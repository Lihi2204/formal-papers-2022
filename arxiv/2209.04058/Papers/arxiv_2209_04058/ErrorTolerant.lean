module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Balkanski, Vasilis Gkatzelis, Xizhi
   Tan, "Strategyproof Scheduling with Predictions", arXiv:2209.04058,
   https://arxiv.org/abs/2209.04058. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04058.ScaledGreedy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `ErrorTolerantScaledGreedy` Mechanism (Section 5)

Formalizes Section 5 (`sec:error`, `main.tex:610-726`) of Eric Balkanski, Vasilis Gkatzelis, and
Xizhi Tan, *"Strategyproof Scheduling with Predictions"* (`arXiv:2209.04058`).

## Formalization notes on Section 5 (`arXiv:2209.04058`)

Two statement-level discrepancies in the literal pseudocode and parameter domain of Section 5 are
formalized alongside public counterexample theorems under standard Lean axioms and repaired
positive theorems:

1. **Line 628 update scope (`mech:errorversionscaledgreedy`, `main.tex:627-629`)**: The literal
   pseudocode updates `r(i, j*) ← 1 / η̄²` for *all* machines `i` satisfying
   `p̂(i*, j*) ≤ p̂(i, j*)`. When `η̄ > 1` and `η(p, p̂) ≤ η̄`, this equalizes `r(i, j*) = 1 / η̄²`
   across multiple machines `i`, allowing jobs from distinct sets `J_{i*}` to collide onto a single
   machine in `p`. This refutes both literal Lemma `lem:errorJ` (`main.tex:645-648`, witnessed by
   `literalErrorTolerantScaledGreedy_J_ne_sdiff_counterexample`) and literal Lemma `lem:errcons` /
   the `η ≤ η̄` clause of the Section 5 Theorem (`main.tex:663-666,721-723`, witnessed by
   `literalErrorTolerantScaledGreedy_errcons_counterexample`). Updating `r(i*, j*) ← 1 / η̄²` only
   for `i = i*` and `r(i, j*) ← 1` for `i ≠ i*` with `p̂(i*, j*) ≤ p̂(i, j*)` (matching the proof
   narrative in `main.tex:650-658`) restores every result of Section 5.
2. **Error-tolerance lower bound `η̄ ≥ 1` (`main.tex:616,692-695,721-723`)**: Because the
   multiplicative prediction error always satisfies `η(p, p̂) ≥ 1`, requiring only `η̄ > 0` allows
   `0 < η̄ < 1`, where `(1 + 1 / γ) η̄² n` can be strictly less than `1` (witnessed by
   `errorTolerantScaledGreedy_errrobust_counterexample_of_lt_one`). Under `1 ≤ η̄`, Lemma
   `lem:errrobust` holds for both the literal and repaired mechanisms.

## Main definitions

* `Papers.arxiv_2209_04058.literalErrorTolerantScaledGreedyAlloc`,
  `Papers.arxiv_2209_04058.literalErrorTolerantScaledGreedyMechanism`: literal Mechanism 3
  (`mech:errorversionscaledgreedy`, `main.tex:615-641`).
* `Papers.arxiv_2209_04058.errorTolerantScaledGreedyAlloc`,
  `Papers.arxiv_2209_04058.errorTolerantScaledGreedyMechanism`: repaired Mechanism 3 setting
  `r(i*, j*) ← 1 / η̄²` and `r(i, j*) ← 1` for `i ≠ i*` with `p̂(i*, j*) ≤ p̂(i, j*)`.

## Main results

* `Papers.arxiv_2209_04058.errorTolerantScaledGreedy_J_eq_sdiff`: Lemma `lem:errorJ`
  (`main.tex:645-648`) for repaired Mechanism 3 under `1 ≤ η̄`.
* `Papers.arxiv_2209_04058.errorTolerantScaledGreedy_errApprox_of_le`: Lemma `lem:errcons`
  (`main.tex:663-666`) for repaired Mechanism 3 under `1 ≤ η̄`.
* `Papers.arxiv_2209_04058.errorTolerantScaledGreedy_isRobust`,
  `Papers.arxiv_2209_04058.literalErrorTolerantScaledGreedy_isRobust`: Lemma `lem:errrobust`
  (`main.tex:692-695`) under `1 ≤ η̄`, for both repaired and literal Mechanism 3.
* `Papers.arxiv_2209_04058.errorTolerantScaledGreedy_isStrategyproof`,
  `Papers.arxiv_2209_04058.literalErrorTolerantScaledGreedy_isStrategyproof`: strategyproofness
  (`main.tex:719`) for both repaired and literal Mechanism 3.
* `Papers.arxiv_2209_04058.errorTolerantScaledGreedy_main`: Section 5 Theorem
  (`main.tex:721-723`) for repaired Mechanism 3 under `0 < γ` and `1 ≤ η̄`.
* `Papers.arxiv_2209_04058.literalErrorTolerantScaledGreedy_J_ne_sdiff_counterexample`,
  `Papers.arxiv_2209_04058.literalErrorTolerantScaledGreedy_errcons_counterexample`,
  `Papers.arxiv_2209_04058.errorTolerantScaledGreedy_errrobust_counterexample_of_lt_one`:
  compiling counterexamples under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_04058

open Cslib.GameTheory.Scheduling

/-! ### Literal and repaired Mechanism 3 definitions -/

section ErrorTolerantDefs

variable {Machine Job : Type*} [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
  [Fintype Job]

/-- Terminal loop state of **literal** Mechanism 3 (`mech:errorversionscaledgreedy`,
`main.tex:620-632`), updating `r(i, j*) ← 1 / η̄²` for all `i` with `p̂(i*, j*) ≤ p̂(i, j*)`. -/
noncomputable abbrev literalErrorTolerantLoopState (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ ηBar : ℝ) : ScaledGreedyState Machine Job :=
  scaledGreedyStateAtWith algo pHat γ (fun _ _ ↦ 1 / ηBar ^ 2) (Fintype.card Job)

/-- Final scaling factors of **literal** Mechanism 3 after lines 633–635 (`eline:enforce1`,
`eline:enforce2`). -/
@[expose] noncomputable def literalErrorTolerantRatio (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ ηBar : ℝ) (i : Machine) (j : Job) : ℝ :=
  if (literalErrorTolerantLoopState algo pHat γ ηBar).assigned j = none ∧ i = algo pHat j then
    1 / ηBar ^ 2
  else
    (literalErrorTolerantLoopState algo pHat γ ηBar).ratio i j

/-- Allocation rule of **literal** Mechanism 3 (`mech:errorversionscaledgreedy`,
`main.tex:615-641`). -/
@[expose] noncomputable def literalErrorTolerantScaledGreedyAlloc (algo : AllocRule Machine Job)
    (γ ηBar : ℝ) : PredictionAllocRule Machine Job :=
  fun pHat ↦
    weightedMinAlloc (literalErrorTolerantRatio algo pHat γ ηBar) (scaledGreedyPrio algo pHat γ)

/-- Strategyproof mechanism of **literal** Mechanism 3 (`mech:errorversionscaledgreedy`). -/
@[expose] noncomputable def literalErrorTolerantScaledGreedyMechanism (algo : AllocRule Machine Job)
    (γ ηBar : ℝ) : PredictionMechanism Machine Job :=
  fun pHat ↦
    weightedMinMechanism (literalErrorTolerantRatio algo pHat γ ηBar)
      (scaledGreedyPrio algo pHat γ)

/-- Terminal loop state of **repaired** Mechanism 3, updating `r(i*, j*) ← 1 / η̄²` for `i = i*`
and `r(i, j*) ← 1` for `i ≠ i*` with `p̂(i*, j*) ≤ p̂(i, j*)`. -/
noncomputable abbrev errorTolerantLoopState (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ ηBar : ℝ) : ScaledGreedyState Machine Job :=
  scaledGreedyStateAtWith algo pHat γ (fun iStar i ↦ if i = iStar then 1 / ηBar ^ 2 else 1)
    (Fintype.card Job)

/-- Final scaling factors of **repaired** Mechanism 3 after lines 633–635. -/
@[expose] noncomputable def errorTolerantRatio (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ ηBar : ℝ) (i : Machine) (j : Job) : ℝ :=
  if (errorTolerantLoopState algo pHat γ ηBar).assigned j = none ∧ i = algo pHat j then
    1 / ηBar ^ 2
  else
    (errorTolerantLoopState algo pHat γ ηBar).ratio i j

/-- Allocation rule of **repaired** Mechanism 3 (`ErrorTolerantScaledGreedy`). -/
@[expose] noncomputable def errorTolerantScaledGreedyAlloc (algo : AllocRule Machine Job)
    (γ ηBar : ℝ) : PredictionAllocRule Machine Job :=
  fun pHat ↦
    weightedMinAlloc (errorTolerantRatio algo pHat γ ηBar) (scaledGreedyPrio algo pHat γ)

/-- Strategyproof mechanism of **repaired** Mechanism 3 (`ErrorTolerantScaledGreedy`). -/
@[expose] noncomputable def errorTolerantScaledGreedyMechanism (algo : AllocRule Machine Job)
    (γ ηBar : ℝ) : PredictionMechanism Machine Job :=
  fun pHat ↦
    weightedMinMechanism (errorTolerantRatio algo pHat γ ηBar) (scaledGreedyPrio algo pHat γ)

theorem literalErrorTolerantLoopState_assigned_eq (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ ηBar : ℝ) :
    (literalErrorTolerantLoopState algo pHat γ ηBar).assigned =
      (scaledGreedyRun algo pHat γ).assigned :=
  (scaledGreedyStateAtWith_assigned_active_eq algo pHat γ _ _ (Fintype.card Job)).1

theorem errorTolerantLoopState_assigned_eq (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ ηBar : ℝ) :
    (errorTolerantLoopState algo pHat γ ηBar).assigned =
      (scaledGreedyRun algo pHat γ).assigned :=
  (scaledGreedyStateAtWith_assigned_active_eq algo pHat γ _ _ (Fintype.card Job)).1

theorem errorTolerantLoopState_jobSet_eq (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ ηBar : ℝ) (i : Machine) :
    (errorTolerantLoopState algo pHat γ ηBar).jobSet i =
      (scaledGreedyRun algo pHat γ).jobSet i := by
  ext j
  simp only [mem_jobSet_iff, errorTolerantLoopState_assigned_eq]

private theorem ratio_pos_of_update_pos (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) {u : Machine → Machine → ℝ}
    (hu : ∀ i₁ i₂, 0 < u i₁ i₂) (k : ℕ) (i : Machine) (j : Job) :
    0 < (scaledGreedyStateAtWith algo pHat γ u k).ratio i j := by
  classical
  induction k with
  | zero =>
    rw [scaledGreedyStateAtWith_zero]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  | succ k ih =>
    rw [scaledGreedyStateAtWith_succ]
    set st := scaledGreedyStateAtWith algo pHat γ u k
    by_cases hT : (scaledGreedyCandidates algo pHat st).Nonempty
    · rw [scaledGreedyStepWith_pos algo pHat γ u st hT]
      by_cases hcond : j = (scaledGreedyPick algo pHat st hT).2 ∧
          pHat (scaledGreedyPick algo pHat st hT).1 (scaledGreedyPick algo pHat st hT).2 ≤
            pHat i (scaledGreedyPick algo pHat st hT).2
      · rw [scaledGreedyUpdate_ratio_pos _ _ _ _ _ hcond.1 hcond.2]
        exact hu _ _
      · rw [scaledGreedyUpdate_ratio_neg _ _ _ _ _ hcond]
        exact ih
    · rw [scaledGreedyStepWith_neg algo pHat γ u st hT]
      exact ih

theorem literalErrorTolerantRatio_pos (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) {ηBar : ℝ} (hη : 0 < ηBar) (i : Machine) (j : Job) :
    0 < literalErrorTolerantRatio algo pHat γ ηBar i j := by
  unfold literalErrorTolerantRatio
  split_ifs
  · positivity
  · exact ratio_pos_of_update_pos algo pHat γ (fun _ _ ↦ by positivity) (Fintype.card Job) i j

theorem errorTolerantRatio_pos (algo : AllocRule Machine Job)
    (pHat : Machine → Job → ℝ) (γ : ℝ) {ηBar : ℝ} (hη : 0 < ηBar) (i : Machine) (j : Job) :
    0 < errorTolerantRatio algo pHat γ ηBar i j := by
  unfold errorTolerantRatio
  split_ifs
  · positivity
  · refine ratio_pos_of_update_pos algo pHat γ (fun iStar k ↦ ?_) (Fintype.card Job) i j
    split_ifs
    · positivity
    · exact zero_lt_one

end ErrorTolerantDefs

/-! ### Positive results for repaired Mechanism 3 (and shared robustness / DSIC) -/

section ErrorTolerantAnalysis

variable {Machine Job : Type*} [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
  [Fintype Job]

/-- Shared robustness engine (`lem:errrobust`, `main.tex:692-717`): any weighted-greedy rule with
tie-breaking `prio` whose scalars satisfy `1 / η̄² ≤ r(i, j)` everywhere and agree with
`ScaledGreedy` whenever `r(i, j) > 1` achieves approximation ratio `(1 + 1 / γ) η̄² n`. -/
private theorem errRobust_of_ratio_bounds (algo : AllocRule Machine Job)
    {γ ηBar : ℝ} (hγ : 0 < γ) (hη : 1 ≤ ηBar)
    {p pHat : Machine → Job → ℝ} (hp : IsNonnegProfile p) (hpHat : IsPositiveProfile pHat)
    {r : Machine → Job → ℝ} (prio : Job → Machine → ℕ)
    (hr_lo : ∀ i j, 1 / ηBar ^ 2 ≤ r i j)
    (hr_gt1 : ∀ i j, 1 < r i j → r i j = (scaledGreedyRun algo pHat γ).ratio i j) :
    makespan p (weightedMinAlloc r prio p) ≤
      (1 + 1 / γ) * ηBar ^ 2 * (Fintype.card Machine : ℝ) * optMakespan p := by
  classical
  have hη_pos : 0 < ηBar := lt_of_lt_of_le zero_lt_one hη
  have hη2_pos : 0 < ηBar ^ 2 := by positivity
  obtain ⟨σStar, hσStar⟩ := exists_makespan_eq_optMakespan p
  set σ := weightedMinAlloc r prio p
  set S1 : Finset Job := Finset.univ.filter fun j ↦ r (σStar j) j ≤ 1
  set S2 : Finset Job := Finset.univ.filter fun j ↦ ¬ r (σStar j) j ≤ 1
  have hjob : ∀ j : Job, p (σ j) j ≤ ηBar ^ 2 * (r (σStar j) j * p (σStar j) j) := fun j ↦ by
    have h1 : (1 / ηBar ^ 2) * p (σ j) j ≤ r (σ j) j * p (σ j) j :=
      mul_le_mul_of_nonneg_right (hr_lo (σ j) j) (hp (σ j) j)
    have h2 : r (σ j) j * p (σ j) j ≤ r (σStar j) j * p (σStar j) j :=
      weightedMinAlloc_le r prio p j (σStar j)
    have h3 : (1 / ηBar ^ 2) * p (σ j) j ≤ r (σStar j) j * p (σStar j) j := h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left h3 hη2_pos.le
    have hcancel : ηBar ^ 2 * ((1 / ηBar ^ 2) * p (σ j) j) = p (σ j) j := by
      field_simp
    rwa [hcancel] at hmul
  have hS1 : ∑ j ∈ S1, p (σ j) j ≤ ηBar ^ 2 * (Fintype.card Machine : ℝ) * optMakespan p := by
    calc ∑ j ∈ S1, p (σ j) j
        ≤ ∑ j ∈ S1, ηBar ^ 2 * p (σStar j) j := Finset.sum_le_sum fun j hj ↦ by
          have hr1 : r (σStar j) j ≤ 1 := (Finset.mem_filter.mp hj).2
          have h1 : r (σStar j) j * p (σStar j) j ≤ 1 * p (σStar j) j :=
            mul_le_mul_of_nonneg_right hr1 (hp (σStar j) j)
          nlinarith [hjob j]
      _ = ηBar ^ 2 * ∑ j ∈ S1, p (σStar j) j := (Finset.mul_sum _ _ _).symm
      _ ≤ ηBar ^ 2 * ∑ j : Job, p (σStar j) j :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
              hp (σStar j) j)
            hη2_pos.le
      _ = ηBar ^ 2 * totalWork p σStar := rfl
      _ ≤ ηBar ^ 2 * ((Fintype.card Machine : ℝ) * makespan p σStar) :=
          mul_le_mul_of_nonneg_left (totalWork_le_card_mul_makespan p σStar) hη2_pos.le
      _ = ηBar ^ 2 * (Fintype.card Machine : ℝ) * optMakespan p := by rw [hσStar]; ring
  have hS2 : ∑ j ∈ S2, p (σ j) j ≤
      ηBar ^ 2 * ((Fintype.card Machine : ℝ) / γ) * optMakespan p := by
    set BigM : Finset Machine := Finset.univ.filter fun i ↦ 1 < scaledGreedyMaxRatio algo pHat γ i
    have hsub : S2 ⊆ BigM.biUnion (assignedJobs σStar) := by
      intro j hj
      have hrgt : 1 < r (σStar j) j := not_le.mp (Finset.mem_filter.mp hj).2
      have hsg_eq := hr_gt1 (σStar j) j hrgt
      have hmax : 1 < scaledGreedyMaxRatio algo pHat γ (σStar j) :=
        (hsg_eq ▸ hrgt).trans_le (le_scaledGreedyMaxRatio algo pHat γ (σStar j) j)
      exact Finset.mem_biUnion.mpr
        ⟨σStar j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax⟩, mem_assignedJobs.mpr rfl⟩
    have hdisj : (BigM : Set Machine).PairwiseDisjoint (assignedJobs σStar) :=
      fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        hne ((mem_assignedJobs.mp hj1).symm.trans (mem_assignedJobs.mp hj2))
    calc ∑ j ∈ S2, p (σ j) j
        ≤ ∑ j ∈ S2, ηBar ^ 2 * ((scaledGreedyRun algo pHat γ).ratio (σStar j) j * p (σStar j) j) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hrgt : 1 < r (σStar j) j := not_le.mp (Finset.mem_filter.mp hj).2
            rw [← hr_gt1 (σStar j) j hrgt]
            exact hjob j
      _ = ηBar ^ 2 * ∑ j ∈ S2,
            (scaledGreedyRun algo pHat γ).ratio (σStar j) j * p (σStar j) j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ηBar ^ 2 * ∑ j ∈ BigM.biUnion (assignedJobs σStar),
            (scaledGreedyRun algo pHat γ).ratio (σStar j) j * p (σStar j) j :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
              mul_nonneg (scaledGreedy_ratio_pos algo pHat γ (Fintype.card Job) _ _).le
                (hp (σStar j) j))
            hη2_pos.le
      _ = ηBar ^ 2 * ∑ i ∈ BigM, ∑ j ∈ assignedJobs σStar i,
            (scaledGreedyRun algo pHat γ).ratio (σStar j) j * p (σStar j) j := by
          rw [Finset.sum_biUnion hdisj]
      _ ≤ ηBar ^ 2 * ∑ i ∈ BigM, scaledGreedyMaxRatio algo pHat γ i * optMakespan p := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) hη2_pos.le
          have hmax_nn : 0 ≤ scaledGreedyMaxRatio algo pHat γ i :=
            (zero_lt_one.trans (Finset.mem_filter.mp hi).2).le
          calc ∑ j ∈ assignedJobs σStar i,
                (scaledGreedyRun algo pHat γ).ratio (σStar j) j * p (σStar j) j
              = ∑ j ∈ assignedJobs σStar i,
                  (scaledGreedyRun algo pHat γ).ratio i j * p i j :=
                Finset.sum_congr rfl fun j hj ↦ by rw [mem_assignedJobs.mp hj]
            _ ≤ ∑ j ∈ assignedJobs σStar i, scaledGreedyMaxRatio algo pHat γ i * p i j :=
                Finset.sum_le_sum fun j _ ↦
                  mul_le_mul_of_nonneg_right (le_scaledGreedyMaxRatio algo pHat γ i j) (hp i j)
            _ = scaledGreedyMaxRatio algo pHat γ i * load p σStar i := (Finset.mul_sum _ _ _).symm
            _ ≤ scaledGreedyMaxRatio algo pHat γ i * makespan p σStar :=
                mul_le_mul_of_nonneg_left (load_le_makespan p σStar i) hmax_nn
            _ = scaledGreedyMaxRatio algo pHat γ i * optMakespan p := by rw [hσStar]
      _ = ηBar ^ 2 * ((∑ i ∈ BigM, scaledGreedyMaxRatio algo pHat γ i) * optMakespan p) := by
          rw [← Finset.sum_mul]
      _ ≤ ηBar ^ 2 * (((Fintype.card Machine : ℝ) / γ) * optMakespan p) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (scaledGreedy_sumMaxRatio_le algo hpHat hγ)
              (optMakespan_nonneg hp))
            hη2_pos.le
      _ = ηBar ^ 2 * ((Fintype.card Machine : ℝ) / γ) * optMakespan p := by ring
  have hpart : ∑ j : Job, p (σ j) j = (∑ j ∈ S1, p (σ j) j) + ∑ j ∈ S2, p (σ j) j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ r (σStar j) j ≤ 1)
      (fun j ↦ p (σ j) j)).symm
  calc makespan p σ ≤ totalWork p σ := makespan_le_totalWork hp σ
    _ = (∑ j ∈ S1, p (σ j) j) + ∑ j ∈ S2, p (σ j) j := hpart
    _ ≤ ηBar ^ 2 * (Fintype.card Machine : ℝ) * optMakespan p +
          ηBar ^ 2 * ((Fintype.card Machine : ℝ) / γ) * optMakespan p := add_le_add hS1 hS2
    _ = (1 + 1 / γ) * ηBar ^ 2 * (Fintype.card Machine : ℝ) * optMakespan p := by ring

private theorem one_div_sq_le_one {ηBar : ℝ} (hη : 1 ≤ ηBar) : 1 / ηBar ^ 2 ≤ 1 := by
  have hη2 : 1 ≤ ηBar ^ 2 := by nlinarith
  exact (div_le_one (by positivity)).mpr hη2

/-- **Lemma (`lem:errrobust`, `main.tex:692-695`) for repaired Mechanism 3** under `1 ≤ η̄` and
`0 < γ`: `ErrorTolerantScaledGreedy` is `(1 + 1 / γ) η̄² n`-robust. -/
theorem errorTolerantScaledGreedy_isRobust (algo : AllocRule Machine Job)
    {γ ηBar : ℝ} (hγ : 0 < γ) (hη : 1 ≤ ηBar)
    {p pHat : Machine → Job → ℝ} (hp : IsNonnegProfile p) (hpHat : IsPositiveProfile pHat) :
    makespan p (errorTolerantScaledGreedyAlloc algo γ ηBar pHat p) ≤
      (1 + 1 / γ) * ηBar ^ 2 * (Fintype.card Machine : ℝ) * optMakespan p := by
  have h1le : 1 / ηBar ^ 2 ≤ 1 := one_div_sq_le_one hη
  refine errRobust_of_ratio_bounds algo hγ hη hp hpHat (scaledGreedyPrio algo pHat γ) ?_ ?_
  · intro i j
    unfold errorTolerantRatio
    split_ifs
    · exact le_rfl
    · have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ
        (fun iStar k ↦ if k = iStar then 1 / ηBar ^ 2 else 1) (Fintype.card Job) i j
      cases hass : (errorTolerantLoopState algo pHat γ ηBar).assigned j with
      | none =>
        rw [hass] at hspec
        exact h1le.trans (hspec ▸ le_max_right _ _)
      | some iStar =>
        rw [hass] at hspec
        dsimp only at hspec
        split_ifs at hspec with hle hEq
        · rw [hspec]
        · rw [hspec]; exact h1le
        · rw [hspec]
          have hlt := (lt_of_not_ge hle).trans (scaledGreedyStateAtWith_assigned_lt hass)
          exact h1le.trans ((one_lt_div (hpHat i j)).mpr hlt).le
  · intro i j hrgt
    unfold errorTolerantRatio at hrgt ⊢
    split_ifs at hrgt ⊢ with hcond
    · linarith
    · have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ
        (fun iStar k ↦ if k = iStar then 1 / ηBar ^ 2 else 1) (Fintype.card Job) i j
      have hspec_sg := scaledGreedyStateAtWith_ratio_spec algo hpHat γ (fun _ _ ↦ 1)
        (Fintype.card Job) i j
      have hass_eq := errorTolerantLoopState_assigned_eq algo pHat γ ηBar
      cases hass : (errorTolerantLoopState algo pHat γ ηBar).assigned j with
      | none =>
        have hass_sg : (scaledGreedyRun algo pHat γ).assigned j = none := by
          rw [← hass_eq, hass]
        rw [hass] at hspec
        rw [hass_sg] at hspec_sg
        exact hspec.trans hspec_sg.symm
      | some iStar =>
        have hass_sg : (scaledGreedyRun algo pHat γ).assigned j = some iStar := by
          rw [← hass_eq, hass]
        rw [hass] at hspec
        rw [hass_sg] at hspec_sg
        dsimp only at hspec hspec_sg
        split_ifs at hspec hspec_sg with hle hEq
        · linarith
        · linarith
        · exact hspec.trans hspec_sg.symm

/-- **Lemma (`lem:errrobust`, `main.tex:692-695`) for literal Mechanism 3** under `1 ≤ η̄` and
`0 < γ`: even the literal pseudocode is `(1 + 1 / γ) η̄² n`-robust when `1 ≤ η̄`. -/
theorem literalErrorTolerantScaledGreedy_isRobust (algo : AllocRule Machine Job)
    {γ ηBar : ℝ} (hγ : 0 < γ) (hη : 1 ≤ ηBar)
    {p pHat : Machine → Job → ℝ} (hp : IsNonnegProfile p) (hpHat : IsPositiveProfile pHat) :
    makespan p (literalErrorTolerantScaledGreedyAlloc algo γ ηBar pHat p) ≤
      (1 + 1 / γ) * ηBar ^ 2 * (Fintype.card Machine : ℝ) * optMakespan p := by
  have h1le : 1 / ηBar ^ 2 ≤ 1 := one_div_sq_le_one hη
  refine errRobust_of_ratio_bounds algo hγ hη hp hpHat (scaledGreedyPrio algo pHat γ) ?_ ?_
  · intro i j
    unfold literalErrorTolerantRatio
    split_ifs
    · exact le_rfl
    · have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ
        (fun _ _ ↦ 1 / ηBar ^ 2) (Fintype.card Job) i j
      cases hass : (literalErrorTolerantLoopState algo pHat γ ηBar).assigned j with
      | none =>
        rw [hass] at hspec
        exact h1le.trans (hspec ▸ le_max_right _ _)
      | some iStar =>
        rw [hass] at hspec
        dsimp only at hspec
        split_ifs at hspec with hle
        · rw [hspec]
        · rw [hspec]
          have hlt := (lt_of_not_ge hle).trans (scaledGreedyStateAtWith_assigned_lt hass)
          exact h1le.trans ((one_lt_div (hpHat i j)).mpr hlt).le
  · intro i j hrgt
    unfold literalErrorTolerantRatio at hrgt ⊢
    split_ifs at hrgt ⊢ with hcond
    · linarith
    · have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ
        (fun _ _ ↦ 1 / ηBar ^ 2) (Fintype.card Job) i j
      have hspec_sg := scaledGreedyStateAtWith_ratio_spec algo hpHat γ (fun _ _ ↦ 1)
        (Fintype.card Job) i j
      have hass_eq := literalErrorTolerantLoopState_assigned_eq algo pHat γ ηBar
      cases hass : (literalErrorTolerantLoopState algo pHat γ ηBar).assigned j with
      | none =>
        have hass_sg : (scaledGreedyRun algo pHat γ).assigned j = none := by
          rw [← hass_eq, hass]
        rw [hass] at hspec
        rw [hass_sg] at hspec_sg
        exact hspec.trans hspec_sg.symm
      | some iStar =>
        have hass_sg : (scaledGreedyRun algo pHat γ).assigned j = some iStar := by
          rw [← hass_eq, hass]
        rw [hass] at hspec
        rw [hass_sg] at hspec_sg
        dsimp only at hspec hspec_sg
        split_ifs at hspec hspec_sg with hle
        · linarith
        · exact hspec.trans hspec_sg.symm

/-- Exact job assignment characterization for repaired Mechanism 3 when `η(p, p̂) ≤ η̄` and
`1 ≤ η̄`: every `j ∈ J_{i'}` is assigned to `i'`, and every `j ∉ ⋃_i J_i` is assigned to `î_j`. -/
theorem errorTolerantScaledGreedy_alloc_eq_of_error_le (algo : AllocRule Machine Job)
    (γ : ℝ) {ηBar : ℝ} (hη : 1 ≤ ηBar)
    {p pHat : Machine → Job → ℝ} (hp : IsPositiveProfile p) (hpHat : IsPositiveProfile pHat)
    (herr : predictionError p pHat ≤ ηBar) (j : Job) :
    match (errorTolerantLoopState algo pHat γ ηBar).assigned j with
    | some i' => errorTolerantScaledGreedyAlloc algo γ ηBar pHat p j = i'
    | none => errorTolerantScaledGreedyAlloc algo γ ηBar pHat p j = algo pHat j := by
  have hη_pos : 0 < ηBar := lt_of_lt_of_le zero_lt_one hη
  have hη2_pos : 0 < ηBar ^ 2 := by positivity
  set η := predictionError p pHat
  have hη_ge1 : 1 ≤ η := one_le_predictionError hp hpHat
  have hη_pos' : 0 < η := lt_of_lt_of_le zero_lt_one hη_ge1
  have hηsq_le : η ^ 2 / ηBar ^ 2 ≤ 1 := by
    rw [div_le_one hη2_pos]
    nlinarith
  have hass_eq := errorTolerantLoopState_assigned_eq algo pHat γ ηBar
  cases hass : (errorTolerantLoopState algo pHat γ ηBar).assigned j with
  | some i' =>
    dsimp only
    rw [errorTolerantScaledGreedyAlloc, weightedMinAlloc_eq_iff]
    intro k hki
    have hlt_pred : pHat i' j < pHat (algo pHat j) j :=
      scaledGreedyStateAtWith_assigned_lt hass
    have hne_pred : i' ≠ algo pHat j := fun heq ↦ by
      rw [heq] at hlt_pred; exact lt_irrefl _ hlt_pred
    have hri' : errorTolerantRatio algo pHat γ ηBar i' j = 1 / ηBar ^ 2 := by
      unfold errorTolerantRatio
      rw [ite_eq_right (by simp [hass])]
      have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ
        (fun iStar m ↦ if m = iStar then 1 / ηBar ^ 2 else 1) (Fintype.card Job) i' j
      rw [hass] at hspec
      simp only [le_rfl, ↓reduceIte] at hspec
      exact hspec
    have hrk_pos : 0 < errorTolerantRatio algo pHat γ ηBar k j :=
      errorTolerantRatio_pos algo pHat γ hη_pos k j
    have hkey : pHat i' j ≤ errorTolerantRatio algo pHat γ ηBar k j * pHat k j ∧
        (k = algo pHat j → pHat i' j < errorTolerantRatio algo pHat γ ηBar k j * pHat k j) := by
      have hrk_def : errorTolerantRatio algo pHat γ ηBar k j =
          (errorTolerantLoopState algo pHat γ ηBar).ratio k j := by
        unfold errorTolerantRatio; rw [ite_eq_right (by simp [hass])]
      rw [hrk_def]
      have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ
        (fun iStar m ↦ if m = iStar then 1 / ηBar ^ 2 else 1) (Fintype.card Job) k j
      rw [hass] at hspec
      dsimp only at hspec
      by_cases hle : pHat i' j ≤ pHat k j
      · simp only [hle, hki, ↓reduceIte] at hspec
        rw [hspec, one_mul]
        exact ⟨hle, fun hk ↦ hk ▸ hlt_pred⟩
      · simp only [hle, ↓reduceIte] at hspec
        rw [hspec, div_mul_cancel₀ _ (hpHat k j).ne']
        exact ⟨hlt_pred.le, fun _ ↦ hlt_pred⟩
    have hpi' : p i' j ≤ η * pHat i' j := (le_predictionError_mul hp hpHat i' j).1
    have hpk : pHat k j ≤ η * p k j := (le_predictionError_mul hp hpHat k j).2
    have hchain_le : errorTolerantRatio algo pHat γ ηBar i' j * p i' j ≤
        errorTolerantRatio algo pHat γ ηBar k j * p k j := by
      rw [hri']
      calc (1 / ηBar ^ 2) * p i' j
          ≤ (1 / ηBar ^ 2) * (η * pHat i' j) :=
            mul_le_mul_of_nonneg_left hpi' (by positivity)
        _ ≤ (1 / ηBar ^ 2) * (η * (errorTolerantRatio algo pHat γ ηBar k j * pHat k j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey.1 hη_pos'.le) (by positivity)
        _ ≤ (1 / ηBar ^ 2) * (η * (errorTolerantRatio algo pHat γ ηBar k j * (η * p k j))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpk hrk_pos.le) hη_pos'.le)
              (by positivity)
        _ = (η ^ 2 / ηBar ^ 2) * (errorTolerantRatio algo pHat γ ηBar k j * p k j) := by ring
        _ ≤ 1 * (errorTolerantRatio algo pHat γ ηBar k j * p k j) :=
            mul_le_mul_of_nonneg_right hηsq_le (mul_nonneg hrk_pos.le (hp k j).le)
        _ = errorTolerantRatio algo pHat γ ηBar k j * p k j := one_mul _
    refine ⟨hchain_le, fun hbetter ↦ ?_⟩
    have hprio_i' : scaledGreedyPrio algo pHat γ j i' = 1 :=
      scaledGreedyPrio_eq_one algo pHat γ hne_pred (hass_eq ▸ hass)
    by_cases hkpred : k = algo pHat j
    · rw [hri']
      calc (1 / ηBar ^ 2) * p i' j
          ≤ (1 / ηBar ^ 2) * (η * pHat i' j) :=
            mul_le_mul_of_nonneg_left hpi' (by positivity)
        _ < (1 / ηBar ^ 2) * (η * (errorTolerantRatio algo pHat γ ηBar k j * pHat k j)) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hkey.2 hkpred) hη_pos') (by positivity)
        _ ≤ (1 / ηBar ^ 2) * (η * (errorTolerantRatio algo pHat γ ηBar k j * (η * p k j))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpk hrk_pos.le) hη_pos'.le)
              (by positivity)
        _ = (η ^ 2 / ηBar ^ 2) * (errorTolerantRatio algo pHat γ ηBar k j * p k j) := by ring
        _ ≤ 1 * (errorTolerantRatio algo pHat γ ηBar k j * p k j) :=
            mul_le_mul_of_nonneg_right hηsq_le (mul_nonneg hrk_pos.le (hp k j).le)
        _ = errorTolerantRatio algo pHat γ ηBar k j * p k j := one_mul _
    · have hprio_k : scaledGreedyPrio algo pHat γ j k = 2 := by
        have hnotk : (scaledGreedyRun algo pHat γ).assigned j ≠ some k := by
          rw [← hass_eq, hass]; intro h; exact hki (Option.some.inj h).symm
        exact scaledGreedyPrio_eq_two algo pHat γ hkpred hnotk
      rcases hbetter with hplt | ⟨hpeq, _⟩ <;> omega
  | none =>
    dsimp only
    rw [errorTolerantScaledGreedyAlloc, weightedMinAlloc_eq_iff]
    intro k hki
    have hrp : errorTolerantRatio algo pHat γ ηBar (algo pHat j) j = 1 / ηBar ^ 2 := by
      unfold errorTolerantRatio
      rw [ite_eq_left ⟨hass, rfl⟩]
    have hrk_pos : 0 < errorTolerantRatio algo pHat γ ηBar k j :=
      errorTolerantRatio_pos algo pHat γ hη_pos k j
    have hrk_ge : pHat (algo pHat j) j ≤ errorTolerantRatio algo pHat γ ηBar k j * pHat k j := by
      unfold errorTolerantRatio
      rw [ite_eq_right (by simp [hki])]
      have hspec := scaledGreedyStateAtWith_ratio_spec algo hpHat γ
        (fun iStar m ↦ if m = iStar then 1 / ηBar ^ 2 else 1) (Fintype.card Job) k j
      rw [hass] at hspec
      dsimp only at hspec
      rw [hspec]
      calc pHat (algo pHat j) j = (pHat (algo pHat j) j / pHat k j) * pHat k j :=
            (div_mul_cancel₀ _ (hpHat k j).ne').symm
        _ ≤ max (pHat (algo pHat j) j / pHat k j) 1 * pHat k j :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (hpHat k j).le
    have hpp : p (algo pHat j) j ≤ η * pHat (algo pHat j) j :=
      (le_predictionError_mul hp hpHat (algo pHat j) j).1
    have hpk : pHat k j ≤ η * p k j := (le_predictionError_mul hp hpHat k j).2
    have hchain_le : errorTolerantRatio algo pHat γ ηBar (algo pHat j) j * p (algo pHat j) j ≤
        errorTolerantRatio algo pHat γ ηBar k j * p k j := by
      rw [hrp]
      calc (1 / ηBar ^ 2) * p (algo pHat j) j
          ≤ (1 / ηBar ^ 2) * (η * pHat (algo pHat j) j) :=
            mul_le_mul_of_nonneg_left hpp (by positivity)
        _ ≤ (1 / ηBar ^ 2) * (η * (errorTolerantRatio algo pHat γ ηBar k j * pHat k j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrk_ge hη_pos'.le) (by positivity)
        _ ≤ (1 / ηBar ^ 2) * (η * (errorTolerantRatio algo pHat γ ηBar k j * (η * p k j))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpk hrk_pos.le) hη_pos'.le)
              (by positivity)
        _ = (η ^ 2 / ηBar ^ 2) * (errorTolerantRatio algo pHat γ ηBar k j * p k j) := by ring
        _ ≤ 1 * (errorTolerantRatio algo pHat γ ηBar k j * p k j) :=
            mul_le_mul_of_nonneg_right hηsq_le (mul_nonneg hrk_pos.le (hp k j).le)
        _ = errorTolerantRatio algo pHat γ ηBar k j * p k j := one_mul _
    refine ⟨hchain_le, fun hbetter ↦ ?_⟩
    have hprio_p : scaledGreedyPrio algo pHat γ j (algo pHat j) = 0 :=
      scaledGreedyPrio_eq_zero algo pHat γ j
    have hprio_k : 0 < scaledGreedyPrio algo pHat γ j k :=
      scaledGreedyPrio_pos_of_ne algo pHat γ hki
    rcases hbetter with hplt | ⟨hpeq, _⟩ <;> omega

/-- **Lemma (`lem:errorJ`, `main.tex:645-648`) for repaired Mechanism 3**: when `1 ≤ η̄` and
`η(p, p̂) ≤ η̄`, for every machine `i`, `J_i = M_i \ M̂_i`. -/
theorem errorTolerantScaledGreedy_J_eq_sdiff [DecidableEq Job] (algo : AllocRule Machine Job)
    (γ : ℝ) {ηBar : ℝ} (hη : 1 ≤ ηBar)
    {p pHat : Machine → Job → ℝ} (hp : IsPositiveProfile p) (hpHat : IsPositiveProfile pHat)
    (herr : predictionError p pHat ≤ ηBar) (i : Machine) :
    (errorTolerantLoopState algo pHat γ ηBar).jobSet i =
      assignedJobs (errorTolerantScaledGreedyAlloc algo γ ηBar pHat p) i \
        assignedJobs (algo pHat) i := by
  ext j
  rw [mem_jobSet_iff, Finset.mem_sdiff, mem_assignedJobs, mem_assignedJobs]
  have hchar := errorTolerantScaledGreedy_alloc_eq_of_error_le algo γ hη hp hpHat herr j
  cases hass : (errorTolerantLoopState algo pHat γ ηBar).assigned j with
  | none =>
    rw [hass] at hchar
    simp only [reduceCtorEq, false_iff, not_and, not_not]
    intro h
    exact hchar.symm.trans h
  | some i' =>
    rw [hass] at hchar
    dsimp only at hchar
    have hlt := scaledGreedyStateAtWith_assigned_lt hass
    have hne : i' ≠ algo pHat j := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    constructor
    · intro heq
      have hi : i' = i := Option.some.inj heq
      subst hi
      exact ⟨hchar, hne.symm⟩
    · rintro ⟨halloc, _⟩
      have hi : i' = i := hchar.symm.trans halloc
      rw [hi]

/-- **Lemma (`lem:errcons`, `main.tex:663-666`) for repaired Mechanism 3**: when `1 ≤ η̄`, `0 ≤ γ`,
`algo` is `α`-approximate, and `η(p, p̂) ≤ η̄`, the makespan of repaired Mechanism 3 is at most
`(2 + γ) α η(p, p̂)² OPT(p)`. -/
theorem errorTolerantScaledGreedy_errApprox_of_le {algo : AllocRule Machine Job} {α : ℝ}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile α)
    {γ ηBar : ℝ} (hγ : 0 ≤ γ) (hη : 1 ≤ ηBar)
    {p pHat : Machine → Job → ℝ} (hp : IsPositiveProfile p) (hpHat : IsPositiveProfile pHat)
    (herr : predictionError p pHat ≤ ηBar) :
    makespan p (errorTolerantScaledGreedyAlloc algo γ ηBar pHat p) ≤
      (2 + γ) * α * (predictionError p pHat) ^ 2 * optMakespan p := by
  classical
  set η := predictionError p pHat
  have hη_ge1 : 1 ≤ η := one_le_predictionError hp hpHat
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_one hη_ge1
  set σ := errorTolerantScaledGreedyAlloc algo γ ηBar pHat p
  -- Step 1: Bound `makespan pHat σ ≤ (2 + γ) * α * optMakespan pHat`.
  have hms_hat : makespan pHat σ ≤ (2 + γ) * α * optMakespan pHat := by
    rw [makespan_le_iff]
    intro i
    rw [load_eq_sum_assignedJobs]
    have hdisj : Disjoint (assignedJobs σ i ∩ assignedJobs (algo pHat) i)
        (assignedJobs σ i \ assignedJobs (algo pHat) i) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
    have hunion : (assignedJobs σ i ∩ assignedJobs (algo pHat) i) ∪
        (assignedJobs σ i \ assignedJobs (algo pHat) i) = assignedJobs σ i := by
      ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← hunion, Finset.sum_union hdisj]
    have hcap : ∑ j ∈ assignedJobs σ i ∩ assignedJobs (algo pHat) i, pHat i j ≤
        makespan pHat (algo pHat) := by
      calc ∑ j ∈ assignedJobs σ i ∩ assignedJobs (algo pHat) i, pHat i j
          ≤ ∑ j ∈ assignedJobs (algo pHat) i, pHat i j :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ ↦
              (hpHat i j).le
        _ = load pHat (algo pHat) i := rfl
        _ ≤ makespan pHat (algo pHat) := load_le_makespan pHat (algo pHat) i
    have hsdiff : ∑ j ∈ assignedJobs σ i \ assignedJobs (algo pHat) i, pHat i j ≤
        (1 + γ) * makespan pHat (algo pHat) := by
      rw [← errorTolerantScaledGreedy_J_eq_sdiff algo γ hη hp hpHat herr i,
        errorTolerantLoopState_jobSet_eq]
      exact scaledGreedy_jobSet_load_le algo hpHat.isNonnegProfile hγ i
    have halgo_le : makespan pHat (algo pHat) ≤ α * optMakespan pHat := halgo pHat hpHat
    have h2γ_nn : 0 ≤ 2 + γ := by linarith
    calc (∑ j ∈ assignedJobs σ i ∩ assignedJobs (algo pHat) i, pHat i j) +
            ∑ j ∈ assignedJobs σ i \ assignedJobs (algo pHat) i, pHat i j
        ≤ (2 + γ) * makespan pHat (algo pHat) := by linarith
      _ ≤ (2 + γ) * (α * optMakespan pHat) := mul_le_mul_of_nonneg_left halgo_le h2γ_nn
      _ = (2 + γ) * α * optMakespan pHat := by ring
  -- Step 2: Relate `optMakespan pHat ≤ η * optMakespan p`.
  have hopt_hat : optMakespan pHat ≤ η * optMakespan p := by
    obtain ⟨σStar, hσStar⟩ := exists_makespan_eq_optMakespan p
    calc optMakespan pHat ≤ makespan pHat σStar := optMakespan_le_makespan pHat σStar
      _ ≤ η * makespan p σStar := by
          rw [makespan_le_iff]
          intro i
          calc load pHat σStar i
              = ∑ j ∈ assignedJobs σStar i, pHat i j := rfl
            _ ≤ ∑ j ∈ assignedJobs σStar i, η * p i j :=
                Finset.sum_le_sum fun j _ ↦ (le_predictionError_mul hp hpHat i j).2
            _ = η * load p σStar i := (Finset.mul_sum _ _ _).symm
            _ ≤ η * makespan p σStar := mul_le_mul_of_nonneg_left (load_le_makespan p σStar i)
                  hη_pos.le
      _ = η * optMakespan p := by rw [hσStar]
  -- Step 3: Relate `makespan p σ ≤ η * makespan pHat σ`.
  have hms_p : makespan p σ ≤ η * makespan pHat σ := by
    rw [makespan_le_iff]
    intro i
    calc load p σ i = ∑ j ∈ assignedJobs σ i, p i j := rfl
      _ ≤ ∑ j ∈ assignedJobs σ i, η * pHat i j :=
          Finset.sum_le_sum fun j _ ↦ (le_predictionError_mul hp hpHat i j).1
      _ = η * load pHat σ i := (Finset.mul_sum _ _ _).symm
      _ ≤ η * makespan pHat σ := mul_le_mul_of_nonneg_left (load_le_makespan pHat σ i) hη_pos.le
  -- Combine Steps 1–3 (handling empty `Job` separately so `α ≥ 0` is never needed vacuously).
  by_cases hJ : Nonempty Job
  · have hpos1 : 0 < optMakespan pHat := optMakespan_pos hpHat
    have hpos2 : 0 < makespan pHat (algo pHat) := makespan_pos hpHat (algo pHat)
    have hα_nn : 0 ≤ α :=
      (pos_of_mul_pos_left (hpos2.trans_le (halgo pHat hpHat)) hpos1.le).le
    calc makespan p σ ≤ η * makespan pHat σ := hms_p
      _ ≤ η * ((2 + γ) * α * optMakespan pHat) := mul_le_mul_of_nonneg_left hms_hat hη_pos.le
      _ = (2 + γ) * α * η * optMakespan pHat := by ring
      _ ≤ (2 + γ) * α * η * (η * optMakespan p) :=
          mul_le_mul_of_nonneg_left hopt_hat (by positivity)
      _ = (2 + γ) * α * η ^ 2 * optMakespan p := by ring
  · rw [not_nonempty_iff] at hJ
    have hzero : ∀ τ : Job → Machine, makespan p τ = 0 := fun τ ↦
      le_antisymm (makespan_le_iff.mpr fun i ↦ by simp [load, rowLoad])
        (makespan_nonneg hp.isNonnegProfile τ)
    have hopt0 : optMakespan p = 0 := by
      obtain ⟨τ, hτ⟩ := exists_makespan_eq_optMakespan p
      rw [← hτ, hzero τ]
    rw [hzero σ, hopt0, mul_zero]

/-- Strategyproofness of repaired Mechanism 3 (`main.tex:719`) for any `η̄ > 0`. -/
theorem errorTolerantScaledGreedy_isStrategyproof (algo : AllocRule Machine Job) (γ : ℝ)
    {ηBar : ℝ} (hη : 0 < ηBar) :
    (errorTolerantScaledGreedyMechanism algo γ ηBar).IsStrategyproof :=
  fun pHat ↦
    weightedMinMechanism_isDSIC (errorTolerantRatio_pos algo pHat γ hη)
      (scaledGreedyPrio algo pHat γ)

/-- Strategyproofness of literal Mechanism 3 (`main.tex:719`) for any `η̄ > 0`. -/
theorem literalErrorTolerantScaledGreedy_isStrategyproof (algo : AllocRule Machine Job) (γ : ℝ)
    {ηBar : ℝ} (hη : 0 < ηBar) :
    (literalErrorTolerantScaledGreedyMechanism algo γ ηBar).IsStrategyproof :=
  fun pHat ↦
    weightedMinMechanism_isDSIC (literalErrorTolerantRatio_pos algo pHat γ hη)
      (scaledGreedyPrio algo pHat γ)

/-- **Section 5 Theorem (`main.tex:721-723`) for repaired Mechanism 3** under `0 < γ` and `1 ≤ η̄`:
repaired `ErrorTolerantScaledGreedy` is strategyproof, achieves `(2 + γ) α η²` approximation
whenever `η(p, p̂) ≤ η̄`, and achieves `(1 + 1 / γ) η̄² n` approximation for all strictly positive
instances and predictions. -/
theorem errorTolerantScaledGreedy_main {algo : AllocRule Machine Job} {α : ℝ}
    (halgo : IsApproxSchedulingAlg algo IsPositiveProfile α)
    {γ ηBar : ℝ} (hγ : 0 < γ) (hη : 1 ≤ ηBar) :
    (errorTolerantScaledGreedyMechanism algo γ ηBar).IsStrategyproof ∧
      (∀ p pHat, IsPositiveProfile p → IsPositiveProfile pHat →
        predictionError p pHat ≤ ηBar →
        makespan p ((errorTolerantScaledGreedyMechanism algo γ ηBar pHat).alloc p) ≤
          (2 + γ) * α * (predictionError p pHat) ^ 2 * optMakespan p) ∧
      (errorTolerantScaledGreedyMechanism algo γ ηBar).IsRobustOn IsPositiveProfile
        ((1 + 1 / γ) * ηBar ^ 2 * (Fintype.card Machine : ℝ)) :=
  ⟨errorTolerantScaledGreedy_isStrategyproof algo γ (lt_of_lt_of_le zero_lt_one hη),
    fun _ _ hp hpHat herr ↦
      errorTolerantScaledGreedy_errApprox_of_le halgo hγ.le hη hp hpHat herr,
    fun _ _ hp hpHat ↦
      errorTolerantScaledGreedy_isRobust algo hγ hη hp.isNonnegProfile hpHat⟩

end ErrorTolerantAnalysis

/-! ### Public counterexamples for literal Mechanism 3 and `0 < η̄ < 1` -/

section Section5Counterexamples

/-- **Counterexample to literal Lemma `lem:errorJ` (`main.tex:627-629,645-648`)**:
on `Machine = Fin 3`, `Job = Fin 2`, `γ = 1 / 4 ∈ (0, 3 / 2 - 1)`, `η̄ = 2 ≥ 1`, and exact
optimal `algo = optSchedule` (`α = 1`), there exist strictly positive instances `p, p̂` with
`η(p, p̂) ≤ 2` such that literal Mechanism 3 has `J₀ ≠ M₀ \ M̂₀`. -/
theorem literalErrorTolerantScaledGreedy_J_ne_sdiff_counterexample :
    ∃ (p pHat : Fin 3 → Fin 2 → ℝ),
      IsPositiveProfile p ∧
      IsPositiveProfile pHat ∧
      predictionError p pHat ≤ 2 ∧
      (literalErrorTolerantLoopState optSchedule pHat (1 / 4) 2).jobSet 0 ≠
        assignedJobs (literalErrorTolerantScaledGreedyAlloc optSchedule (1 / 4) 2 pHat p) 0 \
          assignedJobs (optSchedule pHat) 0 := by
  let pHat : Fin 3 → Fin 2 → ℝ := fun i j ↦
    if j = 0 then
      if i = 0 then 1 else if i = 1 then 2 else 10
    else
      if i = 0 then 2 else 10
  let p : Fin 3 → Fin 2 → ℝ := fun i j ↦
    if j = 0 then
      if i = 0 then 2 else if i = 1 then 1 else 10
    else
      if i = 0 then 2 else 10
  have hp_pos : IsPositiveProfile p := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [p]
  have hpHat_pos : IsPositiveProfile pHat := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [pHat]
  have herr : predictionError p pHat ≤ 2 := by
    rw [predictionError_le_iff (by norm_num)]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [p, pHat]
  -- Optimal makespan of `pHat` is `2`, uniquely achieved by `0 ↦ 1`, `1 ↦ 0`.
  have hopt_le : optMakespan pHat ≤ 2 := by
    let σ₀ : Fin 2 → Fin 3 := fun j ↦ if j = 0 then 1 else 0
    refine (optMakespan_le_makespan pHat σ₀).trans (makespan_le_iff.mpr fun i ↦ ?_)
    fin_cases i <;>
      simp only [load, rowLoad, Finset.sum_filter, Fin.sum_univ_two, σ₀, pHat] <;>
      norm_num
  have hms_opt : makespan pHat (optSchedule pHat) ≤ 2 := by
    rw [makespan_optSchedule]; exact hopt_le
  have hσHat1 : optSchedule pHat 1 = 0 := by
    by_contra hne
    have h10 : (10 : ℝ) ≤ makespan pHat (optSchedule pHat) := by
      have hv : pHat (optSchedule pHat 1) 1 = 10 := by
        cases h : optSchedule pHat 1 using Fin.cases with
        | zero => exact absurd h hne
        | succ k => fin_cases k <;> norm_num [pHat]
      rw [← hv]
      exact entry_le_makespan hpHat_pos.isNonnegProfile (optSchedule pHat) 1
    linarith
  have hσHat0 : optSchedule pHat 0 = 1 := by
    cases h : optSchedule pHat 0 using Fin.cases with
    | zero =>
      have h3 : (3 : ℝ) ≤ load pHat (optSchedule pHat) 0 := by
        simp only [load, rowLoad, Fin.sum_univ_two, h, hσHat1, Finset.sum_filter]
        norm_num [pHat]
      linarith [load_le_makespan pHat (optSchedule pHat) 0]
    | succ k =>
      fin_cases k
      · rfl
      · have h10 : (10 : ℝ) ≤ makespan pHat (optSchedule pHat) := by
          have hv : pHat (optSchedule pHat 0) 0 = 10 := by rw [h]; norm_num [pHat]
          rw [← hv]
          exact entry_le_makespan hpHat_pos.isNonnegProfile (optSchedule pHat) 0
        linarith
  -- Show job `0` must be assigned to machine `0` in `literalErrorTolerantLoopState`.
  set st := literalErrorTolerantLoopState optSchedule pHat (1 / 4) 2
  have hnot_ass1 : st.assigned 1 = none := by
    cases h : st.assigned 1 with
    | none => rfl
    | some i =>
      have hlt := scaledGreedyStateAtWith_assigned_lt h
      rw [hσHat1] at hlt
      fin_cases i <;> norm_num [pHat] at hlt
  have hass0 : st.assigned 0 = some 0 := by
    cases h : st.assigned 0 with
    | some i =>
      have hlt := scaledGreedyStateAtWith_assigned_lt h
      rw [hσHat0] at hlt
      fin_cases i
      · rfl
      · norm_num [pHat] at hlt
      · norm_num [pHat] at hlt
    | none =>
      -- If job `0` remained unassigned, `J_0 = ∅` so `0 ∈ st.active` and `(0, 0) ∈ T`, impossible.
      have hJ0_empty : st.jobSet 0 = ∅ := by
        ext j
        simp only [mem_jobSet_iff, Finset.notMem_empty, iff_false]
        fin_cases j
        · simp [h]
        · simp [hnot_ass1]
      have hms_pos : 0 < makespan pHat (optSchedule pHat) :=
        makespan_pos hpHat_pos (optSchedule pHat)
      have h0_act : (0 : Fin 3) ∈ st.active := by
        apply mem_active_of_jobSet_sum_lt
        rw [hJ0_empty, Finset.sum_empty]
        linarith
      have hlt0 : pHat 0 0 < pHat (optSchedule pHat 0) 0 := by rw [hσHat0]; norm_num [pHat]
      obtain ⟨i', hi'T, _⟩ := exists_mem_scaledGreedyCandidates h h0_act hlt0
      rw [scaledGreedyCandidates_run_empty] at hi'T
      exact False.elim (Finset.notMem_empty _ hi'T)
  -- Compute literal ratios on job `0`: all three machines receive `1 / 4`.
  have hr0 : ∀ i : Fin 3, literalErrorTolerantRatio optSchedule pHat (1 / 4) 2 i 0 = 1 / 4 := by
    intro i
    unfold literalErrorTolerantRatio
    have hnot : ¬ (st.assigned 0 = none ∧ i = optSchedule pHat 0) := by
      intro hc; exact Option.some_ne_none _ (hass0.symm.trans hc.1)
    rw [ite_eq_right hnot]
    have hspec := scaledGreedyStateAtWith_ratio_spec optSchedule hpHat_pos (1 / 4)
      (fun _ _ ↦ 1 / (2 : ℝ) ^ 2) (Fintype.card (Fin 2)) i 0
    rw [hass0] at hspec
    dsimp only at hspec
    have hle : pHat 0 0 ≤ pHat i 0 := by fin_cases i <;> norm_num [pHat]
    rw [ite_eq_left hle] at hspec
    rw [hspec]
    norm_num
  -- Therefore literal Mechanism 3 assigns job `0` to machine `1` (since `p 1 0 = 1 < 2 = p 0 0`).
  have halloc0 : literalErrorTolerantScaledGreedyAlloc optSchedule (1 / 4) 2 pHat p 0 = 1 := by
    rw [literalErrorTolerantScaledGreedyAlloc, weightedMinAlloc_eq_iff]
    intro k hk
    have hstrict : literalErrorTolerantRatio optSchedule pHat (1 / 4) 2 1 0 * p 1 0 <
        literalErrorTolerantRatio optSchedule pHat (1 / 4) 2 k 0 * p k 0 := by
      rw [hr0 1, hr0 k]
      fin_cases k
      · norm_num [p]
      · exact absurd rfl hk
      · norm_num [p]
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  refine ⟨p, pHat, hp_pos, hpHat_pos, herr, ?_⟩
  intro heq
  have hmemL : (0 : Fin 2) ∈ st.jobSet 0 := mem_jobSet_iff.mpr hass0
  rw [heq, Finset.mem_sdiff, mem_assignedJobs] at hmemL
  exact absurd (halloc0.symm.trans hmemL.1) (by decide)

/-- **Counterexample to literal Lemma `lem:errcons` and the `η ≤ η̄` clause of Section 5 Theorem
(`main.tex:627-629,663-666,721-723`)**: on `Machine = Fin 31`, `Job = Fin 31`, `γ = 1`
(satisfying `γ ∈ (0, 31 / 2 - 1)`), `η̄ = 2 ≥ 1`, and exact optimal `algo = optSchedule` (`α = 1`),
there exist strictly positive instances `p, p̂` with `η(p, p̂) ≤ 2` whose makespan under literal
Mechanism 3 strictly exceeds `(2 + γ) · α · η(p, p̂)² · OPT(p)` (`24.5 > 24`). -/
theorem literalErrorTolerantScaledGreedy_errcons_counterexample :
    ∃ (p pHat : Fin 31 → Fin 31 → ℝ),
      IsPositiveProfile p ∧
      IsPositiveProfile pHat ∧
      predictionError p pHat ≤ 2 ∧
      (2 + (1 : ℝ)) * (1 : ℝ) * (predictionError p pHat) ^ 2 * optMakespan p <
        makespan p (literalErrorTolerantScaledGreedyAlloc optSchedule 1 2 pHat p) := by
  -- Machines: `0` (collector), `1..15` (`A_k`), `16..30` (`B_k`).
  -- Jobs: `0..15` (anchors for `0..15`), `16..30` (main jobs `15 + k` for `k = 1..15`).
  let pHat : Fin 31 → Fin 31 → ℝ := fun i j ↦
    if j.val ≤ 15 then
      if i = j then 2 else 100
    else
      if i.val + 15 = j.val then 1
      else if i = j then 2
      else if i = 0 then 3
      else 100
  let p : Fin 31 → Fin 31 → ℝ := fun i j ↦
    if j.val ≤ 15 then
      if i = j then 2 else 100
    else
      if i = 0 then 3 / 2
      else if i.val + 15 = j.val then 2
      else if i = j then 2
      else 100
  have hpHat_pos : IsPositiveProfile pHat := fun i j ↦ by
    dsimp only [pHat]; split_ifs <;> norm_num
  have hp_pos : IsPositiveProfile p := fun i j ↦ by
    dsimp only [p]; split_ifs <;> norm_num
  have herr : predictionError p pHat ≤ 2 := by
    rw [predictionError_le_iff (by norm_num)]
    intro i j
    dsimp only [p, pHat]
    by_cases hj : j.val ≤ 15
    · simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hj, ↓reduceIte]; split_ifs <;> norm_num
  -- `optMakespan pHat ≤ 2` and `optMakespan p ≤ 2` via identity schedule `id`.
  have hopt_id : ∀ q : Fin 31 → Fin 31 → ℝ, (∀ i, q i i = 2) → optMakespan q ≤ 2 := by
    intro q hq
    refine (optMakespan_le_makespan q id).trans (makespan_le_iff.mpr fun i ↦ ?_)
    have hflt : assignedJobs (id : Fin 31 → Fin 31) i = {i} := by
      ext j; simp [mem_assignedJobs]
    rw [load_eq_sum_assignedJobs, hflt, Finset.sum_singleton, hq i]
  have hopt_pHat : optMakespan pHat ≤ 2 := hopt_id pHat fun i ↦ by
    dsimp only [pHat]
    by_cases hi : i.val ≤ 15
    · simp [hi]
    · simp [hi]
  have hopt_p : optMakespan p ≤ 2 := hopt_id p fun i ↦ by
    dsimp only [p]
    by_cases hi : i.val ≤ 15
    · simp [hi]
    · have hne0 : i ≠ 0 := fun h ↦ hi (by simp [h])
      simp [hi, hne0]
  -- Deduce `optSchedule pHat j = j` for every job `j`.
  have hms_hat : makespan pHat (optSchedule pHat) ≤ 2 := by
    rw [makespan_optSchedule]; exact hopt_pHat
  have hσ_anchor : ∀ j : Fin 31, j.val ≤ 15 → optSchedule pHat j = j := by
    intro j hj
    by_contra hne
    have h100 : (100 : ℝ) ≤ makespan pHat (optSchedule pHat) := by
      have hv : pHat (optSchedule pHat j) j = 100 := by simp [pHat, hj, hne]
      rw [← hv]
      exact entry_le_makespan hpHat_pos.isNonnegProfile (optSchedule pHat) j
    linarith
  have hσ_main : ∀ j : Fin 31, 15 < j.val → optSchedule pHat j = j := by
    intro j hj
    have hnotle : ¬ j.val ≤ 15 := by omega
    by_contra hne
    set i := optSchedule pHat j
    by_cases hiA : i.val + 15 = j.val
    · -- Machine `i` carries anchor job `i` (cost `2`), so adding `j` (cost `1`) gives `≥ 3`.
      have hi15 : i.val ≤ 15 := by omega
      have hne_ij : i ≠ j := fun h ↦ by rw [h] at hi15; omega
      have hσi : optSchedule pHat i = i := hσ_anchor i hi15
      have hsub : ({i, j} : Finset (Fin 31)) ⊆ assignedJobs (optSchedule pHat) i := by
        intro x hx
        rw [mem_assignedJobs]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hσi
        · rw [Finset.mem_singleton.mp hx']
      have h3 : (3 : ℝ) ≤ load pHat (optSchedule pHat) i := by
        rw [load_eq_sum_assignedJobs]
        calc (3 : ℝ) = pHat i i + pHat i j := by
              have h1 : pHat i i = 2 := by simp [pHat, hi15]
              have h2 : pHat i j = 1 := by simp [pHat, hnotle, hiA]
              linarith
          _ = ∑ x ∈ ({i, j} : Finset (Fin 31)), pHat i x := (Finset.sum_pair hne_ij).symm
          _ ≤ ∑ x ∈ assignedJobs (optSchedule pHat) i, pHat i x :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hpHat_pos i x).le
      linarith [load_le_makespan pHat (optSchedule pHat) i]
    · by_cases hi0 : i = 0
      · have h3 : (3 : ℝ) ≤ makespan pHat (optSchedule pHat) := by
          have h15ne : (15 : ℕ) ≠ j.val := by omega
          have h0ne : (0 : Fin 31) ≠ j := fun h ↦ by rw [← h] at hj; simp at hj
          have hv : pHat i j = 3 := by simp [pHat, hnotle, hi0, h15ne, h0ne]
          rw [← hv]
          exact entry_le_makespan hpHat_pos.isNonnegProfile (optSchedule pHat) j
        linarith
      · have h100 : (100 : ℝ) ≤ makespan pHat (optSchedule pHat) := by
          have hv : pHat i j = 100 := by simp [pHat, hnotle, hiA, hne, hi0]
          rw [← hv]
          exact entry_le_makespan hpHat_pos.isNonnegProfile (optSchedule pHat) j
        linarith
  have hσ_id : ∀ j : Fin 31, optSchedule pHat j = j := fun j ↦
    if hj : j.val ≤ 15 then hσ_anchor j hj else hσ_main j (by omega)
  -- Show that in `literalErrorTolerantLoopState`, every main job `j` (`15 < j.val`) is assigned
  -- to its unique machine `a_j = ⟨j.val - 15, _⟩`, and no anchor job is ever assigned.
  set st := literalErrorTolerantLoopState optSchedule pHat 1 2
  have hass_anchor : ∀ j : Fin 31, j.val ≤ 15 → st.assigned j = none := by
    intro j hj
    cases h : st.assigned j with
    | none => rfl
    | some i =>
      have hlt := scaledGreedyStateAtWith_assigned_lt h
      rw [hσ_id j] at hlt
      dsimp only [pHat] at hlt
      simp only [hj, ↓reduceIte] at hlt
      split_ifs at hlt <;> norm_num at hlt
  have hass_only : ∀ (i j : Fin 31), st.assigned j = some i → 15 < j.val ∧ i.val + 15 = j.val := by
    intro i j h
    have hj : 15 < j.val := by
      by_contra hle; push Not at hle
      exact Option.some_ne_none _ (h.symm.trans (hass_anchor j hle))
    have hlt := scaledGreedyStateAtWith_assigned_lt h
    rw [hσ_id j] at hlt
    have hnotle : ¬ j.val ≤ 15 := by omega
    have hpj : pHat j j = 2 := by
      dsimp only [pHat]; simp [hnotle]
    rw [hpj] at hlt
    dsimp only [pHat] at hlt
    simp only [hnotle, ↓reduceIte] at hlt
    by_contra hnot
    have hneA : i.val + 15 ≠ j.val := fun hA ↦ hnot ⟨hj, hA⟩
    simp only [hneA, ↓reduceIte] at hlt
    split_ifs at hlt <;> norm_num at hlt
  have hass_main : ∀ j : Fin 31, (hj : 15 < j.val) →
      st.assigned j = some ⟨j.val - 15, by omega⟩ := by
    intro j hj
    set a : Fin 31 := ⟨j.val - 15, by omega⟩
    cases h : st.assigned j with
    | some i =>
      obtain ⟨_, hA⟩ := hass_only i j h
      congr 1; ext; dsimp [a]; omega
    | none =>
      have hJa_empty : st.jobSet a = ∅ := by
        ext j'
        simp only [mem_jobSet_iff, Finset.notMem_empty, iff_false]
        intro h'
        obtain ⟨_, hA'⟩ := hass_only a j' h'
        have hj'eq : j' = j := by ext; dsimp [a] at hA'; omega
        rw [hj'eq, h] at h'
        exact Option.some_ne_none _ h'.symm
      have hms_pos : 0 < makespan pHat (optSchedule pHat) :=
        makespan_pos hpHat_pos (optSchedule pHat)
      have ha_act : a ∈ st.active := by
        apply mem_active_of_jobSet_sum_lt
        rw [hJa_empty, Finset.sum_empty, one_mul]
        exact hms_pos
      have hlt_a : pHat a j < pHat (optSchedule pHat j) j := by
        rw [hσ_id j]
        have hnotle : ¬ j.val ≤ 15 := by omega
        have h1 : pHat a j = 1 := by simp [pHat, hnotle, a]; omega
        have h2 : pHat j j = 2 := by simp [pHat, hnotle]
        linarith
      obtain ⟨i', hi'T, _⟩ := exists_mem_scaledGreedyCandidates h ha_act hlt_a
      rw [scaledGreedyCandidates_run_empty] at hi'T
      exact False.elim (Finset.notMem_empty _ hi'T)
  -- For every main job `j` (`15 < j.val`), literal ratios are `1 / 4` on ALL machines, so machine
  -- `0` strictly wins job `j` (with `p 0 j = 3 / 2`).
  have hr_main : ∀ (i j : Fin 31), 15 < j.val →
      literalErrorTolerantRatio optSchedule pHat 1 2 i j = 1 / 4 := by
    intro i j hj
    set a : Fin 31 := ⟨j.val - 15, by omega⟩
    have hass := hass_main j hj
    unfold literalErrorTolerantRatio
    have hnot : ¬ (st.assigned j = none ∧ i = optSchedule pHat j) := by
      intro hc; exact Option.some_ne_none _ (hass.symm.trans hc.1)
    rw [ite_eq_right hnot]
    have hspec := scaledGreedyStateAtWith_ratio_spec optSchedule hpHat_pos 1
      (fun _ _ ↦ 1 / (2 : ℝ) ^ 2) (Fintype.card (Fin 31)) i j
    rw [hass] at hspec
    dsimp only at hspec
    have hnotle : ¬ j.val ≤ 15 := by omega
    have hpa : pHat a j = 1 := by
      dsimp only [pHat]
      simp only [hnotle, ↓reduceIte, a, Nat.sub_add_cancel (by omega : 15 ≤ j.val), ↓reduceIte]
    have hpi : 1 ≤ pHat i j := by dsimp only [pHat]; split_ifs <;> norm_num
    have hle : pHat a j ≤ pHat i j := hpa ▸ hpi
    rw [ite_eq_left hle] at hspec
    rw [hspec]
    norm_num
  have halloc_main : ∀ j : Fin 31, 15 < j.val →
      literalErrorTolerantScaledGreedyAlloc optSchedule 1 2 pHat p j = 0 := by
    intro j hj
    rw [literalErrorTolerantScaledGreedyAlloc, weightedMinAlloc_eq_iff]
    intro k hk
    have hnotle : ¬ j.val ≤ 15 := by omega
    have hstrict : literalErrorTolerantRatio optSchedule pHat 1 2 0 j * p 0 j <
        literalErrorTolerantRatio optSchedule pHat 1 2 k j * p k j := by
      rw [hr_main 0 j hj, hr_main k j hj]
      have hp0 : p 0 j = 3 / 2 := by simp [p, hnotle]
      have hpk : 2 ≤ p k j := by
        dsimp only [p]; simp only [hnotle, hk, ↓reduceIte]; split_ifs <;> norm_num
      linarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  -- Machine `0` also wins anchor job `0` (ratio `1 / 4`, cost `2`, vs `≥ 1 * 100`).
  have halloc_zero : literalErrorTolerantScaledGreedyAlloc optSchedule 1 2 pHat p 0 = 0 := by
    rw [literalErrorTolerantScaledGreedyAlloc, weightedMinAlloc_eq_iff]
    intro k hk
    have h0none : st.assigned 0 = none := hass_anchor 0 (by decide)
    have hr00 : literalErrorTolerantRatio optSchedule pHat 1 2 0 0 = 1 / 4 := by
      unfold literalErrorTolerantRatio
      rw [ite_eq_left ⟨h0none, (hσ_id 0).symm⟩]
      norm_num
    have hrk0 : 1 ≤ literalErrorTolerantRatio optSchedule pHat 1 2 k 0 := by
      unfold literalErrorTolerantRatio
      rw [ite_eq_right (by rw [hσ_id 0]; simp [hk])]
      have hspec := scaledGreedyStateAtWith_ratio_spec optSchedule hpHat_pos 1
        (fun _ _ ↦ 1 / (2 : ℝ) ^ 2) (Fintype.card (Fin 31)) k 0
      rw [h0none] at hspec
      exact hspec ▸ le_max_right _ _
    have hstrict : literalErrorTolerantRatio optSchedule pHat 1 2 0 0 * p 0 0 <
        literalErrorTolerantRatio optSchedule pHat 1 2 k 0 * p k 0 := by
      rw [hr00]
      have hp00 : p 0 0 = 2 := by simp [p]
      have hpk0 : p k 0 = 100 := by simp [p, hk]
      rw [hp00, hpk0]
      nlinarith
    exact ⟨hstrict.le, fun _ ↦ hstrict⟩
  -- Lower bound load of machine `0`: `2 + 15 * (3 / 2) = 49 / 2 = 24.5`.
  let mainJobs : Finset (Fin 31) := Finset.univ.filter fun j : Fin 31 ↦ 15 < j.val
  have hmain_card : mainJobs.card = 15 := by decide
  have h0_not_main : (0 : Fin 31) ∉ mainJobs := by decide
  have hsub : insert (0 : Fin 31) mainJobs ⊆
      assignedJobs (literalErrorTolerantScaledGreedyAlloc optSchedule 1 2 pHat p) 0 := by
    intro j hj
    rw [mem_assignedJobs]
    rcases Finset.mem_insert.mp hj with rfl | hjm
    · exact halloc_zero
    · exact halloc_main j (Finset.mem_filter.mp hjm).2
  have hms_ge : (49 / 2 : ℝ) ≤
      makespan p (literalErrorTolerantScaledGreedyAlloc optSchedule 1 2 pHat p) := by
    refine le_trans ?_
      (load_le_makespan p (literalErrorTolerantScaledGreedyAlloc optSchedule 1 2 pHat p) 0)
    rw [load_eq_sum_assignedJobs]
    calc (49 / 2 : ℝ) = p 0 0 + ∑ j ∈ mainJobs, p 0 j := by
          have hp00 : p 0 0 = 2 := by simp [p]
          have hpm : ∀ j ∈ mainJobs, p 0 j = 3 / 2 := fun j hj ↦ by
            have h15 : 15 < j.val := (Finset.mem_filter.mp hj).2
            simp [p, show ¬ j.val ≤ 15 by omega]
          rw [hp00, Finset.sum_congr rfl hpm, Finset.sum_const, hmain_card, nsmul_eq_mul]
          norm_num
      _ = ∑ j ∈ insert (0 : Fin 31) mainJobs, p 0 j := (Finset.sum_insert h0_not_main).symm
      _ ≤ ∑ j ∈ assignedJobs (literalErrorTolerantScaledGreedyAlloc optSchedule 1 2 pHat p) 0,
            p 0 j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hp_pos 0 j).le
  have hη_ge1 : 1 ≤ predictionError p pHat := one_le_predictionError hp_pos hpHat_pos
  have hηsq : (predictionError p pHat) ^ 2 ≤ 4 := by nlinarith
  have hopt_nn : 0 ≤ optMakespan p := optMakespan_nonneg hp_pos.isNonnegProfile
  have hrhs_le : (2 + (1 : ℝ)) * (1 : ℝ) * (predictionError p pHat) ^ 2 * optMakespan p ≤ 24 := by
    nlinarith
  exact ⟨p, pHat, hp_pos, hpHat_pos, herr, by linarith⟩

/-- **Counterexample to literal Lemma `lem:errrobust` and Section 5 Theorem for `0 < η̄ < 1`
(`main.tex:616,692-695,721-723`)**: on `Machine = Fin 3`, `Job = Fin 1`,
`γ = 1 / 4 ∈ (0, 3 / 2 - 1)`, and `η̄ = 1 / 10 > 0`, the claimed robustness bound
`(1 + 1 / γ) η̄² n = 3 / 20 < 1` fails for both repaired and literal Mechanism 3. -/
theorem errorTolerantScaledGreedy_errrobust_counterexample_of_lt_one :
    ∃ (p pHat : Fin 3 → Fin 1 → ℝ),
      IsPositiveProfile p ∧
      IsPositiveProfile pHat ∧
      (1 + 1 / (1 / 4 : ℝ)) * (1 / 10 : ℝ) ^ 2 * (Fintype.card (Fin 3) : ℝ) * optMakespan p <
        makespan p (errorTolerantScaledGreedyAlloc optSchedule (1 / 4) (1 / 10) pHat p) ∧
      (1 + 1 / (1 / 4 : ℝ)) * (1 / 10 : ℝ) ^ 2 * (Fintype.card (Fin 3) : ℝ) * optMakespan p <
        makespan p (literalErrorTolerantScaledGreedyAlloc optSchedule (1 / 4) (1 / 10) pHat p) := by
  let p : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hp_pos : IsPositiveProfile p := fun _ _ ↦ zero_lt_one
  have hopt : optMakespan p = 1 := by
    refine le_antisymm ?_ (le_optMakespan_iff.mpr fun σ ↦ ?_)
    · refine (optMakespan_le_makespan p fun _ ↦ 0).trans (makespan_le_iff.mpr fun i ↦ ?_)
      fin_cases i <;> norm_num [load, rowLoad, p]
    · exact entry_le_makespan hp_pos.isNonnegProfile σ 0
  have h1 : (1 : ℝ) ≤
      makespan p (errorTolerantScaledGreedyAlloc optSchedule (1 / 4) (1 / 10) p p) := by
    rw [← hopt]; exact optMakespan_le_makespan p _
  have h2 : (1 : ℝ) ≤
      makespan p (literalErrorTolerantScaledGreedyAlloc optSchedule (1 / 4) (1 / 10) p p) := by
    rw [← hopt]; exact optMakespan_le_makespan p _
  refine ⟨p, p, hp_pos, hp_pos, ?_, ?_⟩ <;> (rw [hopt]; norm_num; linarith)

end Section5Counterexamples

end Papers.arxiv_2209_04058
