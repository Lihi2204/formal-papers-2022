module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Henrique Inacio de Souza, Jose Carlos
   Marinello, Abolfazl Amiri, Taufik Abrao, "QoS-Aware User Scheduling in Crowded XL-MIMO
   Systems Under Non-Stationary Multi-State LoS/NLoS Channels", arXiv:2205.06861 (v1),
   https://arxiv.org/abs/2205.06861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2205_06861.CliqueAndPowerScheduling

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation Metrics and Joint Scheduling & Power Allocation Workflow

Formalizes Subsection V-A and the end-to-end joint scheduling
and power allocation workflow of Figure 4 of `arXiv:2205.06861v1`
under standard Lean axioms:

1. **Evaluation Metrics** (Sec. V-A, eqs. 34-41): `achievableSumRate`, `averageAchievableRate`,
   `condProb`, `distanceCcdf`, `stateCondProb`, `scheduledDistanceCcdf`, `scheduledStateProb`,
   `empiricalDistanceCcdf`, `empiricalStateProb`, and counting-measure empirical bridge theorems
   (`scheduledDistanceCcdf_empirical_eq`, `scheduledStateProb_empirical_eq`).
2. **Joint Scheduling & Power Allocation Workflow** (Fig. 4):
   `isP2FeasibleByPower_iff_p2FeasibleSet_nonempty`, `cbsJointScheduling_p0Feasible_and_p2Optimal`,
   `cbsJointScheduling_p0Feasible_and_p2Optimal_of_diagDom`, `cpbsJointScheduling_p0Feasible`,
   `cpbsJointScheduling_p0Feasible_and_p2Optimal`, and concrete non-orthogonal joint-satisfiability
   witnesses (`exists_nonOrthogonal_cbsJointScheduling_witness`,
   `exists_fourUser_cbsJointScheduling_beyond_diagDom`,
   `exists_nonOrthogonal_cpbsJointScheduling_witness`).

## Source correspondence

Anchored to `paper.tex`:
- Subsection V-A: `achievableSumRate`, `averageAchievableRate`,
  `distanceCcdf`, `scheduledDistanceCcdf`, `stateCondProb`, `scheduledStateProb`,
  `empiricalDistanceCcdf`, `empiricalStateProb`, `scheduledDistanceCcdf_empirical_eq`,
  `scheduledStateProb_empirical_eq`.
- Figure 4: `cbsJointScheduling_p0Feasible_and_p2Optimal`,
  `cbsJointScheduling_p0Feasible_and_p2Optimal_of_diagDom`, `cpbsJointScheduling_p0Feasible`,
  `cpbsJointScheduling_p0Feasible_and_p2Optimal`, `exists_nonOrthogonal_cbsJointScheduling_witness`,
  `exists_fourUser_cbsJointScheduling_beyond_diagDom`,
  `exists_nonOrthogonal_cpbsJointScheduling_witness`.

## Formalization Notes

Subsection V-A conditioning notation notes (equations (36), (38), and (39) vs. Monte-Carlo
estimators (37), (40), and (41)) are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_06861

open scoped BigOperators Matrix _root_.ComplexOrder

/-! ### Evaluation Metrics (Subsection V-A, eqs. 34-41) -/
section EvaluationMetrics
variable {M : ℕ} {ι κ : Type*}

/-- Achievable sum-rate `R = ∑_{k ∈ s} R_k^{ZF}` (eq. 34). -/
@[nolint defsWithUnderscore]
noncomputable def achievableSumRate [DecidableEq κ] (a : κ → Fin M → ℂ) (p : κ → ℝ)
    (σSq : ℝ) (s : Finset κ) : ℝ :=
  ∑ k : s, zfRate (subChannelMatrix a s) (fun j : s ↦ p j.1) σSq k
lemma achievableSumRate_def [DecidableEq κ] (a : κ → Fin M → ℂ) (p : κ → ℝ) (σSq : ℝ)
    (s : Finset κ) : achievableSumRate a p σSq s =
      ∑ k : s, zfRate (subChannelMatrix a s) (fun j : s ↦ p j.1) σSq k := by
  unfold achievableSumRate; rfl
@[simp] theorem achievableSumRate_empty [DecidableEq κ] (a : κ → Fin M → ℂ) (p : κ → ℝ)
    (σSq : ℝ) : achievableSumRate a p σSq ∅ = 0 := by rw [achievableSumRate_def]; simp
theorem achievableSumRate_nonneg [DecidableEq κ] {a : κ → Fin M → ℂ} {p : κ → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) {s : Finset κ} (hp : ∀ k ∈ s, 0 ≤ p k)
    (hA : Function.Injective (subChannelMatrix a s).mulVec) :
    0 ≤ achievableSumRate a p σSq s := by
  rw [achievableSumRate_def]; refine Finset.sum_nonneg fun k _ ↦ ?_; rw [zfRate_def, zfSinr_def]
  exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right <|
    div_nonneg (hp k.1 k.2) (mul_pos hσ (gramMatrix_inv_diag_pos hA k).1).le)

/-- Average achievable rate `\overline{R} = R / |s|` (eq. 35). -/
@[nolint defsWithUnderscore]
noncomputable def averageAchievableRate [DecidableEq κ] (a : κ → Fin M → ℂ) (p : κ → ℝ)
    (σSq : ℝ) (s : Finset κ) : ℝ := achievableSumRate a p σSq s / (s.card : ℝ)
lemma averageAchievableRate_def [DecidableEq κ] (a : κ → Fin M → ℂ) (p : κ → ℝ) (σSq : ℝ)
    (s : Finset κ) : averageAchievableRate a p σSq s =
      achievableSumRate a p σSq s / (s.card : ℝ) := by unfold averageAchievableRate; rfl
@[simp] theorem averageAchievableRate_empty [DecidableEq κ] (a : κ → Fin M → ℂ) (p : κ → ℝ)
    (σSq : ℝ) : averageAchievableRate a p σSq ∅ = 0 := by
  rw [averageAchievableRate_def, achievableSumRate_empty, zero_div]
theorem averageAchievableRate_nonneg [DecidableEq κ] {a : κ → Fin M → ℂ} {p : κ → ℝ} {σSq : ℝ}
    (hσ : 0 < σSq) {s : Finset κ} (hp : ∀ k ∈ s, 0 ≤ p k)
    (hA : Function.Injective (subChannelMatrix a s).mulVec) :
    0 ≤ averageAchievableRate a p σSq s :=
  averageAchievableRate_def a p σSq s ▸
    div_nonneg (achievableSumRate_nonneg hσ hp hA) (Nat.cast_nonneg _)
theorem card_mul_averageAchievableRate [DecidableEq κ] (a : κ → Fin M → ℂ) (p : κ → ℝ) (σSq : ℝ)
    {s : Finset κ} (hs : s.Nonempty) :
    (s.card : ℝ) * averageAchievableRate a p σSq s = achievableSumRate a p σSq s :=
  averageAchievableRate_def a p σSq s ▸ mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.card_pos.ne')
theorem minRate_le_averageAchievableRate [DecidableEq κ] {a : κ → Fin M → ℂ} {p : κ → ℝ}
    {σSq Rmin : ℝ} {s : Finset κ} (hs : s.Nonempty)
    (hR : ∀ k : s, Rmin ≤ zfRate (subChannelMatrix a s) (fun j : s ↦ p j.1) σSq k) :
    Rmin ≤ averageAchievableRate a p σSq s := by
  rw [averageAchievableRate_def, achievableSumRate_def]
  refine (le_div_iff₀ (Nat.cast_pos.mpr hs.card_pos)).mpr ?_
  calc Rmin * (s.card : ℝ) = ∑ _k : s, Rmin := by simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ k : s, zfRate (subChannelMatrix a s) (fun j : s ↦ p j.1) σSq k :=
        Finset.sum_le_sum fun k _ ↦ hR k

/-- Conditional probability `P(A | B) = μ.real (A ∩ B) / μ.real B` used for the analytical
scheduling metrics in Subsection V-A (eqs. 36, 38, 39). -/
@[nolint defsWithUnderscore]
noncomputable def condProb {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A B : Set Ω) : ℝ :=
  μ.real (A ∩ B) / μ.real B
lemma condProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (A B : Set Ω) :
    condProb μ A B = μ.real (A ∩ B) / μ.real B := by
  unfold condProb; rfl
theorem condProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (A B : Set Ω) : 0 ≤ condProb μ A B :=
  condProb_def μ A B ▸ div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg
theorem condProb_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] (A B : Set Ω) : condProb μ A B ≤ 1 := by
  rw [condProb_def]
  exact div_le_one_of_le₀
    (MeasureTheory.measureReal_mono Set.inter_subset_right) MeasureTheory.measureReal_nonneg

/-- Analytical CCDF `\bar{F}(r) = P(k ∈ K | r_k > r)` of scheduled user distances
(eq. 36). -/
@[nolint defsWithUnderscore]
noncomputable def distanceCcdf {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (distRV : Ω → ℝ) (r : ℝ) : ℝ :=
  condProb μ schedEvent {ω | r < distRV ω}
lemma distanceCcdf_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (distRV : Ω → ℝ) (r : ℝ) :
    distanceCcdf μ schedEvent distRV r = condProb μ schedEvent {ω | r < distRV ω} := by
  unfold distanceCcdf; rfl
theorem distanceCcdf_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (distRV : Ω → ℝ) (r : ℝ) :
    0 ≤ distanceCcdf μ schedEvent distRV r :=
  distanceCcdf_def μ schedEvent distRV r ▸ condProb_nonneg μ _ _
theorem distanceCcdf_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] (schedEvent : Set Ω) (distRV : Ω → ℝ) (r : ℝ) :
    distanceCcdf μ schedEvent distRV r ≤ 1 :=
  distanceCcdf_def μ schedEvent distRV r ▸ condProb_le_one μ _ _

/-- Analytical probability `P(k ∈ K | x_k = b)` of scheduling a user given its channel state
(`b = true` for `P_{LoS}` eq. 38; `b = false` for `P_{NLoS}` eq. 39). -/
@[nolint defsWithUnderscore]
noncomputable def stateCondProb {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (stateRV : Ω → Bool) (b : Bool) : ℝ :=
  condProb μ schedEvent {ω | stateRV ω = b}
lemma stateCondProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (stateRV : Ω → Bool) (b : Bool) :
    stateCondProb μ schedEvent stateRV b = condProb μ schedEvent {ω | stateRV ω = b} := by
  unfold stateCondProb; rfl
theorem stateCondProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (stateRV : Ω → Bool) (b : Bool) :
    0 ≤ stateCondProb μ schedEvent stateRV b :=
  stateCondProb_def μ schedEvent stateRV b ▸ condProb_nonneg μ _ _
theorem stateCondProb_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] (schedEvent : Set Ω) (stateRV : Ω → Bool) (b : Bool) :
    stateCondProb μ schedEvent stateRV b ≤ 1 :=
  stateCondProb_def μ schedEvent stateRV b ▸ condProb_le_one μ _ _

/-- Analytical CCDF `\bar{F}(r) = P(r_k > r | k ∈ K)` of distances conditioned on being
scheduled (`paper.tex:673`, Fig. 10; compare literal eq. (36) `distanceCcdf`). -/
@[nolint defsWithUnderscore]
noncomputable def scheduledDistanceCcdf {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (schedEvent : Set Ω) (distRV : Ω → ℝ) (r : ℝ) : ℝ :=
  condProb μ {ω | r < distRV ω} schedEvent
lemma scheduledDistanceCcdf_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (distRV : Ω → ℝ) (r : ℝ) :
    scheduledDistanceCcdf μ schedEvent distRV r =
      condProb μ {ω | r < distRV ω} schedEvent := by
  unfold scheduledDistanceCcdf; rfl
theorem scheduledDistanceCcdf_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (distRV : Ω → ℝ) (r : ℝ) :
    0 ≤ scheduledDistanceCcdf μ schedEvent distRV r :=
  scheduledDistanceCcdf_def μ schedEvent distRV r ▸ condProb_nonneg μ _ _
theorem scheduledDistanceCcdf_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] (schedEvent : Set Ω) (distRV : Ω → ℝ) (r : ℝ) :
    scheduledDistanceCcdf μ schedEvent distRV r ≤ 1 :=
  scheduledDistanceCcdf_def μ schedEvent distRV r ▸ condProb_le_one μ _ _
theorem scheduledDistanceCcdf_antitone {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (schedEvent : Set Ω) (distRV : Ω → ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    scheduledDistanceCcdf μ schedEvent distRV r₂ ≤
      scheduledDistanceCcdf μ schedEvent distRV r₁ := by
  rw [scheduledDistanceCcdf_def, scheduledDistanceCcdf_def, condProb_def, condProb_def]
  refine div_le_div_of_nonneg_right (MeasureTheory.measureReal_mono ?_)
    MeasureTheory.measureReal_nonneg
  exact fun ω hω ↦ ⟨lt_of_le_of_lt hr hω.1, hω.2⟩

/-- Analytical probability `P(x_k = b | k ∈ K)` that a scheduled user has channel state `b`
(`paper.tex:688`, Fig. 11; compare literal eqs. (38)-(39) `stateCondProb`). -/
@[nolint defsWithUnderscore]
noncomputable def scheduledStateProb {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (stateRV : Ω → Bool) (b : Bool) : ℝ :=
  condProb μ {ω | stateRV ω = b} schedEvent
lemma scheduledStateProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (stateRV : Ω → Bool) (b : Bool) :
    scheduledStateProb μ schedEvent stateRV b =
      condProb μ {ω | stateRV ω = b} schedEvent := by
  unfold scheduledStateProb; rfl
theorem scheduledStateProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (schedEvent : Set Ω) (stateRV : Ω → Bool) (b : Bool) :
    0 ≤ scheduledStateProb μ schedEvent stateRV b :=
  scheduledStateProb_def μ schedEvent stateRV b ▸ condProb_nonneg μ _ _
theorem scheduledStateProb_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure μ] (schedEvent : Set Ω) (stateRV : Ω → Bool) (b : Bool) :
    scheduledStateProb μ schedEvent stateRV b ≤ 1 :=
  scheduledStateProb_def μ schedEvent stateRV b ▸ condProb_le_one μ _ _
theorem scheduledStateProb_true_add_false {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (schedEvent : Set Ω) (stateRV : Ω → Bool)
    (hm : MeasurableSet {ω | stateRV ω = true}) (hne : μ.real schedEvent ≠ 0) :
    scheduledStateProb μ schedEvent stateRV true +
      scheduledStateProb μ schedEvent stateRV false = 1 := by
  rw [scheduledStateProb_def, scheduledStateProb_def, condProb_def, condProb_def, ← add_div]
  have h1 : {ω | stateRV ω = true} ∩ schedEvent = schedEvent ∩ {ω | stateRV ω = true} :=
    Set.inter_comm _ _
  have h2 : {ω | stateRV ω = false} ∩ schedEvent = schedEvent \ {ω | stateRV ω = true} := by
    ext ω
    cases h : stateRV ω <;> simp [h]
  rw [h1, h2, MeasureTheory.measureReal_inter_add_sdiff hm (MeasureTheory.measure_ne_top μ _),
    div_self hne]

/-- Total number of scheduled users `∑_{i ∈ S} |K_i|` across Monte-Carlo realizations `S`. -/
@[nolint defsWithUnderscore]
def totalScheduledUsers (S : Finset ι) (sched : ι → Finset κ) : ℕ := ∑ i ∈ S, (sched i).card
lemma totalScheduledUsers_def (S : Finset ι) (sched : ι → Finset κ) :
    totalScheduledUsers S sched = ∑ i ∈ S, (sched i).card := by unfold totalScheduledUsers; rfl
private lemma indicator_ratio_nonneg (S : Finset ι) (sched : ι → Finset κ) (P : ι → κ → Prop)
    [∀ i, DecidablePred (P i)] : (0 : ℝ) ≤ (∑ i ∈ S, ∑ k ∈ sched i, if P i k then 1 else 0) /
      (totalScheduledUsers S sched : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    by split_ifs <;> norm_num) (Nat.cast_nonneg _)
private lemma indicator_ratio_le_one (S : Finset ι) (sched : ι → Finset κ) (P : ι → κ → Prop)
    [∀ i, DecidablePred (P i)] : (∑ i ∈ S, ∑ k ∈ sched i, if P i k then (1 : ℝ) else 0) /
      (totalScheduledUsers S sched : ℝ) ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc ∑ i ∈ S, ∑ k ∈ sched i, (if P i k then (1 : ℝ) else 0)
      ≤ ∑ i ∈ S, ∑ _k ∈ sched i, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = (totalScheduledUsers S sched : ℝ) := by simp [totalScheduledUsers_def]

/-- Empirical CCDF `\widehat{\bar{F}}(r)` of scheduled user distances across `S` (eq. 37). -/
@[nolint defsWithUnderscore]
noncomputable def empiricalDistanceCcdf (S : Finset ι) (sched : ι → Finset κ) (dist : ι → κ → ℝ)
    (r : ℝ) : ℝ :=
  (∑ i ∈ S, ∑ k ∈ sched i, if r < dist i k then 1 else 0) / (totalScheduledUsers S sched : ℝ)
lemma empiricalDistanceCcdf_def (S : Finset ι) (sched : ι → Finset κ) (dist : ι → κ → ℝ) (r : ℝ) :
    empiricalDistanceCcdf S sched dist r =
      (∑ i ∈ S, ∑ k ∈ sched i, if r < dist i k then (1 : ℝ) else 0) /
        (totalScheduledUsers S sched : ℝ) := by unfold empiricalDistanceCcdf; rfl
theorem empiricalDistanceCcdf_nonneg (S : Finset ι) (sched : ι → Finset κ) (dist : ι → κ → ℝ)
    (r : ℝ) : 0 ≤ empiricalDistanceCcdf S sched dist r :=
  empiricalDistanceCcdf_def S sched dist r ▸ indicator_ratio_nonneg S sched _
theorem empiricalDistanceCcdf_le_one (S : Finset ι) (sched : ι → Finset κ) (dist : ι → κ → ℝ)
    (r : ℝ) : empiricalDistanceCcdf S sched dist r ≤ 1 :=
  empiricalDistanceCcdf_def S sched dist r ▸ indicator_ratio_le_one S sched _
theorem empiricalDistanceCcdf_antitone (S : Finset ι) (sched : ι → Finset κ) (dist : ι → κ → ℝ)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    empiricalDistanceCcdf S sched dist r₂ ≤ empiricalDistanceCcdf S sched dist r₁ := by
  rw [empiricalDistanceCcdf_def, empiricalDistanceCcdf_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum fun _ _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs with h2 h1 h1 <;>
    first | exact le_rfl | exact absurd (lt_of_le_of_lt hr h2) h1 | norm_num
theorem empiricalDistanceCcdf_eq_one_of_forall_gt (S : Finset ι) (sched : ι → Finset κ)
    (dist : ι → κ → ℝ) {r : ℝ} (htot : 0 < totalScheduledUsers S sched)
    (hgt : ∀ i ∈ S, ∀ k ∈ sched i, r < dist i k) : empiricalDistanceCcdf S sched dist r = 1 := by
  rw [empiricalDistanceCcdf_def, show
    (∑ i ∈ S, ∑ k ∈ sched i, if r < dist i k then (1 : ℝ) else 0) =
      (totalScheduledUsers S sched : ℝ) from by
    calc ∑ i ∈ S, ∑ k ∈ sched i, (if r < dist i k then (1 : ℝ) else 0)
        = ∑ i ∈ S, ∑ _k ∈ sched i, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦
          Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hgt i hi k hk) h
      _ = (totalScheduledUsers S sched : ℝ) := by simp [totalScheduledUsers_def]]
  exact div_self (Nat.cast_ne_zero.mpr htot.ne')
theorem empiricalDistanceCcdf_eq_zero_of_forall_le (S : Finset ι) (sched : ι → Finset κ)
    (dist : ι → κ → ℝ) {r : ℝ} (hle : ∀ i ∈ S, ∀ k ∈ sched i, dist i k ≤ r) :
    empiricalDistanceCcdf S sched dist r = 0 := by
  rw [empiricalDistanceCcdf_def, Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun k hk ↦
    ite_eq_right_iff.mpr fun h ↦ absurd (hle i hi k hk) (not_le.mpr h), zero_div]

/-- Empirical scheduled-user fraction in channel state `b` (`true` = LoS `\hat{P}_{LoS}` eq. 40,
`false` = NLoS `\hat{P}_{NLoS}` eq. 41) across Monte-Carlo realizations `S`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalStateProb (S : Finset ι) (sched : ι → Finset κ) (state : ι → κ → Bool)
    (b : Bool) : ℝ :=
  (∑ i ∈ S, ∑ k ∈ sched i, if state i k = b then 1 else 0) / (totalScheduledUsers S sched : ℝ)
lemma empiricalStateProb_def (S : Finset ι) (sched : ι → Finset κ) (state : ι → κ → Bool)
    (b : Bool) : empiricalStateProb S sched state b =
      (∑ i ∈ S, ∑ k ∈ sched i, if state i k = b then (1 : ℝ) else 0) /
        (totalScheduledUsers S sched : ℝ) := by unfold empiricalStateProb; rfl
theorem empiricalStateProb_nonneg (S : Finset ι) (sched : ι → Finset κ) (state : ι → κ → Bool)
    (b : Bool) : 0 ≤ empiricalStateProb S sched state b :=
  empiricalStateProb_def S sched state b ▸ indicator_ratio_nonneg S sched _
theorem empiricalStateProb_le_one (S : Finset ι) (sched : ι → Finset κ) (state : ι → κ → Bool)
    (b : Bool) : empiricalStateProb S sched state b ≤ 1 :=
  empiricalStateProb_def S sched state b ▸ indicator_ratio_le_one S sched _
theorem empiricalStateProb_true_add_false (S : Finset ι) (sched : ι → Finset κ)
    (state : ι → κ → Bool) (htot : 0 < totalScheduledUsers S sched) :
    empiricalStateProb S sched state true + empiricalStateProb S sched state false = 1 := by
  rw [empiricalStateProb_def, empiricalStateProb_def, ← add_div, show
    (∑ i ∈ S, ∑ k ∈ sched i, (if state i k = true then (1 : ℝ) else 0)) +
      (∑ i ∈ S, ∑ k ∈ sched i, (if state i k = false then (1 : ℝ) else 0)) =
      (totalScheduledUsers S sched : ℝ) from by
    rw [← Finset.sum_add_distrib, show (totalScheduledUsers S sched : ℝ) =
      ∑ i ∈ S, ∑ _k ∈ sched i, (1 : ℝ) by simp [totalScheduledUsers_def]]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by cases state i k <;> norm_num]
  exact div_self (Nat.cast_ne_zero.mpr htot.ne')

private lemma condProb_count_filter_eq (S : Finset ι) (sched : ι → Finset κ)
    (P : ι → κ → Prop) [∀ i, DecidablePred (P i)] :
    @condProb (ι × κ) ⊤ (@MeasureTheory.Measure.count (ι × κ) ⊤)
        {p : ι × κ | P p.1 p.2} {p : ι × κ | p.1 ∈ S ∧ p.2 ∈ sched p.1} =
      (∑ i ∈ S, ∑ k ∈ sched i, if P i k then (1 : ℝ) else 0) /
        (totalScheduledUsers S sched : ℝ) := by
  classical
  let m : MeasurableSpace (ι × κ) := ⊤
  let pairs : Finset (ι × κ) := S.biUnion fun i ↦ (sched i).image fun k ↦ (i, k)
  let hitPairs : Finset (ι × κ) :=
    S.biUnion fun i ↦ ((sched i).filter (P i)).image fun k ↦ (i, k)
  have hpairs_coe : (pairs : Set (ι × κ)) = {p : ι × κ | p.1 ∈ S ∧ p.2 ∈ sched p.1} := by
    ext ⟨i, k⟩
    simp [pairs, and_comm]
  have hhit_coe : (hitPairs : Set (ι × κ)) =
      {p : ι × κ | P p.1 p.2} ∩ {p : ι × κ | p.1 ∈ S ∧ p.2 ∈ sched p.1} := by
    ext ⟨i, k⟩
    simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.coe_image, Finset.coe_filter,
      Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq, Set.mem_inter_iff, hitPairs]
    constructor
    · rintro ⟨i', hi', k', ⟨hk', hP⟩, rfl, rfl⟩
      exact ⟨hP, hi', hk'⟩
    · rintro ⟨hP, hi, hk⟩
      exact ⟨i, hi, k, ⟨hk, hP⟩, rfl, rfl⟩
  have hpairs_disj : Set.PairwiseDisjoint (S : Set ι)
      fun i ↦ (sched i).image fun k ↦ (i, k) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rcases Finset.mem_image.mp hpi with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hpj with ⟨k₂, _, hk₂⟩
    exact hij (congrArg Prod.fst hk₂).symm
  have hhit_disj : Set.PairwiseDisjoint (S : Set ι)
      fun i ↦ ((sched i).filter (P i)).image fun k ↦ (i, k) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    rcases Finset.mem_image.mp hpi with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hpj with ⟨k₂, _, hk₂⟩
    exact hij (congrArg Prod.fst hk₂).symm
  have hpairs_card : pairs.card = totalScheduledUsers S sched := by
    rw [totalScheduledUsers_def, Finset.card_biUnion hpairs_disj]
    exact Finset.sum_congr rfl fun i _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h
  have hhit_card : (hitPairs.card : ℝ) =
      ∑ i ∈ S, ∑ k ∈ sched i, if P i k then (1 : ℝ) else 0 := by
    rw [Finset.card_biUnion hhit_disj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  have hcount_real (fs : Finset (ι × κ)) :
      (@MeasureTheory.Measure.count (ι × κ) m).real (fs : Set (ι × κ)) = (fs.card : ℝ) := by
    rw [MeasureTheory.measureReal_def,
      @MeasureTheory.Measure.count_apply_finset' (ι × κ) m fs
        (by trivial : @MeasurableSet (ι × κ) m (fs : Set (ι × κ)))]
    simp
  change (@condProb (ι × κ) m (@MeasureTheory.Measure.count (ι × κ) m)
    {p : ι × κ | P p.1 p.2} {p : ι × κ | p.1 ∈ S ∧ p.2 ∈ sched p.1}) = _
  rw [condProb_def, ← hhit_coe, ← hpairs_coe, hcount_real hitPairs, hcount_real pairs,
    hpairs_card, hhit_card]

/-- Under counting measure on scheduled `(realization, user)` pairs, `scheduledDistanceCcdf`
equals the Monte-Carlo estimator `empiricalDistanceCcdf` (eq. 37). -/
theorem scheduledDistanceCcdf_empirical_eq (S : Finset ι) (sched : ι → Finset κ)
    (dist : ι → κ → ℝ) (r : ℝ) :
    @scheduledDistanceCcdf (ι × κ) ⊤ (@MeasureTheory.Measure.count (ι × κ) ⊤)
        {p : ι × κ | p.1 ∈ S ∧ p.2 ∈ sched p.1} (fun p ↦ dist p.1 p.2) r =
      empiricalDistanceCcdf S sched dist r := by
  classical
  simpa [scheduledDistanceCcdf_def, empiricalDistanceCcdf_def] using
    condProb_count_filter_eq S sched (fun i k ↦ r < dist i k)

/-- Under counting measure on scheduled `(realization, user)` pairs, `scheduledStateProb`
equals the Monte-Carlo estimator `empiricalStateProb` (eqs. 40-41). -/
theorem scheduledStateProb_empirical_eq (S : Finset ι) (sched : ι → Finset κ)
    (state : ι → κ → Bool) (b : Bool) :
    @scheduledStateProb (ι × κ) ⊤ (@MeasureTheory.Measure.count (ι × κ) ⊤)
        {p : ι × κ | p.1 ∈ S ∧ p.2 ∈ sched p.1} (fun p ↦ state p.1 p.2) b =
      empiricalStateProb S sched state b := by
  classical
  simpa [scheduledStateProb_def, empiricalStateProb_def] using
    condProb_count_filter_eq S sched (fun i k ↦ state i k = b)

end EvaluationMetrics

/-! ### End-to-End Joint Scheduling and Power Allocation Workflow (Figure 4) -/

section JointWorkflow

variable {M : ℕ} {κ : Type*}

private lemma subChannelMatrix_eq_scheduledSubchannelMatrix (a : κ → Fin M → ℂ) (s : Finset κ) :
    subChannelMatrix a s = scheduledSubchannelMatrix a s := by
  ext m k
  simp [subChannelMatrix_apply, scheduledSubchannelMatrix_apply]

private lemma mem_p0FeasibleSet_of_mem_p2FeasibleSet [DecidableEq κ]
    {a : κ → Fin M → ℂ} {σSq Pmax : ℝ} {Rmin : κ → ℝ} {s' : Finset κ} {pSub : s' → ℝ}
    (hs'_inj : Function.Injective (scheduledSubchannelMatrix a s').mulVec)
    (hpSub : pSub ∈ p2FeasibleSet (scheduledSubchannelMatrix a s') σSq
      (fun k : s' ↦ Rmin k.1) Pmax Finset.univ) :
    (s', fun k ↦ if hk : k ∈ s' then pSub ⟨k, hk⟩ else 0) ∈ p0FeasibleSet a σSq Rmin Pmax := by
  have hm := (mem_p2FeasibleSet_iff _ _ _ _ _ _).mp hpSub
  have hrestrict : (fun k : s' ↦ if hk : k.1 ∈ s' then pSub ⟨k.1, hk⟩ else 0) = pSub := by
    ext k; simp [k.2]
  rw [mem_p0FeasibleSet_iff]
  refine ⟨hs'_inj, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [hrestrict]
    exact hm.1 ⟨k, hk⟩ (Finset.mem_univ _)
  · have hsum : ∑ k ∈ s', (if hk : k ∈ s' then pSub ⟨k, hk⟩ else 0) = ∑ k : s', pSub k := by
      rw [← Finset.sum_attach s' (fun k ↦ if hk : k ∈ s' then pSub ⟨k, hk⟩ else 0)]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
    rw [hsum]
    exact hm.2.1
  · have hval : (if hk : k ∈ s' then pSub ⟨k, hk⟩ else 0) = pSub ⟨k, hk⟩ := by simp [hk]
    rw [hval]
    exact hm.2.2 ⟨k, hk⟩ (Finset.mem_univ _)

/-- Bridge between `IsP2FeasibleByPower` and `p2FeasibleSet` of `PowerAllocationAndInfeasibility`
for any full-column-rank scheduled user subset `s`. -/
theorem isP2FeasibleByPower_iff_p2FeasibleSet_nonempty [DecidableEq κ]
    {a : κ → Fin M → ℂ} {Rmin : κ → ℝ} {σSq Pmax : ℝ} {s : Finset κ}
    (hσ : 0 < σSq) (hR : ∀ k ∈ s, 0 ≤ Rmin k)
    (hA : Function.Injective (scheduledSubchannelMatrix a s).mulVec) :
    IsP2FeasibleByPower a Rmin σSq Pmax s ↔
      (p2FeasibleSet (scheduledSubchannelMatrix a s) σSq
        (fun k : s ↦ Rmin k.1) Pmax Finset.univ).Nonempty := by
  rw [isP2FeasibleByPower_iff, p2TotalMinPower_def,
    p2FeasibleSet_nonempty_iff hσ hA (fun (k : s) _ ↦ hR k.1 k.2)]
  refine ⟨fun h ↦ le_trans (Finset.sum_le_sum fun k _ ↦ ?_) h,
    fun h ↦ le_trans (Finset.sum_le_sum fun k _ ↦ ?_) h⟩
  · simp [p2MinRequiredPower_def, minRequiredPower_def,
      subChannelMatrix_eq_scheduledSubchannelMatrix]
  · simp [p2MinRequiredPower_def, minRequiredPower_def,
      subChannelMatrix_eq_scheduledSubchannelMatrix]

private lemma p2Optimal_of_isP2Feasible [DecidableEq κ]
    {a : κ → Fin M → ℂ} {V : Finset κ} {Rmin : κ → ℝ} {σSq Pmax : ℝ}
    (hσ : 0 < σSq) (hP : 0 ≤ Pmax) (hR : ∀ k ∈ V, 0 ≤ Rmin k)
    {s' : Finset κ} (hs'_sub_V : s' ⊆ V)
    (hs'_inj : Function.Injective (scheduledSubchannelMatrix a s').mulVec)
    (hs'_feas : IsP2FeasibleByPower a Rmin σSq Pmax s') :
    ∃ pStar : κ → ℝ, (s', pStar) ∈ p0FeasibleSet a σSq Rmin Pmax ∧
      IsP2Optimal (scheduledSubchannelMatrix a s') σSq (fun k : s' ↦ Rmin k.1) Pmax Finset.univ
        (fun k : s' ↦ pStar k.1) := by
  have hsum_le : ∑ k : s', minRequiredPower (scheduledSubchannelMatrix a s') σSq
      (fun j : s' ↦ Rmin j.1) k ≤ Pmax := by
    have h1 : p2TotalMinPower a Rmin σSq s' ≤ Pmax :=
      (isP2FeasibleByPower_iff a Rmin σSq Pmax s').mp hs'_feas
    rw [p2TotalMinPower_def] at h1
    refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) h1
    simp [p2MinRequiredPower_def, minRequiredPower_def,
      subChannelMatrix_eq_scheduledSubchannelMatrix]
  rcases eq_or_lt_of_le hsum_le with hsum_eq | hsum_lt
  · have hopt := isP2Optimal_minRequiredPower_of_sum_eq hσ hs'_inj
      (fun (k : s') _ ↦ hR k.1 (hs'_sub_V k.2)) hsum_eq
    have hrestrict : (fun k : s' ↦ if hk : k.1 ∈ s' then
        minRequiredPower (scheduledSubchannelMatrix a s') σSq (fun j : s' ↦ Rmin j.1) ⟨k.1, hk⟩
      else 0) = minRequiredPower (scheduledSubchannelMatrix a s') σSq (fun j : s' ↦ Rmin j.1) := by
      ext k; simp [k.2]
    refine ⟨fun k ↦ if hk : k ∈ s' then
        minRequiredPower (scheduledSubchannelMatrix a s') σSq (fun j : s' ↦ Rmin j.1) ⟨k, hk⟩
      else 0,
      mem_p0FeasibleSet_of_mem_p2FeasibleSet hs'_inj ((isP2Optimal_iff _ _ _ _ _ _).mp hopt).1,
      by rw [hrestrict]; exact hopt⟩
  · by_cases hs'_ne : (Finset.univ : Finset s').Nonempty
    · obtain ⟨mu, ⟨_, hmu_tot⟩, _⟩ := existsUnique_p2WaterLevel hs'_ne hσ hs'_inj hsum_lt
      have hopt := isP2Optimal_waterfillingAlloc hσ hs'_inj
        (fun (k : s') _ ↦ hR k.1 (hs'_sub_V k.2)) hmu_tot
      have hrestrict : (fun k : s' ↦ if hk : k.1 ∈ s' then
          p2WaterfillingAlloc (scheduledSubchannelMatrix a s') σSq (fun j : s' ↦ Rmin j.1) mu
            ⟨k.1, hk⟩
        else 0) = p2WaterfillingAlloc (scheduledSubchannelMatrix a s') σSq
          (fun j : s' ↦ Rmin j.1) mu := by
        ext k; simp [k.2]
      refine ⟨fun k ↦ if hk : k ∈ s' then
          p2WaterfillingAlloc (scheduledSubchannelMatrix a s') σSq (fun j : s' ↦ Rmin j.1) mu
            ⟨k, hk⟩
        else 0,
        mem_p0FeasibleSet_of_mem_p2FeasibleSet hs'_inj ((isP2Optimal_iff _ _ _ _ _ _).mp hopt).1,
        by rw [hrestrict]; exact hopt⟩
    · have hempty : (Finset.univ : Finset s') = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'_ne
      refine ⟨fun _ ↦ 0, ?_, ?_⟩
      · rw [mem_p0FeasibleSet_iff]
        refine ⟨hs'_inj, ?_⟩
        have hs'_empty : s' = ∅ := by
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have : (⟨x, hx⟩ : s') ∈ (Finset.univ : Finset s') := Finset.mem_univ _
          rw [hempty] at this
          exact Finset.notMem_empty _ this
        simp [hs'_empty, hP]
      · rw [isP2Optimal_iff, mem_p2FeasibleSet_iff]
        refine ⟨⟨fun k hk ↦ absurd (hempty ▸ hk) (Finset.notMem_empty k), by simp [hempty, hP],
          fun k hk ↦ absurd (hempty ▸ hk) (Finset.notMem_empty k)⟩, fun p _ ↦ ?_⟩
        simp [hempty]

/-- **Figure 4 Joint CBS, User Removal, and Water-Filling
Optimality**: running Algorithm 1 (`cbsAlgo`) on the `ε`-orthogonality UWG followed by
Algorithm 2 (`userRemovalAlgo`) produces a clique `s' ⊆ V` of `orthogonalityGraph a ε` on which
water-filling power allocation `pStar` solves `P_2` globally (`IsP2Optimal`) and yields a jointly
feasible solution `(s', pStar)` to the original problem `P_0`, assuming the scheduled subchannel
matrix of the initial CBS clique has full column rank (`paper.tex:213`). -/
theorem cbsJointScheduling_p0Feasible_and_p2Optimal [DecidableEq κ]
    (a : κ → Fin M → ℂ) (ε : ℝ) [DecidableRel (orthogonalityGraph a ε).Adj]
    (V : Finset κ) (Rmin : κ → ℝ) {σSq Pmax : ℝ}
    [DecidablePred (IsP2FeasibleByPower a Rmin σSq Pmax)]
    (hσ : 0 < σSq) (hP : 0 ≤ Pmax) (hR : ∀ k ∈ V, 0 ≤ Rmin k)
    (hA : Function.Injective (scheduledSubchannelMatrix a
      (cbsAlgo (orthogonalityGraph a ε) (vertexWeight σSq a Rmin) Pmax V)).mulVec) :
    let s := cbsAlgo (orthogonalityGraph a ε) (vertexWeight σSq a Rmin) Pmax V
    let s' := userRemovalAlgo a (IsP2FeasibleByPower a Rmin σSq Pmax) s
    s' ⊆ V ∧ (orthogonalityGraph a ε).IsClique (s' : Set κ) ∧
      ∃ pStar : κ → ℝ, (s', pStar) ∈ p0FeasibleSet a σSq Rmin Pmax ∧
        IsP2Optimal (scheduledSubchannelMatrix a s') σSq (fun k : s' ↦ Rmin k.1) Pmax Finset.univ
          (fun k : s' ↦ pStar k.1) := by
  intro s s'
  have hs_sub : s ⊆ V := cbsAlgo_subset _ _ Pmax V
  have hs_clique : (orthogonalityGraph a ε).IsClique (s : Set κ) := cbsAlgo_isClique _ _ Pmax V
  have hs'_sub_s : s' ⊆ s := userRemovalAlgo_subset a _ s
  have hs'_sub_V : s' ⊆ V := hs'_sub_s.trans hs_sub
  have hs'_clique : (orthogonalityGraph a ε).IsClique (s' : Set κ) :=
    hs_clique.subset (Finset.coe_subset.mpr hs'_sub_s)
  have hs'_inj : Function.Injective (scheduledSubchannelMatrix a s').mulVec := by
    rw [← subChannelMatrix_eq_scheduledSubchannelMatrix]
    refine userRemovalAlgo_sub_injective _ ?_
    rwa [subChannelMatrix_eq_scheduledSubchannelMatrix]
  have hs'_feas : IsP2FeasibleByPower a Rmin σSq Pmax s' :=
    userRemovalAlgo_p2_feasible a Rmin σSq hP s
  exact ⟨hs'_sub_V, hs'_clique, p2Optimal_of_isP2Feasible hσ hP hR hs'_sub_V hs'_inj hs'_feas⟩

/-- Diagonal-dominance specialization of `cbsJointScheduling_p0Feasible_and_p2Optimal`: derives
full column rank directly from `((s.card - 1 : ℕ) : ℝ) * ε < 1` via
`isClique_scheduledSubchannelMatrix_injective`. -/
theorem cbsJointScheduling_p0Feasible_and_p2Optimal_of_diagDom [DecidableEq κ]
    (a : κ → Fin M → ℂ) (ε : ℝ) [DecidableRel (orthogonalityGraph a ε).Adj]
    (V : Finset κ) (Rmin : κ → ℝ) {σSq Pmax : ℝ}
    [DecidablePred (IsP2FeasibleByPower a Rmin σSq Pmax)]
    (hσ : 0 < σSq) (hP : 0 ≤ Pmax) (hR : ∀ k ∈ V, 0 ≤ Rmin k)
    (ha : ∀ k ∈ V, a k ≠ 0)
    (hε : (((cbsAlgo (orthogonalityGraph a ε) (vertexWeight σSq a Rmin) Pmax V).card - 1 : ℕ) : ℝ) *
      ε < 1) :
    let s := cbsAlgo (orthogonalityGraph a ε) (vertexWeight σSq a Rmin) Pmax V
    let s' := userRemovalAlgo a (IsP2FeasibleByPower a Rmin σSq Pmax) s
    s' ⊆ V ∧ (orthogonalityGraph a ε).IsClique (s' : Set κ) ∧
      ∃ pStar : κ → ℝ, (s', pStar) ∈ p0FeasibleSet a σSq Rmin Pmax ∧
        IsP2Optimal (scheduledSubchannelMatrix a s') σSq (fun k : s' ↦ Rmin k.1) Pmax Finset.univ
          (fun k : s' ↦ pStar k.1) := by
  have hA : Function.Injective (scheduledSubchannelMatrix a
      (cbsAlgo (orthogonalityGraph a ε) (vertexWeight σSq a Rmin) Pmax V)).mulVec :=
    isClique_scheduledSubchannelMatrix_injective (cbsAlgo_isClique _ _ Pmax V)
      (fun k hk ↦ ha k (cbsAlgo_subset _ _ Pmax V hk)) hε
  exact cbsJointScheduling_p0Feasible_and_p2Optimal a ε V Rmin hσ hP hR hA

/-- **CPBS Joint Scheduling, User Removal, and Water-Filling Optimality** (Algorithm 3 +
Algorithm 2 + `P_2`): running `cpbsAlgo` followed by `userRemovalAlgo` yields a `P_0`-feasible
user subset `s' ⊆ V` and a globally `P_2`-optimal water-filling power allocation `pStar` whenever
the initial CPBS selection has full column rank. -/
theorem cpbsJointScheduling_p0Feasible_and_p2Optimal [DecidableEq κ]
    (a : κ → Fin M → ℂ) (V : Finset κ) (Rmin : κ → ℝ) {σSq Pmax : ℝ}
    [DecidablePred (IsP2FeasibleByPower a Rmin σSq Pmax)]
    (hσ : 0 < σSq) (hP : 0 ≤ Pmax) (hR : ∀ k ∈ V, 0 ≤ Rmin k)
    (hA : Function.Injective (scheduledSubchannelMatrix a
      (cpbsAlgo V a Rmin σSq Pmax)).mulVec) :
    let s := cpbsAlgo V a Rmin σSq Pmax
    let s' := userRemovalAlgo a (IsP2FeasibleByPower a Rmin σSq Pmax) s
    s' ⊆ V ∧ ∃ pStar : κ → ℝ, (s', pStar) ∈ p0FeasibleSet a σSq Rmin Pmax ∧
      IsP2Optimal (scheduledSubchannelMatrix a s') σSq (fun k : s' ↦ Rmin k.1) Pmax Finset.univ
        (fun k : s' ↦ pStar k.1) := by
  intro s s'
  have hs'_sub_V : s' ⊆ V :=
    (userRemovalAlgo_subset a _ s).trans (cpbsAlgo_subset V a Rmin σSq Pmax)
  have hs'_inj : Function.Injective (scheduledSubchannelMatrix a s').mulVec := by
    rw [← subChannelMatrix_eq_scheduledSubchannelMatrix]
    refine userRemovalAlgo_sub_injective _ ?_
    rwa [subChannelMatrix_eq_scheduledSubchannelMatrix]
  have hs'_feas : IsP2FeasibleByPower a Rmin σSq Pmax s' :=
    userRemovalAlgo_p2_feasible a Rmin σSq hP s
  exact ⟨hs'_sub_V, p2Optimal_of_isP2Feasible hσ hP hR hs'_sub_V hs'_inj hs'_feas⟩

/-- **CPBS Joint Scheduling and Power Allocation Guarantee** (Algorithm 3 + Algorithm 2):
running `cpbsAlgo` followed by `userRemovalAlgo` yields a `P_0`-feasible user subset `s' ⊆ V`
and power allocation whenever the initial CPBS selection has full column rank. -/
theorem cpbsJointScheduling_p0Feasible [DecidableEq κ]
    (a : κ → Fin M → ℂ) (V : Finset κ) (Rmin : κ → ℝ) {σSq Pmax : ℝ}
    [DecidablePred (IsP2FeasibleByPower a Rmin σSq Pmax)]
    (hσ : 0 < σSq) (hP : 0 ≤ Pmax) (hR : ∀ k ∈ V, 0 ≤ Rmin k)
    (hA : Function.Injective (scheduledSubchannelMatrix a
      (cpbsAlgo V a Rmin σSq Pmax)).mulVec) :
    let s := cpbsAlgo V a Rmin σSq Pmax
    let s' := userRemovalAlgo a (IsP2FeasibleByPower a Rmin σSq Pmax) s
    s' ⊆ V ∧ ∃ pStar : κ → ℝ, (s', pStar) ∈ p0FeasibleSet a σSq Rmin Pmax := by
  obtain ⟨hs', pStar, hp0, _⟩ :=
    cpbsJointScheduling_p0Feasible_and_p2Optimal a V Rmin hσ hP hR hA
  exact ⟨hs', pStar, hp0⟩

private lemma twoUser_witness_setup :
    let a : Fin 2 → Fin 2 → ℂ := fun k ↦ if k = 0 then ![1, 0] else ![1, 3]
    let Rmin : Fin 2 → ℝ := fun _ ↦ 1
    (∀ k : Fin 2, a k ≠ 0) ∧ star (a 0) ⬝ᵥ a 1 ≠ 0 ∧ channelCorr (a 0) (a 1) < 1 / 2 ∧
      channelPower (a 0) = 1 ∧ channelPower (a 1) = 10 ∧
      Function.Injective (scheduledSubchannelMatrix a (Finset.univ : Finset (Fin 2))).mulVec ∧
      IsP2FeasibleByPower a Rmin 1 4 Finset.univ := by
  intro a Rmin
  have ha0 : a 0 ≠ 0 := fun h ↦ by simpa [a] using congrFun h 0
  have ha1 : a 1 ≠ 0 := fun h ↦ by simpa [a] using congrFun h 0
  have ha : ∀ k : Fin 2, a k ≠ 0 := fun k ↦ by fin_cases k <;> assumption
  have hdot : star (a 0) ⬝ᵥ a 1 ≠ 0 := by simp [a, dotProduct, Fin.sum_univ_two]
  have hcp0 : channelPower (a 0) = 1 := by simp [channelPower_def, a, Fin.sum_univ_two]
  have hcp1 : channelPower (a 1) = 10 := by simp [channelPower_def, a, Fin.sum_univ_two]; norm_num
  have hcorr : channelCorr (a 0) (a 1) < 1 / 2 := by
    have hnum : ‖star (a 0) ⬝ᵥ a 1‖ = 1 := by simp [a, dotProduct, Fin.sum_univ_two]
    have hsqrt : (2 : ℝ) < Real.sqrt 10 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [channelCorr_def, hnum, channelNorm_def, channelNorm_def, hcp0, hcp1, Real.sqrt_one,
      one_mul, div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) zero_lt_two]
    linarith
  have hu : (Finset.univ : Finset (Finset.univ : Finset (Fin 2))) =
      {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩} := by
    ext ⟨k, _⟩; fin_cases k <;> simp
  have hne01 : (⟨0, Finset.mem_univ 0⟩ : (Finset.univ : Finset (Fin 2))) ≠
      ⟨1, Finset.mem_univ 1⟩ := by simp
  have hinj : Function.Injective (scheduledSubchannelMatrix a Finset.univ).mulVec := by
    intro x y hxy
    have r0 := congrFun hxy 0; have r1 := congrFun hxy 1
    simp only [Matrix.mulVec, dotProduct, hu, Finset.sum_pair hne01,
      scheduledSubchannelMatrix_apply, a, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_ne_zero, one_mul, zero_mul, zero_add] at r0 r1
    have h1 : x ⟨1, Finset.mem_univ 1⟩ = y ⟨1, Finset.mem_univ 1⟩ :=
      mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) r1
    have h0 : x ⟨0, Finset.mem_univ 0⟩ = y ⟨0, Finset.mem_univ 0⟩ := by
      simpa [h1] using r0
    ext ⟨k, _⟩; fin_cases k <;> assumption
  have hfeas : IsP2FeasibleByPower a Rmin 1 4 Finset.univ := by
    let cand : Matrix (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) ℂ :=
      Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (10 / 9 : ℂ)
        else if i.1 = 1 ∧ j.1 = 1 then (1 / 9 : ℂ) else (-1 / 9 : ℂ)
    have hinv : (gramMatrix (subChannelMatrix a Finset.univ))⁻¹ = cand :=
      Matrix.inv_eq_right_inv (by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        simp only [Matrix.mul_apply, gramMatrix_def, hu, Finset.sum_pair hne01,
          Matrix.conjTranspose_apply, subChannelMatrix_apply, Fin.sum_univ_two,
          Matrix.one_apply, Subtype.mk.injEq, cand]
        fin_cases i <;> fin_cases j <;> simp [a] <;> norm_num)
    rw [isP2FeasibleByPower_iff, p2TotalMinPower_def, hu, Finset.sum_pair hne01,
      p2MinRequiredPower_def, p2MinRequiredPower_def, hinv]
    simp only [cand, Rmin, Matrix.of_apply]
    norm_num
  exact ⟨ha, hdot, hcorr, hcp0, hcp1, hinj, hfeas⟩

/-- Concrete non-orthogonal 2-user witness jointly satisfying all hypotheses of
`cbsJointScheduling_p0Feasible_and_p2Optimal` with two scheduled users (`s = s' = {0, 1}`). -/
theorem exists_nonOrthogonal_cbsJointScheduling_witness :
    ∃ (a : Fin 2 → Fin 2 → ℂ) (ε : ℝ) (V : Finset (Fin 2)) (Rmin : Fin 2 → ℝ) (σSq Pmax : ℝ),
      0 < σSq ∧ 0 ≤ Pmax ∧ (∀ k ∈ V, 0 ≤ Rmin k) ∧ (∀ k ∈ V, a k ≠ 0) ∧
        star (a 0) ⬝ᵥ a 1 ≠ 0 ∧
        ∀ [DecidableRel (orthogonalityGraph a ε).Adj]
          [DecidablePred (IsP2FeasibleByPower a Rmin σSq Pmax)],
          let s := cbsAlgo (orthogonalityGraph a ε) (vertexWeight σSq a Rmin) Pmax V
          let s' := userRemovalAlgo a (IsP2FeasibleByPower a Rmin σSq Pmax) s
          Function.Injective (scheduledSubchannelMatrix a s).mulVec ∧
            (((s.card - 1 : ℕ) : ℝ) * ε < 1) ∧ s = V ∧ s' = V ∧ s'.card = 2 ∧
            ∃ pStar : Fin 2 → ℝ, (s', pStar) ∈ p0FeasibleSet a σSq Rmin Pmax ∧
              IsP2Optimal (scheduledSubchannelMatrix a s') σSq (fun k : s' ↦ Rmin k.1)
                Pmax Finset.univ (fun k : s' ↦ pStar k.1) := by
  let a : Fin 2 → Fin 2 → ℂ := fun k ↦ if k = 0 then ![1, 0] else ![1, 3]
  let Rmin : Fin 2 → ℝ := fun _ ↦ 1
  obtain ⟨ha, hdot, hcorr, hcp0, hcp1, hinj, hfeas⟩ := twoUser_witness_setup
  refine ⟨a, 1 / 2, Finset.univ, Rmin, 1, 4, zero_lt_one, by norm_num, fun _ _ ↦ zero_le_one,
    fun k _ ↦ ha k, hdot, ?_⟩
  intro _ _
  have hω0 : vertexWeight 1 a Rmin 0 = 1 := by
    rw [vertexWeight_apply, singleUserMinPower_apply, hcp0]; simp [Rmin]; norm_num
  have hω1 : vertexWeight 1 a Rmin 1 = 1 / 10 := by
    rw [vertexWeight_apply, singleUserMinPower_apply, hcp1]; simp [Rmin]; norm_num
  have hs : cbsAlgo (orthogonalityGraph a (1 / 2)) (vertexWeight 1 a Rmin) 4 Finset.univ =
      Finset.univ := by
    have hv0 (h) : argminFinset Finset.univ h (vertexWeight 1 a Rmin) = 1 :=
      argminFinset_eq_of_lt h (Finset.mem_univ _) fun y _ hy ↦ by
        rcases show y = 0 ∨ y = 1 from by fin_cases y <;> simp with rfl | rfl
        · linarith [hω0, hω1]
        · exact absurd rfl hy
    have hadj10 : (orthogonalityGraph a (1 / 2)).Adj 1 0 :=
      (orthogonalityGraph_adj_iff a (1 / 2) 1 0).mpr
        ⟨by decide, ha 1, ha 0, channelCorr_symm (a 0) (a 1) ▸ hcorr⟩
    have hf0 : Finset.univ.filter ((orthogonalityGraph a (1 / 2)).Adj 1) = {0} := by
      ext x; rw [Finset.mem_filter, Finset.mem_singleton]
      fin_cases x
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, hadj10⟩⟩
      · exact ⟨fun h ↦ absurd h.2 ((orthogonalityGraph a (1 / 2)).loopless.irrefl 1),
          fun h ↦ by cases h⟩
    rw [cbsAlgo_def]; split_ifs with hV
    · dsimp only; rw [hv0, hf0, cbsLoop_def]; split_ifs with hN1
      · dsimp only
        have harg : argminFinset ({0} : Finset (Fin 2)) hN1 (vertexWeight 1 a Rmin) = 0 :=
          Finset.mem_singleton.mp (argminFinset_mem _ hN1 _)
        split_ifs with hsum
        · have hlt : cliqueWeightSum (vertexWeight 1 a Rmin) (insert 0 ({1} : Finset (Fin 2))) <
              (4 : ℝ) := by
            rw [cliqueWeightSum_insert _ (by decide), cliqueWeightSum_singleton, hω0, hω1]
            norm_num
          exact absurd (harg ▸ hsum) (not_le.mpr hlt)
        · have hf1 : ({0} : Finset (Fin 2)).filter ((orthogonalityGraph a (1 / 2)).Adj 0) = ∅ := by
            ext x; rw [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun ⟨hx, hadj⟩ ↦
                absurd (hx ▸ hadj) ((orthogonalityGraph a (1 / 2)).loopless.irrefl 0),
              fun h ↦ False.elim (Finset.notMem_empty _ h)⟩
          rw [harg, hf1, cbsLoop_def]; split_ifs with hN2
          · exact absurd hN2 Finset.not_nonempty_empty
          · ext x; fin_cases x <;> simp
      · exact absurd (by decide) hN1
    · exact absurd Finset.univ_nonempty hV
  have hs' : userRemovalAlgo a (IsP2FeasibleByPower a Rmin 1 4)
      (cbsAlgo (orthogonalityGraph a (1 / 2)) (vertexWeight 1 a Rmin) 4 Finset.univ) =
      Finset.univ := by rw [hs]; exact userRemovalAlgo_of_feasible a _ hfeas
  have hε : (((cbsAlgo (orthogonalityGraph a (1 / 2)) (vertexWeight 1 a Rmin) 4
      Finset.univ).card - 1 : ℕ) : ℝ) * (1 / 2) < 1 := by rw [hs]; norm_num
  have hA : Function.Injective (scheduledSubchannelMatrix a
      (cbsAlgo (orthogonalityGraph a (1 / 2)) (vertexWeight 1 a Rmin) 4 Finset.univ)).mulVec := by
    rw [hs]; exact hinj
  have hjoint := cbsJointScheduling_p0Feasible_and_p2Optimal a (1 / 2) Finset.univ Rmin zero_lt_one
    (by norm_num) (fun _ _ ↦ zero_le_one) hA
  refine ⟨hA, hε, hs, hs', by rw [hs']; decide, hjoint.2.2⟩

/-- Concrete 4-user non-orthogonal witness at the paper's threshold `ε = 2 / 5` (`0.4`,
`paper.tex:646`) where `((s.card - 1 : ℕ) : ℝ) * ε ≥ 1` (diagonal dominance fails, so `≤ 3`
cap would reject it), yet `scheduledSubchannelMatrix` has full column rank and
`cbsJointScheduling_p0Feasible_and_p2Optimal` schedules all 4 users (`s = s' = Finset.univ`). -/
theorem exists_fourUser_cbsJointScheduling_beyond_diagDom :
    ∃ (a : Fin 4 → Fin 4 → ℂ) (V : Finset (Fin 4)) (Rmin : Fin 4 → ℝ) (σSq Pmax : ℝ),
      0 < σSq ∧ 0 ≤ Pmax ∧ (∀ k ∈ V, 0 ≤ Rmin k) ∧
        ∀ [DecidableRel (orthogonalityGraph a (2 / 5)).Adj]
          [DecidablePred (IsP2FeasibleByPower a Rmin σSq Pmax)],
          let s := cbsAlgo (orthogonalityGraph a (2 / 5)) (vertexWeight σSq a Rmin) Pmax V
          let s' := userRemovalAlgo a (IsP2FeasibleByPower a Rmin σSq Pmax) s
          Function.Injective (scheduledSubchannelMatrix a s).mulVec ∧
            1 ≤ (((s.card - 1 : ℕ) : ℝ) * (2 / 5)) ∧ s = V ∧ s' = V ∧ s'.card = 4 ∧
            ∃ pStar : Fin 4 → ℝ, (s', pStar) ∈ p0FeasibleSet a σSq Rmin Pmax ∧
              IsP2Optimal (scheduledSubchannelMatrix a s') σSq (fun k : s' ↦ Rmin k.1)
                Pmax Finset.univ (fun k : s' ↦ pStar k.1) := by
  let a : Fin 4 → Fin 4 → ℂ := fun k ↦ match k with
    | 0 => ![2, 0, 0, 0]
    | 1 => ![1, 3, 0, 0]
    | 2 => ![0, 0, 3, 0]
    | 3 => ![0, 0, 1, 4]
  let Rmin : Fin 4 → ℝ := fun _ ↦ 1
  have ha : ∀ k : Fin 4, a k ≠ 0 := by
    intro k hk; fin_cases k
    · simpa [a] using congrFun hk 0
    · simpa [a] using congrFun hk 0
    · simpa [a] using congrFun hk 2
    · simpa [a] using congrFun hk 2
  have hcp0 : channelPower (a 0) = 4 := by simp [channelPower_def, a, Fin.sum_univ_four]; norm_num
  have hcp1 : channelPower (a 1) = 10 := by simp [channelPower_def, a, Fin.sum_univ_four]; norm_num
  have hcp2 : channelPower (a 2) = 9 := by simp [channelPower_def, a, Fin.sum_univ_four]; norm_num
  have hcp3 : channelPower (a 3) = 17 := by simp [channelPower_def, a, Fin.sum_univ_four]; norm_num
  have hcorr01 : channelCorr (a 0) (a 1) < 2 / 5 := by
    have hnum : ‖star (a 0) ⬝ᵥ a 1‖ = 2 := by
      simp [a, dotProduct, Fin.sum_univ_four]
    have hsqrt : (5 : ℝ) < 2 * Real.sqrt 10 := by
      have hsq : (5 : ℝ) < Real.sqrt (2 ^ 2 * 10) := Real.lt_sqrt_of_sq_lt (by norm_num)
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsq
    rw [channelCorr_def, hnum, channelNorm_def, channelNorm_def, hcp0, hcp1,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      div_lt_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)]
    linarith
  have hcorr23 : channelCorr (a 2) (a 3) < 2 / 5 := by
    have hnum : ‖star (a 2) ⬝ᵥ a 3‖ = 3 := by
      simp [a, dotProduct, Fin.sum_univ_four]
    have hsqrt : (5 : ℝ) < 2 * Real.sqrt 17 := by
      have hsq : (5 : ℝ) < Real.sqrt (2 ^ 2 * 17) := Real.lt_sqrt_of_sq_lt (by norm_num)
      rwa [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsq
    rw [channelCorr_def, hnum, channelNorm_def, channelNorm_def, hcp2, hcp3,
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      div_lt_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)]
    linarith
  have hcorr_all : ∀ i j : Fin 4, i ≠ j → channelCorr (a i) (a j) < 2 / 5 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd (by decide) hij
      | exact hcorr01
      | exact channelCorr_symm (a 0) (a 1) ▸ hcorr01
      | exact hcorr23
      | exact channelCorr_symm (a 2) (a 3) ▸ hcorr23
      | (rw [channelCorr_def]; simp [a, dotProduct, Fin.sum_univ_four])
  have hu : (Finset.univ : Finset {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))}) =
      {⟨0, Finset.mem_univ 0⟩, ⟨1, Finset.mem_univ 1⟩,
       ⟨2, Finset.mem_univ 2⟩, ⟨3, Finset.mem_univ 3⟩} := by
    ext ⟨k, _⟩; fin_cases k <;> simp
  have hsumC (f : {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))} → ℂ) :
      ∑ k, f k = f ⟨0, Finset.mem_univ 0⟩ + f ⟨1, Finset.mem_univ 1⟩ +
        f ⟨2, Finset.mem_univ 2⟩ + f ⟨3, Finset.mem_univ 3⟩ := by
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hsumR (f : {x : Fin 4 // x ∈ (Finset.univ : Finset (Fin 4))} → ℝ) :
      ∑ k, f k = f ⟨0, Finset.mem_univ 0⟩ + f ⟨1, Finset.mem_univ 1⟩ +
        f ⟨2, Finset.mem_univ 2⟩ + f ⟨3, Finset.mem_univ 3⟩ := by
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hinj : Function.Injective (scheduledSubchannelMatrix a Finset.univ).mulVec := by
    intro x y hxy
    have r0 := congrFun hxy 0; have r1 := congrFun hxy 1
    have r2 := congrFun hxy 2; have r3 := congrFun hxy 3
    simp only [Matrix.mulVec, dotProduct, hsumC, scheduledSubchannelMatrix_apply, a] at r0 r1 r2 r3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at r0 r1 r2 r3
    have h1 : x ⟨1, Finset.mem_univ 1⟩ = y ⟨1, Finset.mem_univ 1⟩ := by
      have : (3 : ℂ) * x ⟨1, Finset.mem_univ 1⟩ = (3 : ℂ) * y ⟨1, Finset.mem_univ 1⟩ := by
        simpa [mul_comm] using r1
      exact mul_left_cancel₀ (by norm_num) this
    have h0 : x ⟨0, Finset.mem_univ 0⟩ = y ⟨0, Finset.mem_univ 0⟩ := by
      have : (2 : ℂ) * x ⟨0, Finset.mem_univ 0⟩ + x ⟨1, Finset.mem_univ 1⟩ =
          (2 : ℂ) * y ⟨0, Finset.mem_univ 0⟩ + y ⟨1, Finset.mem_univ 1⟩ := by
        simpa [mul_comm] using r0
      rw [h1] at this
      exact mul_left_cancel₀ (by norm_num) (add_right_cancel this)
    have h3 : x ⟨3, Finset.mem_univ 3⟩ = y ⟨3, Finset.mem_univ 3⟩ := by
      have : (4 : ℂ) * x ⟨3, Finset.mem_univ 3⟩ = (4 : ℂ) * y ⟨3, Finset.mem_univ 3⟩ := by
        simpa [mul_comm] using r3
      exact mul_left_cancel₀ (by norm_num) this
    have h2 : x ⟨2, Finset.mem_univ 2⟩ = y ⟨2, Finset.mem_univ 2⟩ := by
      have : (3 : ℂ) * x ⟨2, Finset.mem_univ 2⟩ + x ⟨3, Finset.mem_univ 3⟩ =
          (3 : ℂ) * y ⟨2, Finset.mem_univ 2⟩ + y ⟨3, Finset.mem_univ 3⟩ := by
        simpa [mul_comm] using r2
      rw [h3] at this
      exact mul_left_cancel₀ (by norm_num) (add_right_cancel this)
    ext ⟨k, _⟩; fin_cases k <;> assumption
  have hfeas : IsP2FeasibleByPower a Rmin 1 1 Finset.univ := by
    let cand : Matrix (Finset.univ : Finset (Fin 4)) (Finset.univ : Finset (Fin 4)) ℂ :=
      Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => 10 / 36 | 0, 1 => -2 / 36 | 1, 0 => -2 / 36 | 1, 1 => 4 / 36
        | 2, 2 => 17 / 144 | 2, 3 => -3 / 144 | 3, 2 => -3 / 144 | 3, 3 => 9 / 144
        | _, _ => 0
    have hinv : (gramMatrix (subChannelMatrix a Finset.univ))⁻¹ = cand :=
      Matrix.inv_eq_right_inv (by
        ext ⟨i, hi⟩ ⟨j, hj⟩
        simp only [Matrix.mul_apply, hsumC, gramMatrix_def, Matrix.conjTranspose_apply,
          subChannelMatrix_apply, Fin.sum_univ_four, Matrix.one_apply, Subtype.mk.injEq, cand]
        fin_cases i <;> fin_cases j <;> simp [a] <;> norm_num)
    rw [isP2FeasibleByPower_iff, p2TotalMinPower_def, hsumR]
    simp only [p2MinRequiredPower_def, hinv, cand, Rmin, Matrix.of_apply]
    norm_num
  refine ⟨a, Finset.univ, Rmin, 1, 1, zero_lt_one, by norm_num, fun _ _ ↦ zero_le_one, ?_⟩
  intro _ _
  have hω0 : vertexWeight 1 a Rmin 0 = 1 / 4 := by
    rw [vertexWeight_apply, singleUserMinPower_apply, hcp0]; simp [Rmin]; norm_num
  have hω1 : vertexWeight 1 a Rmin 1 = 1 / 10 := by
    rw [vertexWeight_apply, singleUserMinPower_apply, hcp1]; simp [Rmin]; norm_num
  have hω2 : vertexWeight 1 a Rmin 2 = 1 / 9 := by
    rw [vertexWeight_apply, singleUserMinPower_apply, hcp2]; simp [Rmin]; norm_num
  have hω3 : vertexWeight 1 a Rmin 3 = 1 / 17 := by
    rw [vertexWeight_apply, singleUserMinPower_apply, hcp3]; simp [Rmin]; norm_num
  have hadj (i j : Fin 4) (hij : i ≠ j) : (orthogonalityGraph a (2 / 5)).Adj i j :=
    (orthogonalityGraph_adj_iff a (2 / 5) i j).mpr ⟨hij, ha i, ha j, hcorr_all i j hij⟩
  have hfilt (S : Finset (Fin 4)) (i : Fin 4) :
      S.filter ((orthogonalityGraph a (2 / 5)).Adj i) = S.erase i := by
    ext x; rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hx, h⟩; rw [orthogonalityGraph_adj_iff] at h; exact ⟨h.1.symm, hx⟩
    · rintro ⟨hxi, hx⟩; exact ⟨hx, hadj i x hxi.symm⟩
  have hfin4 (y : Fin 4) : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by fin_cases y <;> simp
  have hs : cbsAlgo (orthogonalityGraph a (2 / 5)) (vertexWeight 1 a Rmin) 1 Finset.univ =
      Finset.univ := by
    have hv0 (h) : argminFinset Finset.univ h (vertexWeight 1 a Rmin) = 3 :=
      argminFinset_eq_of_lt h (Finset.mem_univ _) fun y _ hy ↦ by
        rcases hfin4 y with rfl | rfl | rfl | rfl
        · linarith [hω0, hω3]
        · linarith [hω1, hω3]
        · linarith [hω2, hω3]
        · exact absurd rfl hy
    have hS1 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
    have hv1 (h) : argminFinset ({0, 1, 2} : Finset (Fin 4)) h (vertexWeight 1 a Rmin) = 1 :=
      argminFinset_eq_of_lt h (by decide) fun y hy hne ↦ by
        rcases hfin4 y with rfl | rfl | rfl | rfl
        · linarith [hω0, hω1]
        · exact absurd rfl hne
        · linarith [hω2, hω1]
        · exfalso; simp at hy
    have hS2 : ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} := by decide
    have hv2 (h) : argminFinset ({0, 2} : Finset (Fin 4)) h (vertexWeight 1 a Rmin) = 2 :=
      argminFinset_eq_of_lt h (by decide) fun y hy hne ↦ by
        rcases hfin4 y with rfl | rfl | rfl | rfl
        · linarith [hω0, hω2]
        · exfalso; simp at hy
        · exact absurd rfl hne
        · exfalso; simp at hy
    have hS3 : ({0, 2} : Finset (Fin 4)).erase 2 = {0} := by decide
    have hv3 (h) : argminFinset ({0} : Finset (Fin 4)) h (vertexWeight 1 a Rmin) = 0 :=
      Finset.mem_singleton.mp (argminFinset_mem _ h _)
    have hS4 : ({0} : Finset (Fin 4)).erase 0 = ∅ := by decide
    rw [cbsAlgo_def]; split_ifs with hV
    · dsimp only; rw [hv0, hfilt, hS1, cbsLoop_def]; split_ifs with hN1
      · dsimp only; rw [hv1]; split_ifs with hs1
        · have hlt : cliqueWeightSum (vertexWeight 1 a Rmin)
              (insert 1 ({3} : Finset (Fin 4))) < (1 : ℝ) := by
            rw [cliqueWeightSum_insert _ (by decide), cliqueWeightSum_singleton, hω1, hω3]
            norm_num
          exact absurd hs1 (not_le.mpr hlt)
        · rw [hfilt, hS2, cbsLoop_def]; split_ifs with hN2
          · dsimp only; rw [hv2]; split_ifs with hs2
            · have hlt : cliqueWeightSum (vertexWeight 1 a Rmin)
                  (insert 2 (insert 1 ({3} : Finset (Fin 4)))) < (1 : ℝ) := by
                rw [cliqueWeightSum_insert _ (by decide), cliqueWeightSum_insert _ (by decide),
                  cliqueWeightSum_singleton, hω2, hω1, hω3]
                norm_num
              exact absurd hs2 (not_le.mpr hlt)
            · rw [hfilt, hS3, cbsLoop_def]; split_ifs with hN3
              · dsimp only; rw [hv3]; split_ifs with hs3
                · have hlt : cliqueWeightSum (vertexWeight 1 a Rmin)
                      (insert 0 (insert 2 (insert 1 ({3} : Finset (Fin 4))))) < (1 : ℝ) := by
                    rw [cliqueWeightSum_insert _ (by decide),
                      cliqueWeightSum_insert _ (by decide),
                      cliqueWeightSum_insert _ (by decide),
                      cliqueWeightSum_singleton, hω0, hω2, hω1, hω3]
                    norm_num
                  exact absurd hs3 (not_le.mpr hlt)
                · rw [hfilt, hS4, cbsLoop_def]; split_ifs with hN4
                  · exact absurd hN4 Finset.not_nonempty_empty
                  · decide
              · exact absurd (by decide) hN3
          · exact absurd (by decide) hN2
      · exact absurd (by decide) hN1
    · exact absurd Finset.univ_nonempty hV
  have hs' : userRemovalAlgo a (IsP2FeasibleByPower a Rmin 1 1)
      (cbsAlgo (orthogonalityGraph a (2 / 5)) (vertexWeight 1 a Rmin) 1 Finset.univ) =
      Finset.univ := by rw [hs]; exact userRemovalAlgo_of_feasible a _ hfeas
  have hA : Function.Injective (scheduledSubchannelMatrix a
      (cbsAlgo (orthogonalityGraph a (2 / 5)) (vertexWeight 1 a Rmin) 1 Finset.univ)).mulVec := by
    rw [hs]; exact hinj
  have hdd : 1 ≤ (((cbsAlgo (orthogonalityGraph a (2 / 5)) (vertexWeight 1 a Rmin) 1
      Finset.univ).card - 1 : ℕ) : ℝ) * (2 / 5) := by rw [hs]; norm_num
  have hjoint := cbsJointScheduling_p0Feasible_and_p2Optimal a (2 / 5) Finset.univ Rmin zero_lt_one
    (by norm_num) (fun _ _ ↦ zero_le_one) hA
  refine ⟨hA, hdd, hs, hs', by rw [hs']; decide, hjoint.2.2⟩

/-- Concrete non-orthogonal 2-user witness jointly satisfying all hypotheses of
`cpbsJointScheduling_p0Feasible` with two scheduled users (`s = s' = {0, 1}`). -/
theorem exists_nonOrthogonal_cpbsJointScheduling_witness :
    ∃ (a : Fin 2 → Fin 2 → ℂ) (V : Finset (Fin 2)) (Rmin : Fin 2 → ℝ) (σSq Pmax : ℝ),
      0 < σSq ∧ 0 ≤ Pmax ∧ (∀ k ∈ V, 0 ≤ Rmin k) ∧ star (a 0) ⬝ᵥ a 1 ≠ 0 ∧
        ∀ [DecidablePred (IsP2FeasibleByPower a Rmin σSq Pmax)],
          let s := cpbsAlgo V a Rmin σSq Pmax
          let s' := userRemovalAlgo a (IsP2FeasibleByPower a Rmin σSq Pmax) s
          Function.Injective (scheduledSubchannelMatrix a s).mulVec ∧
            s = V ∧ s' = V ∧ s'.card = 2 ∧
            ∃ pStar : Fin 2 → ℝ, (s', pStar) ∈ p0FeasibleSet a σSq Rmin Pmax := by
  let a : Fin 2 → Fin 2 → ℂ := fun k ↦ if k = 0 then ![1, 0] else ![1, 3]
  let Rmin : Fin 2 → ℝ := fun _ ↦ 1
  obtain ⟨_, hdot, _, hcp0, hcp1, hinj, hfeas⟩ := twoUser_witness_setup
  refine ⟨a, Finset.univ, Rmin, 1, 4, zero_lt_one, by norm_num, fun _ _ ↦ zero_le_one, hdot, ?_⟩
  intro _
  have hω0 : vertexWeight 1 a Rmin 0 = 1 := by
    rw [vertexWeight_apply, singleUserMinPower_apply, hcp0]; simp [Rmin]; norm_num
  have hω1 : vertexWeight 1 a Rmin 1 = 1 / 10 := by
    rw [vertexWeight_apply, singleUserMinPower_apply, hcp1]; simp [Rmin]; norm_num
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  have hs : cpbsAlgo Finset.univ a Rmin 1 4 = Finset.univ := by
    have hrem1 : (Finset.univ \ (∅ : Finset (Fin 2))).Nonempty := ⟨0, by decide⟩
    have hk1 (h) : argmaxFinset (Finset.univ \ (∅ : Finset (Fin 2))) h
        (fun i ↦ channelPower (a i)) = 1 := by
      rcases hfin2 (argmaxFinset _ h _) with h0 | h1
      · have hle := le_argmaxFinset (Finset.univ \ (∅ : Finset (Fin 2))) h
          (fun i ↦ channelPower (a i)) (by simp : (1 : Fin 2) ∈ _)
        rw [h0, hcp0, hcp1] at hle; norm_num at hle
      · exact h1
    have hrem2 : (Finset.univ \ ({1} : Finset (Fin 2))).Nonempty := ⟨0, by decide⟩
    have hk2 (h) : argmaxFinset (Finset.univ \ ({1} : Finset (Fin 2))) h
        (fun i ↦ channelPower (a i)) = 0 := by
      have hm := Finset.mem_sdiff.mp (argmaxFinset_mem _ h (fun i ↦ channelPower (a i)))
      rcases hfin2 (argmaxFinset _ h _) with h0 | h1
      · exact h0
      · exfalso; simp [h1] at hm
    have heq1 : insert (1 : Fin 2) ∅ = ({1} : Finset (Fin 2)) := rfl
    rw [cpbsAlgo_def, cpbsLoop_def]; split_ifs
    dsimp only; rw [hk1, heq1]; split_ifs with hsum1
    · rw [cliqueWeightSum_singleton, hω1] at hsum1; norm_num at hsum1
    · rw [cpbsLoop_def]; split_ifs
      dsimp only; rw [hk2]; split_ifs with hsum2
      · rw [cliqueWeightSum_insert _ (by decide), cliqueWeightSum_singleton, hω0, hω1] at hsum2
        norm_num at hsum2
      · rw [cpbsLoop_def]; split_ifs with h3
        · exfalso; rcases h3 with ⟨x, hx⟩; fin_cases x <;> simp at hx
        · ext x; fin_cases x <;> simp
  have hs' : userRemovalAlgo a (IsP2FeasibleByPower a Rmin 1 4)
      (cpbsAlgo Finset.univ a Rmin 1 4) = Finset.univ := by
    rw [hs]; exact userRemovalAlgo_of_feasible a _ hfeas
  have hA : Function.Injective
      (scheduledSubchannelMatrix a (cpbsAlgo Finset.univ a Rmin 1 4)).mulVec := by
    rw [hs]; exact hinj
  have hjoint := cpbsJointScheduling_p0Feasible a Finset.univ Rmin zero_lt_one (by norm_num)
    (fun _ _ ↦ zero_le_one) hA
  exact ⟨hA, hs, hs', by rw [hs']; decide, hjoint.2⟩

end JointWorkflow

end Papers.arxiv_2205_06861
