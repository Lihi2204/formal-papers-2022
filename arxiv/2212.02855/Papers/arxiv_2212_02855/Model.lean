module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang and Wang Chi Cheung,
   "Online Resource Allocation for Reusable Resources", arXiv:2212.02855 (v1, iMWU_v7.tex),
   https://arxiv.org/abs/2212.02855.
   Original paper copyright (c) 2022 Xilin Zhang and Wang Chi Cheung, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Independence.DisjointBlocks

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Online Reusable Resource Allocation Model

This module formalizes the discrete-time online stochastic reusable resource allocation model of
Zhang and Cheung (`arXiv:2212.02855v1`, Section 3 and Section 4.1–4.2), together with its canonical
horizon-independent infinite-horizon product probability space, non-anticipatory online policies,
online stochastic integer program `(IP-C)`, expected linear program `(LP-E)`, steady-state linear
program `(LP-S)`, sample-average surrogate program `(LP-RS)`, and capacity predicates `AssCap` and
`RepairedAssCap`.

## Main declarations

- **Instance & expectations**: `Outcome`, `Outcome.reward`, `Outcome.usage`, `Outcome.duration`,
  `AllocationInstance`, `AllocationInstance.IsRegular`, `expectedReward`, `expectedUsage`,
  `expectedDuration`, `expectedVolume`, `activeUsageProb`,
  `sum_activeUsageProb_eq_expectedVolume`, `vMax`, `cMin`, `gamma`, `xi`.
- **Canonical product space & policies**: `unitUniformMeasure`, `StepSample`, `SamplePath`,
  `stepMeasure`, `pathMeasure`, `arrivalRV`, `outcomeTableRV`, `outcomeRV`, `weightCoinRV`,
  `acceptCoinRV`, `randRV`, `historySigma`, `decisionSigma`, `Policy`, `IsNonAnticipatory`,
  `indep_outcomeTableRV_decisionSigma`.
- **Formulations & capacity predicates**: `(IP-C)` (`policyObjective`, `IsIPCFeasible`,
  `ipCVal`), `(LP-E)` (`IsLPEFeasible`, `lpEObj`, `lpEVal`, `exists_lpE_optimal`), `(LP-S)` /
  `(LP-RS)` (`IsLPSFeasible`, `lpSVal`, `IsLPRSFeasible`, `lpRSVal`, `exists_lpRS_optimal`,
  `exists_lpS_optimal`), `AssCap`, `RepairedAssCap`, `RepairedAssCap.to_assCap`, and witness
  `admissionControlWitness`.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 3.1 (`lines 227–294`): `Outcome`, `AllocationInstance`, `IsRegular`, `expectedReward`,
    `expectedUsage`, `expectedDuration`, `expectedVolume`, `activeUsageProb`, `vMax`, `cMin`,
    `gamma`, `xi`, `pathMeasure`, `IsNonAnticipatory`, `policyObjective`, `IsIPCFeasible`, `ipCVal`.
  - Section 3.1 (`lines 323–331`): `IsLPEFeasible`, `lpEObj`, `lpEVal`.
  - Section 4 (`lines 365–367`): `AssCap`, `RepairedAssCap`.
  - Section 4.1 (`lines 489–495`): `IsLPRSFeasible`, `lpRSObj`, `lpRSVal`.
  - Section 4.2 (`lines 513–520`): `IsLPSFeasible`, `lpSObj`, `lpSVal`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

/-! ### Step Outcomes and Allocation Instances -/

/-- Joint single-step stochastic outcome `(W, A, D)` consisting of the reward vector `W : I_r → ℝ`,
resource usage vector `A : I_c → ℝ`, and integer usage duration vector `D : I_c → ℕ`. -/
abbrev Outcome (I_r I_c : Type*) := (I_r → ℝ) × (I_c → ℝ) × (I_c → ℕ)

section OutcomeAPI

variable {I_r I_c : Type*}

/-- Reward component `W` of an outcome `(W, A, D)`. -/
def Outcome.reward (ω : Outcome I_r I_c) : I_r → ℝ := ω.1
/-- Resource consumption component `A` of an outcome `(W, A, D)`. -/
def Outcome.usage (ω : Outcome I_r I_c) : I_c → ℝ := ω.2.1
/-- Usage duration component `D` of an outcome `(W, A, D)`. -/
def Outcome.duration (ω : Outcome I_r I_c) : I_c → ℕ := ω.2.2

theorem Outcome.reward_def (ω : Outcome I_r I_c) : ω.reward = ω.1 := rfl
theorem Outcome.usage_def (ω : Outcome I_r I_c) : ω.usage = ω.2.1 := rfl
theorem Outcome.duration_def (ω : Outcome I_r I_c) : ω.duration = ω.2.2 := rfl
@[simp, grind =] theorem Outcome.reward_eq (ω : Outcome I_r I_c) : ω.reward = ω.1 := rfl
@[simp, grind =] theorem Outcome.usage_eq (ω : Outcome I_r I_c) : ω.usage = ω.2.1 := rfl
@[simp, grind =] theorem Outcome.duration_eq (ω : Outcome I_r I_c) : ω.duration = ω.2.2 := rfl

@[fun_prop] theorem measurable_outcome_reward (i : I_r) :
    Measurable (fun ω : Outcome I_r I_c ↦ ω.1 i) :=
  (measurable_pi_apply i).comp measurable_fst
@[fun_prop] theorem measurable_outcome_usage (i : I_c) :
    Measurable (fun ω : Outcome I_r I_c ↦ ω.2.1 i) :=
  (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
@[fun_prop] theorem measurable_outcome_duration (i : I_c) :
    Measurable (fun ω : Outcome I_r I_c ↦ ω.2.2 i) :=
  (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)

end OutcomeAPI

/-- An online reusable resource allocation problem instance with reward types `I_r`, resource
types `I_c`, customer types `J`, and actions `K`. -/
@[ext]
structure AllocationInstance (I_r I_c J K : Type*) where
  /-- Distinguished customer type representing no arrival ($j_{\mathrm{null}}$). -/
  nullCustomer : J
  /-- Distinguished rejection action ($k_{\mathrm{null}}$). -/
  nullAction : K
  /-- Resource capacity $c_i$ for each resource $i \in I_c$. -/
  capacity : I_c → ℝ
  /-- Common i.i.d. arrival probability distribution $p_j$ over customer types. -/
  arrivalProb : PMF J
  /-- Joint outcome distribution $\mathcal{O}_{jk}$ for $(W_{jk}, A_{jk}, D_{jk})$. -/
  outcomeDist : J → K → Measure (Outcome I_r I_c)
  /-- Known almost-sure upper bound $w_{\max}$ on per-step rewards. -/
  wMax : ℝ
  /-- Known almost-sure upper bound $a_{\max}$ on per-step resource usage. -/
  aMax : ℝ
  /-- Known almost-sure upper bound $d_{\max}$ on usage durations. -/
  dMax : ℕ

namespace AllocationInstance

section Regularity

variable {I_r I_c J K : Type*}

/-- Regularity hypotheses of Section 3.1 on an `AllocationInstance`: positive capacities,
probability laws $\mathcal{O}_{jk}$, nonnegative bounds, almost-sure zero outcomes for
`nullCustomer` and `nullAction`, and almost-sure box bounds $[0, w_{\max}]$, $[0, a_{\max}]$,
and $\{0, \dots, d_{\max}\}$. -/
class IsRegular (inst : AllocationInstance I_r I_c J K) : Prop where
  /-- Every resource capacity $c_i$ is strictly positive. -/
  capacity_pos : ∀ i, 0 < inst.capacity i
  /-- Each joint outcome distribution $\mathcal{O}_{jk}$ is a probability measure. -/
  outcomeDist_prob : ∀ j k, IsProbabilityMeasure (inst.outcomeDist j k)
  /-- The reward upper bound $w_{\max}$ is nonnegative. -/
  wMax_nonneg : 0 ≤ inst.wMax
  /-- The usage upper bound $a_{\max}$ is nonnegative. -/
  aMax_nonneg : 0 ≤ inst.aMax
  /-- No arrival yields zero rewards, zero usage, and zero durations almost surely. -/
  nullCustomer_zero : ∀ k, ∀ᵐ ω ∂(inst.outcomeDist inst.nullCustomer k),
    (∀ i, ω.1 i = 0) ∧ (∀ i, ω.2.1 i = 0) ∧ (∀ i, ω.2.2 i = 0)
  /-- The null action yields zero rewards, zero usage, and zero durations almost surely. -/
  nullAction_zero : ∀ j, ∀ᵐ ω ∂(inst.outcomeDist j inst.nullAction),
    (∀ i, ω.1 i = 0) ∧ (∀ i, ω.2.1 i = 0) ∧ (∀ i, ω.2.2 i = 0)
  /-- Realized rewards lie in $[0, w_{\max}]$ almost surely. -/
  reward_mem_Icc : ∀ j k i, ∀ᵐ ω ∂(inst.outcomeDist j k), ω.1 i ∈ Set.Icc 0 inst.wMax
  /-- Realized resource usages lie in $[0, a_{\max}]$ almost surely. -/
  usage_mem_Icc : ∀ j k i, ∀ᵐ ω ∂(inst.outcomeDist j k), ω.2.1 i ∈ Set.Icc 0 inst.aMax
  /-- Realized usage durations lie in $\{0, \dots, d_{\max}\}$ almost surely. -/
  duration_le : ∀ j k i, ∀ᵐ ω ∂(inst.outcomeDist j k), ω.2.2 i ≤ inst.dMax

/-- Outcome distributions of a regular `AllocationInstance` are probability measures. -/
instance instIsProbabilityMeasureOutcomeDist (inst : AllocationInstance I_r I_c J K)
    [hreg : inst.IsRegular] (j : J) (k : K) : IsProbabilityMeasure (inst.outcomeDist j k) :=
  hreg.outcomeDist_prob j k

end Regularity

/-! ### Mean Parameters and Derived Quantities -/

section Expectations

variable {I_r I_c J K : Type*} (inst : AllocationInstance I_r I_c J K)

/-- Expected type-`i` reward $w_{ijk} = \mathbb{E}[W_{ijk}]$. -/
noncomputable def expectedReward (i : I_r) (j : J) (k : K) : ℝ :=
  ∫ ω, ω.1 i ∂(inst.outcomeDist j k)
/-- Expected type-`i` usage $a_{ijk} = \mathbb{E}[A_{ijk}]$. -/
noncomputable def expectedUsage (i : I_c) (j : J) (k : K) : ℝ :=
  ∫ ω, ω.2.1 i ∂(inst.outcomeDist j k)
/-- Expected type-`i` duration $d_{ijk} = \mathbb{E}[D_{ijk}]$. -/
noncomputable def expectedDuration (i : I_c) (j : J) (k : K) : ℝ :=
  ∫ ω, (ω.2.2 i : ℝ) ∂(inst.outcomeDist j k)
/-- Expected type-`i` resource volume $v_{ijk} = \mathbb{E}[A_{ijk} D_{ijk}]$. -/
noncomputable def expectedVolume (i : I_c) (j : J) (k : K) : ℝ :=
  ∫ ω, ω.2.1 i * (ω.2.2 i : ℝ) ∂(inst.outcomeDist j k)
/-- Expected type-`i` active resource contribution at lag `lag`, i.e.,
$\mathbb{E}[A_{ijk} \mathbf{1}(D_{ijk} \ge \mathrm{lag})]$. -/
noncomputable def activeUsageProb (i : I_c) (j : J) (k : K) (lag : ℕ) : ℝ :=
  ∫ ω, ω.2.1 i * (if lag ≤ ω.2.2 i then (1 : ℝ) else 0) ∂(inst.outcomeDist j k)

theorem expectedReward_def (i : I_r) (j : J) (k : K) :
    inst.expectedReward i j k = ∫ ω, ω.1 i ∂(inst.outcomeDist j k) := rfl
theorem expectedUsage_def (i : I_c) (j : J) (k : K) :
    inst.expectedUsage i j k = ∫ ω, ω.2.1 i ∂(inst.outcomeDist j k) := rfl
theorem expectedDuration_def (i : I_c) (j : J) (k : K) :
    inst.expectedDuration i j k = ∫ ω, (ω.2.2 i : ℝ) ∂(inst.outcomeDist j k) := rfl
theorem expectedVolume_def (i : I_c) (j : J) (k : K) :
    inst.expectedVolume i j k = ∫ ω, ω.2.1 i * (ω.2.2 i : ℝ) ∂(inst.outcomeDist j k) := rfl
theorem activeUsageProb_def (i : I_c) (j : J) (k : K) (lag : ℕ) :
    inst.activeUsageProb i j k lag =
      ∫ ω, ω.2.1 i * (if lag ≤ ω.2.2 i then (1 : ℝ) else 0) ∂(inst.outcomeDist j k) := rfl

theorem expectedDuration_nonneg (i : I_c) (j : J) (k : K) : 0 ≤ inst.expectedDuration i j k :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _
@[simp] theorem activeUsageProb_zero (i : I_c) (j : J) (k : K) :
    inst.activeUsageProb i j k 0 = inst.expectedUsage i j k := by
  simp [activeUsageProb_def, expectedUsage_def]

section RegularExpectations

variable [hreg : inst.IsRegular]

theorem integrable_outcome_reward (j : J) (k : K) (i : I_r) :
    Integrable (fun ω : Outcome I_r I_c ↦ ω.1 i) (inst.outcomeDist j k) :=
  Integrable.of_mem_Icc 0 inst.wMax (measurable_outcome_reward i).aemeasurable
    (hreg.reward_mem_Icc j k i)
theorem integrable_outcome_usage (j : J) (k : K) (i : I_c) :
    Integrable (fun ω : Outcome I_r I_c ↦ ω.2.1 i) (inst.outcomeDist j k) :=
  Integrable.of_mem_Icc 0 inst.aMax (measurable_outcome_usage i).aemeasurable
    (hreg.usage_mem_Icc j k i)
theorem integrable_outcome_duration (j : J) (k : K) (i : I_c) :
    Integrable (fun ω : Outcome I_r I_c ↦ (ω.2.2 i : ℝ)) (inst.outcomeDist j k) :=
  Integrable.of_mem_Icc 0 (inst.dMax : ℝ)
    ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_outcome_duration i)).aemeasurable
    ((hreg.duration_le j k i).mono fun _ hω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hω⟩)
theorem integrable_outcome_volume (j : J) (k : K) (i : I_c) :
    Integrable (fun ω : Outcome I_r I_c ↦ ω.2.1 i * (ω.2.2 i : ℝ)) (inst.outcomeDist j k) :=
  Integrable.of_mem_Icc 0 (inst.aMax * (inst.dMax : ℝ))
    ((measurable_outcome_usage i).mul ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_outcome_duration i))).aemeasurable
    (by
      filter_upwards [hreg.usage_mem_Icc j k i, hreg.duration_le j k i] with ω hA hD
      exact ⟨mul_nonneg hA.1 (Nat.cast_nonneg _),
        mul_le_mul hA.2 (Nat.cast_le.mpr hD) (Nat.cast_nonneg _) hreg.aMax_nonneg⟩)
theorem integrable_outcome_activeUsage (j : J) (k : K) (i : I_c) (lag : ℕ) :
    Integrable (fun ω : Outcome I_r I_c ↦ ω.2.1 i * (if lag ≤ ω.2.2 i then (1 : ℝ) else 0))
      (inst.outcomeDist j k) := by
  refine Integrable.of_mem_Icc 0 inst.aMax ((measurable_outcome_usage i).mul
    ((measurable_from_top (f := fun n : ℕ ↦ if lag ≤ n then (1 : ℝ) else 0)).comp
      (measurable_outcome_duration i))).aemeasurable ?_
  filter_upwards [hreg.usage_mem_Icc j k i] with ω hA
  by_cases h : lag ≤ ω.2.2 i
  · simpa [h] using hA
  · simpa [h] using (⟨le_rfl, hreg.aMax_nonneg⟩ : (0 : ℝ) ∈ Set.Icc 0 inst.aMax)

theorem expectedReward_nonneg (i : I_r) (j : J) (k : K) : 0 ≤ inst.expectedReward i j k :=
  integral_nonneg_of_ae ((hreg.reward_mem_Icc j k i).mono fun _ h ↦ h.1)
theorem expectedReward_le_wMax (i : I_r) (j : J) (k : K) :
    inst.expectedReward i j k ≤ inst.wMax := by
  simpa [expectedReward_def] using integral_mono_ae (inst.integrable_outcome_reward j k i)
    (integrable_const inst.wMax) ((hreg.reward_mem_Icc j k i).mono fun _ h ↦ h.2)
theorem expectedReward_mem_Icc (i : I_r) (j : J) (k : K) :
    inst.expectedReward i j k ∈ Set.Icc 0 inst.wMax :=
  ⟨inst.expectedReward_nonneg i j k, inst.expectedReward_le_wMax i j k⟩
theorem expectedUsage_nonneg (i : I_c) (j : J) (k : K) : 0 ≤ inst.expectedUsage i j k :=
  integral_nonneg_of_ae ((hreg.usage_mem_Icc j k i).mono fun _ h ↦ h.1)
theorem expectedUsage_le_aMax (i : I_c) (j : J) (k : K) : inst.expectedUsage i j k ≤ inst.aMax := by
  simpa [expectedUsage_def] using integral_mono_ae (inst.integrable_outcome_usage j k i)
    (integrable_const inst.aMax) ((hreg.usage_mem_Icc j k i).mono fun _ h ↦ h.2)
theorem expectedDuration_le_dMax (i : I_c) (j : J) (k : K) :
    inst.expectedDuration i j k ≤ (inst.dMax : ℝ) := by
  simpa [expectedDuration_def] using integral_mono_ae (inst.integrable_outcome_duration j k i)
    (integrable_const (inst.dMax : ℝ)) ((hreg.duration_le j k i).mono fun _ h ↦ Nat.cast_le.mpr h)
theorem expectedVolume_nonneg (i : I_c) (j : J) (k : K) : 0 ≤ inst.expectedVolume i j k :=
  integral_nonneg_of_ae ((hreg.usage_mem_Icc j k i).mono fun _ hA ↦
    mul_nonneg hA.1 (Nat.cast_nonneg _))
theorem expectedVolume_le_aMax_mul_dMax (i : I_c) (j : J) (k : K) :
    inst.expectedVolume i j k ≤ inst.aMax * (inst.dMax : ℝ) := by
  have hae : ∀ᵐ ω ∂(inst.outcomeDist j k),
      ω.2.1 i * (ω.2.2 i : ℝ) ≤ inst.aMax * (inst.dMax : ℝ) := by
    filter_upwards [hreg.usage_mem_Icc j k i, hreg.duration_le j k i] with ω hA hD
    exact mul_le_mul hA.2 (Nat.cast_le.mpr hD) (Nat.cast_nonneg _) hreg.aMax_nonneg
  simpa [expectedVolume_def] using integral_mono_ae (inst.integrable_outcome_volume j k i)
    (integrable_const _) hae
theorem activeUsageProb_nonneg (i : I_c) (j : J) (k : K) (lag : ℕ) :
    0 ≤ inst.activeUsageProb i j k lag := by
  refine integral_nonneg_of_ae ((hreg.usage_mem_Icc j k i).mono fun ω hA ↦ ?_)
  dsimp only; by_cases h : lag ≤ ω.2.2 i <;> simp [h, hA.1]
theorem activeUsageProb_le_expectedUsage (i : I_c) (j : J) (k : K) (lag : ℕ) :
    inst.activeUsageProb i j k lag ≤ inst.expectedUsage i j k := by
  rw [activeUsageProb_def, expectedUsage_def]
  refine integral_mono_ae (inst.integrable_outcome_activeUsage j k i lag)
    (inst.integrable_outcome_usage j k i) ((hreg.usage_mem_Icc j k i).mono fun ω hA ↦ ?_)
  by_cases h : lag ≤ ω.2.2 i <;> simp [h, hA.1]
theorem activeUsageProb_eq_zero_of_lt (i : I_c) (j : J) (k : K) {lag : ℕ}
    (hlag : inst.dMax < lag) : inst.activeUsageProb i j k lag = 0 :=
  integral_eq_zero_of_ae ((hreg.duration_le j k i).mono fun ω hD ↦ by
    have hnot : ¬ lag ≤ ω.2.2 i := by omega
    simp [hnot])

/-- Fundamental volume decomposition: summing $\mathbb{E}[A_{ijk}\mathbf{1}(D_{ijk} \ge s)]$ over
$s \in \{1, \dots, d_{\max}\}$ recovers the expected resource volume $v_{ijk}$. -/
theorem sum_activeUsageProb_eq_expectedVolume (i : I_c) (j : J) (k : K) :
    ∑ lag ∈ Finset.Icc 1 inst.dMax, inst.activeUsageProb i j k lag = inst.expectedVolume i j k := by
  simp_rw [activeUsageProb_def]
  rw [← integral_finsetSum (Finset.Icc 1 inst.dMax)
    (fun lag _ ↦ inst.integrable_outcome_activeUsage j k i lag), expectedVolume_def]
  refine integral_congr_ae ((hreg.duration_le j k i).mono fun ω hD ↦ ?_)
  have hsum : (∑ lag ∈ Finset.Icc 1 inst.dMax, (if lag ≤ ω.2.2 i then (1 : ℝ) else 0)) =
      (ω.2.2 i : ℝ) := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 inst.dMax).filter (fun lag ↦ lag ≤ ω.2.2 i) =
        Finset.Icc 1 (ω.2.2 i) := by
      ext lag; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
  dsimp only; rw [← Finset.mul_sum, hsum]

/-- Partial sums of active usage contributions over lags $1, \dots, n$ are bounded above by
$v_{ijk}$. -/
theorem sum_activeUsageProb_range_le_expectedVolume (i : I_c) (j : J) (k : K) (n : ℕ) :
    ∑ lag ∈ Finset.Icc 1 n, inst.activeUsageProb i j k lag ≤ inst.expectedVolume i j k := by
  rw [← inst.sum_activeUsageProb_eq_expectedVolume i j k]
  calc
    ∑ lag ∈ Finset.Icc 1 n, inst.activeUsageProb i j k lag
      ≤ ∑ lag ∈ Finset.Icc 1 (max n inst.dMax), inst.activeUsageProb i j k lag :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (le_max_left _ _))
          fun lag _ _ ↦ inst.activeUsageProb_nonneg i j k lag
    _ = ∑ lag ∈ Finset.Icc 1 inst.dMax, inst.activeUsageProb i j k lag := by
        refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) ?_).symm
        intro lag h1 h2; simp only [Finset.mem_Icc, not_and, not_le] at h1 h2
        exact inst.activeUsageProb_eq_zero_of_lt i j k (h2 h1.1)

@[simp] theorem expectedReward_nullCustomer (i : I_r) (k : K) :
    inst.expectedReward i inst.nullCustomer k = 0 :=
  integral_eq_zero_of_ae ((hreg.nullCustomer_zero k).mono fun _ h ↦ h.1 i)
@[simp] theorem expectedReward_nullAction (i : I_r) (j : J) :
    inst.expectedReward i j inst.nullAction = 0 :=
  integral_eq_zero_of_ae ((hreg.nullAction_zero j).mono fun _ h ↦ h.1 i)
@[simp] theorem expectedUsage_nullCustomer (i : I_c) (k : K) :
    inst.expectedUsage i inst.nullCustomer k = 0 :=
  integral_eq_zero_of_ae ((hreg.nullCustomer_zero k).mono fun _ h ↦ h.2.1 i)
@[simp] theorem expectedUsage_nullAction (i : I_c) (j : J) :
    inst.expectedUsage i j inst.nullAction = 0 :=
  integral_eq_zero_of_ae ((hreg.nullAction_zero j).mono fun _ h ↦ h.2.1 i)
@[simp] theorem expectedVolume_nullCustomer (i : I_c) (k : K) :
    inst.expectedVolume i inst.nullCustomer k = 0 :=
  integral_eq_zero_of_ae ((hreg.nullCustomer_zero k).mono fun ω h ↦ by simp [h.2.1 i])
@[simp] theorem expectedVolume_nullAction (i : I_c) (j : J) :
    inst.expectedVolume i j inst.nullAction = 0 :=
  integral_eq_zero_of_ae ((hreg.nullAction_zero j).mono fun ω h ↦ by simp [h.2.1 i])
@[simp] theorem activeUsageProb_nullCustomer (i : I_c) (k : K) (lag : ℕ) :
    inst.activeUsageProb i inst.nullCustomer k lag = 0 :=
  integral_eq_zero_of_ae ((hreg.nullCustomer_zero k).mono fun ω h ↦ by simp [h.2.1 i])
@[simp] theorem activeUsageProb_nullAction (i : I_c) (j : J) (lag : ℕ) :
    inst.activeUsageProb i j inst.nullAction lag = 0 :=
  integral_eq_zero_of_ae ((hreg.nullAction_zero j).mono fun ω h ↦ by simp [h.2.1 i])

end RegularExpectations

end Expectations

section DerivedParams

variable {I_r I_c J K : Type*} [Fintype I_c] [Nonempty I_c] (inst : AllocationInstance I_r I_c J K)

/-- Maximum expected resource volume $v_{\max} = \max_{i, j, k} v_{ijk}$. -/
noncomputable def vMax [Fintype J] [Fintype K] : ℝ :=
  have : Nonempty (I_c × J × K) := ⟨(Classical.arbitrary I_c, inst.nullCustomer, inst.nullAction)⟩
  Finset.univ.sup' Finset.univ_nonempty fun p : I_c × J × K ↦ inst.expectedVolume p.1 p.2.1 p.2.2
/-- Minimum resource capacity $c_{\min} = \min_{i \in I_c} c_i$. -/
noncomputable def cMin : ℝ := Finset.univ.inf' Finset.univ_nonempty inst.capacity
/-- Scale bound $\gamma = \max\{w_{\max}, v_{\max}\}$. -/
noncomputable def gamma [Fintype J] [Fintype K] : ℝ := max inst.wMax inst.vMax
/-- Relative per-step resource consumption ratio $\xi = a_{\max} / c_{\min}$. -/
noncomputable def xi : ℝ := inst.aMax / inst.cMin

theorem vMax_def [Fintype J] [Fintype K] :
    inst.vMax = have : Nonempty (I_c × J × K) :=
      ⟨(Classical.arbitrary I_c, inst.nullCustomer, inst.nullAction)⟩
      Finset.univ.sup' Finset.univ_nonempty
        fun p : I_c × J × K ↦ inst.expectedVolume p.1 p.2.1 p.2.2 := rfl
attribute [irreducible] vMax
theorem cMin_def : inst.cMin = Finset.univ.inf' Finset.univ_nonempty inst.capacity := rfl
theorem gamma_def [Fintype J] [Fintype K] : inst.gamma = max inst.wMax inst.vMax := rfl
theorem xi_def : inst.xi = inst.aMax / inst.cMin := rfl

theorem expectedVolume_le_vMax [Fintype J] [Fintype K] (i : I_c) (j : J) (k : K) :
    inst.expectedVolume i j k ≤ inst.vMax := by
  rw [vMax_def]
  exact Finset.le_sup' (fun p : I_c × J × K ↦ inst.expectedVolume p.1 p.2.1 p.2.2)
    (Finset.mem_univ (i, j, k))
theorem vMax_nonneg [Fintype J] [Fintype K] [inst.IsRegular] : 0 ≤ inst.vMax :=
  (inst.expectedVolume_nonneg (Classical.arbitrary I_c) inst.nullCustomer inst.nullAction).trans
    (inst.expectedVolume_le_vMax _ _ _)
theorem vMax_le_aMax_mul_dMax [Fintype J] [Fintype K] [inst.IsRegular] :
    inst.vMax ≤ inst.aMax * (inst.dMax : ℝ) := by
  rw [vMax_def]
  have : Nonempty (I_c × J × K) := ⟨(Classical.arbitrary I_c, inst.nullCustomer, inst.nullAction)⟩
  exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦
    inst.expectedVolume_le_aMax_mul_dMax p.1 p.2.1 p.2.2
theorem cMin_le_capacity (i : I_c) : inst.cMin ≤ inst.capacity i :=
  Finset.inf'_le _ (Finset.mem_univ i)
theorem cMin_pos [hreg : inst.IsRegular] : 0 < inst.cMin := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty inst.capacity
  rw [cMin_def, hi]; exact hreg.capacity_pos i
theorem wMax_le_gamma [Fintype J] [Fintype K] : inst.wMax ≤ inst.gamma := le_max_left _ _
theorem vMax_le_gamma [Fintype J] [Fintype K] : inst.vMax ≤ inst.gamma := le_max_right _ _
theorem expectedReward_le_gamma [Fintype J] [Fintype K] [inst.IsRegular] (i : I_r) (j : J)
    (k : K) : inst.expectedReward i j k ≤ inst.gamma :=
  (inst.expectedReward_le_wMax i j k).trans inst.wMax_le_gamma
theorem expectedVolume_le_gamma [Fintype J] [Fintype K] (i : I_c) (j : J) (k : K) :
    inst.expectedVolume i j k ≤ inst.gamma :=
  (inst.expectedVolume_le_vMax i j k).trans inst.vMax_le_gamma
theorem gamma_nonneg [Fintype J] [Fintype K] [hreg : inst.IsRegular] : 0 ≤ inst.gamma :=
  hreg.wMax_nonneg.trans inst.wMax_le_gamma
theorem xi_nonneg [hreg : inst.IsRegular] : 0 ≤ inst.xi :=
  div_nonneg hreg.aMax_nonneg inst.cMin_pos.le
theorem xi_pos [inst.IsRegular] (ha : 0 < inst.aMax) : 0 < inst.xi := div_pos ha inst.cMin_pos
theorem aMax_div_capacity_le_xi [hreg : inst.IsRegular] (i : I_c) :
    inst.aMax / inst.capacity i ≤ inst.xi :=
  div_le_div_of_nonneg_left hreg.aMax_nonneg inst.cMin_pos (inst.cMin_le_capacity i)

end DerivedParams

end AllocationInstance

/-! ### Canonical Infinite-Horizon Product Probability Space -/

section UnitUniform

/-- Uniform probability measure on $[0, 1] \subset \mathbb{R}$, providing independent internal
randomness coins for randomized policies and algorithm thinning. -/
noncomputable def unitUniformMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitUniformMeasure_def : unitUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl

/-- `unitUniformMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniformMeasure where
  measure_univ := by
    rw [unitUniformMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

theorem ae_mem_Icc_unitUniformMeasure : ∀ᵐ u ∂unitUniformMeasure, u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitUniformMeasure_def, ae_restrict_iff' measurableSet_Icc]; exact ae_of_all _ fun _ h ↦ h

theorem unitUniformMeasure_Iic {q : ℝ} (hq1 : q ≤ 1) :
    unitUniformMeasure (Set.Iic q) = ENNReal.ofReal q := by
  rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic q ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) q := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hxq, hx0, _⟩ ↦ ⟨hx0, hxq⟩, fun ⟨hx0, hxq⟩ ↦ ⟨hxq, hx0, hxq.trans hq1⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero]

theorem unitUniformMeasure_Ico {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) :
    unitUniformMeasure (Set.Ico a b) = ENNReal.ofReal (b - a) := by
  rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ico]
  have hinter : Set.Ico a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ico a b :=
    Set.inter_eq_left.mpr (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ha0 hb1))
  rw [hinter, Real.volume_Ico]

end UnitUniform

/-- Single-step sample `(arrival, outcomes, weightCoin, acceptCoin)` encoding the customer arrival,
full counterfactual outcome table $\{(W_{jk}, A_{jk}, D_{jk})\}_{j, k}$, and two independent
$[0, 1]$ internal coins for algorithmic randomization. -/
abbrev StepSample (I_r I_c J K : Type*) := J × (J × K → Outcome I_r I_c) × ℝ × ℝ

/-- Horizon-independent infinite-horizon sample path $\mathbb{N} \to \mathrm{StepSample}$. -/
abbrev SamplePath (I_r I_c J K : Type*) := ℕ → StepSample I_r I_c J K

section SampleRVs

variable {I_r I_c J K : Type*}

/-- Customer arrival type $j(t)$ at step $t$. -/
def arrivalRV (t : ℕ) (ω : SamplePath I_r I_c J K) : J := (ω t).1
/-- Full step-$t$ outcome table $((W_{jk}(t), A_{jk}(t), D_{jk}(t)))_{j, k}$. -/
def outcomeTableRV (t : ℕ) (ω : SamplePath I_r I_c J K) : J × K → Outcome I_r I_c :=
  (ω t).2.1
/-- Realization $(W_{jk}(t), A_{jk}(t), D_{jk}(t))$ for customer type `j` and action `k` at
step `t`. -/
def outcomeRV (t : ℕ) (j : J) (k : K) (ω : SamplePath I_r I_c J K) : Outcome I_r I_c :=
  (ω t).2.1 (j, k)
/-- First internal $[0, 1]$ coin at step $t$ (used for uniform weight sampling). -/
def weightCoinRV (t : ℕ) (ω : SamplePath I_r I_c J K) : ℝ := (ω t).2.2.1
/-- Second internal $[0, 1]$ coin at step $t$ (used for Bernoulli acceptance thinning). -/
def acceptCoinRV (t : ℕ) (ω : SamplePath I_r I_c J K) : ℝ := (ω t).2.2.2
/-- Pair of internal coins $U(t)$ at step $t$. -/
def randRV (t : ℕ) (ω : SamplePath I_r I_c J K) : ℝ × ℝ := (ω t).2.2

theorem arrivalRV_def (t : ℕ) (ω : SamplePath I_r I_c J K) : arrivalRV t ω = (ω t).1 := rfl
theorem outcomeTableRV_def (t : ℕ) (ω : SamplePath I_r I_c J K) :
    outcomeTableRV t ω = (ω t).2.1 := rfl
theorem outcomeRV_def (t : ℕ) (j : J) (k : K) (ω : SamplePath I_r I_c J K) :
    outcomeRV t j k ω = (ω t).2.1 (j, k) := rfl
theorem weightCoinRV_def (t : ℕ) (ω : SamplePath I_r I_c J K) :
    weightCoinRV t ω = (ω t).2.2.1 := rfl
theorem acceptCoinRV_def (t : ℕ) (ω : SamplePath I_r I_c J K) :
    acceptCoinRV t ω = (ω t).2.2.2 := rfl
theorem randRV_def (t : ℕ) (ω : SamplePath I_r I_c J K) : randRV t ω = (ω t).2.2 := rfl

@[fun_prop] theorem measurable_arrivalRV [MeasurableSpace J] (t : ℕ) :
    Measurable (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) :=
  measurable_fst.comp (measurable_pi_apply (X := fun _ : ℕ ↦ StepSample I_r I_c J K) t)
@[fun_prop] theorem measurable_outcomeTableRV [MeasurableSpace J] (t : ℕ) :
    Measurable (outcomeTableRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) :=
  measurable_fst.comp (measurable_snd.comp
    (measurable_pi_apply (X := fun _ : ℕ ↦ StepSample I_r I_c J K) t))
@[fun_prop] theorem measurable_outcomeRV [MeasurableSpace J] (t : ℕ) (j : J) (k : K) :
    Measurable (outcomeRV (I_r := I_r) (I_c := I_c) t j k) :=
  (measurable_pi_apply (j, k)).comp (measurable_outcomeTableRV t)
@[fun_prop] theorem measurable_weightCoinRV [MeasurableSpace J] (t : ℕ) :
    Measurable (weightCoinRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_pi_apply (X := fun _ : ℕ ↦ StepSample I_r I_c J K) t)))
@[fun_prop] theorem measurable_acceptCoinRV [MeasurableSpace J] (t : ℕ) :
    Measurable (acceptCoinRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_pi_apply (X := fun _ : ℕ ↦ StepSample I_r I_c J K) t)))
@[fun_prop] theorem measurable_randRV [MeasurableSpace J] (t : ℕ) :
    Measurable (randRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) :=
  measurable_snd.comp (measurable_snd.comp
    (measurable_pi_apply (X := fun _ : ℕ ↦ StepSample I_r I_c J K) t))

/-- Historical σ-algebra $\mathcal{H}(t - 1)$ generated by all step samples before time `t`. -/
@[implicit_reducible]
def historySigma [MeasurableSpace J] (t : ℕ) : MeasurableSpace (SamplePath I_r I_c J K) :=
  TauCeti.Probability.blockSigma (fun s (ω : SamplePath I_r I_c J K) ↦ ω s) (Set.Iio t)

/-- Decision σ-algebra at time `t`, combining $\mathcal{H}(t - 1)$, $j(t)$, and $U(t)$. -/
@[implicit_reducible]
def decisionSigma [MeasurableSpace J] (t : ℕ) : MeasurableSpace (SamplePath I_r I_c J K) :=
  historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t ⊔
    MeasurableSpace.comap (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t)
      inferInstance ⊔
    MeasurableSpace.comap (randRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) inferInstance

theorem historySigma_def [MeasurableSpace J] (t : ℕ) :
    historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t =
      TauCeti.Probability.blockSigma
        (fun s (ω : SamplePath I_r I_c J K) ↦ ω s) (Set.Iio t) := rfl
theorem decisionSigma_def [MeasurableSpace J] (t : ℕ) :
    decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t =
      historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t ⊔
        MeasurableSpace.comap (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t)
          inferInstance ⊔
        MeasurableSpace.comap (randRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t)
          inferInstance := rfl
theorem historySigma_le [MeasurableSpace J] (t : ℕ) :
    historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t ≤
      (inferInstance : MeasurableSpace (SamplePath I_r I_c J K)) :=
  TauCeti.Probability.blockSigma_le _ fun s _ ↦ measurable_pi_apply s
theorem historySigma_mono [MeasurableSpace J] {s t : ℕ} (hst : s ≤ t) :
    historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) s ≤ historySigma t :=
  TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio hst)
theorem decisionSigma_le [MeasurableSpace J] (t : ℕ) :
    decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t ≤
      (inferInstance : MeasurableSpace (SamplePath I_r I_c J K)) :=
  sup_le (sup_le (historySigma_le t) (measurable_arrivalRV t).comap_le)
    (measurable_randRV t).comap_le

/-- A horizon-independent online policy mapping step index and sample path to an action `K`. -/
abbrev Policy (I_r I_c J K : Type*) := ℕ → SamplePath I_r I_c J K → K

/-- Non-anticipatory policy requirement (Section 3.1): $\pi(t)$ is `decisionSigma t`-measurable. -/
def IsNonAnticipatory [MeasurableSpace J] [MeasurableSpace K] (π : Policy I_r I_c J K) : Prop :=
  ∀ t, Measurable[decisionSigma t] (π t)

theorem isNonAnticipatory_def [MeasurableSpace J] [MeasurableSpace K]
    (π : Policy I_r I_c J K) : IsNonAnticipatory π ↔ ∀ t, Measurable[decisionSigma t] (π t) :=
  Iff.rfl
theorem IsNonAnticipatory.measurable [MeasurableSpace J] [MeasurableSpace K]
    {π : Policy I_r I_c J K} (hπ : IsNonAnticipatory π) (t : ℕ) : Measurable (π t) :=
  (hπ t).mono (decisionSigma_le t) le_rfl
theorem constAction_isNonAnticipatory [MeasurableSpace J] [MeasurableSpace K] (k₀ : K) :
    IsNonAnticipatory (fun _ (_ : SamplePath I_r I_c J K) ↦ k₀) := fun _ ↦ measurable_const

end SampleRVs

namespace AllocationInstance

section PathMeasures

variable {I_r I_c J K : Type*} [Fintype J] [Fintype K] [MeasurableSpace J]
  (inst : AllocationInstance I_r I_c J K)

/-- Single-step product probability measure on `StepSample I_r I_c J K`. -/
noncomputable def stepMeasure : Measure (StepSample I_r I_c J K) :=
  inst.arrivalProb.toMeasure.prod
    ((Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2).prod
      (unitUniformMeasure.prod unitUniformMeasure))

/-- Canonical infinite-horizon product probability measure on `SamplePath I_r I_c J K`. -/
noncomputable def pathMeasure : Measure (SamplePath I_r I_c J K) :=
  Measure.infinitePi (fun _ : ℕ ↦ inst.stepMeasure)

theorem stepMeasure_def :
    inst.stepMeasure = inst.arrivalProb.toMeasure.prod
      ((Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2).prod
        (unitUniformMeasure.prod unitUniformMeasure)) := rfl
theorem pathMeasure_def :
    inst.pathMeasure = Measure.infinitePi (fun _ : ℕ ↦ inst.stepMeasure) := rfl

/-- Under regularity, `stepMeasure` is a probability measure. -/
instance instIsProbabilityMeasureStepMeasure [inst.IsRegular] :
    IsProbabilityMeasure inst.stepMeasure := by
  rw [stepMeasure_def]
  have hpi : IsProbabilityMeasure (Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2) :=
    inferInstance
  have hrand : IsProbabilityMeasure (unitUniformMeasure.prod unitUniformMeasure) := inferInstance
  infer_instance
/-- Under regularity, `pathMeasure` is a probability measure. -/
instance instIsProbabilityMeasurePathMeasure [inst.IsRegular] :
    IsProbabilityMeasure inst.pathMeasure := by
  rw [pathMeasure_def]; infer_instance

variable [inst.IsRegular]

/-- Coordinate step samples across discrete time are jointly independent under `pathMeasure`. -/
theorem iIndepFun_stepEval :
    iIndepFun (fun t (ω : SamplePath I_r I_c J K) ↦ ω t) inst.pathMeasure :=
  TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ inst.stepMeasure)
theorem map_stepEval (t : ℕ) :
    inst.pathMeasure.map (fun ω : SamplePath I_r I_c J K ↦ ω t) = inst.stepMeasure := by
  rw [pathMeasure_def, Measure.infinitePi_map_eval]
/-- Step samples at any two times `t` and `s` are identically distributed. -/
theorem identDistrib_stepEval (t s : ℕ) :
    IdentDistrib (fun ω : SamplePath I_r I_c J K ↦ ω t) (fun ω ↦ ω s)
      inst.pathMeasure inst.pathMeasure :=
  ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply s).aemeasurable, by
    rw [inst.map_stepEval t, inst.map_stepEval s]⟩
theorem map_arrivalRV (t : ℕ) :
    inst.pathMeasure.map (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) =
      inst.arrivalProb.toMeasure := by
  change inst.pathMeasure.map (Prod.fst ∘ fun ω : SamplePath I_r I_c J K ↦ ω t) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply t), inst.map_stepEval t,
    stepMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
theorem map_outcomeTableRV (t : ℕ) :
    inst.pathMeasure.map (outcomeTableRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) =
      Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2 := by
  change inst.pathMeasure.map ((Prod.fst ∘ Prod.snd) ∘ fun ω : SamplePath I_r I_c J K ↦ ω t) = _
  rw [← Measure.map_map (measurable_fst.comp measurable_snd) (measurable_pi_apply t),
    inst.map_stepEval t, stepMeasure_def, ← Measure.map_map measurable_fst measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
theorem map_outcomeRV (t : ℕ) (j : J) (k : K) :
    inst.pathMeasure.map (outcomeRV (I_r := I_r) (I_c := I_c) t j k) = inst.outcomeDist j k := by
  classical
  change inst.pathMeasure.map
    ((fun f : J × K → Outcome I_r I_c ↦ f (j, k)) ∘ outcomeTableRV t) = _
  rw [← Measure.map_map (measurable_pi_apply (j, k)) (measurable_outcomeTableRV t),
    inst.map_outcomeTableRV t, Measure.pi_map_eval]
  simp [measure_univ]
theorem map_randRV (t : ℕ) :
    inst.pathMeasure.map (randRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) =
      unitUniformMeasure.prod unitUniformMeasure := by
  change inst.pathMeasure.map ((Prod.snd ∘ Prod.snd) ∘ fun ω : SamplePath I_r I_c J K ↦ ω t) = _
  rw [← Measure.map_map (measurable_snd.comp measurable_snd) (measurable_pi_apply t),
    inst.map_stepEval t, stepMeasure_def, ← Measure.map_map measurable_snd measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
theorem map_weightCoinRV (t : ℕ) :
    inst.pathMeasure.map (weightCoinRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) =
      unitUniformMeasure := by
  change inst.pathMeasure.map (Prod.fst ∘ randRV t) = _
  rw [← Measure.map_map measurable_fst (measurable_randRV t), inst.map_randRV t,
    Measure.map_fst_prod, measure_univ, one_smul]
theorem map_acceptCoinRV (t : ℕ) :
    inst.pathMeasure.map (acceptCoinRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) =
      unitUniformMeasure := by
  change inst.pathMeasure.map (Prod.snd ∘ randRV t) = _
  rw [← Measure.map_map measurable_snd (measurable_randRV t), inst.map_randRV t,
    Measure.map_snd_prod, measure_univ, one_smul]
theorem iIndepFun_arrivalRV :
    iIndepFun (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K)) inst.pathMeasure :=
  (inst.iIndepFun_stepEval).comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
theorem indep_historySigma_stepEval (t : ℕ) :
    Indep (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t)
      (MeasurableSpace.comap (fun ω : SamplePath I_r I_c J K ↦ ω t) inferInstance)
      inst.pathMeasure := by
  have hdisj : Disjoint (Set.Iio t) ({t} : Set ℕ) :=
    Set.disjoint_singleton_right.mpr Set.self_notMem_Iio
  have hblocks := TauCeti.Probability.indep_blockSigma_of_disjoint
    inst.iIndepFun_stepEval (fun s ↦ measurable_pi_apply s) hdisj
  have hsing : TauCeti.Probability.blockSigma
      (fun s (ω : SamplePath I_r I_c J K) ↦ ω s) ({t} : Set ℕ) =
      MeasurableSpace.comap (fun ω : SamplePath I_r I_c J K ↦ ω t) inferInstance := by
    simp [TauCeti.Probability.blockSigma_def]
  rwa [← historySigma_def, hsing] at hblocks
/-- Arrival type $j(t)$ is independent of the historical σ-algebra `historySigma t`. -/
theorem indep_arrivalRV_historySigma (t : ℕ) :
    Indep (MeasurableSpace.comap
        (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) inferInstance)
      (historySigma t) inst.pathMeasure :=
  indep_of_indep_of_le_left (inst.indep_historySigma_stepEval t).symm
    (Measurable.comap_le (measurable_fst.comp (comap_measurable _)))

/-- Crucial non-anticipatory independence: at every step `t`, `outcomeTableRV t` is independent of
`decisionSigma t = σ(H(t-1) ∪ {j(t), U(t)})`. -/
theorem indep_outcomeTableRV_decisionSigma (t : ℕ) :
    Indep (MeasurableSpace.comap
        (outcomeTableRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t) inferInstance)
      (decisionSigma t) inst.pathMeasure := by
  let curOut : StepSample I_r I_c J K → (J × K → Outcome I_r I_c) := fun x ↦ x.2.1
  let curObs : StepSample I_r I_c J K → J × (ℝ × ℝ) := fun x ↦ (x.1, x.2.2)
  have hcurOut_meas : Measurable curOut := measurable_fst.comp measurable_snd
  have hcurObs_meas : Measurable curObs :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  let μ₁ := inst.arrivalProb.toMeasure
  let μ₂ := Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2
  let μ₃ := unitUniformMeasure.prod unitUniformMeasure
  have hstep_eq : inst.stepMeasure = μ₁.prod (μ₂.prod μ₃) := rfl
  have hstep_map : inst.stepMeasure.map (fun x ↦ (curOut x, curObs x)) = μ₂.prod (μ₁.prod μ₃) := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply (hcurOut_meas.prodMk hcurObs_meas) (hA.prod hB), hstep_eq,
      Measure.prod_apply ((hcurOut_meas.prodMk hcurObs_meas) (hA.prod hB)), Measure.prod_apply hB]
    have hpt : ∀ x₁ : J,
        (μ₂.prod μ₃) (Prod.mk x₁ ⁻¹' ((fun x ↦ (curOut x, curObs x)) ⁻¹' (A ×ˢ B))) =
          μ₂ A * μ₃ (Prod.mk x₁ ⁻¹' B) := fun x₁ ↦ by
      have heq : Prod.mk x₁ ⁻¹' ((fun x ↦ (curOut x, curObs x)) ⁻¹' (A ×ˢ B)) =
          A ×ˢ (Prod.mk x₁ ⁻¹' B) := by ext ⟨y₂, y₃⟩; simp [curOut, curObs]
      rw [heq, Measure.prod_prod]
    simp_rw [hpt]; rw [lintegral_const_mul _ (measurable_measure_prodMk_left hB)]
  have hstep_indep : IndepFun curOut curObs inst.stepMeasure := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hcurOut_meas.aemeasurable
      hcurObs_meas.aemeasurable).mpr ?_
    have hm1 : inst.stepMeasure.map curOut = μ₂ := by
      change (μ₁.prod (μ₂.prod μ₃)).map (Prod.fst ∘ Prod.snd) = μ₂
      rw [← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
        one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    have hm2 : inst.stepMeasure.map curObs = μ₁.prod μ₃ := by
      refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
      rw [Measure.map_apply hcurObs_meas (hA.prod hB), hstep_eq]
      have hpre : curObs ⁻¹' (A ×ˢ B) = A ×ˢ (Set.univ ×ˢ B) := by ext x; simp [curObs]
      rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
    rw [hstep_map, hm1, hm2]
  have hpath_indep : IndepFun (curOut ∘ fun ω : SamplePath I_r I_c J K ↦ ω t)
      (curObs ∘ fun ω : SamplePath I_r I_c J K ↦ ω t) inst.pathMeasure := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (hcurOut_meas.comp (measurable_pi_apply t)).aemeasurable
      (hcurObs_meas.comp (measurable_pi_apply t)).aemeasurable).mpr ?_
    change inst.pathMeasure.map ((fun x ↦ (curOut x, curObs x)) ∘ fun ω ↦ ω t) = _
    rw [← Measure.map_map (hcurOut_meas.prodMk hcurObs_meas) (measurable_pi_apply t),
      ← Measure.map_map hcurOut_meas (measurable_pi_apply t),
      ← Measure.map_map hcurObs_meas (measurable_pi_apply t), inst.map_stepEval t]
    exact hstep_indep.map_prod_eq_prod_map_map hcurOut_meas.aemeasurable hcurObs_meas.aemeasurable
  let mObs := MeasurableSpace.comap (curObs ∘ fun ω : SamplePath I_r I_c J K ↦ ω t) inferInstance
  have hmObs_eq : mObs =
      MeasurableSpace.comap (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t)
        inferInstance ⊔
        MeasurableSpace.comap (randRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t)
          inferInstance :=
    MeasurableSpace.comap_prodMk (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t)
      (randRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t)
  have hsup := ProbabilityTheory.Indep.sup_left hpath_indep.symm
    (indep_of_indep_of_le_right (inst.indep_historySigma_stepEval t)
      (sup_le (Measurable.comap_le (hcurObs_meas.comp (comap_measurable _)))
        (Measurable.comap_le (hcurOut_meas.comp (comap_measurable _)))))
    ((hcurObs_meas.comp (measurable_pi_apply t)).comap_le)
    (historySigma_le t) ((measurable_outcomeTableRV t).comap_le)
  have hdec : decisionSigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) t =
      mObs ⊔ historySigma t := by
    rw [decisionSigma_def, hmObs_eq]; ac_rfl
  rw [hdec]; exact hsup.symm

end PathMeasures

end AllocationInstance

/-! ### Realized Process Under a Policy -/

section RealizedProcess

variable {I_r I_c J K : Type*}

/-- Realized outcome `(W(t), A(t), D(t))` at step `t` under policy `π`. -/
def policyOutcome (π : Policy I_r I_c J K) (t : ℕ) (ω : SamplePath I_r I_c J K) :
    Outcome I_r I_c := outcomeRV t (arrivalRV t ω) (π t ω) ω
/-- Realized type-`i` reward $W_i^\pi(t)$ at step `t`. -/
def policyReward (π : Policy I_r I_c J K) (t : ℕ) (i : I_r) (ω : SamplePath I_r I_c J K) : ℝ :=
  (policyOutcome π t ω).1 i
/-- Realized type-`i` resource consumption $A_i^\pi(t)$ at step `t`. -/
def policyUsage (π : Policy I_r I_c J K) (t : ℕ) (i : I_c) (ω : SamplePath I_r I_c J K) : ℝ :=
  (policyOutcome π t ω).2.1 i
/-- Realized type-`i` usage duration $D_i^\pi(t)$ at step `t`. -/
def policyDuration (π : Policy I_r I_c J K) (t : ℕ) (i : I_c) (ω : SamplePath I_r I_c J K) : ℕ :=
  (policyOutcome π t ω).2.2 i
/-- Total units of resource `i` occupied at step `t` under policy `π`:
$\sum_{\tau = 0}^{t} \mathbf{1}(D_i^\pi(\tau) \ge t - \tau + 1) A_i^\pi(\tau)$. -/
def occupiedResources (π : Policy I_r I_c J K) (t : ℕ) (i : I_c)
    (ω : SamplePath I_r I_c J K) : ℝ :=
  ∑ τ ∈ Finset.range (t + 1),
    if t - τ + 1 ≤ policyDuration π τ i ω then policyUsage π τ i ω else 0

theorem policyOutcome_def (π : Policy I_r I_c J K) (t : ℕ) (ω : SamplePath I_r I_c J K) :
    policyOutcome π t ω = outcomeRV t (arrivalRV t ω) (π t ω) ω := rfl
theorem policyReward_def (π : Policy I_r I_c J K) (t : ℕ) (i : I_r)
    (ω : SamplePath I_r I_c J K) : policyReward π t i ω = (policyOutcome π t ω).1 i := rfl
theorem policyUsage_def (π : Policy I_r I_c J K) (t : ℕ) (i : I_c)
    (ω : SamplePath I_r I_c J K) : policyUsage π t i ω = (policyOutcome π t ω).2.1 i := rfl
theorem policyDuration_def (π : Policy I_r I_c J K) (t : ℕ) (i : I_c)
    (ω : SamplePath I_r I_c J K) : policyDuration π t i ω = (policyOutcome π t ω).2.2 i := rfl
theorem occupiedResources_def (π : Policy I_r I_c J K) (t : ℕ) (i : I_c)
    (ω : SamplePath I_r I_c J K) :
    occupiedResources π t i ω = ∑ τ ∈ Finset.range (t + 1),
      if t - τ + 1 ≤ policyDuration π τ i ω then policyUsage π τ i ω else 0 := rfl

section PolicyMeasurability

variable [Finite J] [Finite K] [MeasurableSpace J] [DiscreteMeasurableSpace J]
  [MeasurableSpace K] [DiscreteMeasurableSpace K]

theorem measurable_policyOutcome {π : Policy I_r I_c J K} {t : ℕ} (hπ : Measurable (π t)) :
    Measurable (policyOutcome π t) := by
  intro s hs
  have heq : policyOutcome π t ⁻¹' s =
      ⋃ j : J, ⋃ k : K, (arrivalRV t ⁻¹' {j}) ∩ (π t ⁻¹' {k}) ∩ (outcomeRV t j k ⁻¹' s) := by
    ext ω; simp [policyOutcome_def]
  rw [heq]
  refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦ ?_
  exact (((measurable_arrivalRV t) (MeasurableSet.of_discrete)).inter
    (hπ (MeasurableSet.of_discrete))).inter ((measurable_outcomeRV t j k) hs)
theorem measurable_policyReward {π : Policy I_r I_c J K} {t : ℕ} (hπ : Measurable (π t))
    (i : I_r) : Measurable (policyReward π t i) :=
  (measurable_outcome_reward i).comp (measurable_policyOutcome hπ)
theorem measurable_policyUsage {π : Policy I_r I_c J K} {t : ℕ} (hπ : Measurable (π t))
    (i : I_c) : Measurable (policyUsage π t i) :=
  (measurable_outcome_usage i).comp (measurable_policyOutcome hπ)
theorem measurable_policyDuration {π : Policy I_r I_c J K} {t : ℕ} (hπ : Measurable (π t))
    (i : I_c) : Measurable (policyDuration π t i) :=
  (measurable_outcome_duration i).comp (measurable_policyOutcome hπ)
theorem measurable_occupiedResources {π : Policy I_r I_c J K} {t : ℕ}
    (hπ : ∀ τ ≤ t, Measurable (π τ)) (i : I_c) : Measurable (occupiedResources π t i) := by
  have heq : occupiedResources π t i = fun ω ↦ ∑ τ ∈ Finset.range (t + 1),
      if t - τ + 1 ≤ policyDuration π τ i ω then policyUsage π τ i ω else 0 := rfl
  rw [heq]
  refine Finset.measurable_sum _ fun τ hτ ↦ ?_
  have hτle : τ ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
  have hcond : MeasurableSet
      (policyDuration π τ i ⁻¹' Set.Ici (t - τ + 1)) :=
    (measurable_policyDuration (hπ τ hτle) i) MeasurableSet.of_discrete
  exact Measurable.ite hcond (measurable_policyUsage (hπ τ hτle) i) measurable_const

end PolicyMeasurability

end RealizedProcess

namespace AllocationInstance

section PolicyBounds

variable {I_r I_c J K : Type*} [Fintype J] [Fintype K] [MeasurableSpace J]
  (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]

private theorem ae_forall_outcomeRV {p : Outcome I_r I_c → Prop}
    (hp : ∀ j k, ∀ᵐ ω ∂(inst.outcomeDist j k), p ω) (t : ℕ) :
    ∀ᵐ ω ∂inst.pathMeasure, ∀ j k, p (outcomeRV t j k ω) := by
  rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
  have hae := hp j k; rw [← inst.map_outcomeRV t j k] at hae
  exact ae_of_ae_map (measurable_outcomeRV t j k).aemeasurable hae

theorem ae_policyReward_mem_Icc (π : Policy I_r I_c J K) (t : ℕ) (i : I_r) :
    ∀ᵐ ω ∂inst.pathMeasure, policyReward π t i ω ∈ Set.Icc 0 inst.wMax :=
  (inst.ae_forall_outcomeRV (fun j k ↦ hreg.reward_mem_Icc j k i) t).mono fun ω hω ↦
    hω (arrivalRV t ω) (π t ω)
theorem ae_policyUsage_mem_Icc (π : Policy I_r I_c J K) (t : ℕ) (i : I_c) :
    ∀ᵐ ω ∂inst.pathMeasure, policyUsage π t i ω ∈ Set.Icc 0 inst.aMax :=
  (inst.ae_forall_outcomeRV (fun j k ↦ hreg.usage_mem_Icc j k i) t).mono fun ω hω ↦
    hω (arrivalRV t ω) (π t ω)
theorem ae_policyDuration_le (π : Policy I_r I_c J K) (t : ℕ) (i : I_c) :
    ∀ᵐ ω ∂inst.pathMeasure, policyDuration π t i ω ≤ inst.dMax :=
  (inst.ae_forall_outcomeRV (fun j k ↦ hreg.duration_le j k i) t).mono fun ω hω ↦
    hω (arrivalRV t ω) (π t ω)

theorem ae_occupiedResources_nullAction_eq_zero (t : ℕ) (i : I_c) :
    ∀ᵐ ω ∂inst.pathMeasure, occupiedResources (fun _ _ ↦ inst.nullAction) t i ω = 0 := by
  have hτ : ∀ τ ∈ Finset.range (t + 1),
      ∀ᵐ ω ∂inst.pathMeasure, (outcomeRV τ (arrivalRV τ ω) inst.nullAction ω).2.1 i = 0 := by
    intro τ _
    have hzero : ∀ᵐ ω ∂inst.pathMeasure,
        ∀ j : J, (outcomeRV τ j inst.nullAction ω).2.1 i = 0 := by
      rw [ae_all_iff]; intro j
      have hae := (hreg.nullAction_zero j).mono fun _ h ↦ h.2.1 i
      rw [← inst.map_outcomeRV τ j inst.nullAction] at hae
      exact ae_of_ae_map (measurable_outcomeRV τ j inst.nullAction).aemeasurable hae
    exact hzero.mono fun ω h ↦ h (arrivalRV τ ω)
  filter_upwards [(ae_ball_iff (Finset.range (t + 1)).countable_toSet).mpr hτ] with ω hω
  rw [occupiedResources_def]
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  have hz : policyUsage (fun _ _ ↦ inst.nullAction) τ i ω = 0 := hω τ hτ
  split_ifs <;> simp [hz]

theorem integrable_policyReward [DiscreteMeasurableSpace J] [MeasurableSpace K]
    [DiscreteMeasurableSpace K] {π : Policy I_r I_c J K} (hπ : IsNonAnticipatory π) (t : ℕ)
    (i : I_r) : Integrable (policyReward π t i) inst.pathMeasure :=
  Integrable.of_mem_Icc 0 inst.wMax
    (measurable_policyReward (hπ.measurable t) i).aemeasurable (inst.ae_policyReward_mem_Icc π t i)
theorem integrable_policyUsage [DiscreteMeasurableSpace J] [MeasurableSpace K]
    [DiscreteMeasurableSpace K] {π : Policy I_r I_c J K} (hπ : IsNonAnticipatory π) (t : ℕ)
    (i : I_c) : Integrable (policyUsage π t i) inst.pathMeasure :=
  Integrable.of_mem_Icc 0 inst.aMax
    (measurable_policyUsage (hπ.measurable t) i).aemeasurable (inst.ae_policyUsage_mem_Icc π t i)

end PolicyBounds

/-! ### Optimization Formulations `(IP-C)`, `(LP-E)`, `(LP-S)`, `(LP-RS)` and Capacity Regimes -/

section IPC

variable {I_r I_c J K : Type*} [Fintype J] [Fintype K] [MeasurableSpace J]

/-- Expected minimum time-averaged reward of policy `π` over horizon `T`. -/
noncomputable def policyObjective [Fintype I_r] [Nonempty I_r]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) (π : Policy I_r I_c J K) : ℝ :=
  ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i : I_r ↦
    (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)) ∂inst.pathMeasure
/-- Feasibility of policy `π` for `(IP-C)` over horizon `T`. -/
def IsIPCFeasible [MeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) (π : Policy I_r I_c J K) : Prop :=
  IsNonAnticipatory π ∧ ∀ i : I_c, ∀ t ∈ Finset.range T,
    ∀ᵐ ω ∂inst.pathMeasure, occupiedResources π t i ω ≤ inst.capacity i
/-- Optimal value $\lambda_*^C = \mathrm{opt}(\text{IP-C})$ over horizon `T`. -/
noncomputable def ipCVal [Fintype I_r] [Nonempty I_r] [MeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) : ℝ :=
  sSup (inst.policyObjective T '' {π | inst.IsIPCFeasible T π})

theorem policyObjective_def [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K)
    (T : ℕ) (π : Policy I_r I_c J K) :
    inst.policyObjective T π = ∫ ω, (Finset.univ.inf' Finset.univ_nonempty fun i : I_r ↦
      (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)) ∂inst.pathMeasure := rfl
theorem isIPCFeasible_def [MeasurableSpace K] (inst : AllocationInstance I_r I_c J K)
    (T : ℕ) (π : Policy I_r I_c J K) :
    inst.IsIPCFeasible T π ↔ IsNonAnticipatory π ∧ ∀ i : I_c, ∀ t ∈ Finset.range T,
      ∀ᵐ ω ∂inst.pathMeasure, occupiedResources π t i ω ≤ inst.capacity i := Iff.rfl
theorem ipCVal_def [Fintype I_r] [Nonempty I_r] [MeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) :
    inst.ipCVal T = sSup (inst.policyObjective T '' {π | inst.IsIPCFeasible T π}) := rfl
theorem nullPolicy_isIPCFeasible [MeasurableSpace K] (inst : AllocationInstance I_r I_c J K)
    [hreg : inst.IsRegular] (T : ℕ) : inst.IsIPCFeasible T (fun _ _ ↦ inst.nullAction) := by
  refine ⟨constAction_isNonAnticipatory inst.nullAction, fun i t _ ↦ ?_⟩
  filter_upwards [inst.ae_occupiedResources_nullAction_eq_zero t i] with ω hω
  rw [hω]; exact (hreg.capacity_pos i).le
theorem ae_policyAvgReward_mem_Icc (inst : AllocationInstance I_r I_c J K)
    [hreg : inst.IsRegular] (T : ℕ) (π : Policy I_r I_c J K) (i : I_r) :
    ∀ᵐ ω ∂inst.pathMeasure,
      (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ) ∈ Set.Icc 0 inst.wMax := by
  have hall := (ae_ball_iff (Finset.range T).countable_toSet).mpr fun t _ ↦
    inst.ae_policyReward_mem_Icc π t i
  filter_upwards [hall] with ω hω
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [hreg.wMax_nonneg]
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    exact ⟨div_nonneg (Finset.sum_nonneg fun t ht ↦ (hω t ht).1) hTpos.le,
      (div_le_iff₀' hTpos).mpr ((Finset.sum_le_sum fun t ht ↦ (hω t ht).2).trans (by simp))⟩

section
variable [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]

theorem policyObjective_nonneg (T : ℕ) (π : Policy I_r I_c J K) :
    0 ≤ inst.policyObjective T π :=
  integral_nonneg_of_ae ((ae_all_iff.mpr fun i ↦ inst.ae_policyAvgReward_mem_Icc T π i).mono
    fun _ hω ↦ (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hω i).1)
private lemma measurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs fun i ↦ f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun ω ↦ (insert a t).inf' (Finset.insert_nonempty a t) fun i ↦ f i ω) =
          fun ω ↦ min (f a ω) (t.inf' ht fun i ↦ f i ω) := by
        ext ω; exact Finset.inf'_insert ht _
      rw [heq]; exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst hte; simpa using hf a (Finset.mem_singleton_self a)
theorem policyObjective_le_wMax (T : ℕ) (π : Policy I_r I_c J K)
    [DiscreteMeasurableSpace J] [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (hπ : IsNonAnticipatory π) : inst.policyObjective T π ≤ inst.wMax := by
  have hmeas : Measurable fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i : I_r ↦
      (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ) :=
    measurable_finset_inf' Finset.univ Finset.univ_nonempty _ fun i _ ↦
      (Finset.measurable_sum _ fun t _ ↦ measurable_policyReward (hπ.measurable t) i).div_const _
  have hall : ∀ᵐ ω ∂inst.pathMeasure,
      (Finset.univ.inf' Finset.univ_nonempty fun i : I_r ↦
        (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)) ∈ Set.Icc 0 inst.wMax := by
    filter_upwards [ae_all_iff.mpr fun i ↦ inst.ae_policyAvgReward_mem_Icc T π i] with ω hω
    exact ⟨(Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ (hω i).1,
      (Finset.inf'_le (fun i : I_r ↦ (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ))
        (Finset.mem_univ (Classical.arbitrary I_r))).trans (hω _).2⟩
  simpa [policyObjective_def] using integral_mono_ae
    (Integrable.of_mem_Icc 0 inst.wMax hmeas.aemeasurable hall)
    (integrable_const inst.wMax) (hall.mono fun _ h ↦ h.2)
theorem policyObjective_le_ipCVal [DiscreteMeasurableSpace J] [MeasurableSpace K]
    [DiscreteMeasurableSpace K] {T : ℕ} {π : Policy I_r I_c J K} (hπ : inst.IsIPCFeasible T π) :
    inst.policyObjective T π ≤ inst.ipCVal T :=
  le_csSup ⟨inst.wMax, by rintro _ ⟨σ, hσ, rfl⟩; exact inst.policyObjective_le_wMax T σ hσ.1⟩
    ⟨π, hπ, rfl⟩
theorem ipCVal_le_of_forall [MeasurableSpace K] {T : ℕ} {M : ℝ}
    (hM : ∀ π, inst.IsIPCFeasible T π → inst.policyObjective T π ≤ M) : inst.ipCVal T ≤ M := by
  refine csSup_le ⟨inst.policyObjective T (fun _ _ ↦ inst.nullAction),
    ⟨fun _ _ ↦ inst.nullAction, inst.nullPolicy_isIPCFeasible T, rfl⟩⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩; exact hM π hπ
theorem ipCVal_nonneg [DiscreteMeasurableSpace J] [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (T : ℕ) : 0 ≤ inst.ipCVal T :=
  (inst.policyObjective_nonneg T (fun _ _ ↦ inst.nullAction)).trans
    (inst.policyObjective_le_ipCVal (inst.nullPolicy_isIPCFeasible T))
theorem ipCVal_le_wMax [DiscreteMeasurableSpace J] [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (T : ℕ) : inst.ipCVal T ≤ inst.wMax :=
  inst.ipCVal_le_of_forall fun π hπ ↦ inst.policyObjective_le_wMax T π hπ.1
end
end IPC

section LPs

variable {I_r I_c J K : Type*} [Fintype J] [Fintype K]

/-- Feasibility of `x : ℕ → J → K → ℝ` for the expected linear program `(LP-E)` over horizon `T`.
-/
def IsLPEFeasible (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (x : ℕ → J → K → ℝ) : Prop :=
  (∀ t ∈ Finset.range T, ∀ j k, 0 ≤ x t j k) ∧
  (∀ t ∈ Finset.range T, ∀ j, ∑ k : K, x t j k ≤ 1) ∧
  (∀ i : I_c, ∀ t ∈ Finset.range T,
    ∑ τ ∈ Finset.range (t + 1), ∑ j : J, ∑ k : K,
      (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) * x τ j k ≤
        inst.capacity i)

/-- Time-averaged expected type-`i` reward in `(LP-E)`. -/
noncomputable def lpEReward (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (x : ℕ → J → K → ℝ) (i : I_r) : ℝ :=
  (∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
    (inst.arrivalProb j).toReal * inst.expectedReward i j k * x t j k) / (T : ℝ)

/-- Objective value $\min_{i \in I_r} \text{lpEReward}$ in `(LP-E)`. -/
noncomputable def lpEObj [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K)
    (T : ℕ) (x : ℕ → J → K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (inst.lpEReward T x)

/-- Optimal value $\lambda_*^E = \mathrm{opt}(\text{LP-E})$ over horizon `T`. -/
noncomputable def lpEVal [Fintype I_r] [Nonempty I_r]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) : ℝ :=
  sSup (inst.lpEObj T '' {x | inst.IsLPEFeasible T x})

/-- Feasibility of `y : J → K → ℝ` for the sample-average surrogate LP `(LP-RS)` with arrival
weights `q : J → ℝ`. -/
def IsLPRSFeasible (inst : AllocationInstance I_r I_c J K) (q : J → ℝ) (y : J → K → ℝ) : Prop :=
  (∀ j k, 0 ≤ y j k) ∧ (∀ j, ∑ k : K, y j k ≤ 1) ∧
  (∀ i : I_c, ∑ j : J, ∑ k : K, q j * inst.expectedVolume i j k * y j k ≤ inst.capacity i)

/-- Expected type-`i` reward in `(LP-RS)` under weights `q`. -/
noncomputable def lpRSReward (inst : AllocationInstance I_r I_c J K) (q : J → ℝ)
    (y : J → K → ℝ) (i : I_r) : ℝ :=
  ∑ j : J, ∑ k : K, q j * inst.expectedReward i j k * y j k

/-- Objective value of `(LP-RS)` under weights `q`. -/
noncomputable def lpRSObj [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K)
    (q : J → ℝ) (y : J → K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (inst.lpRSReward q y)

/-- Optimal value $\hat{\lambda}_*(q) = \mathrm{opt}(\text{LP-RS})$ under weights `q`. -/
noncomputable def lpRSVal [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K)
    (q : J → ℝ) : ℝ :=
  sSup (inst.lpRSObj q '' {y | inst.IsLPRSFeasible q y})

/-- Feasibility of `y : J → K → ℝ` for the steady-state linear program `(LP-S)`. -/
def IsLPSFeasible (inst : AllocationInstance I_r I_c J K) (y : J → K → ℝ) : Prop :=
  inst.IsLPRSFeasible (fun j ↦ (inst.arrivalProb j).toReal) y
/-- Expected type-`i` reward in `(LP-S)`. -/
noncomputable def lpSReward (inst : AllocationInstance I_r I_c J K) (y : J → K → ℝ) (i : I_r) : ℝ :=
  inst.lpRSReward (fun j ↦ (inst.arrivalProb j).toReal) y i
/-- Objective value of `(LP-S)`. -/
noncomputable def lpSObj [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K)
    (y : J → K → ℝ) : ℝ :=
  inst.lpRSObj (fun j ↦ (inst.arrivalProb j).toReal) y
/-- Optimal value $\lambda_* = \mathrm{opt}(\text{LP-S})$. -/
noncomputable def lpSVal [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K) : ℝ :=
  inst.lpRSVal (fun j ↦ (inst.arrivalProb j).toReal)

theorem isLPEFeasible_def (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (x : ℕ → J → K → ℝ) : inst.IsLPEFeasible T x ↔
      (∀ t ∈ Finset.range T, ∀ j k, 0 ≤ x t j k) ∧
      (∀ t ∈ Finset.range T, ∀ j, ∑ k : K, x t j k ≤ 1) ∧
      (∀ i : I_c, ∀ t ∈ Finset.range T, ∑ τ ∈ Finset.range (t + 1), ∑ j : J, ∑ k : K,
        (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) * x τ j k ≤
          inst.capacity i) := Iff.rfl
theorem lpEReward_def (inst : AllocationInstance I_r I_c J K) (T : ℕ) (x : ℕ → J → K → ℝ)
    (i : I_r) : inst.lpEReward T x i = (∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
      (inst.arrivalProb j).toReal * inst.expectedReward i j k * x t j k) / (T : ℝ) := rfl
theorem lpEObj_def [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (x : ℕ → J → K → ℝ) :
    inst.lpEObj T x = Finset.univ.inf' Finset.univ_nonempty (inst.lpEReward T x) := rfl
theorem lpEVal_def [Fintype I_r] [Nonempty I_r]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) :
    inst.lpEVal T = sSup (inst.lpEObj T '' {x | inst.IsLPEFeasible T x}) := rfl
theorem isLPRSFeasible_def (inst : AllocationInstance I_r I_c J K) (q : J → ℝ) (y : J → K → ℝ) :
    inst.IsLPRSFeasible q y ↔ (∀ j k, 0 ≤ y j k) ∧ (∀ j, ∑ k : K, y j k ≤ 1) ∧
      (∀ i : I_c, ∑ j : J, ∑ k : K, q j * inst.expectedVolume i j k * y j k ≤ inst.capacity i) :=
  Iff.rfl
theorem lpRSReward_def (inst : AllocationInstance I_r I_c J K) (q : J → ℝ) (y : J → K → ℝ)
    (i : I_r) :
    inst.lpRSReward q y i = ∑ j : J, ∑ k : K, q j * inst.expectedReward i j k * y j k := rfl
theorem lpRSObj_def [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K)
    (q : J → ℝ) (y : J → K → ℝ) :
    inst.lpRSObj q y = Finset.univ.inf' Finset.univ_nonempty (inst.lpRSReward q y) := rfl
theorem lpRSVal_def [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K)
    (q : J → ℝ) :
    inst.lpRSVal q = sSup (inst.lpRSObj q '' {y | inst.IsLPRSFeasible q y}) := rfl
theorem isLPSFeasible_iff_isLPRSFeasible (inst : AllocationInstance I_r I_c J K)
    (y : J → K → ℝ) :
    inst.IsLPSFeasible y ↔ inst.IsLPRSFeasible (fun j ↦ (inst.arrivalProb j).toReal) y := Iff.rfl
theorem lpSReward_eq_lpRSReward (inst : AllocationInstance I_r I_c J K) (y : J → K → ℝ)
    (i : I_r) :
    inst.lpSReward y i = inst.lpRSReward (fun j ↦ (inst.arrivalProb j).toReal) y i := rfl
theorem lpSObj_eq_lpRSObj [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K)
    (y : J → K → ℝ) :
    inst.lpSObj y = inst.lpRSObj (fun j ↦ (inst.arrivalProb j).toReal) y := rfl
theorem lpSVal_eq_lpRSVal [Fintype I_r] [Nonempty I_r] (inst : AllocationInstance I_r I_c J K) :
    inst.lpSVal = inst.lpRSVal (fun j ↦ (inst.arrivalProb j).toReal) := rfl

section LPProperties

variable (inst : AllocationInstance I_r I_c J K)

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x ↦ (insert a t).inf' (Finset.insert_nonempty a t) fun i ↦ f i x) =
          fun x ↦ min (f a x) (t.inf' ht fun i ↦ f i x) := by
        ext x; exact Finset.inf'_insert ht _
      rw [heq]; exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst hte; simpa using hf a (Finset.mem_singleton_self a)

private lemma isClosed_forall_le {X ι : Type*} [TopologicalSpace X] {f g : ι → X → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IsClosed {x | ∀ i, f i x ≤ g i x} := by
  have h : {x | ∀ i, f i x ≤ g i x} = ⋂ i, {x | f i x ≤ g i x} := by ext; simp
  rw [h]; exact isClosed_iInter fun i ↦ isClosed_le (hf i) (hg i)

private lemma isClosed_ball_le {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f g : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) (hg : ∀ i ∈ s, Continuous (g i)) :
    IsClosed {x | ∀ i ∈ s, f i x ≤ g i x} := by
  have h : {x | ∀ i ∈ s, f i x ≤ g i x} = ⋂ i ∈ (s : Set ι), {x | f i x ≤ g i x} := by
    ext; simp
  rw [h]; exact isClosed_biInter fun i hi ↦ isClosed_le (hf i hi) (hg i hi)

/-- The `(LP-RS)` feasible region is compact in `J → K → ℝ`. -/
theorem isCompact_lpRSFeasible (q : J → ℝ) :
    IsCompact {y : J → K → ℝ | inst.IsLPRSFeasible q y} := by
  have hcoord (j : J) (k : K) : Continuous (fun y : J → K → ℝ ↦ y j k) := by fun_prop
  have hsub : {y : J → K → ℝ | inst.IsLPRSFeasible q y} ⊆
      Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := fun y hy j _ k _ ↦
    ⟨hy.1 j k, (Finset.single_le_sum (fun k' _ ↦ hy.1 j k') (Finset.mem_univ k)).trans (hy.2.1 j)⟩
  have h1 : IsClosed {y : J → K → ℝ | ∀ j k, 0 ≤ y j k} := by
    have heq : {y : J → K → ℝ | ∀ j k, 0 ≤ y j k} = ⋂ j, {y | ∀ k, 0 ≤ y j k} := by ext; simp
    rw [heq]; exact isClosed_iInter fun j ↦ isClosed_forall_le (fun _ ↦ continuous_const) (hcoord j)
  have h2 : IsClosed {y : J → K → ℝ | ∀ j, ∑ k : K, y j k ≤ 1} :=
    isClosed_forall_le (fun j ↦ continuous_finsetSum Finset.univ fun k _ ↦ hcoord j k)
      (fun _ ↦ continuous_const)
  have h3 : IsClosed {y : J → K → ℝ | ∀ i : I_c,
      ∑ j : J, ∑ k : K, q j * inst.expectedVolume i j k * y j k ≤ inst.capacity i} :=
    isClosed_forall_le (fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (hcoord j k))
      (fun _ ↦ continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (h1.inter (h2.inter h3)) hsub

theorem continuous_lpRSObj [Fintype I_r] [Nonempty I_r] (q : J → ℝ) :
    Continuous (inst.lpRSObj q) := by
  have hcoord (j : J) (k : K) : Continuous (fun y : J → K → ℝ ↦ y j k) := by fun_prop
  refine continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun i _ ↦ ?_
  exact continuous_finsetSum Finset.univ fun j _ ↦ continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul (hcoord j k)

theorem lpRSObj_le_lpRSVal [Fintype I_r] [Nonempty I_r] {q : J → ℝ} {y : J → K → ℝ}
    (hy : inst.IsLPRSFeasible q y) : inst.lpRSObj q y ≤ inst.lpRSVal q :=
  le_csSup ((inst.isCompact_lpRSFeasible q).image (inst.continuous_lpRSObj q)).bddAbove
    ⟨y, hy, rfl⟩

theorem lpSObj_le_lpSVal [Fintype I_r] [Nonempty I_r] {y : J → K → ℝ}
    (hy : inst.IsLPSFeasible y) : inst.lpSObj y ≤ inst.lpSVal :=
  inst.lpRSObj_le_lpRSVal hy

variable [hreg : inst.IsRegular]

theorem zero_isLPEFeasible (T : ℕ) : inst.IsLPEFeasible T (fun _ _ _ ↦ 0) :=
  ⟨fun _ _ _ _ ↦ le_rfl, fun _ _ _ ↦ by simp, fun i _ _ ↦ by simpa using (hreg.capacity_pos i).le⟩

theorem lpEObj_nonneg_of_isLPEFeasible [Fintype I_r] [Nonempty I_r]
    {T : ℕ} {x : ℕ → J → K → ℝ} (hx : inst.IsLPEFeasible T x) : 0 ≤ inst.lpEObj T x := by
  rw [lpEObj_def, Finset.le_inf'_iff Finset.univ_nonempty]
  intro i _; rw [lpEReward_def]
  exact div_nonneg (Finset.sum_nonneg fun t ht ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
      (inst.expectedReward_nonneg i j k)) (hx.1 t ht j k)) (Nat.cast_nonneg T)

theorem lpEObj_le_wMax_of_isLPEFeasible [Fintype I_r] [Nonempty I_r]
    {T : ℕ} {x : ℕ → J → K → ℝ} (hx : inst.IsLPEFeasible T x) : inst.lpEObj T x ≤ inst.wMax := by
  let i₀ : I_r := Classical.arbitrary I_r
  refine (Finset.inf'_le (inst.lpEReward T x) (Finset.mem_univ i₀)).trans ?_
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simpa [lpEReward_def] using hreg.wMax_nonneg
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsum_p : (∑ j : J, (inst.arrivalProb j).toReal * inst.wMax) = inst.wMax := by
      rw [← Finset.sum_mul, inst.arrivalProb.sum_toReal_eq_one, one_mul]
    rw [lpEReward_def, div_le_iff₀ hTpos]
    calc
      ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
          (inst.arrivalProb j).toReal * inst.expectedReward i₀ j k * x t j k
        ≤ ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
            (inst.arrivalProb j).toReal * inst.wMax * x t j k :=
          Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (inst.expectedReward_le_wMax i₀ j k) ENNReal.toReal_nonneg)
              (hx.1 t ht j k)
      _ = ∑ t ∈ Finset.range T, ∑ j : J,
            ((inst.arrivalProb j).toReal * inst.wMax) * ∑ k : K, x t j k := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ Finset.range T, ∑ j : J, ((inst.arrivalProb j).toReal * inst.wMax) * 1 :=
          Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hx.2.1 t ht j)
              (mul_nonneg ENNReal.toReal_nonneg hreg.wMax_nonneg)
      _ = inst.wMax * (T : ℝ) := by
          simp_rw [mul_one, hsum_p, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem lpEObj_le_lpEVal [Fintype I_r] [Nonempty I_r] {T : ℕ}
    {x : ℕ → J → K → ℝ} (hx : inst.IsLPEFeasible T x) : inst.lpEObj T x ≤ inst.lpEVal T :=
  le_csSup ⟨inst.wMax, by rintro _ ⟨z, hz, rfl⟩; exact inst.lpEObj_le_wMax_of_isLPEFeasible hz⟩
    ⟨x, hx, rfl⟩

theorem lpEVal_le_of_forall [Fintype I_r] [Nonempty I_r] {T : ℕ} {M : ℝ}
    (hM : ∀ x, inst.IsLPEFeasible T x → inst.lpEObj T x ≤ M) : inst.lpEVal T ≤ M := by
  refine csSup_le ⟨inst.lpEObj T (fun _ _ _ ↦ 0), ⟨_, inst.zero_isLPEFeasible T, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; exact hM x hx

theorem lpEVal_nonneg [Fintype I_r] [Nonempty I_r] (T : ℕ) : 0 ≤ inst.lpEVal T :=
  (inst.lpEObj_nonneg_of_isLPEFeasible (inst.zero_isLPEFeasible T)).trans
    (inst.lpEObj_le_lpEVal (inst.zero_isLPEFeasible T))

theorem lpEVal_le_wMax [Fintype I_r] [Nonempty I_r] (T : ℕ) :
    inst.lpEVal T ≤ inst.wMax :=
  inst.lpEVal_le_of_forall fun _ hx ↦ inst.lpEObj_le_wMax_of_isLPEFeasible hx

/-- Existence of an optimal `(LP-E)` solution attaining `lpEVal`. -/
theorem exists_lpE_optimal [Fintype I_r] [Nonempty I_r] (T : ℕ) :
    ∃ x, inst.IsLPEFeasible T x ∧ inst.lpEObj T x = inst.lpEVal T := by
  let ext : (Fin T → J → K → ℝ) → (ℕ → J → K → ℝ) :=
    fun u t j k ↦ if h : t < T then u ⟨t, h⟩ j k else 0
  let S : Set (Fin T → J → K → ℝ) := {u | inst.IsLPEFeasible T (ext u)}
  have hcoord (t : Fin T) (j : J) (k : K) :
      Continuous (fun u : Fin T → J → K → ℝ ↦ u t j k) := by fun_prop
  have hext (t : ℕ) (j : J) (k : K) :
      Continuous (fun u : Fin T → J → K → ℝ ↦ ext u t j k) := by
    by_cases ht : t < T
    · simp_rw [ext, ht, dite_true]; exact hcoord ⟨t, ht⟩ j k
    · simp_rw [ext, ht, dite_false]; exact continuous_const
  have hS_sub : S ⊆ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦
      Set.Icc (0 : ℝ) 1 := by
    intro u hu t _ j _ k _; have ht : (t : ℕ) ∈ Finset.range T := Finset.mem_range.mpr t.isLt
    exact ⟨by simpa [ext, t.isLt] using hu.1 t.1 ht j k,
      (Finset.single_le_sum (fun k' _ ↦ by simpa [ext, t.isLt] using hu.1 t.1 ht j k')
        (Finset.mem_univ k)).trans (by simpa [ext, t.isLt] using hu.2.1 t.1 ht j)⟩
  have h1 : IsClosed {u : Fin T → J → K → ℝ | ∀ t ∈ Finset.range T, ∀ j k, 0 ≤ ext u t j k} := by
    have heq : {u : Fin T → J → K → ℝ | ∀ t ∈ Finset.range T, ∀ j k, 0 ≤ ext u t j k} =
        ⋂ t ∈ (Finset.range T : Set ℕ), ⋂ j : J, {u | ∀ k : K, 0 ≤ ext u t j k} := by ext; simp
    rw [heq]; exact isClosed_biInter fun t _ ↦ isClosed_iInter fun j ↦
      isClosed_forall_le (fun _ ↦ continuous_const) (fun k ↦ hext t j k)
  have h2 : IsClosed {u : Fin T → J → K → ℝ | ∀ t ∈ Finset.range T, ∀ j,
      ∑ k : K, ext u t j k ≤ 1} := by
    have heq : {u : Fin T → J → K → ℝ | ∀ t ∈ Finset.range T, ∀ j, ∑ k : K, ext u t j k ≤ 1} =
        ⋂ t ∈ (Finset.range T : Set ℕ), {u | ∀ j, ∑ k : K, ext u t j k ≤ 1} := by ext; simp
    rw [heq]; exact isClosed_biInter fun t _ ↦ isClosed_forall_le
      (fun j ↦ continuous_finsetSum Finset.univ fun k _ ↦ hext t j k) (fun _ ↦ continuous_const)
  have hterm (i : I_c) (t τ : ℕ) (j : J) (k : K) : Continuous (fun u : Fin T → J → K → ℝ ↦
      (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) * ext u τ j k) :=
    continuous_const.mul (hext τ j k)
  have h3 : IsClosed {u : Fin T → J → K → ℝ | ∀ i : I_c, ∀ t ∈ Finset.range T,
      ∑ τ ∈ Finset.range (t + 1), ∑ j : J, ∑ k : K,
        (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) * ext u τ j k ≤
          inst.capacity i} := by
    have heq : {u : Fin T → J → K → ℝ | ∀ i : I_c, ∀ t ∈ Finset.range T,
        ∑ τ ∈ Finset.range (t + 1), ∑ j : J, ∑ k : K,
          (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) * ext u τ j k ≤
            inst.capacity i} =
        ⋂ i : I_c, {u | ∀ t ∈ Finset.range T, ∑ τ ∈ Finset.range (t + 1), ∑ j : J, ∑ k : K,
          (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) * ext u τ j k ≤
            inst.capacity i} := by ext; simp
    rw [heq]; exact isClosed_iInter fun i ↦ isClosed_ball_le (Finset.range T)
      (fun t _ ↦ continuous_finsetSum (Finset.range (t + 1)) fun τ _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          continuous_finsetSum Finset.univ fun k _ ↦ hterm i t τ j k) (fun _ _ ↦ continuous_const)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin T ↦ Set.pi Set.univ fun _ : J ↦
      Set.pi Set.univ fun _ : K ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont : ContinuousOn (fun u ↦ inst.lpEObj T (ext u)) S := by
    refine Continuous.continuousOn
      (continuous_finset_inf' Finset.univ Finset.univ_nonempty _ fun i _ ↦ ?_)
    exact (continuous_finsetSum (Finset.range T) fun t _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul (hext t j k)).div_const _
  have hzeroS : (0 : Fin T → J → K → ℝ) ∈ S :=
    ⟨fun _ _ _ _ ↦ by dsimp [ext]; split_ifs <;> rfl, fun _ _ _ ↦ by dsimp [ext]; simp,
      fun i _ _ ↦ by dsimp [ext]; simp [(hreg.capacity_pos i).le]⟩
  obtain ⟨u, huS, huMax⟩ := (hbox.of_isClosed_subset (h1.inter (h2.inter h3)) hS_sub).exists_isMaxOn
    ⟨0, hzeroS⟩ hcont
  refine ⟨ext u, huS, le_antisymm (inst.lpEObj_le_lpEVal huS) ?_⟩
  refine inst.lpEVal_le_of_forall fun x hx ↦ ?_
  let ux : Fin T → J → K → ℝ := fun t j k ↦ x t.1 j k
  have hux_S : ux ∈ S := by
    refine ⟨fun t ht j k ↦ by simpa [ext, Finset.mem_range.mp ht, ux] using hx.1 t ht j k,
      fun t ht j ↦ by simpa [ext, Finset.mem_range.mp ht, ux] using hx.2.1 t ht j,
      fun i t ht ↦ ?_⟩
    have ht' : t < T := Finset.mem_range.mp ht
    have hτ_eq : ∀ τ ∈ Finset.range (t + 1), ext ux τ = x τ := fun τ hτ ↦ by
      have hτ' : τ < T := (Finset.mem_range.mp hτ).trans_le (Nat.succ_le_of_lt ht')
      ext j k; simp [ext, hτ', ux]
    calc
      ∑ τ ∈ Finset.range (t + 1), ∑ j : J, ∑ k : K,
          (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) * ext ux τ j k
        = ∑ τ ∈ Finset.range (t + 1), ∑ j : J, ∑ k : K,
            (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) * x τ j k :=
          Finset.sum_congr rfl fun τ hτ ↦ by rw [hτ_eq τ hτ]
      _ ≤ inst.capacity i := hx.2.2 i t ht
  have hobj_eq : inst.lpEObj T (ext ux) = inst.lpEObj T x := by
    simp only [lpEObj_def]
    refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun i ↦ ?_)
    rw [lpEReward_def, lpEReward_def]
    refine congrArg (· / (T : ℝ)) (Finset.sum_congr rfl fun t ht ↦ ?_)
    have ht' : t < T := Finset.mem_range.mp ht; simp [ext, ht', ux]
  rw [← hobj_eq]; exact huMax hux_S

theorem zero_isLPRSFeasible (q : J → ℝ) : inst.IsLPRSFeasible q (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp, fun i ↦ by simpa using (hreg.capacity_pos i).le⟩

theorem lpRSVal_le_of_forall [Fintype I_r] [Nonempty I_r] {q : J → ℝ} {M : ℝ}
    (hM : ∀ y, inst.IsLPRSFeasible q y → inst.lpRSObj q y ≤ M) : inst.lpRSVal q ≤ M := by
  refine csSup_le ⟨inst.lpRSObj q 0, ⟨0, inst.zero_isLPRSFeasible q, rfl⟩⟩ ?_
  rintro _ ⟨y, hy, rfl⟩; exact hM y hy

/-- Existence of an optimal `(LP-RS)` solution attaining `lpRSVal`. -/
theorem exists_lpRS_optimal [Fintype I_r] [Nonempty I_r] (q : J → ℝ) :
    ∃ y, inst.IsLPRSFeasible q y ∧ inst.lpRSObj q y = inst.lpRSVal q := by
  obtain ⟨y, hy, hyMax⟩ := (inst.isCompact_lpRSFeasible q).exists_isMaxOn
    ⟨0, inst.zero_isLPRSFeasible q⟩ (inst.continuous_lpRSObj q).continuousOn
  exact ⟨y, hy, le_antisymm (inst.lpRSObj_le_lpRSVal hy) (inst.lpRSVal_le_of_forall fun _ hz ↦
    hyMax hz)⟩

theorem lpRSObj_nonneg_of_isLPRSFeasible [Fintype I_r] [Nonempty I_r] {q : J → ℝ}
    (hq : ∀ j, 0 ≤ q j) {y : J → K → ℝ} (hy : inst.IsLPRSFeasible q y) :
    0 ≤ inst.lpRSObj q y := by
  rw [lpRSObj_def, Finset.le_inf'_iff Finset.univ_nonempty]
  intro i _
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (hq j) (inst.expectedReward_nonneg i j k)) (hy.1 j k)

theorem lpRSObj_le_wMax_mul_sum_of_isLPRSFeasible [Fintype I_r] [Nonempty I_r] {q : J → ℝ}
    (hq : ∀ j, 0 ≤ q j) {y : J → K → ℝ} (hy : inst.IsLPRSFeasible q y) :
    inst.lpRSObj q y ≤ inst.wMax * ∑ j : J, q j := by
  let i₀ : I_r := Classical.arbitrary I_r
  refine (Finset.inf'_le (inst.lpRSReward q y) (Finset.mem_univ i₀)).trans ?_
  rw [lpRSReward_def]
  calc
    ∑ j : J, ∑ k : K, q j * inst.expectedReward i₀ j k * y j k
      ≤ ∑ j : J, ∑ k : K, q j * inst.wMax * y j k :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (inst.expectedReward_le_wMax i₀ j k) (hq j)) (hy.1 j k)
    _ = ∑ j : J, (q j * inst.wMax) * ∑ k : K, y j k := by simp_rw [Finset.mul_sum]
    _ ≤ ∑ j : J, (q j * inst.wMax) * 1 := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hy.2.1 j) (mul_nonneg (hq j) hreg.wMax_nonneg)
    _ = inst.wMax * ∑ j : J, q j := by simp_rw [mul_one, ← Finset.sum_mul, mul_comm]

theorem zero_isLPSFeasible : inst.IsLPSFeasible (fun _ _ ↦ 0) := inst.zero_isLPRSFeasible _
/-- Existence of an optimal `(LP-S)` solution attaining `lpSVal`. -/
theorem exists_lpS_optimal [Fintype I_r] [Nonempty I_r] :
    ∃ y, inst.IsLPSFeasible y ∧ inst.lpSObj y = inst.lpSVal := inst.exists_lpRS_optimal _
theorem lpSVal_le_of_forall [Fintype I_r] [Nonempty I_r] {M : ℝ}
    (hM : ∀ y, inst.IsLPSFeasible y → inst.lpSObj y ≤ M) : inst.lpSVal ≤ M :=
  inst.lpRSVal_le_of_forall hM
theorem lpSVal_nonneg [Fintype I_r] [Nonempty I_r] : 0 ≤ inst.lpSVal :=
  (inst.lpRSObj_nonneg_of_isLPRSFeasible (fun _ ↦ ENNReal.toReal_nonneg)
    inst.zero_isLPSFeasible).trans (inst.lpSObj_le_lpSVal inst.zero_isLPSFeasible)
theorem lpSVal_le_wMax [Fintype I_r] [Nonempty I_r] : inst.lpSVal ≤ inst.wMax :=
  inst.lpSVal_le_of_forall fun _ hy ↦ by
    simpa [lpSObj_eq_lpRSObj, inst.arrivalProb.sum_toReal_eq_one] using
      inst.lpRSObj_le_wMax_mul_sum_of_isLPRSFeasible (fun _ ↦ ENNReal.toReal_nonneg) hy

end LPProperties

end LPs

section CapacityAssumptions

variable {I_r I_c J K : Type*} [Fintype I_c] [Nonempty I_c]

/-- Original capacity assumption (`\label{ass:cap}`, line 366 of `iMWU_v7.tex`):
$\xi \log(|\mathcal{I}_c| / \xi) \le 1$. -/
def AssCap (inst : AllocationInstance I_r I_c J K) : Prop :=
  inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi) ≤ 1

/-- Strengthened capacity assumption: $\xi \le 1/4$ and $12 \xi \log(|\mathcal{I}_c| / \xi) \le 1$.
-/
def RepairedAssCap (inst : AllocationInstance I_r I_c J K) : Prop :=
  inst.xi ≤ 1 / 4 ∧ 12 * inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi) ≤ 1

theorem assCap_def (inst : AllocationInstance I_r I_c J K) :
    inst.AssCap ↔ inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi) ≤ 1 := Iff.rfl
theorem repairedAssCap_def (inst : AllocationInstance I_r I_c J K) :
    inst.RepairedAssCap ↔
      inst.xi ≤ 1 / 4 ∧ 12 * inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi) ≤ 1 := Iff.rfl

/-- `RepairedAssCap` implies the original `AssCap`. -/
theorem RepairedAssCap.to_assCap {inst : AllocationInstance I_r I_c J K} [inst.IsRegular]
    (h : inst.RepairedAssCap) : inst.AssCap := by
  rw [assCap_def]
  rcases eq_or_lt_of_le inst.xi_nonneg with hxi0 | hxi_pos
  · rw [← hxi0, zero_mul]; exact zero_le_one
  · have hcard : (1 : ℝ) ≤ Fintype.card I_c := by exact_mod_cast Fintype.card_pos (α := I_c)
    have hgt1 : 1 < (Fintype.card I_c : ℝ) / inst.xi := by
      rw [one_lt_div hxi_pos]; linarith [h.1, hcard]
    have hlog_nonneg : 0 ≤ Real.log ((Fintype.card I_c : ℝ) / inst.xi) := (Real.log_pos hgt1).le
    exact (mul_le_mul_of_nonneg_right (by linarith [hxi_pos]) hlog_nonneg).trans h.2

end CapacityAssumptions

end AllocationInstance

/-! ### Concrete Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def witnessArrivalPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun j : Fin 2 ↦ if j = 0 then ((1 / 4 : ℝ≥0) : ℝ≥0∞) else (3 / 4 : ℝ≥0)) (by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [← ENNReal.coe_add, show (1 / 4 : ℝ≥0) + 3 / 4 = 1 by norm_num, ENNReal.coe_one])
private noncomputable def witnessOutcome1 : Outcome (Fin 2) (Fin 2) :=
  (fun i ↦ if i = 0 then 2 else 1, fun i ↦ if i = 0 then 1 else 1 / 2,
    fun i ↦ if i = 0 then 1 else 2)
private noncomputable def witnessOutcome2 : Outcome (Fin 2) (Fin 2) :=
  (fun i ↦ if i = 0 then 1 else 2, fun i ↦ if i = 0 then 1 / 2 else 1,
    fun i ↦ if i = 0 then 3 else 1)
private noncomputable def witnessAcceptMeasure : Measure (Outcome (Fin 2) (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac witnessOutcome1 + (1 / 2 : ℝ≥0∞) • Measure.dirac witnessOutcome2

/-- Non-degenerate 2-objective, 2-resource, 2-customer-type, 2-action admission-control instance
with correlated stochastic usage and duration satisfying `AllocationInstance.IsRegular`. -/
@[no_expose] noncomputable def admissionControlWitness :
    AllocationInstance (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  nullCustomer := 0
  nullAction := 0
  capacity := fun _ ↦ 120
  arrivalProb := witnessArrivalPMF
  outcomeDist j k := if j = 1 ∧ k = 1 then witnessAcceptMeasure else Measure.dirac (0, 0, 0)
  wMax := 2
  aMax := 1
  dMax := 3

private lemma ae_witnessAcceptMeasure_iff {p : Outcome (Fin 2) (Fin 2) → Prop} :
    (∀ᵐ ω ∂witnessAcceptMeasure, p ω) ↔ p witnessOutcome1 ∧ p witnessOutcome2 := by
  rw [witnessAcceptMeasure, ae_add_measure_iff, ae_iff, ae_iff, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]; simp [mul_eq_zero]

/-- The concrete witness `admissionControlWitness` satisfies `AllocationInstance.IsRegular`. -/
instance instIsRegularAdmissionControlWitness : admissionControlWitness.IsRegular where
  capacity_pos _ := by dsimp [admissionControlWitness]; norm_num
  outcomeDist_prob j k := by
    dsimp [admissionControlWitness]; split_ifs
    · refine ⟨?_⟩
      simp only [witnessAcceptMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1
    · infer_instance
  wMax_nonneg := by dsimp [admissionControlWitness]; norm_num
  aMax_nonneg := by dsimp [admissionControlWitness]; norm_num
  nullCustomer_zero k := by simp [admissionControlWitness]
  nullAction_zero j := by simp [admissionControlWitness]
  reward_mem_Icc j k i := by
    dsimp [admissionControlWitness]; split_ifs
    · rw [ae_witnessAcceptMeasure_iff]; fin_cases i <;> simp [witnessOutcome1, witnessOutcome2]
    · simp
  usage_mem_Icc j k i := by
    dsimp [admissionControlWitness]; split_ifs
    · rw [ae_witnessAcceptMeasure_iff]
      fin_cases i <;> (simp [witnessOutcome1, witnessOutcome2]; norm_num)
    · simp
  duration_le j k i := by
    dsimp [admissionControlWitness]; split_ifs
    · rw [ae_witnessAcceptMeasure_iff]; fin_cases i <;> simp [witnessOutcome1, witnessOutcome2]
    · simp

end NonVacuityWitness

end Papers.arxiv_2212_02855
