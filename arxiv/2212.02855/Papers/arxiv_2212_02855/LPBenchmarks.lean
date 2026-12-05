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

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2212_02855.Model

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Linear Programming Benchmarks and Duality

This module formalizes the offline linear programming benchmarks, dual formulations, strong
duality, benchmark comparison inequalities, and the deterministic `d / 8` separation instance of
Zhang and Cheung (`arXiv:2212.02855v1`, Section 3.1, Section 4.2, and Appendices C.1–C.3), under
standard Lean axioms:

1. **Online-to-expected relaxation (`lem:benchmark1`)**: `inducedLPSolution`,
   `inducedLPSolution_isLPEFeasible`, `policyObjective_le_lpEObj_induced`, and `ipCVal_le_lpEVal`
   for all horizons `T : ℕ`.
2. **Dual formulations and strong LP duality**: `(LP-E-D0)` (`IsLPED0Feasible`, `lpED0Obj`),
   `(LP-E-D)` (`IsLPEDFeasible`, `lpEDObj`), `(LP-RS-D)` (`IsLPRSDualFeasible`, `lpRSDualObj`),
   `(LP-S-D)` (`IsLPSDualFeasible`, `lpSDualObj`), weak duality (`lpEObj_le_lpED0Obj`,
   `lpEObj_le_lpEDObj`, `lpRSObj_le_lpRSDualObj`, `lpSObj_le_lpSDualObj`), and unconditional
   strong duality (`exists_lpRSDual_optimal`, `exists_lpSDual_optimal`) yielding `∑ i, ρ* i = 1`
   and `β* j ∈ Set.Icc 0 inst.wMax`.
3. **Expected vs. steady-state benchmark comparison (`lem:benchmark2`)**: `lpSVal_le_lpEVal`,
   `benchmark2_ineq` for all `T : ℕ`, and `lpEVal_sub_div_le_lpSVal` for `1 ≤ T`.
4. **Deterministic `d / 8` separation witness**: `lpBenchmarkGapInstance`,
   `isRegular_lpBenchmarkGapInstance`, `lpEVal_lpBenchmarkGapInstance`,
   `lpSVal_lpBenchmarkGapInstance`, and `benchmark2_gap_witness`.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 3.1 (`lines 333–335`) & Appendix C.1 (`lines 791–810`):
    `inducedLPSolution`, `inducedLPSolution_isLPEFeasible`, `policyObjective_le_lpEObj_induced`,
    `ipCVal_le_lpEVal`.
  - Appendix C.2 (`lines 817–877`) & Appendix C.3 (`lines 909–928`):
    `IsLPED0Feasible`, `lpED0Obj`, `IsLPEDFeasible`, `lpEDObj`, `lpEObj_le_lpED0Obj`,
    `lpEObj_le_lpEDObj`, `IsLPRSDualFeasible`, `lpRSDualObj`, `IsLPSDualFeasible`, `lpSDualObj`,
    `lpRSObj_le_lpRSDualObj`, `lpSObj_le_lpSDualObj`, `exists_lpRSDual_optimal`,
    `exists_lpSDual_optimal`.
  - Section 4.2 (`lines 522–525`):
    `lpSVal_le_lpEVal`, `benchmark2_ineq`, `lpEVal_sub_div_le_lpSVal`, `lpBenchmarkGapInstance`,
    `benchmark2_gap_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2212_02855

namespace AllocationInstance

/-! ### Online-to-Expected Relaxation -/

section Benchmark1

variable {I_r I_c J K : Type*} [Fintype J] [Fintype K] [MeasurableSpace J]

/-- Induced `(LP-E)` decision vector `x_{jk}(t) = Pr(π(t) = k | j(t) = j)` of policy `π`
(equal to `0` when `(inst.arrivalProb j).toReal = 0`). -/
noncomputable def inducedLPSolution (inst : AllocationInstance I_r I_c J K)
    (π : Policy I_r I_c J K) (t : ℕ) (j : J) (k : K) : ℝ :=
  if (inst.arrivalProb j).toReal = 0 then 0
  else inst.pathMeasure.real {ω | arrivalRV t ω = j ∧ π t ω = k} / (inst.arrivalProb j).toReal

theorem inducedLPSolution_def (inst : AllocationInstance I_r I_c J K)
    (π : Policy I_r I_c J K) (t : ℕ) (j : J) (k : K) :
    inst.inducedLPSolution π t j k =
      if (inst.arrivalProb j).toReal = 0 then 0
      else inst.pathMeasure.real {ω | arrivalRV t ω = j ∧ π t ω = k} /
        (inst.arrivalProb j).toReal := rfl

theorem inducedLPSolution_nonneg (inst : AllocationInstance I_r I_c J K)
    (π : Policy I_r I_c J K) (t : ℕ) (j : J) (k : K) :
    0 ≤ inst.inducedLPSolution π t j k := by
  rw [inducedLPSolution_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg measureReal_nonneg ENNReal.toReal_nonneg

private lemma pathMeasureReal_arrival_eq [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (t : ℕ) (j : J) :
    inst.pathMeasure.real {ω : SamplePath I_r I_c J K | arrivalRV t ω = j} =
      (inst.arrivalProb j).toReal := by
  change (inst.pathMeasure (arrivalRV t ⁻¹' {j})).toReal = (inst.arrivalProb j).toReal
  rw [← Measure.map_apply (measurable_arrivalRV t) MeasurableSet.of_discrete, inst.map_arrivalRV t,
    inst.arrivalProb.toMeasure_apply_singleton j MeasurableSet.of_discrete]

private lemma pathMeasureReal_arrival_action_eq [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (π : Policy I_r I_c J K) (t : ℕ) (j : J) (k : K) :
    inst.pathMeasure.real {ω | arrivalRV t ω = j ∧ π t ω = k} =
      (inst.arrivalProb j).toReal * inst.inducedLPSolution π t j k := by
  rw [inducedLPSolution_def]
  split_ifs with hp
  · have hle : inst.pathMeasure.real {ω | arrivalRV t ω = j ∧ π t ω = k} ≤
        inst.pathMeasure.real {ω | arrivalRV t ω = j} :=
      measureReal_mono fun _ h ↦ h.1
    rw [inst.pathMeasureReal_arrival_eq t j, hp] at hle
    have h0 : inst.pathMeasure.real {ω | arrivalRV t ω = j ∧ π t ω = k} = 0 :=
      le_antisymm hle measureReal_nonneg
    simp [hp, h0]
  · rw [mul_div_cancel₀ _ hp]

private lemma integrable_and_integral_policy_comp [DiscreteMeasurableSpace J]
    [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    {π : Policy I_r I_c J K} (hπ : IsNonAnticipatory π) (τ : ℕ)
    (g : J → K → Outcome I_r I_c → ℝ)
    (hg_meas : ∀ j k, Measurable (g j k))
    (hg_int : ∀ j k, Integrable (g j k) (inst.outcomeDist j k)) :
    Integrable (fun ω ↦ g (arrivalRV τ ω) (π τ ω)
        (outcomeRV τ (arrivalRV τ ω) (π τ ω) ω)) inst.pathMeasure ∧
      ∫ ω, g (arrivalRV τ ω) (π τ ω) (outcomeRV τ (arrivalRV τ ω) (π τ ω) ω)
          ∂inst.pathMeasure =
        ∑ j : J, ∑ k : K, (inst.arrivalProb j).toReal *
          (∫ u, g j k u ∂(inst.outcomeDist j k)) * inst.inducedLPSolution π τ j k := by
  classical
  have harr_dec : Measurable[decisionSigma τ]
      (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) τ) := by
    rw [decisionSigma_def]
    exact (comap_measurable _).mono (le_sup_right.trans le_sup_left) le_rfl
  let ind : J → K → SamplePath I_r I_c J K → ℝ := fun j k ω ↦
    if arrivalRV τ ω = j ∧ π τ ω = k then 1 else 0
  let val : J → K → SamplePath I_r I_c J K → ℝ := fun j k ω ↦ g j k (outcomeRV τ j k ω)
  have hind_dec : ∀ j k, Measurable[decisionSigma τ] (ind j k) := fun j k ↦ by
    have hset : @MeasurableSet _ (decisionSigma τ) {ω | arrivalRV τ ω = j ∧ π τ ω = k} := by
      change @MeasurableSet _ (decisionSigma τ) (arrivalRV τ ⁻¹' {j} ∩ π τ ⁻¹' {k})
      exact @MeasurableSet.inter _ (decisionSigma τ) _ _
        (harr_dec MeasurableSet.of_discrete) ((hπ τ) MeasurableSet.of_discrete)
    exact Measurable.ite hset measurable_const measurable_const
  have hind_meas : ∀ j k, Measurable (ind j k) := fun j k ↦
    (hind_dec j k).mono (decisionSigma_le τ) le_rfl
  have hval_comap : ∀ j k, Measurable[MeasurableSpace.comap
        (outcomeTableRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) τ) inferInstance]
      (val j k) := fun j k ↦ by
    change Measurable[MeasurableSpace.comap
        (outcomeTableRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) τ) inferInstance]
      ((fun tbl : J × K → Outcome I_r I_c ↦ g j k (tbl (j, k))) ∘ outcomeTableRV τ)
    exact ((hg_meas j k).comp (measurable_pi_apply (j, k))).comp (comap_measurable _)
  have hval_int : ∀ j k, Integrable (val j k) inst.pathMeasure := fun j k ↦ by
    change Integrable (g j k ∘ outcomeRV τ j k) inst.pathMeasure
    rw [← integrable_map_measure (hg_meas j k).aestronglyMeasurable
      (measurable_outcomeRV τ j k).aemeasurable, inst.map_outcomeRV τ j k]
    exact hg_int j k
  have hprod_int : ∀ j k, Integrable (fun ω ↦ ind j k ω * val j k ω) inst.pathMeasure :=
    fun j k ↦ (hval_int j k).bdd_mul (c := 1) (hind_meas j k).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [ind]; split_ifs <;> norm_num)
  have hpoint : (fun ω ↦ g (arrivalRV τ ω) (π τ ω)
        (outcomeRV τ (arrivalRV τ ω) (π τ ω) ω)) =
      fun ω ↦ ∑ j : J, ∑ k : K, ind j k ω * val j k ω := by
    ext ω; symm
    rw [Finset.sum_eq_single (arrivalRV τ ω)
      (fun j _ hj ↦ Finset.sum_eq_zero fun k _ ↦ by simp [ind, hj.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (π τ ω)
      (fun k _ hk ↦ by simp [ind, hk.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [ind, val]
  refine ⟨?_, ?_⟩
  · rw [hpoint]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k
  · rw [hpoint, integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hprod_int j k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hindep : ind j k ⟂ᵢ[inst.pathMeasure] val j k := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
        (inst.indep_outcomeTableRV_decisionSigma τ).symm (hind_dec j k).comap_le)
        (hval_comap j k).comap_le
    have hmul : ∫ ω, ind j k ω * val j k ω ∂inst.pathMeasure =
        (∫ ω, ind j k ω ∂inst.pathMeasure) * (∫ ω, val j k ω ∂inst.pathMeasure) :=
      hindep.integral_mul_eq_mul_integral (hind_meas j k).aestronglyMeasurable
        ((hg_meas j k).comp (measurable_outcomeRV τ j k)).aestronglyMeasurable
    have hind_eq : ∫ ω, ind j k ω ∂inst.pathMeasure =
        inst.pathMeasure.real {ω | arrivalRV τ ω = j ∧ π τ ω = k} := by
      have hind_ind : ind j k = {ω : SamplePath I_r I_c J K |
          arrivalRV τ ω = j ∧ π τ ω = k}.indicator 1 := by
        ext ω; simp [ind, Set.indicator_apply]
      have hset : MeasurableSet {ω : SamplePath I_r I_c J K |
          arrivalRV τ ω = j ∧ π τ ω = k} := by
        change MeasurableSet (arrivalRV τ ⁻¹' {j} ∩ π τ ⁻¹' {k})
        exact ((measurable_arrivalRV τ) MeasurableSet.of_discrete).inter
          ((hπ.measurable τ) MeasurableSet.of_discrete)
      rw [hind_ind, integral_indicator_one hset]
    have hval_eq : ∫ ω, val j k ω ∂inst.pathMeasure =
        ∫ u, g j k u ∂(inst.outcomeDist j k) := by
      change ∫ ω, g j k (outcomeRV τ j k ω) ∂inst.pathMeasure = _
      rw [← integral_map (measurable_outcomeRV τ j k).aemeasurable
        (hg_meas j k).aestronglyMeasurable, inst.map_outcomeRV τ j k]
    rw [hmul, hind_eq, hval_eq, inst.pathMeasureReal_arrival_action_eq π τ j k]; ring

/-- Feasibility of the induced `(LP-E)` solution for any `(IP-C)`-feasible policy
(`lem:benchmark1`). -/
theorem inducedLPSolution_isLPEFeasible [DiscreteMeasurableSpace J] [MeasurableSpace K]
    [DiscreteMeasurableSpace K] (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    {T : ℕ} {π : Policy I_r I_c J K} (hπ : inst.IsIPCFeasible T π) :
    inst.IsLPEFeasible T (inst.inducedLPSolution π) := by
  refine ⟨fun t _ j k ↦ inst.inducedLPSolution_nonneg π t j k, fun t _ j ↦ ?_, fun i t ht ↦ ?_⟩
  · simp_rw [inducedLPSolution_def]
    split_ifs with hp
    · simp
    · have hp_pos : 0 < (inst.arrivalProb j).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
      rw [← Finset.sum_div, div_le_one hp_pos, ← inst.pathMeasureReal_arrival_eq t j]
      let S : K → Set (SamplePath I_r I_c J K) := fun k ↦ {ω | arrivalRV t ω = j ∧ π t ω = k}
      have hS_meas : ∀ k : K, MeasurableSet (S k) := fun k ↦ by
        change MeasurableSet (arrivalRV t ⁻¹' {j} ∩ π t ⁻¹' {k})
        exact ((measurable_arrivalRV t) MeasurableSet.of_discrete).inter
          ((hπ.1.measurable t) MeasurableSet.of_discrete)
      have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset K) S :=
        fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
      have hUnion : (⋃ k ∈ (Finset.univ : Finset K), S k) = {ω | arrivalRV t ω = j} := by
        ext ω; simp [S]
      have hsum_meas : (∑ k : K, inst.pathMeasure (S k)) =
          inst.pathMeasure {ω | arrivalRV t ω = j} := by
        rw [← measure_biUnion_finset hS_disj fun k _ ↦ hS_meas k, hUnion]
      change (∑ k : K, (inst.pathMeasure (S k)).toReal) ≤
        (inst.pathMeasure {ω | arrivalRV t ω = j}).toReal
      rw [← hsum_meas, ENNReal.toReal_sum fun k _ ↦ measure_ne_top inst.pathMeasure (S k)]
  · have hstep : ∀ τ ∈ Finset.range (t + 1),
        Integrable (fun ω ↦ if t - τ + 1 ≤ policyDuration π τ i ω
            then policyUsage π τ i ω else 0) inst.pathMeasure ∧
          ∫ ω, (if t - τ + 1 ≤ policyDuration π τ i ω
              then policyUsage π τ i ω else 0) ∂inst.pathMeasure =
            ∑ j : J, ∑ k : K, (inst.arrivalProb j).toReal *
              inst.activeUsageProb i j k (t - τ + 1) * inst.inducedLPSolution π τ j k := by
      intro τ _
      let g : J → K → Outcome I_r I_c → ℝ := fun _ _ u ↦
        u.2.1 i * (if t - τ + 1 ≤ u.2.2 i then (1 : ℝ) else 0)
      have hcomp := inst.integrable_and_integral_policy_comp hπ.1 τ g
        (fun _ _ ↦ (measurable_outcome_usage i).mul
          ((measurable_from_top (f := fun n : ℕ ↦
            if t - τ + 1 ≤ n then (1 : ℝ) else 0)).comp (measurable_outcome_duration i)))
        (fun j k ↦ inst.integrable_outcome_activeUsage j k i (t - τ + 1))
      have hfn : (fun ω ↦ g (arrivalRV τ ω) (π τ ω)
            (outcomeRV τ (arrivalRV τ ω) (π τ ω) ω)) =
          fun ω ↦ if t - τ + 1 ≤ policyDuration π τ i ω
            then policyUsage π τ i ω else 0 := by
        ext ω; dsimp only [g]
        rw [policyDuration_def, policyUsage_def, policyOutcome_def]; split_ifs <;> simp
      have hact : ∀ j k, ∫ u, g j k u ∂(inst.outcomeDist j k) =
          inst.activeUsageProb i j k (t - τ + 1) := fun j k ↦
        (inst.activeUsageProb_def i j k (t - τ + 1)).symm
      rw [hfn] at hcomp; simp_rw [hact] at hcomp; exact hcomp
    have hocc_int : Integrable (occupiedResources π t i) inst.pathMeasure :=
      integrable_finsetSum _ fun τ hτ ↦ (hstep τ hτ).1
    have hsum_eq : ∑ τ ∈ Finset.range (t + 1), ∑ j : J, ∑ k : K,
        (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) *
          inst.inducedLPSolution π τ j k =
        ∫ ω, occupiedResources π t i ω ∂inst.pathMeasure := by
      rw [show occupiedResources π t i = fun ω ↦ ∑ τ ∈ Finset.range (t + 1),
          if t - τ + 1 ≤ policyDuration π τ i ω then policyUsage π τ i ω else 0 from rfl,
        integral_finsetSum (Finset.range (t + 1)) fun τ hτ ↦ (hstep τ hτ).1]
      exact Finset.sum_congr rfl fun τ hτ ↦ (hstep τ hτ).2.symm
    rw [hsum_eq]
    calc
      ∫ ω, occupiedResources π t i ω ∂inst.pathMeasure
        ≤ ∫ _, inst.capacity i ∂inst.pathMeasure :=
          integral_mono_ae hocc_int (integrable_const _) (hπ.2 i t ht)
      _ = inst.capacity i := by simp

/-- The induced `(LP-E)` solution achieves an objective at least `inst.policyObjective T π`. -/
theorem policyObjective_le_lpEObj_induced [Fintype I_r] [Nonempty I_r]
    [DiscreteMeasurableSpace J] [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (T : ℕ)
    {π : Policy I_r I_c J K} (hπ : IsNonAnticipatory π) :
    inst.policyObjective T π ≤ inst.lpEObj T (inst.inducedLPSolution π) := by
  rw [lpEObj_def, Finset.le_inf'_iff Finset.univ_nonempty]
  intro i _
  have hstep : ∀ t ∈ Finset.range T,
      Integrable (policyReward π t i) inst.pathMeasure ∧
        ∫ ω, policyReward π t i ω ∂inst.pathMeasure = ∑ j : J, ∑ k : K,
          (inst.arrivalProb j).toReal * inst.expectedReward i j k *
            inst.inducedLPSolution π t j k := by
    intro t _
    have hcomp := inst.integrable_and_integral_policy_comp hπ t
      (fun _ _ (u : Outcome I_r I_c) ↦ u.1 i)
      (fun _ _ ↦ measurable_outcome_reward i) (fun j k ↦ inst.integrable_outcome_reward j k i)
    have hfn : (fun ω ↦ (outcomeRV t (arrivalRV t ω) (π t ω) ω).1 i) = policyReward π t i := by
      ext ω; simp [policyReward_def, policyOutcome_def]
    rw [hfn] at hcomp; simpa only [← expectedReward_def] using hcomp
  have hrhs_eq : ∫ ω, (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)
      ∂inst.pathMeasure = inst.lpEReward T (inst.inducedLPSolution π) i := by
    rw [integral_div, integral_finsetSum (Finset.range T) fun t ht ↦ (hstep t ht).1, lpEReward_def]
    exact congrArg (· / (T : ℝ)) (Finset.sum_congr rfl fun t ht ↦ (hstep t ht).2)
  have hrhs_int : Integrable (fun ω ↦ (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ))
      inst.pathMeasure := (integrable_finsetSum _ fun t ht ↦ (hstep t ht).1).div_const _
  have hlhs_int : Integrable (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i' : I_r ↦
      (∑ t ∈ Finset.range T, policyReward π t i' ω) / (T : ℝ)) inst.pathMeasure := by
    refine Integrable.of_mem_Icc 0 inst.wMax ?_ ?_
    · have hmeas_inf : ∀ (s : Finset I_r) (hs : s.Nonempty)
          (f : I_r → SamplePath I_r I_c J K → ℝ),
          (∀ j ∈ s, Measurable (f j)) → Measurable (fun ω ↦ s.inf' hs fun j ↦ f j ω) := by
        classical
        intro s hs f hf
        induction s using Finset.induction_on with
        | empty => exact (Finset.not_nonempty_empty hs).elim
        | @insert a t _ ih =>
          by_cases ht : t.Nonempty
          · rw [show (fun ω ↦ (insert a t).inf' (Finset.insert_nonempty a t) fun j ↦ f j ω) =
                fun ω ↦ min (f a ω) (t.inf' ht fun j ↦ f j ω) from
              funext fun ω ↦ Finset.inf'_insert ht _]
            exact (hf a (Finset.mem_insert_self a t)).min
              (ih ht fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
          · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
            subst hte; simpa using hf a (Finset.mem_singleton_self a)
      exact (hmeas_inf Finset.univ Finset.univ_nonempty _ fun i' _ ↦
        (Finset.measurable_sum _ fun t _ ↦
          measurable_policyReward (hπ.measurable t) i').div_const _).aemeasurable
    · filter_upwards [ae_all_iff.mpr fun i' ↦ inst.ae_policyAvgReward_mem_Icc T π i'] with ω hω
      exact ⟨(Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i' _ ↦ (hω i').1,
        (Finset.inf'_le (fun i' : I_r ↦ (∑ t ∈ Finset.range T, policyReward π t i' ω) / (T : ℝ))
          (Finset.mem_univ i)).trans (hω i).2⟩
  rw [← hrhs_eq, policyObjective_def]
  exact integral_mono hlhs_int hrhs_int fun ω ↦
    Finset.inf'_le (fun i' : I_r ↦ (∑ t ∈ Finset.range T, policyReward π t i' ω) / (T : ℝ))
      (Finset.mem_univ i)

/-- **Lemma `lem:benchmark1` (`iMWU_v7.tex`, lines 333–335, 791–810)**:
The optimal value of `(LP-E)` upper bounds the optimal value of `(IP-C)` for every horizon
`T : ℕ`. -/
theorem ipCVal_le_lpEVal [Fintype I_r] [Nonempty I_r]
    [DiscreteMeasurableSpace J] [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (T : ℕ) :
    inst.ipCVal T ≤ inst.lpEVal T :=
  inst.ipCVal_le_of_forall fun _ hπ ↦
    (inst.policyObjective_le_lpEObj_induced T hπ.1).trans
      (inst.lpEObj_le_lpEVal (inst.inducedLPSolution_isLPEFeasible hπ))

end Benchmark1

/-! ### Dual Linear Programs `(LP-E-D0)`, `(LP-E-D)`, `(LP-RS-D)`, and `(LP-S-D)` -/

section DualLPs

variable {I_r I_c J K : Type*}

/-- Feasibility for the unscaled dual `(LP-E-D0)` (`iMWU_v7.tex`, lines 817–825). -/
def IsLPED0Feasible [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) (ρ : I_r → ℝ) : Prop :=
  (∀ j k, ∀ t ∈ Finset.range T,
    0 ≤ β j t + (inst.arrivalProb j).toReal * ∑ i : I_c,
      ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
        inst.activeUsageProb i j k (τ - t + 1) * α i τ -
      (inst.arrivalProb j).toReal * ∑ i : I_r, inst.expectedReward i j k * ρ i) ∧
  (1 ≤ (T : ℝ) * ∑ i : I_r, ρ i) ∧ (∀ i : I_r, 0 ≤ ρ i) ∧
  (∀ i : I_c, ∀ t ∈ Finset.range T, 0 ≤ α i t) ∧ (∀ j : J, ∀ t ∈ Finset.range T, 0 ≤ β j t)

theorem isLPED0Feasible_def [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) (ρ : I_r → ℝ) :
    inst.IsLPED0Feasible T α β ρ ↔
      (∀ j k, ∀ t ∈ Finset.range T,
        0 ≤ β j t + (inst.arrivalProb j).toReal * ∑ i : I_c,
          ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
            inst.activeUsageProb i j k (τ - t + 1) * α i τ -
          (inst.arrivalProb j).toReal * ∑ i : I_r, inst.expectedReward i j k * ρ i) ∧
      (1 ≤ (T : ℝ) * ∑ i : I_r, ρ i) ∧ (∀ i : I_r, 0 ≤ ρ i) ∧
      (∀ i : I_c, ∀ t ∈ Finset.range T, 0 ≤ α i t) ∧
      (∀ j : J, ∀ t ∈ Finset.range T, 0 ≤ β j t) := Iff.rfl

@[simp, grind =] theorem isLPED0Feasible_iff [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) (ρ : I_r → ℝ) :
    inst.IsLPED0Feasible T α β ρ ↔
      (∀ j k, ∀ t ∈ Finset.range T,
        0 ≤ β j t + (inst.arrivalProb j).toReal * ∑ i : I_c,
          ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
            inst.activeUsageProb i j k (τ - t + 1) * α i τ -
          (inst.arrivalProb j).toReal * ∑ i : I_r, inst.expectedReward i j k * ρ i) ∧
      (1 ≤ (T : ℝ) * ∑ i : I_r, ρ i) ∧ (∀ i : I_r, 0 ≤ ρ i) ∧
      (∀ i : I_c, ∀ t ∈ Finset.range T, 0 ≤ α i t) ∧
      (∀ j : J, ∀ t ∈ Finset.range T, 0 ≤ β j t) := Iff.rfl

/-- Objective value of `(LP-E-D0)`. -/
noncomputable def lpED0Obj [Fintype J] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T, (∑ j : J, β j t + ∑ i : I_c, inst.capacity i * α i t)

theorem lpED0Obj_def [Fintype J] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) :
    inst.lpED0Obj T α β =
      ∑ t ∈ Finset.range T, (∑ j : J, β j t + ∑ i : I_c, inst.capacity i * α i t) := rfl

/-- Feasibility for the probability-scaled dual `(LP-E-D)` (`iMWU_v7.tex`, lines 829–838). -/
def IsLPEDFeasible [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) (ρ : I_r → ℝ) : Prop :=
  (∀ j k, ∀ t ∈ Finset.range T,
    0 ≤ β j t + ∑ i : I_c,
      ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
        inst.activeUsageProb i j k (τ - t + 1) * α i τ -
      ∑ i : I_r, inst.expectedReward i j k * ρ i) ∧
  (1 ≤ (T : ℝ) * ∑ i : I_r, ρ i) ∧ (∀ i : I_r, 0 ≤ ρ i) ∧
  (∀ i : I_c, ∀ t ∈ Finset.range T, 0 ≤ α i t) ∧ (∀ j : J, ∀ t ∈ Finset.range T, 0 ≤ β j t)

theorem isLPEDFeasible_def [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) (ρ : I_r → ℝ) :
    inst.IsLPEDFeasible T α β ρ ↔
      (∀ j k, ∀ t ∈ Finset.range T,
        0 ≤ β j t + ∑ i : I_c,
          ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
            inst.activeUsageProb i j k (τ - t + 1) * α i τ -
          ∑ i : I_r, inst.expectedReward i j k * ρ i) ∧
      (1 ≤ (T : ℝ) * ∑ i : I_r, ρ i) ∧ (∀ i : I_r, 0 ≤ ρ i) ∧
      (∀ i : I_c, ∀ t ∈ Finset.range T, 0 ≤ α i t) ∧
      (∀ j : J, ∀ t ∈ Finset.range T, 0 ≤ β j t) := Iff.rfl

@[simp, grind =] theorem isLPEDFeasible_iff [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ)
    (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) (ρ : I_r → ℝ) :
    inst.IsLPEDFeasible T α β ρ ↔
      (∀ j k, ∀ t ∈ Finset.range T,
        0 ≤ β j t + ∑ i : I_c,
          ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
            inst.activeUsageProb i j k (τ - t + 1) * α i τ -
          ∑ i : I_r, inst.expectedReward i j k * ρ i) ∧
      (1 ≤ (T : ℝ) * ∑ i : I_r, ρ i) ∧ (∀ i : I_r, 0 ≤ ρ i) ∧
      (∀ i : I_c, ∀ t ∈ Finset.range T, 0 ≤ α i t) ∧
      (∀ j : J, ∀ t ∈ Finset.range T, 0 ≤ β j t) := Iff.rfl

/-- Objective value of `(LP-E-D)`. -/
noncomputable def lpEDObj [Fintype J] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range T,
    (∑ j : J, (inst.arrivalProb j).toReal * β j t + ∑ i : I_c, inst.capacity i * α i t)

theorem lpEDObj_def [Fintype J] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (T : ℕ) (α : I_c → ℕ → ℝ) (β : J → ℕ → ℝ) :
    inst.lpEDObj T α β = ∑ t ∈ Finset.range T,
      (∑ j : J, (inst.arrivalProb j).toReal * β j t + ∑ i : I_c, inst.capacity i * α i t) := rfl

theorem IsLPEDFeasible.to_isLPED0Feasible [Fintype I_r] [Fintype I_c]
    {inst : AllocationInstance I_r I_c J K} {T : ℕ}
    {α : I_c → ℕ → ℝ} {β : J → ℕ → ℝ} {ρ : I_r → ℝ}
    (hd : inst.IsLPEDFeasible T α β ρ) :
    inst.IsLPED0Feasible T α (fun j t ↦ (inst.arrivalProb j).toReal * β j t) ρ := by
  refine ⟨fun j k t ht ↦ ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, fun j t ht ↦
    mul_nonneg ENNReal.toReal_nonneg (hd.2.2.2.2 j t ht)⟩
  have hmul := mul_nonneg (ENNReal.toReal_nonneg (a := inst.arrivalProb j)) (hd.1 j k t ht)
  linarith

/-- Weak duality between `(LP-E)` and `(LP-E-D0)`. -/
theorem lpEObj_le_lpED0Obj [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] {T : ℕ} (hT : 1 ≤ T)
    {x : ℕ → J → K → ℝ} {α : I_c → ℕ → ℝ} {β : J → ℕ → ℝ} {ρ : I_r → ℝ}
    (hx : inst.IsLPEFeasible T x) (hd : inst.IsLPED0Feasible T α β ρ) :
    inst.lpEObj T x ≤ inst.lpED0Obj T α β := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hrew : ∀ i : I_r, (T : ℝ) * inst.lpEObj T x ≤ ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
      (inst.arrivalProb j).toReal * inst.expectedReward i j k * x t j k := fun i ↦ by
    have hi := Finset.inf'_le (inst.lpEReward T x) (Finset.mem_univ i)
    rw [← lpEObj_def, lpEReward_def, le_div_iff₀ hTpos] at hi
    simpa [mul_comm] using hi
  have h1 : inst.lpEObj T x ≤ ((T : ℝ) * ∑ i : I_r, ρ i) * inst.lpEObj T x :=
    le_mul_of_one_le_left (inst.lpEObj_nonneg_of_isLPEFeasible hx) hd.2.1
  have h2 : ((T : ℝ) * ∑ i : I_r, ρ i) * inst.lpEObj T x ≤
      ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
        ((inst.arrivalProb j).toReal * ∑ i : I_r, inst.expectedReward i j k * ρ i) *
          x t j k := by
    calc
      ((T : ℝ) * ∑ i : I_r, ρ i) * inst.lpEObj T x
        = ∑ i : I_r, ρ i * ((T : ℝ) * inst.lpEObj T x) := by
          rw [mul_comm (T : ℝ), mul_assoc, Finset.sum_mul]
      _ ≤ ∑ i : I_r, ρ i * ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
            (inst.arrivalProb j).toReal * inst.expectedReward i j k * x t j k :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrew i) (hd.2.2.1 i)
      _ = _ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
      ((inst.arrivalProb j).toReal * ∑ i : I_r, inst.expectedReward i j k * ρ i) * x t j k ≤
      ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
        (β j t + (inst.arrivalProb j).toReal * ∑ i : I_c,
          ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
            inst.activeUsageProb i j k (τ - t + 1) * α i τ) * x t j k :=
    Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (sub_nonneg.mp (hd.1 j k t ht)) (hx.1 t ht j k)
  have hβ : ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K, β j t * x t j k ≤
      ∑ t ∈ Finset.range T, ∑ j : J, β j t :=
    Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum fun j _ ↦ by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (hd.2.2.2.2 j t ht) (hx.2.1 t ht j)
  have hα : ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
      ((inst.arrivalProb j).toReal * ∑ i : I_c,
        ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
          inst.activeUsageProb i j k (τ - t + 1) * α i τ) * x t j k ≤
      ∑ τ ∈ Finset.range T, ∑ i : I_c, inst.capacity i * α i τ := by
    let g : I_c → ℕ → ℕ → ℝ := fun i t τ ↦ α i τ * ∑ j : J, ∑ k : K,
      (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (τ - t + 1) * x t j k
    have hinner : ∀ t : ℕ, (∑ j : J, ∑ k : K, ((inst.arrivalProb j).toReal * ∑ i : I_c,
        ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
          inst.activeUsageProb i j k (τ - t + 1) * α i τ) * x t j k) =
        ∑ i : I_c, ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T), g i t τ := fun t ↦ by
      calc
        _ = ∑ j : J, ∑ k : K, ∑ i : I_c, ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
              α i τ * ((inst.arrivalProb j).toReal *
                inst.activeUsageProb i j k (τ - t + 1) * x t j k) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
        _ = ∑ i : I_c, ∑ j : J, ∑ k : K, ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
              α i τ * ((inst.arrivalProb j).toReal *
                inst.activeUsageProb i j k (τ - t + 1) * x t j k) := by
            have hjk : ∀ j : J, _ = ∑ i : I_c, ∑ k : K,
                ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T), α i τ *
                  ((inst.arrivalProb j).toReal *
                    inst.activeUsageProb i j k (τ - t + 1) * x t j k) :=
              fun _ ↦ Finset.sum_comm
            simp_rw [hjk]; exact Finset.sum_comm
        _ = ∑ i : I_c, ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T), g i t τ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hkt : ∀ j : J, _ = ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T), ∑ k : K,
                α i τ * ((inst.arrivalProb j).toReal *
                  inst.activeUsageProb i j k (τ - t + 1) * x t j k) :=
              fun _ ↦ Finset.sum_comm
            simp_rw [hkt]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            simp_rw [g, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun t _ ↦ hinner t, Finset.sum_comm]
    have hbound : ∑ i : I_c, ∑ t ∈ Finset.range T,
        ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T), g i t τ ≤
        ∑ i : I_c, ∑ τ ∈ Finset.range T, inst.capacity i * α i τ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdrop : ∑ t ∈ Finset.range T, ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T), g i t τ ≤
          ∑ t ∈ Finset.range T, ∑ τ ∈ Finset.Ico t T, g i t τ :=
        Finset.sum_le_sum fun t ht ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Ico_right (min_le_right _ _)) fun τ hτ _ ↦
          mul_nonneg (hd.2.2.2.1 i τ (Finset.mem_range.mpr (Finset.mem_Ico.mp hτ).2))
            (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
              mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (inst.activeUsageProb_nonneg i j k _))
                (hx.1 t ht j k))
      have hswap : ∑ t ∈ Finset.range T, ∑ τ ∈ Finset.Ico t T, g i t τ =
          ∑ τ ∈ Finset.range T, ∑ t ∈ Finset.range (τ + 1), g i t τ := by
        have hL : ∀ t, ∑ τ ∈ Finset.Ico t T, g i t τ =
            ∑ τ ∈ Finset.range T, if t ≤ τ then g i t τ else 0 := fun t ↦ by
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext τ; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; tauto
        have hR : ∀ τ ∈ Finset.range T, ∑ t ∈ Finset.range (τ + 1), g i t τ =
            ∑ t ∈ Finset.range T, if t ≤ τ then g i t τ else 0 := fun τ hτ ↦ by
          have := Finset.mem_range.mp hτ
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
        simp_rw [hL]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun τ hτ ↦ (hR τ hτ).symm
      calc
        _ ≤ ∑ τ ∈ Finset.range T, ∑ t ∈ Finset.range (τ + 1), g i t τ := hdrop.trans_eq hswap
        _ = ∑ τ ∈ Finset.range T, α i τ * ∑ t ∈ Finset.range (τ + 1), ∑ j : J, ∑ k : K,
              (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (τ - t + 1) * x t j k :=
            Finset.sum_congr rfl fun τ _ ↦ by simp_rw [g, Finset.mul_sum]
        _ ≤ ∑ τ ∈ Finset.range T, α i τ * inst.capacity i :=
            Finset.sum_le_sum fun τ hτ ↦
              mul_le_mul_of_nonneg_left (hx.2.2 i τ hτ) (hd.2.2.2.1 i τ hτ)
        _ = ∑ τ ∈ Finset.range T, inst.capacity i * α i τ :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact hbound.trans_eq Finset.sum_comm
  calc
    inst.lpEObj T x
      ≤ _ := h1.trans (h2.trans h3)
    _ = (∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K, β j t * x t j k) +
          ∑ t ∈ Finset.range T, ∑ j : J, ∑ k : K,
            ((inst.arrivalProb j).toReal * ∑ i : I_c,
              ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
                inst.activeUsageProb i j k (τ - t + 1) * α i τ) * x t j k := by
        simp_rw [add_mul, Finset.sum_add_distrib]
    _ ≤ inst.lpED0Obj T α β := by
        rw [lpED0Obj_def, Finset.sum_add_distrib]; exact add_le_add hβ hα

/-- Weak duality between `(LP-E)` and `(LP-E-D)`. -/
theorem lpEObj_le_lpEDObj [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] {T : ℕ} (hT : 1 ≤ T)
    {x : ℕ → J → K → ℝ} {α : I_c → ℕ → ℝ} {β : J → ℕ → ℝ} {ρ : I_r → ℝ}
    (hx : inst.IsLPEFeasible T x) (hd : inst.IsLPEDFeasible T α β ρ) :
    inst.lpEObj T x ≤ inst.lpEDObj T α β := by
  simpa [lpEDObj_def, lpED0Obj_def] using
    inst.lpEObj_le_lpED0Obj hT hx hd.to_isLPED0Feasible

/-- Feasibility for the dual `(LP-RS-D)` (`iMWU_v7.tex`, lines 920–928). Notice the dual
feasible set is independent of the arrival distribution `q`, so `(LP-RS-D)` and `(LP-S-D)` share
the same feasible domain. -/
def IsLPRSDualFeasible [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (α : I_c → ℝ) (β : J → ℝ) (ρ : I_r → ℝ) : Prop :=
  (∀ j k, 0 ≤ β j + ∑ i : I_c, inst.expectedVolume i j k * α i -
    ∑ i : I_r, inst.expectedReward i j k * ρ i) ∧
  (1 ≤ ∑ i : I_r, ρ i) ∧ (∀ i : I_r, 0 ≤ ρ i) ∧ (∀ i : I_c, 0 ≤ α i) ∧ (∀ j : J, 0 ≤ β j)

theorem isLPRSDualFeasible_def [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (α : I_c → ℝ) (β : J → ℝ) (ρ : I_r → ℝ) :
    inst.IsLPRSDualFeasible α β ρ ↔
      (∀ j k, 0 ≤ β j + ∑ i : I_c, inst.expectedVolume i j k * α i -
        ∑ i : I_r, inst.expectedReward i j k * ρ i) ∧
      (1 ≤ ∑ i : I_r, ρ i) ∧ (∀ i : I_r, 0 ≤ ρ i) ∧ (∀ i : I_c, 0 ≤ α i) ∧
      (∀ j : J, 0 ≤ β j) := Iff.rfl

@[simp, grind =] theorem isLPRSDualFeasible_iff [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (α : I_c → ℝ) (β : J → ℝ) (ρ : I_r → ℝ) :
    inst.IsLPRSDualFeasible α β ρ ↔
      (∀ j k, 0 ≤ β j + ∑ i : I_c, inst.expectedVolume i j k * α i -
        ∑ i : I_r, inst.expectedReward i j k * ρ i) ∧
      (1 ≤ ∑ i : I_r, ρ i) ∧ (∀ i : I_r, 0 ≤ ρ i) ∧ (∀ i : I_c, 0 ≤ α i) ∧
      (∀ j : J, 0 ≤ β j) := Iff.rfl

/-- Objective value of `(LP-RS-D)` under weights `q`. -/
noncomputable def lpRSDualObj [Fintype J] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (q : J → ℝ) (α : I_c → ℝ) (β : J → ℝ) : ℝ :=
  ∑ j : J, q j * β j + ∑ i : I_c, inst.capacity i * α i

theorem lpRSDualObj_def [Fintype J] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (q : J → ℝ) (α : I_c → ℝ) (β : J → ℝ) :
    inst.lpRSDualObj q α β = ∑ j : J, q j * β j + ∑ i : I_c, inst.capacity i * α i := rfl

/-- Feasibility for the steady-state dual `(LP-S-D)` (`iMWU_v7.tex`, lines 842–850, 909–917). -/
def IsLPSDualFeasible [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (α : I_c → ℝ) (β : J → ℝ) (ρ : I_r → ℝ) : Prop :=
  inst.IsLPRSDualFeasible α β ρ

/-- Objective value of `(LP-S-D)`. -/
noncomputable def lpSDualObj [Fintype J] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (α : I_c → ℝ) (β : J → ℝ) : ℝ :=
  inst.lpRSDualObj (fun j ↦ (inst.arrivalProb j).toReal) α β

theorem isLPSDualFeasible_iff_isLPRSDualFeasible [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (α : I_c → ℝ) (β : J → ℝ) (ρ : I_r → ℝ) :
    inst.IsLPSDualFeasible α β ρ ↔ inst.IsLPRSDualFeasible α β ρ := Iff.rfl

theorem lpSDualObj_eq_lpRSDualObj [Fintype J] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K) (α : I_c → ℝ) (β : J → ℝ) :
    inst.lpSDualObj α β = inst.lpRSDualObj (fun j ↦ (inst.arrivalProb j).toReal) α β := rfl

/-- Weak duality between `(LP-RS)` and `(LP-RS-D)`. -/
theorem lpRSObj_le_lpRSDualObj [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] {q : J → ℝ} (hq : ∀ j, 0 ≤ q j)
    {y : J → K → ℝ} {α : I_c → ℝ} {β : J → ℝ} {ρ : I_r → ℝ}
    (hy : inst.IsLPRSFeasible q y) (hd : inst.IsLPRSDualFeasible α β ρ) :
    inst.lpRSObj q y ≤ inst.lpRSDualObj q α β := by
  have h1 : inst.lpRSObj q y ≤ (∑ i : I_r, ρ i) * inst.lpRSObj q y :=
    le_mul_of_one_le_left (inst.lpRSObj_nonneg_of_isLPRSFeasible hq hy) hd.2.1
  have h2 : (∑ i : I_r, ρ i) * inst.lpRSObj q y ≤
      ∑ j : J, ∑ k : K, q j * (∑ i : I_r, inst.expectedReward i j k * ρ i) * y j k := by
    calc
      (∑ i : I_r, ρ i) * inst.lpRSObj q y
        = ∑ i : I_r, ρ i * inst.lpRSObj q y := Finset.sum_mul _ _ _
      _ ≤ ∑ i : I_r, ρ i * inst.lpRSReward q y i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le (inst.lpRSReward q y) (Finset.mem_univ i)) (hd.2.2.1 i)
      _ = _ := by
          simp_rw [lpRSReward_def, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : ∑ j : J, ∑ k : K, q j * (∑ i : I_r, inst.expectedReward i j k * ρ i) * y j k ≤
      ∑ j : J, ∑ k : K, q j * (β j + ∑ i : I_c, inst.expectedVolume i j k * α i) * y j k :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_nonneg.mp (hd.1 j k)) (hq j)) (hy.1 j k)
  have hsplit : ∑ j : J, ∑ k : K,
      q j * (β j + ∑ i : I_c, inst.expectedVolume i j k * α i) * y j k =
      (∑ j : J, (q j * β j) * ∑ k : K, y j k) +
        ∑ i : I_c, α i * ∑ j : J, ∑ k : K, q j * inst.expectedVolume i j k * y j k := by
    have hjk : ∀ j k, q j * (β j + ∑ i : I_c, inst.expectedVolume i j k * α i) * y j k =
        (q j * β j) * y j k + ∑ i : I_c, α i * (q j * inst.expectedVolume i j k * y j k) :=
      fun j k ↦ by
        simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        exact congrArg ((q j * β j) * y j k + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    simp_rw [hjk, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm) ?_
    have hki : ∀ j : J, (∑ k : K, ∑ i : I_c, α i * (q j * inst.expectedVolume i j k * y j k)) =
        ∑ i : I_c, ∑ k : K, α i * (q j * inst.expectedVolume i j k * y j k) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hki]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hβ : ∑ j : J, (q j * β j) * ∑ k : K, y j k ≤ ∑ j : J, q j * β j :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_right (mul_nonneg (hq j) (hd.2.2.2.2 j)) (hy.2.1 j)
  have hα : ∑ i : I_c, α i * ∑ j : J, ∑ k : K, q j * inst.expectedVolume i j k * y j k ≤
      ∑ i : I_c, inst.capacity i * α i :=
    Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (hy.2.2 i) (hd.2.2.2.1 i)).trans_eq (mul_comm _ _)
  exact h1.trans (h2.trans (h3.trans (hsplit.trans_le (by
    rw [lpRSDualObj_def]; exact add_le_add hβ hα))))

/-- Weak duality between `(LP-S)` and `(LP-S-D)`. -/
theorem lpSObj_le_lpSDualObj [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    {y : J → K → ℝ} {α : I_c → ℝ} {β : J → ℝ} {ρ : I_r → ℝ}
    (hy : inst.IsLPSFeasible y) (hd : inst.IsLPSDualFeasible α β ρ) :
    inst.lpSObj y ≤ inst.lpSDualObj α β :=
  inst.lpRSObj_le_lpRSDualObj (fun _ ↦ ENNReal.toReal_nonneg) hy hd

/-- Unconditional strong LP duality for `(LP-RS)` and `(LP-RS-D)`, producing optimal dual
multipliers `(α*, β*, ρ*)` with `∑ i, ρ* i = 1` and `β* j ∈ Set.Icc 0 inst.wMax`. -/
theorem exists_lpRSDual_optimal [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    {q : J → ℝ} (hq : ∀ j, 0 ≤ q j) :
    ∃ (α : I_c → ℝ) (β : J → ℝ) (ρ : I_r → ℝ),
      inst.IsLPRSDualFeasible α β ρ ∧ ∑ i : I_r, ρ i = 1 ∧
      (∀ j : J, β j ∈ Set.Icc 0 inst.wMax) ∧ inst.lpRSDualObj q α β = inst.lpRSVal q := by
  classical
  obtain ⟨y₀, hy₀, hy₀_obj⟩ := inst.exists_lpRS_optimal q
  have hval_nonneg : 0 ≤ inst.lpRSVal q :=
    hy₀_obj ▸ inst.lpRSObj_nonneg_of_isLPRSFeasible hq hy₀
  let A : Matrix ((I_r ⊕ I_c) ⊕ J) ((J × K) ⊕ Unit) ℝ := Matrix.of fun row col ↦
    match row, col with
    | .inl (.inl i), .inl (j, k) => q j * inst.expectedReward i j k
    | .inl (.inl _), .inr () => -1
    | .inl (.inr i), .inl (j, k) => -(q j * inst.expectedVolume i j k)
    | .inl (.inr _), .inr () => 0
    | .inr j, .inl (j', _) => if j' = j then (-1 : ℝ) else 0
    | .inr _, .inr () => 0
  let b : (I_r ⊕ I_c) ⊕ J → ℝ := Sum.elim (Sum.elim 0 (-inst.capacity)) (fun _ ↦ -1)
  let c : (J × K) ⊕ Unit → ℝ := Sum.elim 0 (fun _ ↦ -1)
  let z₀ : (J × K) ⊕ Unit → ℝ :=
    Sum.elim (fun p : J × K ↦ y₀ p.1 p.2) (fun _ ↦ inst.lpRSVal q)
  have hAz : ∀ z : (J × K) ⊕ Unit → ℝ,
      (∀ i : I_r, (A *ᵥ z) (.inl (.inl i)) =
        inst.lpRSReward q (fun j k ↦ z (.inl (j, k))) i - z (.inr ())) ∧
      (∀ i : I_c, (A *ᵥ z) (.inl (.inr i)) =
        -∑ j : J, ∑ k : K, q j * inst.expectedVolume i j k * z (.inl (j, k))) ∧
      (∀ j : J, (A *ᵥ z) (.inr j) = -∑ k : K, z (.inl (j, k))) := fun z ↦ by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        lpRSReward_def, sub_eq_add_neg]
    · simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    · simp only [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul]
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [hj'])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp [Finset.sum_neg_distrib]
  have hcz : ∀ z : (J × K) ⊕ Unit → ℝ, c ⬝ᵥ z = -z (.inr ()) := fun z ↦ by
    simp [c, dotProduct, Fintype.sum_sum_type]
  have hz₀_feas : LinearProgramming.IsIneqPrimalFeasible A b z₀ := by
    refine ⟨fun row ↦ ?_, fun col ↦ ?_⟩
    · rcases row with (i | i) | j
      · rw [(hAz z₀).1 i]
        change 0 ≤ inst.lpRSReward q y₀ i - inst.lpRSVal q
        rw [← hy₀_obj, lpRSObj_def, sub_nonneg]
        exact Finset.inf'_le (inst.lpRSReward q y₀) (Finset.mem_univ i)
      · rw [(hAz z₀).2.1 i]
        exact neg_le_neg (hy₀.2.2 i)
      · rw [(hAz z₀).2.2 j]
        exact neg_le_neg (hy₀.2.1 j)
    · rcases col with ⟨j, k⟩ | ⟨⟩
      · exact hy₀.1 j k
      · exact hval_nonneg
  have hz₀_opt : LinearProgramming.IsIneqPrimalOptimal A b c z₀ := by
    refine ⟨hz₀_feas, fun z' hz' ↦ ?_⟩
    have hy' : inst.IsLPRSFeasible q (fun j k ↦ z' (.inl (j, k))) := by
      refine ⟨fun j k ↦ hz'.nonneg (.inl (j, k)), fun j ↦ ?_, fun i ↦ ?_⟩
      · have hj := hz'.le_mulVec (.inr j); rw [(hAz z').2.2 j] at hj
        change -1 ≤ -∑ k : K, z' (.inl (j, k)) at hj; linarith
      · have hi := hz'.le_mulVec (.inl (.inr i)); rw [(hAz z').2.1 i] at hi
        change -inst.capacity i ≤ _ at hi; linarith
    have hlam : z' (.inr ()) ≤ inst.lpRSVal q := by
      have hle_obj : z' (.inr ()) ≤ inst.lpRSObj q (fun j k ↦ z' (.inl (j, k))) := by
        rw [lpRSObj_def, Finset.le_inf'_iff Finset.univ_nonempty]
        intro i _
        have hi := hz'.le_mulVec (.inl (.inl i)); rw [(hAz z').1 i] at hi
        change 0 ≤ _ at hi; linarith
      exact hle_obj.trans (inst.lpRSObj_le_lpRSVal hy')
    rw [hcz z₀, hcz z']; exact neg_le_neg hlam
  obtain ⟨u, hu_opt, hu_eq⟩ :=
    LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hz₀_opt
  let ρ₀ : I_r → ℝ := fun i ↦ u (.inl (.inl i))
  let α₀ : I_c → ℝ := fun i ↦ u (.inl (.inr i))
  let μ₀ : J → ℝ := fun j ↦ u (.inr j)
  have hsum_ρ₀ : 1 ≤ ∑ i : I_r, ρ₀ i := by
    have hcol := hu_opt.isIneqDualFeasible.le (.inr ())
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
      neg_one_mul, Finset.sum_neg_distrib] at hcol
    change -∑ i : I_r, ρ₀ i ≤ -1 at hcol; linarith
  let s : ℝ := ∑ i : I_r, ρ₀ i
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hsum_ρ₀
  let ρ : I_r → ℝ := fun i ↦ ρ₀ i / s
  let α : I_c → ℝ := fun i ↦ α₀ i / s
  let μ : J → ℝ := fun j ↦ μ₀ j / s
  let β' : J → ℝ := fun j ↦ if q j = 0 then inst.wMax else min (μ j / q j) inst.wMax
  have hsum_ρ : ∑ i : I_r, ρ i = 1 := by simp only [ρ, ← Finset.sum_div, s, div_self hs_pos.ne']
  have hρ_nonneg : ∀ i, 0 ≤ ρ i := fun i ↦
    div_nonneg (hu_opt.isIneqDualFeasible.nonneg (.inl (.inl i))) hs_pos.le
  have hα_nonneg : ∀ i, 0 ≤ α i := fun i ↦
    div_nonneg (hu_opt.isIneqDualFeasible.nonneg (.inl (.inr i))) hs_pos.le
  have hμ_nonneg : ∀ j, 0 ≤ μ j := fun j ↦
    div_nonneg (hu_opt.isIneqDualFeasible.nonneg (.inr j)) hs_pos.le
  have hβ_mem : ∀ j, β' j ∈ Set.Icc 0 inst.wMax := fun j ↦ by
    dsimp only [β']; split_ifs with hqj
    · exact ⟨hreg.wMax_nonneg, le_rfl⟩
    · exact ⟨le_min (div_nonneg (hμ_nonneg j) (hq j)) hreg.wMax_nonneg, min_le_right _ _⟩
  have hdual₀ : ∀ j k,
      0 ≤ μ₀ j + q j * ∑ i : I_c, inst.expectedVolume i j k * α₀ i -
        q j * ∑ i : I_r, inst.expectedReward i j k * ρ₀ i := fun j k ↦ by
    have hcol := hu_opt.isIneqDualFeasible.le (.inl (j, k))
    simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply, neg_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_neg_distrib] at hcol
    change (∑ i : I_r, q j * inst.expectedReward i j k * ρ₀ i) +
      -(∑ i : I_c, q j * inst.expectedVolume i j k * α₀ i) + -μ₀ j ≤ 0 at hcol
    simp_rw [Finset.mul_sum, ← mul_assoc]; linarith
  have hfeas : inst.IsLPRSDualFeasible α β' ρ := by
    refine ⟨fun j k ↦ ?_, hsum_ρ.ge, hρ_nonneg, hα_nonneg, fun j ↦ (hβ_mem j).1⟩
    have hrew_le : ∑ i : I_r, inst.expectedReward i j k * ρ i ≤ inst.wMax :=
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (inst.expectedReward_le_wMax i j k) (hρ_nonneg i)).trans
        (by rw [← Finset.mul_sum, hsum_ρ, mul_one])
    have hvol_nonneg : 0 ≤ ∑ i : I_c, inst.expectedVolume i j k * α i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (inst.expectedVolume_nonneg i j k) (hα_nonneg i)
    dsimp only [β']; split_ifs with hqj
    · linarith
    · have hqj_pos : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm hqj)
      rcases le_total inst.wMax (μ j / q j) with hle | hle
      · rw [min_eq_right hle]; linarith
      · rw [min_eq_left hle]
        have hs_eq : (μ₀ j + q j * ∑ i : I_c, inst.expectedVolume i j k * α₀ i -
            q j * ∑ i : I_r, inst.expectedReward i j k * ρ₀ i) / s =
            μ j + q j * ∑ i : I_c, inst.expectedVolume i j k * α i -
              q j * ∑ i : I_r, inst.expectedReward i j k * ρ i := by
          simp only [μ, α, ρ, Finset.mul_sum, sub_div, add_div, Finset.sum_div]
          simp_rw [mul_div_assoc]
        have hdiv_q := div_nonneg (hs_eq ▸ div_nonneg (hdual₀ j k) hs_pos.le) hqj_pos.le
        rw [sub_div, add_div, mul_div_cancel_left₀ _ hqj_pos.ne',
          mul_div_cancel_left₀ _ hqj_pos.ne'] at hdiv_q
        exact hdiv_q
  have hobj_le : inst.lpRSDualObj q α β' ≤ inst.lpRSVal q := by
    have hbu : b ⬝ᵥ u = -(∑ j : J, μ₀ j + ∑ i : I_c, inst.capacity i * α₀ i) := by
      simp only [b, μ₀, α₀, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, Pi.neg_apply, zero_mul, Finset.sum_const_zero, zero_add, neg_mul,
        Finset.sum_neg_distrib, one_mul]
      rw [neg_add, add_comm]
    have heq_sum : ∑ j : J, μ₀ j + ∑ i : I_c, inst.capacity i * α₀ i = inst.lpRSVal q := by
      rw [hcz z₀] at hu_eq; change b ⬝ᵥ u = -inst.lpRSVal q at hu_eq; linarith
    have hμ_le : ∀ j : J, q j * β' j ≤ μ j := fun j ↦ by
      dsimp only [β']; split_ifs with hqj
      · simpa [hqj] using hμ_nonneg j
      · have hqj_pos : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm hqj)
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hqj_pos.le).trans_eq
          (mul_div_cancel₀ _ hqj_pos.ne')
    calc
      inst.lpRSDualObj q α β'
        ≤ ∑ j : J, μ j + ∑ i : I_c, inst.capacity i * α i :=
          add_le_add (Finset.sum_le_sum fun j _ ↦ hμ_le j) le_rfl
      _ = (∑ j : J, μ₀ j + ∑ i : I_c, inst.capacity i * α₀ i) / s := by
          simp only [μ, α, ← Finset.sum_div]
          rw [add_div]; congr 1; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = inst.lpRSVal q / s := by rw [heq_sum]
      _ ≤ inst.lpRSVal q := div_le_self hval_nonneg hsum_ρ₀
  exact ⟨α, β', ρ, hfeas, hsum_ρ, hβ_mem,
    le_antisymm hobj_le (hy₀_obj ▸ inst.lpRSObj_le_lpRSDualObj hq hy₀ hfeas)⟩

/-- Unconditional strong LP duality for `(LP-S)` and `(LP-S-D)`. -/
theorem exists_lpSDual_optimal [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] :
    ∃ (α : I_c → ℝ) (β : J → ℝ) (ρ : I_r → ℝ),
      inst.IsLPSDualFeasible α β ρ ∧ ∑ i : I_r, ρ i = 1 ∧
      (∀ j : J, β j ∈ Set.Icc 0 inst.wMax) ∧ inst.lpSDualObj α β = inst.lpSVal :=
  inst.exists_lpRSDual_optimal fun _ ↦ ENNReal.toReal_nonneg

end DualLPs

/-! ### Expected vs. Steady-State Benchmark Comparison -/

section Benchmark2

variable {I_r I_c J K : Type*} [Fintype J] [Fintype K]

/-- For every horizon `T ≥ 1`, `inst.lpSVal ≤ inst.lpEVal T`. -/
theorem lpSVal_le_lpEVal [Fintype I_r] [Nonempty I_r]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] {T : ℕ} (hT : 1 ≤ T) :
    inst.lpSVal ≤ inst.lpEVal T := by
  obtain ⟨y, hy, hy_obj⟩ := inst.exists_lpS_optimal
  let x : ℕ → J → K → ℝ := fun _ j k ↦ y j k
  have hx : inst.IsLPEFeasible T x := by
    refine ⟨fun _ _ j k ↦ hy.1 j k, fun _ _ j ↦ hy.2.1 j, fun i t _ ↦ ?_⟩
    have hswap : ∑ τ ∈ Finset.range (t + 1), ∑ j : J, ∑ k : K,
        (inst.arrivalProb j).toReal * inst.activeUsageProb i j k (t - τ + 1) * x τ j k =
        ∑ j : J, ∑ k : K, (inst.arrivalProb j).toReal *
          (∑ τ ∈ Finset.range (t + 1), inst.activeUsageProb i j k (t - τ + 1)) * y j k := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [x]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    have hlag : ∀ j k, ∑ τ ∈ Finset.range (t + 1), inst.activeUsageProb i j k (t - τ + 1) ≤
        inst.expectedVolume i j k := fun j k ↦ by
      have heq : ∑ τ ∈ Finset.range (t + 1), inst.activeUsageProb i j k (t - τ + 1) =
          ∑ lag ∈ Finset.Icc 1 (t + 1), inst.activeUsageProb i j k lag := by
        rw [← Finset.sum_range_reflect (fun τ ↦ inst.activeUsageProb i j k (t - τ + 1)) (t + 1)]
        change _ = ∑ lag ∈ Finset.Ico 1 (t + 2), inst.activeUsageProb i j k lag
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun m hm ↦
          congrArg (inst.activeUsageProb i j k) (by have := Finset.mem_range.mp hm; omega)
      exact heq ▸ inst.sum_activeUsageProb_range_le_expectedVolume i j k (t + 1)
    rw [hswap]
    exact (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hlag j k) ENNReal.toReal_nonneg) (hy.1 j k)).trans (hy.2.2 i)
  have hobj : inst.lpEObj T x = inst.lpSObj y := by
    have hTne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
    simp only [lpEObj_def, lpSObj_eq_lpRSObj, lpRSObj_def]
    refine congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun i ↦ ?_)
    rw [lpEReward_def, lpRSReward_def]
    simp only [x, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hTne]
  exact (hy_obj ▸ hobj ▸ inst.lpEObj_le_lpEVal hx)

/-- **Lemma `lem:benchmark2` (`iMWU_v7.tex`, lines 522–524, 812–877)**:
For every horizon `T : ℕ`,
`T * lpEVal T - dMax * wMax ≤ T * lpSVal ≤ T * lpEVal T`. -/
theorem benchmark2_ineq [Fintype I_r] [Nonempty I_r] [Finite I_c]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (T : ℕ) :
    (T : ℝ) * inst.lpEVal T - (inst.dMax : ℝ) * inst.wMax ≤ (T : ℝ) * inst.lpSVal ∧
      (T : ℝ) * inst.lpSVal ≤ (T : ℝ) * inst.lpEVal T := by
  have : Fintype I_c := Fintype.ofFinite I_c
  refine ⟨?_, ?_⟩
  · by_cases hTd : T ≤ inst.dMax
    · have h1 : (T : ℝ) * inst.lpEVal T ≤ (inst.dMax : ℝ) * inst.wMax :=
        mul_le_mul (Nat.cast_le.mpr hTd) (inst.lpEVal_le_wMax T) (inst.lpEVal_nonneg T)
          (Nat.cast_nonneg _)
      have h2 : 0 ≤ (T : ℝ) * inst.lpSVal := mul_nonneg (Nat.cast_nonneg _) inst.lpSVal_nonneg
      linarith
    · have hdT : inst.dMax < T := Nat.lt_of_not_ge hTd
      have hT : 1 ≤ T := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hdT)
      have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      obtain ⟨αs, βs, ρs, hd_s, hsum_ρ, hβ_mem, hobj_s⟩ := inst.exists_lpSDual_optimal
      let αbar : I_c → ℕ → ℝ := fun i _ ↦ αs i / (T : ℝ)
      let βbar : J → ℕ → ℝ := fun j t ↦
        if t + inst.dMax ≤ T then βs j / (T : ℝ) else inst.wMax / (T : ℝ)
      let ρbar : I_r → ℝ := fun i ↦ ρs i / (T : ℝ)
      have hbar_feas : inst.IsLPEDFeasible T αbar βbar ρbar := by
        refine ⟨fun j k t _ ↦ ?_, ?_, fun i ↦ div_nonneg (hd_s.2.2.1 i) hTpos.le,
          fun i _ _ ↦ div_nonneg (hd_s.2.2.2.1 i) hTpos.le, fun j t _ ↦ ?_⟩
        · by_cases htd : t + inst.dMax ≤ T
          · have hact : ∀ i : I_c, ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
                inst.activeUsageProb i j k (τ - t + 1) * αbar i τ =
                inst.expectedVolume i j k * (αs i / (T : ℝ)) := fun i ↦ by
              rw [min_eq_left htd, ← Finset.sum_mul, Finset.sum_Ico_eq_sum_range,
                add_tsub_cancel_left]
              rw [← inst.sum_activeUsageProb_eq_expectedVolume i j k]
              change (∑ m ∈ Finset.range inst.dMax,
                  inst.activeUsageProb i j k (t + m - t + 1)) * _ =
                (∑ lag ∈ Finset.Ico 1 (inst.dMax + 1), inst.activeUsageProb i j k lag) * _
              rw [Finset.sum_Ico_eq_sum_range]
              congr 1; exact Finset.sum_congr rfl fun m _ ↦
                congrArg (inst.activeUsageProb i j k) (by omega)
            simp only [βbar, htd, ↓reduceIte, hact, ρbar]
            have hscale : βs j / (T : ℝ) +
                (∑ i : I_c, inst.expectedVolume i j k * (αs i / (T : ℝ))) -
                (∑ i : I_r, inst.expectedReward i j k * (ρs i / (T : ℝ))) =
                (βs j + ∑ i : I_c, inst.expectedVolume i j k * αs i -
                  ∑ i : I_r, inst.expectedReward i j k * ρs i) / (T : ℝ) := by
              simp only [sub_div, add_div, Finset.sum_div]; simp_rw [mul_div_assoc]
            exact hscale ▸ div_nonneg (hd_s.1 j k) hTpos.le
          · simp only [βbar, htd, ↓reduceIte]
            have hα_nonneg : 0 ≤ ∑ i : I_c, ∑ τ ∈ Finset.Ico t (min (t + inst.dMax) T),
                inst.activeUsageProb i j k (τ - t + 1) * αbar i τ :=
              Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun τ _ ↦
                mul_nonneg (inst.activeUsageProb_nonneg i j k _)
                  (div_nonneg (hd_s.2.2.2.1 i) hTpos.le)
            have hrew_le : ∑ i : I_r, inst.expectedReward i j k * ρbar i ≤ inst.wMax / (T : ℝ) := by
              calc
                ∑ i : I_r, inst.expectedReward i j k * (ρs i / (T : ℝ))
                  ≤ ∑ i : I_r, inst.wMax * (ρs i / (T : ℝ)) :=
                    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
                      (inst.expectedReward_le_wMax i j k) (div_nonneg (hd_s.2.2.1 i) hTpos.le)
                _ = (inst.wMax / (T : ℝ)) * ∑ i : I_r, ρs i := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
                _ = inst.wMax / (T : ℝ) := by rw [hsum_ρ, mul_one]
            linarith
        · simp only [ρbar, ← Finset.sum_div, hsum_ρ, mul_div_cancel₀ _ hTpos.ne', le_rfl]
        · dsimp only [βbar]; split_ifs
          · exact div_nonneg (hβ_mem j).1 hTpos.le
          · exact div_nonneg AllocationInstance.IsRegular.wMax_nonneg hTpos.le
      obtain ⟨x, hx, hx_obj⟩ := inst.exists_lpE_optimal T
      have hweak : inst.lpEVal T ≤ inst.lpEDObj T αbar βbar :=
        hx_obj ▸ inst.lpEObj_le_lpEDObj hT hx hbar_feas
      have htail_card : ((Finset.range T).filter (fun t ↦ ¬ t + inst.dMax ≤ T)).card ≤
          inst.dMax := by
        have hsub : (Finset.range T).filter (fun t ↦ ¬ t + inst.dMax ≤ T) ⊆
            Finset.Ico (T - inst.dMax) T := fun t ht ↦ by
          simp only [Finset.mem_filter, Finset.mem_range, not_le] at ht
          simp only [Finset.mem_Ico]; omega
        exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Ico]; omega)
      have hβ_sum : ∑ t ∈ Finset.range T, ∑ j : J, (inst.arrivalProb j).toReal * βbar j t ≤
          (∑ j : J, (inst.arrivalProb j).toReal * βs j) +
            (inst.dMax : ℝ) * inst.wMax / (T : ℝ) := by
        have hpt : ∀ t ∈ Finset.range T,
            ∑ j : J, (inst.arrivalProb j).toReal * βbar j t ≤
              (∑ j : J, (inst.arrivalProb j).toReal * βs j) / (T : ℝ) +
                if t + inst.dMax ≤ T then 0 else inst.wMax / (T : ℝ) := fun t _ ↦ by
          by_cases htd : t + inst.dMax ≤ T
          · simp only [βbar, htd, ↓reduceIte, add_zero, Finset.sum_div]
            exact (Finset.sum_congr rfl fun j _ ↦ by ring).le
          · simp only [βbar, htd, ↓reduceIte]
            have h1 : ∑ j : J, (inst.arrivalProb j).toReal * (inst.wMax / (T : ℝ)) =
                inst.wMax / (T : ℝ) := by
              rw [← Finset.sum_mul, inst.arrivalProb.sum_toReal_eq_one, one_mul]
            have h2 : 0 ≤ (∑ j : J, (inst.arrivalProb j).toReal * βs j) / (T : ℝ) :=
              div_nonneg (Finset.sum_nonneg fun j _ ↦
                mul_nonneg ENNReal.toReal_nonneg (hβ_mem j).1) hTpos.le
            linarith
        have hsum1 : ∑ t ∈ Finset.range T,
            (∑ j : J, (inst.arrivalProb j).toReal * βs j) / (T : ℝ) =
            ∑ j : J, (inst.arrivalProb j).toReal * βs j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne']
        have hsum2 : ∑ t ∈ Finset.range T,
            (if t + inst.dMax ≤ T then (0 : ℝ) else inst.wMax / (T : ℝ)) ≤
            (inst.dMax : ℝ) * inst.wMax / (T : ℝ) := by
          calc
            _ = (((Finset.range T).filter (fun t ↦ ¬ t + inst.dMax ≤ T)).card : ℝ) *
                  (inst.wMax / (T : ℝ)) := by
                simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
                  nsmul_eq_mul]
            _ ≤ (inst.dMax : ℝ) * (inst.wMax / (T : ℝ)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr htail_card)
                  (div_nonneg AllocationInstance.IsRegular.wMax_nonneg hTpos.le)
            _ = (inst.dMax : ℝ) * inst.wMax / (T : ℝ) := (mul_div_assoc _ _ _).symm
        calc
          ∑ t ∈ Finset.range T, ∑ j : J, (inst.arrivalProb j).toReal * βbar j t
            ≤ ∑ t ∈ Finset.range T,
                ((∑ j : J, (inst.arrivalProb j).toReal * βs j) / (T : ℝ) +
                  if t + inst.dMax ≤ T then 0 else inst.wMax / (T : ℝ)) :=
              Finset.sum_le_sum hpt
          _ = (∑ j : J, (inst.arrivalProb j).toReal * βs j) + ∑ t ∈ Finset.range T,
                (if t + inst.dMax ≤ T then (0 : ℝ) else inst.wMax / (T : ℝ)) := by
              rw [Finset.sum_add_distrib, hsum1]
          _ ≤ _ := add_le_add le_rfl hsum2
      have hα_sum : ∑ t ∈ Finset.range T, ∑ i : I_c, inst.capacity i * αbar i t =
          ∑ i : I_c, inst.capacity i * αs i := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [αbar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [mul_left_comm, mul_div_cancel₀ _ hTpos.ne']
      have hobj_bound : inst.lpEDObj T αbar βbar ≤
          inst.lpSVal + (inst.dMax : ℝ) * inst.wMax / (T : ℝ) := by
        rw [lpEDObj_def, Finset.sum_add_distrib, hα_sum, ← hobj_s, lpSDualObj_eq_lpRSDualObj,
          lpRSDualObj_def]
        linarith [hβ_sum]
      have hmul := mul_le_mul_of_nonneg_left (hweak.trans hobj_bound) hTpos.le
      rw [mul_add, mul_div_cancel₀ _ hTpos.ne'] at hmul; linarith
  · rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp
    · exact mul_le_mul_of_nonneg_left (inst.lpSVal_le_lpEVal hT) (Nat.cast_nonneg T)

/-- Time-averaged form of `benchmark2_ineq` for horizons `1 ≤ T`. -/
theorem lpEVal_sub_div_le_lpSVal [Fintype I_r] [Nonempty I_r] [Finite I_c]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] {T : ℕ} (hT : 1 ≤ T) :
    inst.lpEVal T - (inst.dMax : ℝ) * inst.wMax / (T : ℝ) ≤ inst.lpSVal ∧
      inst.lpSVal ≤ inst.lpEVal T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨?_, inst.lpSVal_le_lpEVal hT⟩
  have hdiv := div_le_div_of_nonneg_right (inst.benchmark2_ineq T).1 hTpos.le
  rw [sub_div, mul_div_cancel_left₀ _ hTpos.ne', mul_div_cancel_left₀ _ hTpos.ne'] at hdiv
  exact hdiv

end Benchmark2

end AllocationInstance

/-! ### Deterministic `d / 8` Separation Instance (`iMWU_v7.tex`, line 525) -/

section GapWitness

open AllocationInstance

private lemma inf'_unit {f : Unit → ℝ} : Finset.univ.inf' Finset.univ_nonempty f = f () :=
  le_antisymm (Finset.inf'_le f (Finset.mem_univ ()))
    ((Finset.le_inf'_iff Finset.univ_nonempty f).mpr fun () _ ↦ le_rfl)

/-- Deterministic `d / 8` separation instance (`iMWU_v7.tex`, line 525) with `d = 2 * m`:
one reward type, one resource of capacity `m`, customer type `0 = nullCustomer` with probability
`0`, active customer type `1` with probability `1`, null action `0`, action `1` yielding
`(3/4, 1, m)`, and action `2` yielding `(1, 1, 2 * m)`. -/
noncomputable def lpBenchmarkGapInstance (m : ℕ) :
    AllocationInstance Unit Unit (Fin 2) (Fin 3) where
  nullCustomer := 0
  nullAction := 0
  capacity := fun _ ↦ (m : ℝ)
  arrivalProb := PMF.ofFintype (fun j : Fin 2 ↦ if j = 1 then (1 : ℝ≥0∞) else 0) (by simp)
  outcomeDist j k :=
    if j = 1 ∧ k = 1 then Measure.dirac (fun _ ↦ 3 / 4, fun _ ↦ 1, fun _ ↦ m)
    else if j = 1 ∧ k = 2 then Measure.dirac (fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2 * m)
    else Measure.dirac (0, 0, 0)
  wMax := 1
  aMax := 1
  dMax := 2 * m

@[simp] theorem lpBenchmarkGapInstance_dMax (m : ℕ) : (lpBenchmarkGapInstance m).dMax = 2 * m := rfl
@[simp] theorem lpBenchmarkGapInstance_wMax (m : ℕ) : (lpBenchmarkGapInstance m).wMax = 1 := rfl
@[simp] theorem lpBenchmarkGapInstance_capacity (m : ℕ) (i : Unit) :
    (lpBenchmarkGapInstance m).capacity i = (m : ℝ) := rfl

private lemma lpBenchmarkGapInstance_arrivalProb (m : ℕ) (j : Fin 2) :
    (lpBenchmarkGapInstance m).arrivalProb j = if j = 1 then 1 else 0 := by
  simp [lpBenchmarkGapInstance]

/-- For every `m ≥ 1`, `lpBenchmarkGapInstance m` satisfies `AllocationInstance.IsRegular`. -/
theorem isRegular_lpBenchmarkGapInstance {m : ℕ} (hm : 1 ≤ m) :
    (lpBenchmarkGapInstance m).IsRegular where
  capacity_pos _ := by simp only [lpBenchmarkGapInstance_capacity]; exact Nat.cast_pos.mpr hm
  outcomeDist_prob j k := by dsimp [lpBenchmarkGapInstance]; split_ifs <;> infer_instance
  wMax_nonneg := by norm_num [lpBenchmarkGapInstance]
  aMax_nonneg := by norm_num [lpBenchmarkGapInstance]
  nullCustomer_zero k := by simp [lpBenchmarkGapInstance]
  nullAction_zero j := by simp [lpBenchmarkGapInstance]
  reward_mem_Icc j k i := by dsimp [lpBenchmarkGapInstance]; split_ifs <;> simp; norm_num
  usage_mem_Icc j k i := by dsimp [lpBenchmarkGapInstance]; split_ifs <;> simp
  duration_le j k i := by dsimp [lpBenchmarkGapInstance]; split_ifs <;> simp; omega

private lemma lpBenchmarkGap_expectedReward_11 (m : ℕ) :
    (lpBenchmarkGapInstance m).expectedReward () 1 1 = 3 / 4 := by
  rw [expectedReward_def]; simp only [lpBenchmarkGapInstance, Fin.isValue, true_and, ↓reduceIte]
  rw [integral_dirac' _ _ (measurable_outcome_reward ()).stronglyMeasurable]

private lemma lpBenchmarkGap_expectedReward_12 (m : ℕ) :
    (lpBenchmarkGapInstance m).expectedReward () 1 2 = 1 := by
  rw [expectedReward_def]
  simp only [lpBenchmarkGapInstance, Fin.isValue, Fin.reduceEq, true_and, ↓reduceIte]
  rw [integral_dirac' _ _ (measurable_outcome_reward ()).stronglyMeasurable]

private lemma lpBenchmarkGap_expectedVolume_11 (m : ℕ) :
    (lpBenchmarkGapInstance m).expectedVolume () 1 1 = (m : ℝ) := by
  rw [expectedVolume_def]; simp only [lpBenchmarkGapInstance, Fin.isValue, true_and, ↓reduceIte]
  have hmeas : Measurable (fun ω : Outcome Unit Unit ↦ ω.2.1 () * (ω.2.2 () : ℝ)) :=
    (measurable_outcome_usage ()).mul
      ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_outcome_duration ()))
  rw [integral_dirac' _ _ hmeas.stronglyMeasurable, one_mul]

private lemma lpBenchmarkGap_expectedVolume_12 (m : ℕ) :
    (lpBenchmarkGapInstance m).expectedVolume () 1 2 = 2 * (m : ℝ) := by
  rw [expectedVolume_def]
  simp only [lpBenchmarkGapInstance, Fin.isValue, Fin.reduceEq, true_and, ↓reduceIte]
  have hmeas : Measurable (fun ω : Outcome Unit Unit ↦ ω.2.1 () * (ω.2.2 () : ℝ)) :=
    (measurable_outcome_usage ()).mul
      ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_outcome_duration ()))
  rw [integral_dirac' _ _ hmeas.stronglyMeasurable, one_mul]; push_cast; rfl

private lemma lpBenchmarkGap_activeUsageProb_12 (m lag : ℕ) (hlag : lag ≤ 2 * m) :
    (lpBenchmarkGapInstance m).activeUsageProb () 1 2 lag = 1 := by
  rw [activeUsageProb_def]
  simp only [lpBenchmarkGapInstance, Fin.isValue, Fin.reduceEq, true_and, ↓reduceIte]
  have hmeas : Measurable (fun ω : Outcome Unit Unit ↦
      ω.2.1 () * (if lag ≤ ω.2.2 () then (1 : ℝ) else 0)) :=
    (measurable_outcome_usage ()).mul
      ((measurable_from_top (f := fun n : ℕ ↦
        if lag ≤ n then (1 : ℝ) else 0)).comp (measurable_outcome_duration ()))
  rw [integral_dirac' _ _ hmeas.stronglyMeasurable]; simp [hlag]

/-- At horizon `T = m ≥ 1`, `(LP-E)` achieves optimal value `1` on `lpBenchmarkGapInstance m`. -/
theorem lpEVal_lpBenchmarkGapInstance {m : ℕ} (hm : 1 ≤ m) :
    (lpBenchmarkGapInstance m).lpEVal m = 1 := by
  have : (lpBenchmarkGapInstance m).IsRegular := isRegular_lpBenchmarkGapInstance hm
  refine le_antisymm (by simpa using (lpBenchmarkGapInstance m).lpEVal_le_wMax m) ?_
  let x : ℕ → Fin 2 → Fin 3 → ℝ := fun _ j k ↦ if j = 1 ∧ k = 2 then 1 else 0
  have hx : (lpBenchmarkGapInstance m).IsLPEFeasible m x := by
    refine ⟨fun _ _ j k ↦ by dsimp [x]; split_ifs <;> norm_num, fun _ _ j ↦ ?_, fun _ t ht ↦ ?_⟩
    · fin_cases j <;> simp [x]
    · have ht_lt : t < m := Finset.mem_range.mp ht
      have hτ : ∀ τ ∈ Finset.range (t + 1), ∑ j : Fin 2, ∑ k : Fin 3,
          ((lpBenchmarkGapInstance m).arrivalProb j).toReal *
            (lpBenchmarkGapInstance m).activeUsageProb () j k (t - τ + 1) * x τ j k = 1 :=
        fun τ _ ↦ by
          simp [x, Fin.sum_univ_three, lpBenchmarkGapInstance_arrivalProb,
            lpBenchmarkGap_activeUsageProb_12 m (t - τ + 1) (by omega)]
      rw [Finset.sum_congr rfl hτ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        lpBenchmarkGapInstance_capacity]
      exact_mod_cast ht_lt
  have hobj : (lpBenchmarkGapInstance m).lpEObj m x = 1 := by
    rw [lpEObj_def, inf'_unit, lpEReward_def]
    have ht_eq : ∀ t ∈ Finset.range m, ∑ j : Fin 2, ∑ k : Fin 3,
        ((lpBenchmarkGapInstance m).arrivalProb j).toReal *
          (lpBenchmarkGapInstance m).expectedReward () j k * x t j k = 1 := fun _ _ ↦ by
      simp [x, Fin.sum_univ_three, lpBenchmarkGapInstance_arrivalProb,
        lpBenchmarkGap_expectedReward_12 m]
    rw [Finset.sum_congr rfl ht_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      div_self (Nat.cast_pos.mpr hm).ne']
  exact hobj ▸ (lpBenchmarkGapInstance m).lpEObj_le_lpEVal hx

/-- On `lpBenchmarkGapInstance m` (`m ≥ 1`), `(LP-S)` achieves optimal value `3 / 4`. -/
theorem lpSVal_lpBenchmarkGapInstance {m : ℕ} (hm : 1 ≤ m) :
    (lpBenchmarkGapInstance m).lpSVal = 3 / 4 := by
  have : (lpBenchmarkGapInstance m).IsRegular := isRegular_lpBenchmarkGapInstance hm
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h10_vol : (lpBenchmarkGapInstance m).expectedVolume () 1 0 = 0 :=
    (lpBenchmarkGapInstance m).expectedVolume_nullAction () 1
  have h10_rew : (lpBenchmarkGapInstance m).expectedReward () 1 0 = 0 :=
    (lpBenchmarkGapInstance m).expectedReward_nullAction () 1
  refine le_antisymm ?_ ?_
  · refine (lpBenchmarkGapInstance m).lpSVal_le_of_forall fun y hy ↦ ?_
    have hcap := hy.2.2 ()
    simp only [Fin.sum_univ_two, Fin.sum_univ_three, lpBenchmarkGapInstance_arrivalProb,
      Fin.isValue, ↓reduceIte, ENNReal.toReal_one, one_mul] at hcap
    have hcap' : (m : ℝ) * y 1 1 + (2 * (m : ℝ)) * y 1 2 ≤ (m : ℝ) := by
      simpa [h10_vol, lpBenchmarkGap_expectedVolume_11, lpBenchmarkGap_expectedVolume_12] using hcap
    have hdiv : y 1 1 + 2 * y 1 2 ≤ 1 := by nlinarith
    have hrew : (lpBenchmarkGapInstance m).lpSObj y = (3 / 4 : ℝ) * y 1 1 + y 1 2 := by
      rw [lpSObj_eq_lpRSObj, lpRSObj_def, inf'_unit, lpRSReward_def]
      simp [Fin.sum_univ_two, Fin.sum_univ_three, lpBenchmarkGapInstance_arrivalProb, h10_rew,
        lpBenchmarkGap_expectedReward_11 m, lpBenchmarkGap_expectedReward_12 m]
    rw [hrew]; linarith [hy.1 1 2]
  · let y : Fin 2 → Fin 3 → ℝ := fun j k ↦ if j = 1 ∧ k = 1 then 1 else 0
    have hy : (lpBenchmarkGapInstance m).IsLPSFeasible y := by
      refine ⟨fun j k ↦ by dsimp [y]; split_ifs <;> norm_num, fun j ↦ ?_, fun _ ↦ ?_⟩
      · fin_cases j <;> simp [y]
      · simp [y, Fin.sum_univ_three, lpBenchmarkGapInstance_arrivalProb,
          lpBenchmarkGap_expectedVolume_11 m]
    have hobj : (lpBenchmarkGapInstance m).lpSObj y = 3 / 4 := by
      rw [lpSObj_eq_lpRSObj, lpRSObj_def, inf'_unit, lpRSReward_def]
      simp [y, Fin.sum_univ_three, lpBenchmarkGapInstance_arrivalProb,
        lpBenchmarkGap_expectedReward_11 m]
    exact hobj ▸ (lpBenchmarkGapInstance m).lpSObj_le_lpSVal hy

/-- **Deterministic `d / 8` separation witness (`iMWU_v7.tex`, line 525)**:
With `d = 2 * m = inst.dMax` (`m ≥ 1`) and `T = m`,
`T * opt(LP-E) - T * opt(LP-S) = d / 8`. -/
theorem benchmark2_gap_witness {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (lpBenchmarkGapInstance m).lpEVal m -
      (m : ℝ) * (lpBenchmarkGapInstance m).lpSVal =
      ((lpBenchmarkGapInstance m).dMax : ℝ) / 8 := by
  rw [lpEVal_lpBenchmarkGapInstance hm, lpSVal_lpBenchmarkGapInstance hm,
    lpBenchmarkGapInstance_dMax]
  push_cast; ring

end GapWitness

end Papers.arxiv_2212_02855
