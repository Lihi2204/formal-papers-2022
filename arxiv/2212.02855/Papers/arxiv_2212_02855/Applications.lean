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

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2212_02855.Model
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import all Papers.arxiv_2212_02855.Model
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Reusable Resource Allocation Applications: Admission Control and MNL Assortment Planning

This module formalizes the KPI target scaling reduction (Section 3.1, lines 310–314), admission
control and assortment planning applications (Section 3.2, lines 338–361), and the 3-objective
multinomial logit (MNL) assortment experiment and Davis–Gallego–Topaloglu linear program
equivalence (Section 6, lines 644–689) of Zhang and Cheung (`arXiv:2212.02855v1`, `iMWU_v7.tex`),
under standard Lean axioms.

## Main declarations

- **KPI target scaling**: `kpiScaledOutcome`, `kpiScaledStep`, `kpiScaledPath`,
  `kpiScaledInstance`, `kpiScaledInstance_isRegular`, `kpiScaledStep_measure`,
  `kpiScaledPath_measure`, `kpiScaled_isNonAnticipatory`, `kpiScaled_isIPCFeasible_iff`,
  `kpiScaled_reward_prob_eq`, `kpiScaled_reward_equiv`.
- **Admission control**: `admissionControlInstance`, `admissionControlInstance_isRegular`,
  `oracleObjective`, `admissionControl_oracle_iff`, `admissionControl_oracle_decide`,
  `admissionControlWitness_repairedAssCap`, `admissionControlWitness_expectedVolume`.
- **MNL choice & correlated assortment model**: `mnlChoiceProb`, `mnlNoPurchaseProb`,
  `mnlChoiceProb_nonneg`, `mnlChoiceProb_le_one`, `mnlNoPurchaseProb_pos`,
  `sum_mnlChoiceProb_add_noPurchase_eq_one`, `mnlChoicePMF`, `assortmentOutcome`,
  `assortmentStepMeasure`, `assortmentStepMeasure_expectedUsage`,
  `assortmentStepMeasure_expectedDuration`, `assortmentStepMeasure_expectedVolume`,
  `assortmentStepMeasure_expectedReward`, `assortmentInstance`, `assortmentInstance_isRegular`,
  `assortment_expectedUsage`, `assortment_expectedDuration`, `assortment_expectedVolume`,
  `assortment_expectedReward`.
- **Section 6 KPI partition & Davis–Gallego–Topaloglu MNL LP**: `section6RewardMat`, `kpiCatSigma`,
  `kpiCatWeight`, `section6_oracle_eq`, `IsMNLCardinalityLPFeasible`, `mnlLPObj`, `mnlLPVec`,
  `mnlLPVec_feasible`, `mnlLP_objective_eq`, `mnlLP_exists_assortment_ge`,
  `mnlLP_val_eq_oracle_val`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2212_02855

private lemma ae_dirac_outcome_zero {I_r I_c : Type*} [Countable I_r] [Countable I_c] :
    ∀ᵐ ω : Outcome I_r I_c ∂Measure.dirac (0, 0, 0),
      (∀ i, ω.1 i = 0) ∧ (∀ i, ω.2.1 i = 0) ∧ (∀ i, ω.2.2 i = 0) := by
  have hs : MeasurableSet {ω : Outcome I_r I_c |
      (∀ i, ω.1 i = 0) ∧ (∀ i, ω.2.1 i = 0) ∧ (∀ i, ω.2.2 i = 0)} := by
    have heq : {ω : Outcome I_r I_c |
          (∀ i, ω.1 i = 0) ∧ (∀ i, ω.2.1 i = 0) ∧ (∀ i, ω.2.2 i = 0)} =
        (⋂ i : I_r, (fun ω : Outcome I_r I_c ↦ ω.1 i) ⁻¹' {0}) ∩
          (⋂ i : I_c, (fun ω : Outcome I_r I_c ↦ ω.2.1 i) ⁻¹' {0}) ∩
          (⋂ i : I_c, (fun ω : Outcome I_r I_c ↦ ω.2.2 i) ⁻¹' {0}) := by
      ext ω; simp [Set.mem_iInter, and_assoc]
    rw [heq]
    exact ((MeasurableSet.iInter fun i ↦
        (measurableSet_singleton 0).preimage (measurable_outcome_reward i)).inter
      (MeasurableSet.iInter fun i ↦
        (measurableSet_singleton 0).preimage (measurable_outcome_usage i))).inter
      (MeasurableSet.iInter fun i ↦
        (measurableSet_singleton 0).preimage (measurable_outcome_duration i))
  exact (ae_dirac_iff hs).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-! ### Section 3.1: KPI Target Scaling Reduction -/

section KPIScaling

variable {I_r I_c J K : Type*}

/-- Rescale realized reward coordinates of an outcome by KPI target parameters `σ : I_r → ℝ`. -/
noncomputable def kpiScaledOutcome (σ : I_r → ℝ) (ω : Outcome I_r I_c) : Outcome I_r I_c :=
  (fun i ↦ ω.1 i / σ i, ω.2.1, ω.2.2)

theorem kpiScaledOutcome_def (σ : I_r → ℝ) (ω : Outcome I_r I_c) :
    kpiScaledOutcome σ ω = (fun i ↦ ω.1 i / σ i, ω.2.1, ω.2.2) := rfl

@[simp, grind =] theorem kpiScaledOutcome_fst (σ : I_r → ℝ) (ω : Outcome I_r I_c) (i : I_r) :
    (kpiScaledOutcome σ ω).1 i = ω.1 i / σ i := rfl

@[simp, grind =] theorem kpiScaledOutcome_usage (σ : I_r → ℝ) (ω : Outcome I_r I_c) :
    (kpiScaledOutcome σ ω).2.1 = ω.2.1 := rfl

@[simp, grind =] theorem kpiScaledOutcome_duration (σ : I_r → ℝ) (ω : Outcome I_r I_c) :
    (kpiScaledOutcome σ ω).2.2 = ω.2.2 := rfl

@[fun_prop] theorem measurable_kpiScaledOutcome (σ : I_r → ℝ) :
    Measurable (kpiScaledOutcome (I_c := I_c) σ) :=
  (measurable_pi_iff.mpr fun i ↦ (measurable_outcome_reward i).div_const (σ i)).prodMk
    measurable_snd

/-- Measurable equivalence induced by nonzero KPI target scaling `σ`. -/
noncomputable def kpiScaledOutcomeEquiv (σ : I_r → ℝ) (hσ : ∀ i, σ i ≠ 0) :
    Outcome I_r I_c ≃ᵐ Outcome I_r I_c where
  toFun := kpiScaledOutcome σ
  invFun ω := (fun i ↦ ω.1 i * σ i, ω.2.1, ω.2.2)
  left_inv ω := by
    ext i
    · simp [kpiScaledOutcome_def, div_mul_cancel₀ _ (hσ i)]
    · rfl
    · rfl
  right_inv ω := by
    ext i
    · simp [kpiScaledOutcome_def, mul_div_cancel_right₀ _ (hσ i)]
    · rfl
    · rfl
  measurable_toFun := measurable_kpiScaledOutcome σ
  measurable_invFun :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_outcome_reward i).mul_const (σ i)).prodMk
      measurable_snd

/-- Pushforward of a single-step sample under KPI target scaling `σ`. -/
noncomputable def kpiScaledStep (σ : I_r → ℝ) (x : StepSample I_r I_c J K) :
    StepSample I_r I_c J K :=
  (x.1, fun p ↦ kpiScaledOutcome σ (x.2.1 p), x.2.2)

theorem kpiScaledStep_def (σ : I_r → ℝ) (x : StepSample I_r I_c J K) :
    kpiScaledStep σ x = (x.1, fun p ↦ kpiScaledOutcome σ (x.2.1 p), x.2.2) := rfl

@[fun_prop] theorem measurable_kpiScaledStep [MeasurableSpace J] (σ : I_r → ℝ) :
    Measurable (kpiScaledStep (I_c := I_c) (J := J) (K := K) σ) :=
  measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun p ↦ (measurable_kpiScaledOutcome σ).comp
      ((measurable_pi_apply (X := fun _ : J × K ↦ Outcome I_r I_c) p).comp
        (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))

/-- Pushforward of an infinite-horizon sample path under KPI target scaling `σ`. -/
noncomputable def kpiScaledPath (σ : I_r → ℝ) (ω : SamplePath I_r I_c J K) :
    SamplePath I_r I_c J K :=
  fun t ↦ kpiScaledStep σ (ω t)

theorem kpiScaledPath_def (σ : I_r → ℝ) (ω : SamplePath I_r I_c J K) (t : ℕ) :
    kpiScaledPath σ ω t = kpiScaledStep σ (ω t) := rfl

@[fun_prop] theorem measurable_kpiScaledPath [MeasurableSpace J] (σ : I_r → ℝ) :
    Measurable (kpiScaledPath (I_c := I_c) (J := J) (K := K) σ) :=
  measurable_pi_iff.mpr fun t ↦ (measurable_kpiScaledStep σ).comp (measurable_pi_apply t)

/-- KPI-normalized `AllocationInstance` whose rewards equal $W'_{ijk} / \sigma_i$. -/
@[simps] noncomputable def kpiScaledInstance (inst : AllocationInstance I_r I_c J K)
    (σ : I_r → ℝ) (wMax' : ℝ) : AllocationInstance I_r I_c J K where
  nullCustomer := inst.nullCustomer
  nullAction := inst.nullAction
  capacity := inst.capacity
  arrivalProb := inst.arrivalProb
  outcomeDist j k := (inst.outcomeDist j k).map (kpiScaledOutcome σ)
  wMax := wMax'
  aMax := inst.aMax
  dMax := inst.dMax

/-- Scaling a regular instance by positive KPI targets `σ` preserves regularity. -/
theorem kpiScaledInstance_isRegular [Nonempty I_r] (inst : AllocationInstance I_r I_c J K)
    [hreg : inst.IsRegular] (σ : I_r → ℝ) (wMax' : ℝ)
    (hσ : ∀ i, 0 < σ i) (hwMax : ∀ i, inst.wMax / σ i ≤ wMax') :
    (kpiScaledInstance inst σ wMax').IsRegular where
  capacity_pos := hreg.capacity_pos
  outcomeDist_prob j k :=
    (Measure.isProbabilityMeasure_map_iff (measurable_kpiScaledOutcome σ).aemeasurable).mpr
      inferInstance
  wMax_nonneg :=
    let i₀ : I_r := Classical.arbitrary I_r
    (div_nonneg hreg.wMax_nonneg (hσ i₀).le).trans (hwMax i₀)
  aMax_nonneg := hreg.aMax_nonneg
  nullCustomer_zero k := by
    let e := kpiScaledOutcomeEquiv (I_c := I_c) σ fun i ↦ (hσ i).ne'
    change ∀ᵐ ω ∂((inst.outcomeDist inst.nullCustomer k).map e), _
    rw [e.measurableEmbedding.ae_map_iff]
    exact (hreg.nullCustomer_zero k).mono fun ω hω ↦
      ⟨fun i ↦ by change ω.1 i / σ i = 0; simp [hω.1 i], hω.2.1, hω.2.2⟩
  nullAction_zero j := by
    let e := kpiScaledOutcomeEquiv (I_c := I_c) σ fun i ↦ (hσ i).ne'
    change ∀ᵐ ω ∂((inst.outcomeDist j inst.nullAction).map e), _
    rw [e.measurableEmbedding.ae_map_iff]
    exact (hreg.nullAction_zero j).mono fun ω hω ↦
      ⟨fun i ↦ by change ω.1 i / σ i = 0; simp [hω.1 i], hω.2.1, hω.2.2⟩
  reward_mem_Icc j k i := by
    rw [kpiScaledInstance_outcomeDist, ae_map_iff (measurable_kpiScaledOutcome σ).aemeasurable
      (measurableSet_Icc.preimage (measurable_outcome_reward i))]
    exact (hreg.reward_mem_Icc j k i).mono fun ω hω ↦
      ⟨div_nonneg hω.1 (hσ i).le, (div_le_div_of_nonneg_right hω.2 (hσ i).le).trans (hwMax i)⟩
  usage_mem_Icc j k i := by
    rw [kpiScaledInstance_outcomeDist, ae_map_iff (measurable_kpiScaledOutcome σ).aemeasurable
      (measurableSet_Icc.preimage (measurable_outcome_usage i))]
    exact hreg.usage_mem_Icc j k i
  duration_le j k i := by
    change ∀ᵐ ω ∂((inst.outcomeDist j k).map (kpiScaledOutcome σ)),
      ω.2.2 i ∈ Set.Iic (kpiScaledInstance inst σ wMax').dMax
    rw [ae_map_iff (measurable_kpiScaledOutcome σ).aemeasurable
      (measurableSet_Iic.preimage (measurable_outcome_duration i))]
    exact hreg.duration_le j k i

theorem kpiScaledStep_measure [Fintype J] [Fintype K] [MeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (σ : I_r → ℝ) (wMax' : ℝ) :
    inst.stepMeasure.map (kpiScaledStep σ) =
      (kpiScaledInstance inst σ wMax').stepMeasure := by
  have hmTbl : Measurable (fun (tbl : J × K → Outcome I_r I_c) (p : J × K) ↦
      kpiScaledOutcome σ (tbl p)) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_kpiScaledOutcome σ).comp
      (measurable_pi_apply (X := fun _ : J × K ↦ Outcome I_r I_c) p)
  have heq : kpiScaledStep (I_r := I_r) (I_c := I_c) (J := J) (K := K) σ =
      Prod.map id (Prod.map (fun tbl p ↦ kpiScaledOutcome σ (tbl p)) id) := by
    ext x <;> rfl
  have hpi : IsProbabilityMeasure (Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2) :=
    inferInstance
  have hrand : IsProbabilityMeasure (unitUniformMeasure.prod unitUniformMeasure) := inferInstance
  have hpr : IsProbabilityMeasure
      ((Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2).prod
        (unitUniformMeasure.prod unitUniformMeasure)) := inferInstance
  rw [AllocationInstance.stepMeasure_def, AllocationInstance.stepMeasure_def, heq,
    ← Measure.map_prod_map _ _ measurable_id (hmTbl.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hmTbl measurable_id, Measure.map_id, Measure.map_id,
    kpiScaledInstance_arrivalProb]
  simp only [kpiScaledInstance_outcomeDist]
  rw [Measure.pi_map_pi (μ := fun p : J × K ↦ inst.outcomeDist p.1 p.2)
    (f := fun _ : J × K ↦ kpiScaledOutcome σ)
    fun _ ↦ (measurable_kpiScaledOutcome σ).aemeasurable]

theorem kpiScaledPath_measure [Fintype J] [Fintype K] [MeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (σ : I_r → ℝ) (wMax' : ℝ) :
    inst.pathMeasure.map (kpiScaledPath σ) =
      (kpiScaledInstance inst σ wMax').pathMeasure := by
  rw [AllocationInstance.pathMeasure_def, AllocationInstance.pathMeasure_def]
  change (Measure.infinitePi fun _ : ℕ ↦ inst.stepMeasure).map
      (fun ω t ↦ kpiScaledStep σ (ω t)) = _
  rw [Measure.infinitePi_map_pi _ fun _ ↦ measurable_kpiScaledStep σ]
  simp_rw [kpiScaledStep_measure inst σ wMax']

private lemma measurable_decisionSigma_kpiScaledPath [MeasurableSpace J]
    (σ : I_r → ℝ) (t : ℕ) :
    Measurable[decisionSigma t, decisionSigma t]
      (kpiScaledPath (I_c := I_c) (J := J) (K := K) σ) := by
  rw [measurable_iff_comap_le, decisionSigma_def, MeasurableSpace.comap_sup,
    MeasurableSpace.comap_sup]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [historySigma_def, TauCeti.Probability.blockSigma_def, MeasurableSpace.comap_iSup]
    refine iSup_le fun s ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hs ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : ((fun ω : SamplePath I_r I_c J K ↦ ω s) ∘ kpiScaledPath σ) =
        fun ω ↦ kpiScaledStep σ (ω s) := rfl
    rw [hcomp, ← measurable_iff_comap_le]
    have hm : Measurable[TauCeti.Probability.blockSigma
          (fun τ (ω : SamplePath I_r I_c J K) ↦ ω τ) (Set.Iio t)]
        (fun ω : SamplePath I_r I_c J K ↦ ω s) :=
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun τ (ω : SamplePath I_r I_c J K) ↦ ω τ) hs
    rw [TauCeti.Probability.blockSigma_def] at hm
    exact (measurable_kpiScaledStep σ).comp ((hm.mono le_sup_left le_rfl).mono le_sup_left le_rfl)
  · rw [MeasurableSpace.comap_comp]
    have hcomp : arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t ∘ kpiScaledPath σ =
        arrivalRV t := rfl
    rw [hcomp]
    exact le_sup_right.trans le_sup_left
  · rw [MeasurableSpace.comap_comp]
    have hcomp : randRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) t ∘ kpiScaledPath σ =
        randRV t := rfl
    rw [hcomp]
    exact le_sup_right

theorem kpiScaled_isNonAnticipatory [MeasurableSpace J] [MeasurableSpace K]
    (σ : I_r → ℝ) {π' : Policy I_r I_c J K} (hπ' : IsNonAnticipatory π') :
    IsNonAnticipatory (fun t ω ↦ π' t (kpiScaledPath σ ω)) :=
  fun t ↦ (hπ' t).comp (measurable_decisionSigma_kpiScaledPath σ t)

theorem kpiScaled_isIPCFeasible_iff [Fintype J] [Fintype K]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (σ : I_r → ℝ) (wMax' : ℝ)
    {π' : Policy I_r I_c J K} (hπ' : IsNonAnticipatory π') (T : ℕ) :
    inst.IsIPCFeasible T (fun t ω ↦ π' t (kpiScaledPath σ ω)) ↔
      (kpiScaledInstance inst σ wMax').IsIPCFeasible T π' := by
  let π : Policy I_r I_c J K := fun t ω ↦ π' t (kpiScaledPath σ ω)
  have hπ : IsNonAnticipatory π := kpiScaled_isNonAnticipatory σ hπ'
  have hmap : ∀ (i : I_c) (t : ℕ),
      (∀ᵐ ω ∂inst.pathMeasure,
          occupiedResources π t i ω ∈ Set.Iic (inst.capacity i)) ↔
        (∀ᵐ ω' ∂(kpiScaledInstance inst σ wMax').pathMeasure,
          occupiedResources π' t i ω' ∈ Set.Iic ((kpiScaledInstance inst σ wMax').capacity i)) := by
    intro i t
    rw [← kpiScaledPath_measure inst σ wMax', ae_map_iff
      (measurable_kpiScaledPath σ).aemeasurable
      (measurableSet_Iic.preimage (measurable_occupiedResources
        (fun τ _ ↦ IsNonAnticipatory.measurable hπ' τ) i))]
    rfl
  rw [AllocationInstance.isIPCFeasible_def, AllocationInstance.isIPCFeasible_def]
  exact ⟨fun ⟨_, hcap⟩ ↦ ⟨hπ', fun i t ht ↦ (hmap i t).mp (hcap i t ht)⟩,
    fun ⟨_, hcap⟩ ↦ ⟨hπ, fun i t ht ↦ (hmap i t).mpr (hcap i t ht)⟩⟩

theorem kpiScaled_reward_prob_eq [Countable I_r] [Fintype J] [Fintype K]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (σ : I_r → ℝ) (wMax' : ℝ) (hσ : ∀ i, 0 < σ i)
    (π' : Policy I_r I_c J K) (hπ' : IsNonAnticipatory π') (T : ℕ) (c : I_r → ℝ) :
    inst.pathMeasure
        {ω | ∀ i, σ i * c i ≤
          (∑ t ∈ Finset.range T, policyReward (fun t ω ↦ π' t (kpiScaledPath σ ω)) t i ω) /
            (T : ℝ)} =
      (kpiScaledInstance inst σ wMax').pathMeasure
        {ω' | ∀ i, c i ≤ (∑ t ∈ Finset.range T, policyReward π' t i ω') / (T : ℝ)} := by
  let S : Set (SamplePath I_r I_c J K) :=
    {ω' | ∀ i, c i ≤ (∑ t ∈ Finset.range T, policyReward π' t i ω') / (T : ℝ)}
  have hS : MeasurableSet S := by
    have heq : S = ⋂ i : I_r,
        (fun ω' ↦ (∑ t ∈ Finset.range T, policyReward π' t i ω') / (T : ℝ)) ⁻¹' Set.Ici (c i) := by
      ext; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage
      ((Finset.measurable_sum _ fun t _ ↦
        measurable_policyReward (IsNonAnticipatory.measurable hπ' t) i).div_const _)
  have hpre : kpiScaledPath σ ⁻¹' S =
      {ω | ∀ i, σ i * c i ≤
        (∑ t ∈ Finset.range T, policyReward (fun t ω ↦ π' t (kpiScaledPath σ ω)) t i ω) /
          (T : ℝ)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    refine forall_congr' fun i ↦ ?_
    have hsum : (∑ t ∈ Finset.range T, policyReward π' t i (kpiScaledPath σ ω)) / (T : ℝ) =
        ((∑ t ∈ Finset.range T,
          policyReward (fun t ω ↦ π' t (kpiScaledPath σ ω)) t i ω) / (T : ℝ)) / σ i := by
      have hterm : ∀ t, policyReward π' t i (kpiScaledPath σ ω) =
          policyReward (fun t ω ↦ π' t (kpiScaledPath σ ω)) t i ω / σ i := fun _ ↦ rfl
      simp_rw [hterm, ← Finset.sum_div, div_right_comm]
    rw [hsum, le_div_iff₀' (hσ i)]
  rw [← kpiScaledPath_measure inst σ wMax',
    Measure.map_apply (measurable_kpiScaledPath σ) hS, hpre]

/-- Any policy achieving `(1 - ε) * ipCVal` on `kpiScaledInstance` simultaneously achieves
`(1 - ε) * σ_i * ipCVal` on the unscaled rewards `W'` for every reward type `i ∈ I_r`. -/
theorem kpiScaled_reward_equiv [Fintype I_r] [Nonempty I_r] [Fintype J] [Fintype K]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    [MeasurableSpace K] [DiscreteMeasurableSpace K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (σ : I_r → ℝ) (wMax' : ℝ) (hσ : ∀ i, 0 < σ i)
    {π' : Policy I_r I_c J K} (hπ' : IsNonAnticipatory π') (T : ℕ) (ε δ : ℝ)
    (hfeas : (kpiScaledInstance inst σ wMax').IsIPCFeasible T π')
    (hprob : ENNReal.ofReal (1 - δ) ≤
      (kpiScaledInstance inst σ wMax').pathMeasure
        {ω' | ∀ i, (1 - ε) * (kpiScaledInstance inst σ wMax').ipCVal T ≤
          (∑ t ∈ Finset.range T, policyReward π' t i ω') / (T : ℝ)}) :
    inst.IsIPCFeasible T (fun t ω ↦ π' t (kpiScaledPath σ ω)) ∧
      ENNReal.ofReal (1 - δ) ≤
        inst.pathMeasure
          {ω | ∀ i, (1 - ε) * σ i * (kpiScaledInstance inst σ wMax').ipCVal T ≤
            (∑ t ∈ Finset.range T,
              policyReward (fun t ω ↦ π' t (kpiScaledPath σ ω)) t i ω) / (T : ℝ)} := by
  refine ⟨(kpiScaled_isIPCFeasible_iff inst σ wMax' hπ' T).mpr hfeas, ?_⟩
  have heq := kpiScaled_reward_prob_eq inst σ wMax' hσ π' hπ' T
    (fun _ ↦ (1 - ε) * (kpiScaledInstance inst σ wMax').ipCVal T)
  have hset :
      {ω | ∀ i, σ i * ((1 - ε) * (kpiScaledInstance inst σ wMax').ipCVal T) ≤
        (∑ t ∈ Finset.range T, policyReward (fun t ω ↦ π' t (kpiScaledPath σ ω)) t i ω) /
          (T : ℝ)} =
      {ω | ∀ i, (1 - ε) * σ i * (kpiScaledInstance inst σ wMax').ipCVal T ≤
        (∑ t ∈ Finset.range T, policyReward (fun t ω ↦ π' t (kpiScaledPath σ ω)) t i ω) /
          (T : ℝ)} := by
    ext ω; exact forall_congr' fun i ↦ by rw [← mul_assoc, mul_comm (σ i) (1 - ε)]
  rw [← hset, heq]
  exact hprob

end KPIScaling

/-! ### Section 3.2: Admission Control Application -/

section AdmissionControl

/-- Admission control `AllocationInstance` with binary action set `Bool` (`false` = reject,
`true` = accept) and accept outcome laws `μ : J → Measure (Outcome I_r I_c)`. -/
noncomputable def admissionControlInstance {I_r I_c J : Type*}
    (j_null : J) (c : I_c → ℝ) (p : PMF J) (μ : J → Measure (Outcome I_r I_c))
    (wMax aMax : ℝ) (dMax : ℕ) : AllocationInstance I_r I_c J Bool where
  nullCustomer := j_null
  nullAction := false
  capacity := c
  arrivalProb := p
  outcomeDist j k := if k then μ j else Measure.dirac (0, 0, 0)
  wMax := wMax
  aMax := aMax
  dMax := dMax

@[simp] theorem admissionControlInstance_outcomeDist_true {I_r I_c J : Type*}
    (j_null : J) (c : I_c → ℝ) (p : PMF J) (μ : J → Measure (Outcome I_r I_c))
    (wMax aMax : ℝ) (dMax : ℕ) (j : J) :
    (admissionControlInstance j_null c p μ wMax aMax dMax).outcomeDist j true = μ j := rfl

@[simp] theorem admissionControlInstance_outcomeDist_false {I_r I_c J : Type*}
    (j_null : J) (c : I_c → ℝ) (p : PMF J) (μ : J → Measure (Outcome I_r I_c))
    (wMax aMax : ℝ) (dMax : ℕ) (j : J) :
    (admissionControlInstance j_null c p μ wMax aMax dMax).outcomeDist j false =
      Measure.dirac (0, 0, 0) := rfl

/-- Regularity of `admissionControlInstance` under standard capacity, probability, null-arrival,
and support-bound hypotheses. -/
theorem admissionControlInstance_isRegular {I_r I_c J : Type*} [Countable I_r] [Countable I_c]
    (j_null : J) (c : I_c → ℝ) (p : PMF J) (μ : J → Measure (Outcome I_r I_c))
    (wMax aMax : ℝ) (dMax : ℕ)
    (hc : ∀ i, 0 < c i) (hprob : ∀ j, IsProbabilityMeasure (μ j))
    (hwMax : 0 ≤ wMax) (haMax : 0 ≤ aMax)
    (hnull : ∀ᵐ ω ∂(μ j_null),
      (∀ i, ω.1 i = 0) ∧ (∀ i, ω.2.1 i = 0) ∧ (∀ i, ω.2.2 i = 0))
    (hrew : ∀ j i, ∀ᵐ ω ∂(μ j), ω.1 i ∈ Set.Icc 0 wMax)
    (huse : ∀ j i, ∀ᵐ ω ∂(μ j), ω.2.1 i ∈ Set.Icc 0 aMax)
    (hdur : ∀ j i, ∀ᵐ ω ∂(μ j), ω.2.2 i ≤ dMax) :
    (admissionControlInstance j_null c p μ wMax aMax dMax).IsRegular where
  capacity_pos := hc
  outcomeDist_prob j k := by cases k <;> [exact Measure.dirac.isProbabilityMeasure; exact hprob j]
  wMax_nonneg := hwMax
  aMax_nonneg := haMax
  nullCustomer_zero k := by cases k <;> [exact ae_dirac_outcome_zero; exact hnull]
  nullAction_zero j := ae_dirac_outcome_zero
  reward_mem_Icc j k i := by
    cases k
    · exact (ae_dirac_iff (measurableSet_Icc.preimage (measurable_outcome_reward i))).mpr
        ⟨le_rfl, hwMax⟩
    · exact hrew j i
  usage_mem_Icc j k i := by
    cases k
    · exact (ae_dirac_iff (measurableSet_Icc.preimage (measurable_outcome_usage i))).mpr
        ⟨le_rfl, haMax⟩
    · exact huse j i
  duration_le j k i := by
    cases k
    · change ∀ᵐ ω : Outcome I_r I_c ∂Measure.dirac (0, 0, 0), ω.2.2 i ∈ Set.Iic dMax
      exact (ae_dirac_iff (measurableSet_Iic.preimage (measurable_outcome_duration i))).mpr
        (Nat.zero_le dMax)
    · exact hdur j i

/-- Optimization oracle objective
$\sum_{i \in I_r} \phi_i w_{ijk} - \sum_{i \in I_c} \psi_i v_{ijk}$. -/
noncomputable def oracleObjective {I_r I_c J K : Type*} [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K)
    (φ : I_r → ℝ) (ψ : I_c → ℝ) (j : J) (k : K) : ℝ :=
  ∑ i : I_r, φ i * inst.expectedReward i j k -
    ∑ i : I_c, ψ i * inst.expectedVolume i j k

theorem oracleObjective_def {I_r I_c J K : Type*} [Fintype I_r] [Fintype I_c]
    (inst : AllocationInstance I_r I_c J K)
    (φ : I_r → ℝ) (ψ : I_c → ℝ) (j : J) (k : K) :
    oracleObjective inst φ ψ j k =
      ∑ i : I_r, φ i * inst.expectedReward i j k -
        ∑ i : I_c, ψ i * inst.expectedVolume i j k := rfl

@[simp] theorem admissionControlInstance_oracleObjective_false {I_r I_c J : Type*}
    [Fintype I_r] [Fintype I_c]
    (j_null : J) (c : I_c → ℝ) (p : PMF J) (μ : J → Measure (Outcome I_r I_c))
    (wMax aMax : ℝ) (dMax : ℕ) (φ : I_r → ℝ) (ψ : I_c → ℝ) (j : J) :
    oracleObjective (admissionControlInstance j_null c p μ wMax aMax dMax) φ ψ j false = 0 := by
  simp only [oracleObjective_def, AllocationInstance.expectedReward_def,
    AllocationInstance.expectedVolume_def, admissionControlInstance_outcomeDist_false]
  have hr : ∀ i : I_r, ∫ ω : Outcome I_r I_c, ω.1 i ∂Measure.dirac (0, 0, 0) = 0 := fun i ↦ by
    rw [integral_dirac' _ _ (measurable_outcome_reward i).stronglyMeasurable]; rfl
  have hv : ∀ i : I_c,
      ∫ ω : Outcome I_r I_c, ω.2.1 i * (ω.2.2 i : ℝ) ∂Measure.dirac (0, 0, 0) = 0 := fun i ↦ by
    rw [integral_dirac' (fun ω : Outcome I_r I_c ↦ ω.2.1 i * (ω.2.2 i : ℝ)) (0, 0, 0)
      ((measurable_outcome_usage i).mul ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp
        (measurable_outcome_duration i))).stronglyMeasurable]
    simp
  simp [hr, hv]

/-- In admission control, accepting (`true`) maximizes the oracle objective iff weighted
expected reward is at least weighted expected resource volume. -/
theorem admissionControl_oracle_iff {I_r I_c J : Type*} [Fintype I_r] [Fintype I_c]
    (j_null : J) (c : I_c → ℝ) (p : PMF J) (μ : J → Measure (Outcome I_r I_c))
    (wMax aMax : ℝ) (dMax : ℕ) (φ : I_r → ℝ) (ψ : I_c → ℝ) (j : J) :
    (∀ k : Bool,
      oracleObjective (admissionControlInstance j_null c p μ wMax aMax dMax) φ ψ j k ≤
        oracleObjective (admissionControlInstance j_null c p μ wMax aMax dMax) φ ψ j true) ↔
      ∑ i : I_c,
          ψ i * (admissionControlInstance j_null c p μ wMax aMax dMax).expectedVolume i j true ≤
        ∑ i : I_r,
          φ i *
            (admissionControlInstance j_null c p μ wMax aMax dMax).expectedReward i j true := by
  have hfalse := admissionControlInstance_oracleObjective_false j_null c p μ wMax aMax dMax φ ψ j
  refine ⟨fun h ↦ ?_, fun h k ↦ ?_⟩
  · have h0 := h false
    rwa [hfalse, oracleObjective_def, sub_nonneg] at h0
  · cases k
    · rwa [hfalse, oracleObjective_def, sub_nonneg]
    · exact le_rfl

/-- The explicit threshold policy `decide (∑ ψ_i v_{ij} ≤ ∑ φ_i w_{ij})` achieves the
admission-control oracle maximum. -/
theorem admissionControl_oracle_decide {I_r I_c J : Type*} [Fintype I_r] [Fintype I_c]
    (j_null : J) (c : I_c → ℝ) (p : PMF J) (μ : J → Measure (Outcome I_r I_c))
    (wMax aMax : ℝ) (dMax : ℕ) (φ : I_r → ℝ) (ψ : I_c → ℝ) (j : J) :
    let inst := admissionControlInstance j_null c p μ wMax aMax dMax
    let k₀ := decide (∑ i : I_c, ψ i * inst.expectedVolume i j true ≤
      ∑ i : I_r, φ i * inst.expectedReward i j true)
    ∀ k : Bool, oracleObjective inst φ ψ j k ≤ oracleObjective inst φ ψ j k₀ := by
  intro inst k₀ k
  dsimp only [k₀]
  by_cases h : ∑ i : I_c, ψ i * inst.expectedVolume i j true ≤
      ∑ i : I_r, φ i * inst.expectedReward i j true
  · rw [decide_eq_true h]
    exact (admissionControl_oracle_iff j_null c p μ wMax aMax dMax φ ψ j).mpr h k
  · rw [decide_eq_false h, admissionControlInstance_oracleObjective_false]
    cases k
    · rw [admissionControlInstance_oracleObjective_false]
    · rw [oracleObjective_def, sub_nonpos]
      exact (not_le.mp h).le

/-- The concrete witness `admissionControlWitness` satisfies `RepairedAssCap`
($\xi = 1/120 \le 1/4$ and $12 \cdot (1/120) \log 240 \le 1$). -/
theorem admissionControlWitness_repairedAssCap : admissionControlWitness.RepairedAssCap := by
  have haMax : admissionControlWitness.aMax = 1 := by rfl
  have hcap : admissionControlWitness.capacity = fun _ ↦ 120 := by rfl
  have hcMin : admissionControlWitness.cMin = 120 := by
    rw [AllocationInstance.cMin_def, hcap]; simp
  have hxi : admissionControlWitness.xi = 1 / 120 := by
    rw [AllocationInstance.xi_def, haMax, hcMin]
  rw [AllocationInstance.repairedAssCap_def, hxi]
  refine ⟨by norm_num, ?_⟩
  have hcard : (Fintype.card (Fin 2) : ℝ) / (1 / 120 : ℝ) = 240 := by norm_num
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp6 : (240 : ℝ) < Real.exp 6 := calc
    (240 : ℝ) < (2.7 : ℝ) ^ 6 := by norm_num
    _ < (Real.exp 1) ^ 6 := by gcongr
    _ = Real.exp (6 * 1) := (Real.exp_nat_mul 1 6).symm
    _ = Real.exp 6 := by ring_nf
  have hlog : Real.log 240 < 6 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp6
  rw [hcard]
  nlinarith

/-- Exact correlated expected volumes on `admissionControlWitness` (`v_{0,1,1} = 5/4`,
`v_{1,1,1} = 1`, and `0` otherwise). -/
theorem admissionControlWitness_expectedVolume (i j k : Fin 2) :
    admissionControlWitness.expectedVolume i j k =
      if j = 1 ∧ k = 1 then (if i = 0 then (5 / 4 : ℝ) else 1) else 0 := by
  rw [AllocationInstance.expectedVolume_def]
  by_cases hjk : j = 1 ∧ k = 1
  · rcases hjk with ⟨rfl, rfl⟩
    have hout : admissionControlWitness.outcomeDist 1 1 =
        (1 / 2 : ℝ≥0∞) • Measure.dirac
          (fun m : Fin 2 ↦ if m = 0 then 2 else 1,
           fun m : Fin 2 ↦ if m = 0 then 1 else 1 / 2,
           fun m : Fin 2 ↦ if m = 0 then 1 else 2) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac
          (fun m : Fin 2 ↦ if m = 0 then 1 else 2,
           fun m : Fin 2 ↦ if m = 0 then 1 / 2 else 1,
           fun m : Fin 2 ↦ if m = 0 then 3 else 1) := by rfl
    rw [hout, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
      fin_cases i <;> norm_num
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by simp)
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by simp)
  · have hout : admissionControlWitness.outcomeDist j k = Measure.dirac (0, 0, 0) := by
      have hite : admissionControlWitness.outcomeDist j k =
          if j = 1 ∧ k = 1 then admissionControlWitness.outcomeDist 1 1 else
            Measure.dirac (0, 0, 0) := by rfl
      rw [hite, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
    rw [hout, integral_dirac, ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
    simp

end AdmissionControl

/-! ### Section 3.2 & Section 6: MNL Choice Model and Correlated Assortment Planning -/

section MNLChoice

/-- Multinomial logit (MNL) choice probability $q_{ijk}$. -/
noncomputable def mnlChoiceProb {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J)
    (k : Finset I_c) (i : I_c) : ℝ :=
  if i ∈ k then Real.exp (b i j ⬝ᵥ f i) / (1 + ∑ ℓ ∈ k, Real.exp (b ℓ j ⬝ᵥ f ℓ)) else 0

/-- MNL no-purchase probability
$q_{0,jk} = (1 + \sum_{\ell \in k} \exp(b_{\ell j}^\top f_\ell))^{-1}$. -/
noncomputable def mnlNoPurchaseProb {I_c J : Type*} {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) : ℝ :=
  1 / (1 + ∑ ℓ ∈ k, Real.exp (b ℓ j ⬝ᵥ f ℓ))

theorem mnlChoiceProb_def {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) (i : I_c) :
    mnlChoiceProb f b j k i =
      if i ∈ k then Real.exp (b i j ⬝ᵥ f i) / (1 + ∑ ℓ ∈ k, Real.exp (b ℓ j ⬝ᵥ f ℓ))
      else 0 := rfl

theorem mnlNoPurchaseProb_def {I_c J : Type*} {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) :
    mnlNoPurchaseProb f b j k = 1 / (1 + ∑ ℓ ∈ k, Real.exp (b ℓ j ⬝ᵥ f ℓ)) := rfl

theorem mnlDenom_pos {I_c J : Type*} {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) :
    0 < 1 + ∑ ℓ ∈ k, Real.exp (b ℓ j ⬝ᵥ f ℓ) :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

@[simp] theorem mnlChoiceProb_of_notMem {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J)
    {k : Finset I_c} {i : I_c} (hi : i ∉ k) :
    mnlChoiceProb f b j k i = 0 := by simp [mnlChoiceProb_def, hi]

theorem mnlChoiceProb_of_mem {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J)
    {k : Finset I_c} {i : I_c} (hi : i ∈ k) :
    mnlChoiceProb f b j k i =
      Real.exp (b i j ⬝ᵥ f i) / (1 + ∑ ℓ ∈ k, Real.exp (b ℓ j ⬝ᵥ f ℓ)) := by
  simp [mnlChoiceProb_def, hi]

theorem mnlChoiceProb_nonneg {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) (i : I_c) :
    0 ≤ mnlChoiceProb f b j k i := by
  rw [mnlChoiceProb_def]
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (mnlDenom_pos f b j k).le
  · exact le_rfl

theorem mnlChoiceProb_le_one {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) (i : I_c) :
    mnlChoiceProb f b j k i ≤ 1 := by
  rw [mnlChoiceProb_def]
  split_ifs with hi
  · rw [div_le_one (mnlDenom_pos f b j k)]
    have hle : Real.exp (b i j ⬝ᵥ f i) ≤ ∑ ℓ ∈ k, Real.exp (b ℓ j ⬝ᵥ f ℓ) :=
      Finset.single_le_sum (f := fun ℓ ↦ Real.exp (b ℓ j ⬝ᵥ f ℓ))
        (fun ℓ _ ↦ (Real.exp_pos _).le) hi
    linarith
  · exact zero_le_one

theorem mnlNoPurchaseProb_pos {I_c J : Type*} {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) :
    0 < mnlNoPurchaseProb f b j k :=
  div_pos zero_lt_one (mnlDenom_pos f b j k)

theorem mnlChoiceProb_empty {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (i : I_c) :
    mnlChoiceProb f b j ∅ i = 0 := by simp

@[simp] theorem mnlNoPurchaseProb_empty {I_c J : Type*} {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) :
    mnlNoPurchaseProb f b j ∅ = 1 := by simp [mnlNoPurchaseProb_def]

theorem sum_mnlChoiceProb_mem_add_noPurchase_eq_one {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) :
    (∑ i ∈ k, mnlChoiceProb f b j k i) + mnlNoPurchaseProb f b j k = 1 := by
  have hsum : ∑ i ∈ k, mnlChoiceProb f b j k i =
      (∑ i ∈ k, Real.exp (b i j ⬝ᵥ f i)) / (1 + ∑ ℓ ∈ k, Real.exp (b ℓ j ⬝ᵥ f ℓ)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i hi ↦ mnlChoiceProb_of_mem f b j hi
  rw [hsum, mnlNoPurchaseProb_def, ← add_div, add_comm _ 1,
    div_self (mnlDenom_pos f b j k).ne']

/-- Total MNL choice probabilities across all products plus the no-purchase probability equal `1`.
-/
theorem sum_mnlChoiceProb_add_noPurchase_eq_one {I_c J : Type*} [Fintype I_c] [DecidableEq I_c]
    {m : ℕ} (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) :
    (∑ i : I_c, mnlChoiceProb f b j k i) + mnlNoPurchaseProb f b j k = 1 := by
  have hsub : ∑ i : I_c, mnlChoiceProb f b j k i = ∑ i ∈ k, mnlChoiceProb f b j k i :=
    (Finset.sum_subset (Finset.subset_univ k) fun i _ hi ↦
      mnlChoiceProb_of_notMem f b j hi).symm
  rw [hsub]
  exact sum_mnlChoiceProb_mem_add_noPurchase_eq_one f b j k

theorem mnlChoiceProb_div_exp_of_mem {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J)
    {k : Finset I_c} {i : I_c} (hi : i ∈ k) :
    mnlChoiceProb f b j k i / Real.exp (b i j ⬝ᵥ f i) = mnlNoPurchaseProb f b j k := by
  rw [mnlChoiceProb_of_mem f b j hi, mnlNoPurchaseProb_def, div_div, mul_comm, ← div_div,
    div_self (Real.exp_pos _).ne']

/-- Categorical `PMF (Option I_c)` representing the MNL choice distribution on `I_c ∪ {0}`. -/
noncomputable def mnlChoicePMF {I_c J : Type*} [Fintype I_c] [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J)
    (k : Finset I_c) : PMF (Option I_c) :=
  PMF.ofFintype (fun c : Option I_c ↦ match c with
    | none => ENNReal.ofReal (mnlNoPurchaseProb f b j k)
    | some i => ENNReal.ofReal (mnlChoiceProb f b j k i)) (by
    rw [Fintype.sum_option]
    dsimp only
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mnlChoiceProb_nonneg f b j k i,
      ← ENNReal.ofReal_add (mnlNoPurchaseProb_pos f b j k).le
        (Finset.sum_nonneg fun i _ ↦ mnlChoiceProb_nonneg f b j k i),
      add_comm, sum_mnlChoiceProb_add_noPurchase_eq_one, ENNReal.ofReal_one])

@[simp] theorem mnlChoicePMF_some {I_c J : Type*} [Fintype I_c] [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) (i : I_c) :
    (mnlChoicePMF f b j k (some i)).toReal = mnlChoiceProb f b j k i := by
  simp [mnlChoicePMF, mnlChoiceProb_nonneg]

@[simp] theorem mnlChoicePMF_none {I_c J : Type*} [Fintype I_c] [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) :
    (mnlChoicePMF f b j k none).toReal = mnlNoPurchaseProb f b j k := by
  simp [mnlChoicePMF, (mnlNoPurchaseProb_pos f b j k).le]

@[simp] theorem mnlChoicePMF_empty {I_c J : Type*} [Fintype I_c] [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) :
    mnlChoicePMF f b j ∅ = PMF.pure none := by
  ext c; cases c <;> simp [mnlChoicePMF]

/-- Map a product choice `c : Option I_c` and duration vector `d : I_c → ℕ` to an outcome
`(W, A, D)` with correlated duration $D_i = A_i \cdot \mathrm{Duration}_i$. -/
def assortmentOutcome {I_r I_c : Type*} [DecidableEq I_c]
    (rewardMat : I_r → I_c → ℝ) (p : Option I_c × (I_c → ℕ)) : Outcome I_r I_c :=
  (Option.elim p.1 (fun _ ↦ 0) (fun i₀ r ↦ rewardMat r i₀),
   fun i ↦ if p.1 = some i then 1 else 0,
   fun i ↦ if p.1 = some i then p.2 i else 0)

theorem assortmentOutcome_def {I_r I_c : Type*} [DecidableEq I_c]
    (rewardMat : I_r → I_c → ℝ) (p : Option I_c × (I_c → ℕ)) :
    assortmentOutcome rewardMat p =
      (Option.elim p.1 (fun _ ↦ 0) (fun i₀ r ↦ rewardMat r i₀),
       fun i ↦ if p.1 = some i then 1 else 0,
       fun i ↦ if p.1 = some i then p.2 i else 0) := rfl

private lemma measurableSet_singleton_option {I_c : Type*} [MeasurableSpace I_c]
    [DiscreteMeasurableSpace I_c] (c : Option I_c) :
    MeasurableSet ({c} : Set (Option I_c)) := by
  cases c with
  | none => exact Option.measurableSet_none
  | some i =>
    have him : some '' ({i} : Set I_c) = {some i} := Set.image_singleton
    rw [← him]
    exact Option.measurableEmbedding_some.measurableSet_image.mpr MeasurableSet.of_discrete

@[fun_prop] theorem measurable_assortmentOutcome {I_r I_c : Type*} [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c] (rewardMat : I_r → I_c → ℝ) :
    Measurable (assortmentOutcome rewardMat) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · refine measurable_pi_iff.mpr fun r ↦ ?_
    exact (Option.measurable_iff
      (f := fun c : Option I_c ↦ Option.elim c (fun _ ↦ (0 : ℝ))
        (fun i₀ r' ↦ rewardMat r' i₀) r).mpr Measurable.of_discrete).comp measurable_fst
  · refine measurable_pi_iff.mpr fun i ↦ ?_
    exact (Option.measurable_iff
      (f := fun c : Option I_c ↦ if c = some i then (1 : ℝ) else 0).mpr
        Measurable.of_discrete).comp measurable_fst
  · refine measurable_pi_iff.mpr fun i ↦ ?_
    exact Measurable.ite ((measurableSet_singleton_option (some i)).preimage measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd) measurable_const

/-- Joint step outcome law for assortment planning: categorical customer choice `choicePMF` on
`Option I_c` paired independently with per-product durations `durDist : I_c → Measure ℕ`. -/
noncomputable def assortmentStepMeasure {I_r I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] (choicePMF : PMF (Option I_c))
    (durDist : I_c → Measure ℕ) (rewardMat : I_r → I_c → ℝ) :
    Measure (Outcome I_r I_c) :=
  (choicePMF.toMeasure.prod (Measure.pi durDist)).map (assortmentOutcome rewardMat)

theorem assortmentStepMeasure_def {I_r I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] (choicePMF : PMF (Option I_c))
    (durDist : I_c → Measure ℕ) (rewardMat : I_r → I_c → ℝ) :
    assortmentStepMeasure choicePMF durDist rewardMat =
      (choicePMF.toMeasure.prod (Measure.pi durDist)).map (assortmentOutcome rewardMat) := rfl

private lemma integral_option_indicator {I_c : Type*} [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c]
    (choicePMF : PMF (Option I_c)) (i : I_c) :
    ∫ c : Option I_c, (if c = some i then (1 : ℝ) else 0) ∂choicePMF.toMeasure =
      (choicePMF (some i)).toReal := by
  have hsing : MeasurableSet ({some i} : Set (Option I_c)) := measurableSet_singleton_option _
  have hind : (fun c : Option I_c ↦ if c = some i then (1 : ℝ) else 0) =
      ({some i} : Set (Option I_c)).indicator 1 := by
    ext c; simp [Set.indicator_apply]
  rw [hind, integral_indicator_one hsing, measureReal_def,
    choicePMF.toMeasure_apply_singleton (some i) hsing]

private lemma integral_assortment_mul_duration {I_r I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c]
    (choicePMF : PMF (Option I_c)) (durDist : I_c → Measure ℕ)
    (hdur : ∀ i', IsProbabilityMeasure (durDist i')) (rewardMat : I_r → I_c → ℝ) (i : I_c)
    {g : Outcome I_r I_c → ℝ} (hg : StronglyMeasurable g)
    (heq : ∀ p : Option I_c × (I_c → ℕ),
      g (assortmentOutcome rewardMat p) = (if p.1 = some i then (1 : ℝ) else 0) * (p.2 i : ℝ)) :
    ∫ ω, g ω ∂assortmentStepMeasure choicePMF durDist rewardMat =
      (choicePMF (some i)).toReal * ∫ n, (n : ℝ) ∂(durDist i) := by
  have hinst : ∀ i', IsProbabilityMeasure (durDist i') := hdur
  rw [assortmentStepMeasure_def,
    integral_map_of_stronglyMeasurable (measurable_assortmentOutcome rewardMat) hg]
  simp_rw [heq]
  rw [integral_prod_mul (fun c : Option I_c ↦ if c = some i then (1 : ℝ) else 0)
      (fun d : I_c → ℕ ↦ (d i : ℝ)),
    integral_option_indicator, ← (measurePreserving_eval (μ := durDist) i).map_eq,
    integral_map_of_stronglyMeasurable (measurable_pi_apply i)
      (measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).stronglyMeasurable]

theorem assortmentStepMeasure_expectedUsage {I_r I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c]
    (choicePMF : PMF (Option I_c)) (durDist : I_c → Measure ℕ)
    (hdur : ∀ i', IsProbabilityMeasure (durDist i')) (rewardMat : I_r → I_c → ℝ) (i : I_c) :
    ∫ ω, ω.2.1 i ∂assortmentStepMeasure choicePMF durDist rewardMat =
      (choicePMF (some i)).toReal := by
  have hinst : ∀ i', IsProbabilityMeasure (durDist i') := hdur
  rw [assortmentStepMeasure_def, integral_map_of_stronglyMeasurable
    (measurable_assortmentOutcome rewardMat) (measurable_outcome_usage i).stronglyMeasurable]
  have hprod : (fun p : Option I_c × (I_c → ℕ) ↦ (assortmentOutcome rewardMat p).2.1 i) =
      fun p ↦ (if p.1 = some i then (1 : ℝ) else 0) := by
    ext p; rfl
  rw [hprod, integral_fun_fst (fun c : Option I_c ↦ if c = some i then (1 : ℝ) else 0),
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, integral_option_indicator]

theorem assortmentStepMeasure_expectedDuration {I_r I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c]
    (choicePMF : PMF (Option I_c)) (durDist : I_c → Measure ℕ)
    (hdur : ∀ i', IsProbabilityMeasure (durDist i')) (rewardMat : I_r → I_c → ℝ) (i : I_c) :
    ∫ ω, (ω.2.2 i : ℝ) ∂assortmentStepMeasure choicePMF durDist rewardMat =
      (choicePMF (some i)).toReal * ∫ n, (n : ℝ) ∂(durDist i) :=
  integral_assortment_mul_duration choicePMF durDist hdur rewardMat i
    ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_outcome_duration i)).stronglyMeasurable
    fun p ↦ by dsimp only [assortmentOutcome_def]; split_ifs <;> simp

theorem assortmentStepMeasure_expectedVolume {I_r I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c]
    (choicePMF : PMF (Option I_c)) (durDist : I_c → Measure ℕ)
    (hdur : ∀ i', IsProbabilityMeasure (durDist i')) (rewardMat : I_r → I_c → ℝ) (i : I_c) :
    ∫ ω, ω.2.1 i * (ω.2.2 i : ℝ) ∂assortmentStepMeasure choicePMF durDist rewardMat =
      (choicePMF (some i)).toReal * ∫ n, (n : ℝ) ∂(durDist i) :=
  integral_assortment_mul_duration choicePMF durDist hdur rewardMat i
    ((measurable_outcome_usage i).mul ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_outcome_duration i))).stronglyMeasurable
    fun p ↦ by dsimp only [assortmentOutcome_def]; split_ifs <;> simp

theorem assortmentStepMeasure_expectedReward {I_r I_c : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c]
    (choicePMF : PMF (Option I_c)) (durDist : I_c → Measure ℕ)
    (hdur : ∀ i', IsProbabilityMeasure (durDist i')) (rewardMat : I_r → I_c → ℝ) (r : I_r) :
    ∫ ω, ω.1 r ∂assortmentStepMeasure choicePMF durDist rewardMat =
      ∑ i : I_c, (choicePMF (some i)).toReal * rewardMat r i := by
  have hinst : ∀ i', IsProbabilityMeasure (durDist i') := hdur
  rw [assortmentStepMeasure_def, integral_map_of_stronglyMeasurable
    (measurable_assortmentOutcome rewardMat) (measurable_outcome_reward r).stronglyMeasurable]
  have hdecomp : (fun p : Option I_c × (I_c → ℕ) ↦ (assortmentOutcome rewardMat p).1 r) =
      fun p ↦ ∑ i : I_c, (if p.1 = some i then (1 : ℝ) else 0) * rewardMat r i := by
    ext ⟨c, d⟩
    cases c <;> simp [assortmentOutcome_def]
  rw [hdecomp, integral_fun_fst (fun c : Option I_c ↦
      ∑ i : I_c, (if c = some i then (1 : ℝ) else 0) * rewardMat r i),
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hint : ∀ i : I_c, Integrable
      (fun c : Option I_c ↦ (if c = some i then (1 : ℝ) else 0) * rewardMat r i)
      choicePMF.toMeasure := fun i ↦
    Integrable.of_mem_Icc (-|rewardMat r i|) |rewardMat r i|
      (Option.measurable_iff
        (f := fun c : Option I_c ↦ (if c = some i then (1 : ℝ) else 0) * rewardMat r i).mpr
          Measurable.of_discrete).aemeasurable
      (ae_of_all _ fun c ↦ by
        by_cases hc : c = some i
        · simp only [hc, ↓reduceIte, one_mul, Set.mem_Icc]
          exact ⟨neg_abs_le _, le_abs_self _⟩
        · simp only [hc, ↓reduceIte, zero_mul, Set.mem_Icc]
          exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩)
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const, integral_option_indicator]

/-- Cardinality-constrained MNL assortment planning `AllocationInstance` with action set
`{k : Finset I_c // k.card ≤ cap}` and correlated duration laws
$D_i = A_i \cdot \mathrm{Duration}_i$. -/
noncomputable def assortmentInstance {I_r I_c J : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (rewardMat : I_r → I_c → ℝ)
    (wMax : ℝ) (dMax : ℕ) :
    AllocationInstance I_r I_c J {k : Finset I_c // k.card ≤ cap} where
  nullCustomer := j_null
  nullAction := ⟨∅, Nat.zero_le cap⟩
  capacity := c
  arrivalProb := p
  outcomeDist j k :=
    if j = j_null then Measure.dirac (0, 0, 0)
    else assortmentStepMeasure (mnlChoicePMF f b j k.1) (durDist j) rewardMat
  wMax := wMax
  aMax := 1
  dMax := dMax

@[simp] theorem assortmentInstance_nullCustomer {I_r I_c J : Type*} [Fintype I_c]
    [DecidableEq I_c] [MeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (rewardMat : I_r → I_c → ℝ) (wMax : ℝ) (dMax : ℕ) :
    (assortmentInstance j_null cap c p f b durDist rewardMat wMax dMax).nullCustomer =
      j_null := rfl

@[simp] theorem assortmentInstance_nullAction {I_r I_c J : Type*} [Fintype I_c]
    [DecidableEq I_c] [MeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (rewardMat : I_r → I_c → ℝ) (wMax : ℝ) (dMax : ℕ) :
    (assortmentInstance j_null cap c p f b durDist rewardMat wMax dMax).nullAction =
      ⟨∅, Nat.zero_le cap⟩ := rfl

@[simp] theorem assortmentInstance_outcomeDist_of_ne {I_r I_c J : Type*} [Fintype I_c]
    [DecidableEq I_c] [MeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (rewardMat : I_r → I_c → ℝ) (wMax : ℝ) (dMax : ℕ)
    {j : J} (hj : j ≠ j_null) (k : {k : Finset I_c // k.card ≤ cap}) :
    (assortmentInstance j_null cap c p f b durDist rewardMat wMax dMax).outcomeDist j k =
      assortmentStepMeasure (mnlChoicePMF f b j k.1) (durDist j) rewardMat := by
  simp [assortmentInstance, hj]

/-- Regularity of the MNL assortment planning `AllocationInstance`. -/
theorem assortmentInstance_isRegular {I_r I_c J : Type*} [Countable I_r]
    [Fintype I_c] [DecidableEq I_c] [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c]
    [DecidableEq J] {m : ℕ} (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (rewardMat : I_r → I_c → ℝ) (wMax : ℝ) (dMax : ℕ)
    (hc : ∀ i, 0 < c i) (hdurProb : ∀ j i, IsProbabilityMeasure (durDist j i))
    (hwMax : 0 ≤ wMax) (hrew : ∀ r i, rewardMat r i ∈ Set.Icc 0 wMax)
    (hdurLe : ∀ j i, ∀ᵐ n ∂(durDist j i), n ≤ dMax) :
    (assortmentInstance j_null cap c p f b durDist rewardMat wMax dMax).IsRegular where
  capacity_pos := hc
  outcomeDist_prob j k := by
    dsimp only [assortmentInstance]
    split_ifs
    · exact Measure.dirac.isProbabilityMeasure
    · have hinst : ∀ i', IsProbabilityMeasure (durDist j i') := hdurProb j
      have hpi : IsProbabilityMeasure (Measure.pi (durDist j)) := inferInstance
      exact (Measure.isProbabilityMeasure_map_iff
        (measurable_assortmentOutcome rewardMat).aemeasurable).mpr inferInstance
  wMax_nonneg := hwMax
  aMax_nonneg := zero_le_one
  nullCustomer_zero k := by
    dsimp only [assortmentInstance]
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    exact ae_dirac_outcome_zero
  nullAction_zero j := by
    dsimp only [assortmentInstance]
    split_ifs with hj
    · exact ae_dirac_outcome_zero
    · have hinst : ∀ i', IsProbabilityMeasure (durDist j i') := hdurProb j
      have hconst : (assortmentOutcome rewardMat ∘ Prod.mk (none : Option I_c)) =
          fun _ ↦ ((0 : I_r → ℝ), (0 : I_c → ℝ), (0 : I_c → ℕ)) := by
        ext d i <;> rfl
      rw [assortmentStepMeasure_def, mnlChoicePMF_empty, PMF.toMeasure_pure,
        Measure.dirac_prod, Measure.map_map (measurable_assortmentOutcome rewardMat)
          measurable_prodMk_left, hconst, Measure.map_const, measure_univ, one_smul]
      exact ae_dirac_outcome_zero
  reward_mem_Icc j k r := by
    dsimp only [assortmentInstance]
    split_ifs
    · exact (ae_dirac_iff (measurableSet_Icc.preimage (measurable_outcome_reward r))).mpr
        ⟨le_rfl, hwMax⟩
    · rw [assortmentStepMeasure_def, ae_map_iff
        (measurable_assortmentOutcome rewardMat).aemeasurable
        (measurableSet_Icc.preimage (measurable_outcome_reward r))]
      exact ae_of_all _ fun ⟨c₀, d₀⟩ ↦ by cases c₀ with
        | none => exact ⟨le_rfl, hwMax⟩
        | some i₀ => exact hrew r i₀
  usage_mem_Icc j k i := by
    dsimp only [assortmentInstance]
    split_ifs
    · exact (ae_dirac_iff (measurableSet_Icc.preimage (measurable_outcome_usage i))).mpr
        ⟨le_rfl, zero_le_one⟩
    · rw [assortmentStepMeasure_def, ae_map_iff
        (measurable_assortmentOutcome rewardMat).aemeasurable
        (measurableSet_Icc.preimage (measurable_outcome_usage i))]
      exact ae_of_all _ fun ⟨c₀, d₀⟩ ↦ by
        dsimp only [assortmentOutcome_def]; split_ifs <;> norm_num
  duration_le j k i := by
    dsimp only [assortmentInstance]
    split_ifs
    · change ∀ᵐ ω : Outcome I_r I_c ∂Measure.dirac (0, 0, 0), ω.2.2 i ∈ Set.Iic dMax
      exact (ae_dirac_iff (measurableSet_Iic.preimage (measurable_outcome_duration i))).mpr
        (Nat.zero_le dMax)
    · have hinst : ∀ i', IsProbabilityMeasure (durDist j i') := hdurProb j
      change ∀ᵐ ω ∂(assortmentStepMeasure (mnlChoicePMF f b j k.1) (durDist j) rewardMat),
        ω.2.2 i ∈ Set.Iic dMax
      rw [assortmentStepMeasure_def, ae_map_iff
        (measurable_assortmentOutcome rewardMat).aemeasurable
        (measurableSet_Iic.preimage (measurable_outcome_duration i))]
      have hpi : ∀ᵐ d : I_c → ℕ ∂(Measure.pi (durDist j)), d i ≤ dMax := by
        have hae := hdurLe j i
        rw [← (measurePreserving_eval (μ := durDist j) i).map_eq] at hae
        exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hae
      have hm : MeasurableSet {z : Option I_c × (I_c → ℕ) |
          (assortmentOutcome rewardMat z).2.2 i ∈ Set.Iic dMax} :=
        measurableSet_Iic.preimage
          ((measurable_outcome_duration i).comp (measurable_assortmentOutcome rewardMat))
      change ∀ᵐ z : Option I_c × (I_c → ℕ) ∂_,
        (assortmentOutcome rewardMat z).2.2 i ∈ Set.Iic dMax
      rw [Measure.ae_prod_iff_ae_ae hm]
      refine ae_of_all _ fun c₀ ↦ hpi.mono fun d₀ hd₀ ↦ ?_
      dsimp only [assortmentOutcome_def, Set.mem_Iic]
      split_ifs <;> simp [hd₀]

theorem assortment_expectedUsage {I_r I_c J : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (hdurProb : ∀ j i, IsProbabilityMeasure (durDist j i))
    (rewardMat : I_r → I_c → ℝ) (wMax : ℝ) (dMax : ℕ)
    {j : J} (hj : j ≠ j_null) (k : {k : Finset I_c // k.card ≤ cap}) (i : I_c) :
    (assortmentInstance j_null cap c p f b durDist rewardMat wMax dMax).expectedUsage i j k =
      mnlChoiceProb f b j k.1 i := by
  rw [AllocationInstance.expectedUsage_def, assortmentInstance_outcomeDist_of_ne _ _ _ _ _ _ _ _ _
    _ hj, assortmentStepMeasure_expectedUsage _ _ (hdurProb j), mnlChoicePMF_some]

theorem assortment_expectedDuration {I_r I_c J : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (hdurProb : ∀ j i, IsProbabilityMeasure (durDist j i))
    (rewardMat : I_r → I_c → ℝ) (wMax : ℝ) (dMax : ℕ)
    {j : J} (hj : j ≠ j_null) (k : {k : Finset I_c // k.card ≤ cap}) (i : I_c) :
    (assortmentInstance j_null cap c p f b durDist rewardMat wMax dMax).expectedDuration i j k =
      mnlChoiceProb f b j k.1 i * ∫ n, (n : ℝ) ∂(durDist j i) := by
  rw [AllocationInstance.expectedDuration_def, assortmentInstance_outcomeDist_of_ne _ _ _ _ _ _ _ _
    _ _ hj, assortmentStepMeasure_expectedDuration _ _ (hdurProb j), mnlChoicePMF_some]

theorem assortment_expectedVolume {I_r I_c J : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (hdurProb : ∀ j i, IsProbabilityMeasure (durDist j i))
    (rewardMat : I_r → I_c → ℝ) (wMax : ℝ) (dMax : ℕ)
    {j : J} (hj : j ≠ j_null) (k : {k : Finset I_c // k.card ≤ cap}) (i : I_c) :
    (assortmentInstance j_null cap c p f b durDist rewardMat wMax dMax).expectedVolume i j k =
      mnlChoiceProb f b j k.1 i * ∫ n, (n : ℝ) ∂(durDist j i) := by
  rw [AllocationInstance.expectedVolume_def, assortmentInstance_outcomeDist_of_ne _ _ _ _ _ _ _ _ _
    _ hj, assortmentStepMeasure_expectedVolume _ _ (hdurProb j), mnlChoicePMF_some]

theorem assortment_expectedReward {I_r I_c J : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (hdurProb : ∀ j i, IsProbabilityMeasure (durDist j i))
    (rewardMat : I_r → I_c → ℝ) (wMax : ℝ) (dMax : ℕ)
    {j : J} (hj : j ≠ j_null) (k : {k : Finset I_c // k.card ≤ cap}) (r : I_r) :
    (assortmentInstance j_null cap c p f b durDist rewardMat wMax dMax).expectedReward r j k =
      ∑ i : I_c, mnlChoiceProb f b j k.1 i * rewardMat r i := by
  rw [AllocationInstance.expectedReward_def, assortmentInstance_outcomeDist_of_ne _ _ _ _ _ _ _ _ _
    _ hj, assortmentStepMeasure_expectedReward _ _ (hdurProb j)]
  simp only [mnlChoicePMF_some]

end MNLChoice

/-! ### Section 6: Three-Objective KPI Transformation and Davis–Gallego–Topaloglu MNL LP -/

section Section6LP

/-- Normalized 3-objective reward matrix (`I_r = Fin 3`: revenue, category-1 volume, category-2
volume) induced by prices `r`, KPI scales `σ`, and category partition `cat : I_c → Bool`. -/
noncomputable def section6RewardMat {I_c : Type*} (r : I_c → ℝ) (σ : Fin 3 → ℝ)
    (cat : I_c → Bool) : Fin 3 → I_c → ℝ
  | 0, i => r i / σ 0
  | 1, i => if cat i then 1 / σ 1 else 0
  | 2, i => if !cat i then 1 / σ 2 else 0

/-- Category-dependent KPI scale $\sigma'_i$. -/
def kpiCatSigma {I_c : Type*} (σ : Fin 3 → ℝ) (cat : I_c → Bool) (i : I_c) : ℝ :=
  if cat i then σ 1 else σ 2

/-- Category-dependent dual weight $\phi'_i$. -/
def kpiCatWeight {I_c : Type*} (φ : Fin 3 → ℝ) (cat : I_c → Bool) (i : I_c) : ℝ :=
  if cat i then φ 1 else φ 2

@[simp] theorem kpiCatSigma_true {I_c : Type*} (σ : Fin 3 → ℝ) (cat : I_c → Bool) {i : I_c}
    (hi : cat i = true) : kpiCatSigma σ cat i = σ 1 := by simp [kpiCatSigma, hi]

@[simp] theorem kpiCatSigma_false {I_c : Type*} (σ : Fin 3 → ℝ) (cat : I_c → Bool) {i : I_c}
    (hi : cat i = false) : kpiCatSigma σ cat i = σ 2 := by simp [kpiCatSigma, hi]

@[simp] theorem kpiCatWeight_true {I_c : Type*} (φ : Fin 3 → ℝ) (cat : I_c → Bool) {i : I_c}
    (hi : cat i = true) : kpiCatWeight φ cat i = φ 1 := by simp [kpiCatWeight, hi]

@[simp] theorem kpiCatWeight_false {I_c : Type*} (φ : Fin 3 → ℝ) (cat : I_c → Bool) {i : I_c}
    (hi : cat i = false) : kpiCatWeight φ cat i = φ 2 := by simp [kpiCatWeight, hi]

/-- Three-objective KPI assortment oracle identity. -/
theorem section6_oracle_eq {I_c J : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (hdurProb : ∀ j i, IsProbabilityMeasure (durDist j i))
    (r : I_c → ℝ) (σ : Fin 3 → ℝ) (cat : I_c → Bool) (wMax : ℝ) (dMax : ℕ)
    (φ : Fin 3 → ℝ) (ψ : I_c → ℝ) {j : J} (hj : j ≠ j_null)
    (k : {k : Finset I_c // k.card ≤ cap}) :
    oracleObjective
        (assortmentInstance j_null cap c p f b durDist (section6RewardMat r σ cat) wMax dMax)
        φ ψ j k =
      ∑ i : I_c,
        (r i * φ 0 / σ 0 + kpiCatWeight φ cat i / kpiCatSigma σ cat i -
          (∫ n, (n : ℝ) ∂(durDist j i)) * ψ i) *
        mnlChoiceProb f b j k.1 i := by
  rw [oracleObjective_def]
  simp only [assortment_expectedReward _ _ _ _ _ _ _ hdurProb _ _ _ hj,
    assortment_expectedVolume _ _ _ _ _ _ _ hdurProb _ _ _ hj,
    Fin.sum_univ_three, Fin.isValue, section6RewardMat, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hcat : cat i <;> simp [kpiCatSigma, kpiCatWeight, hcat] <;> ring

/-- Feasibility of `z : Option I_c → ℝ` (`z_0 = z none`, `z_i = z (some i)`) in the
Davis–Gallego–Topaloglu cardinality-constrained MNL LP. -/
def IsMNLCardinalityLPFeasible {I_c J : Type*} [Fintype I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (cap : ℕ)
    (z : Option I_c → ℝ) : Prop :=
  (∑ i : I_c, z (some i)) + z none = 1 ∧
  (∑ i : I_c, z (some i) / Real.exp (b i j ⬝ᵥ f i)) ≤ (cap : ℝ) * z none ∧
  ∀ i : I_c, 0 ≤ z (some i) / Real.exp (b i j ⬝ᵥ f i) ∧
    z (some i) / Real.exp (b i j ⬝ᵥ f i) ≤ z none

/-- Objective function $\sum_{i \in I_c} u_i z_i$ of the Davis–Gallego–Topaloglu MNL LP. -/
def mnlLPObj {I_c : Type*} [Fintype I_c] (u : I_c → ℝ) (z : Option I_c → ℝ) : ℝ :=
  ∑ i : I_c, u i * z (some i)

/-- Embed an assortment `k : Finset I_c` into the MNL LP vector `z_i = q_{ijk}`, `z_0 = q_{0,jk}`.
-/
noncomputable def mnlLPVec {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) :
    Option I_c → ℝ
  | none => mnlNoPurchaseProb f b j k
  | some i => mnlChoiceProb f b j k i

@[simp] theorem mnlLPVec_none {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) :
    mnlLPVec f b j k none = mnlNoPurchaseProb f b j k := rfl

@[simp] theorem mnlLPVec_some {I_c J : Type*} [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) (i : I_c) :
    mnlLPVec f b j k (some i) = mnlChoiceProb f b j k i := rfl

theorem mnlLPVec_sum_div_exp {I_c J : Type*} [Fintype I_c] [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (k : Finset I_c) :
    ∑ i : I_c, mnlLPVec f b j k (some i) / Real.exp (b i j ⬝ᵥ f i) =
      (k.card : ℝ) * mnlLPVec f b j k none := by
  have hsub : ∑ i : I_c, mnlChoiceProb f b j k i / Real.exp (b i j ⬝ᵥ f i) =
      ∑ i ∈ k, mnlChoiceProb f b j k i / Real.exp (b i j ⬝ᵥ f i) :=
    (Finset.sum_subset (Finset.subset_univ k) fun i _ hi ↦ by
      simp [mnlChoiceProb_of_notMem f b j hi]).symm
  simp only [mnlLPVec_some, mnlLPVec_none, hsub]
  calc
    ∑ i ∈ k, mnlChoiceProb f b j k i / Real.exp (b i j ⬝ᵥ f i)
      = ∑ _i ∈ k, mnlNoPurchaseProb f b j k :=
        Finset.sum_congr rfl fun i hi ↦ mnlChoiceProb_div_exp_of_mem f b j hi
    _ = (k.card : ℝ) * mnlNoPurchaseProb f b j k := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Every cardinality-constrained assortment `k` (`k.card ≤ cap`) produces a feasible
Davis–Gallego–Topaloglu MNL LP vector `mnlLPVec f b j k`. -/
theorem mnlLPVec_feasible {I_c J : Type*} [Fintype I_c] [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J)
    {k : Finset I_c} {cap : ℕ} (hcard : k.card ≤ cap) :
    IsMNLCardinalityLPFeasible f b j cap (mnlLPVec f b j k) := by
  refine ⟨sum_mnlChoiceProb_add_noPurchase_eq_one f b j k, ?_, fun i ↦ ?_⟩
  · rw [mnlLPVec_sum_div_exp, mnlLPVec_none]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
      (mnlNoPurchaseProb_pos f b j k).le
  · by_cases hi : i ∈ k
    · rw [mnlLPVec_some, mnlLPVec_none, mnlChoiceProb_div_exp_of_mem f b j hi]
      exact ⟨(mnlNoPurchaseProb_pos f b j k).le, le_rfl⟩
    · rw [mnlLPVec_some, mnlLPVec_none, mnlChoiceProb_of_notMem f b j hi, zero_div]
      exact ⟨le_rfl, (mnlNoPurchaseProb_pos f b j k).le⟩

/-- Exact equivalence between the Section 6 assortment oracle objective and the
Davis–Gallego–Topaloglu LP objective at `mnlLPVec f b j k.1`. -/
theorem mnlLP_objective_eq {I_c J : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (hdurProb : ∀ j i, IsProbabilityMeasure (durDist j i))
    (r : I_c → ℝ) (σ : Fin 3 → ℝ) (cat : I_c → Bool) (wMax : ℝ) (dMax : ℕ)
    (φ : Fin 3 → ℝ) (ψ : I_c → ℝ) {j : J} (hj : j ≠ j_null)
    (k : {k : Finset I_c // k.card ≤ cap}) :
    oracleObjective
        (assortmentInstance j_null cap c p f b durDist (section6RewardMat r σ cat) wMax dMax)
        φ ψ j k =
      mnlLPObj
        (fun i ↦ r i * φ 0 / σ 0 + kpiCatWeight φ cat i / kpiCatSigma σ cat i -
          (∫ n, (n : ℝ) ∂(durDist j i)) * ψ i)
        (mnlLPVec f b j k.1) := by
  rw [section6_oracle_eq j_null cap c p f b durDist hdurProb r σ cat wMax dMax φ ψ hj k]
  rfl

private lemma knapsack_box_sup_subset {I_c : Type*}
    (S : Finset I_c) (cap : ℕ) (c x : I_c → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i) (hx0 : ∀ i ∈ S, 0 ≤ x i) (hx1 : ∀ i ∈ S, x i ≤ 1)
    (hsum : ∑ i ∈ S, x i ≤ cap) :
    ∃ k : Finset I_c, k ⊆ S ∧ k.card ≤ cap ∧ ∑ i ∈ S, c i * x i ≤ ∑ i ∈ k, c i := by
  classical
  by_cases hle : S.card ≤ cap
  · refine ⟨S, Finset.Subset.rfl, hle, Finset.sum_le_sum fun i hi ↦ ?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx1 i hi) (hc i hi)
  · have hlt : cap < S.card := Nat.lt_of_not_le hle
    rcases Nat.eq_zero_or_pos cap with rfl | hcap
    · have hzero : ∀ i ∈ S, x i = 0 := fun i hi ↦
        le_antisymm (le_trans (Finset.single_le_sum hx0 hi) (by simpa using hsum)) (hx0 i hi)
      refine ⟨∅, Finset.empty_subset S, le_rfl, ?_⟩
      rw [Finset.sum_empty, Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]]
    · obtain ⟨k, hk_pow, hk_max⟩ := Finset.exists_max_image (S.powersetCard cap)
        (fun k ↦ ∑ i ∈ k, c i) (Finset.powersetCard_nonempty.mpr hlt.le)
      obtain ⟨hk_sub, hk_card⟩ := Finset.mem_powersetCard.mp hk_pow
      have hk_ne : k.Nonempty := Finset.card_pos.mp (hk_card.symm ▸ hcap)
      obtain ⟨i₀, hi₀, hi₀_min⟩ := Finset.exists_min_image k c hk_ne
      have hswap : ∀ j ∈ S \ k, c j ≤ c i₀ := by
        intro j hj
        obtain ⟨hjS, hjk⟩ := Finset.mem_sdiff.mp hj
        let k' := insert j (k.erase i₀)
        have hk'_sub : k' ⊆ S := Finset.insert_subset_iff.mpr
          ⟨hjS, (Finset.erase_subset i₀ k).trans hk_sub⟩
        have hk'_card : k'.card = cap := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hjk (Finset.erase_subset _ _ h)),
            Finset.card_erase_of_mem hi₀, hk_card, Nat.sub_add_cancel hcap]
        have hle_sum := hk_max k' (Finset.mem_powersetCard.mpr ⟨hk'_sub, hk'_card⟩)
        have hk_split : ∑ ℓ ∈ k, c ℓ = c i₀ + ∑ ℓ ∈ k.erase i₀, c ℓ :=
          (Finset.add_sum_erase k c hi₀).symm
        have hk'_split : ∑ ℓ ∈ k', c ℓ = c j + ∑ ℓ ∈ k.erase i₀, c ℓ :=
          Finset.sum_insert fun h ↦ hjk (Finset.erase_subset _ _ h)
        linarith
      have hx_sdiff : ∑ j ∈ S \ k, x j ≤ ∑ i ∈ k, (1 - x i) := by
        have hsplit := Finset.sum_sdiff hk_sub (f := x)
        have hcap_sum : ∑ i ∈ k, (1 - x i) = (cap : ℝ) - ∑ i ∈ k, x i := by
          simp [Finset.sum_sub_distrib, hk_card]
        linarith
      have hm_le : ∑ j ∈ S \ k, c j * x j ≤ ∑ i ∈ k, c i * (1 - x i) := calc
        ∑ j ∈ S \ k, c j * x j
          ≤ ∑ j ∈ S \ k, c i₀ * x j := Finset.sum_le_sum fun j hj ↦
              mul_le_mul_of_nonneg_right (hswap j hj) (hx0 j (Finset.sdiff_subset hj))
        _ = c i₀ * ∑ j ∈ S \ k, x j := (Finset.mul_sum _ _ _).symm
        _ ≤ c i₀ * ∑ i ∈ k, (1 - x i) := mul_le_mul_of_nonneg_left hx_sdiff (hc i₀ (hk_sub hi₀))
        _ = ∑ i ∈ k, c i₀ * (1 - x i) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ k, c i * (1 - x i) := Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_right (hi₀_min i hi) (sub_nonneg.mpr (hx1 i (hk_sub hi)))
      refine ⟨k, hk_sub, hk_card.le, ?_⟩
      rw [← Finset.sum_sdiff hk_sub (f := fun i ↦ c i * x i)]
      have hsub_eq : ∑ i ∈ k, c i = ∑ i ∈ k, c i * x i + ∑ i ∈ k, c i * (1 - x i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith

/-- Every feasible solution `z` of the Davis–Gallego–Topaloglu MNL LP is bounded above in
objective by `mnlLPVec f b j k` for some cardinality-constrained assortment `k` (`k.card ≤ cap`).
-/
theorem mnlLP_exists_assortment_ge {I_c J : Type*} [Fintype I_c] [DecidableEq I_c] {m : ℕ}
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ) (j : J) (cap : ℕ)
    (u : I_c → ℝ) {z : Option I_c → ℝ} (hz : IsMNLCardinalityLPFeasible f b j cap z) :
    ∃ k : {k : Finset I_c // k.card ≤ cap}, mnlLPObj u z ≤ mnlLPObj u (mnlLPVec f b j k.1) := by
  classical
  rcases hz with ⟨hz_sum, hz_cap, hz_box⟩
  let v : I_c → ℝ := fun i ↦ Real.exp (b i j ⬝ᵥ f i)
  have hv_pos : ∀ i, 0 < v i := fun i ↦ Real.exp_pos _
  have hz0_pos : 0 < z none := by
    by_contra hle
    have hz0_le : z none ≤ 0 := not_lt.mp hle
    have hnonpos : ∀ i, z (some i) ≤ 0 := fun i ↦ by
      have hdiv := (hz_box i).2
      rw [div_le_iff₀ (hv_pos i)] at hdiv
      exact hdiv.trans (mul_nonpos_of_nonpos_of_nonneg hz0_le (hv_pos i).le)
    have hsum_le : (∑ i : I_c, z (some i)) + z none ≤ 0 :=
      add_nonpos (Finset.sum_nonpos fun i _ ↦ hnonpos i) hz0_le
    linarith
  let x : I_c → ℝ := fun i ↦ z (some i) / (v i * z none)
  have hx_eq : ∀ i, x i = (z (some i) / v i) / z none := fun i ↦ by
    simp only [x, div_div, mul_comm (v i) (z none)]
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by rw [hx_eq]; exact div_nonneg (hz_box i).1 hz0_pos.le
  have hx1 : ∀ i, x i ≤ 1 := fun i ↦ by rw [hx_eq, div_le_one hz0_pos]; exact (hz_box i).2
  have hx_sum : ∑ i : I_c, x i ≤ cap := by
    simp_rw [hx_eq, ← Finset.sum_div, div_le_iff₀ hz0_pos]; exact hz_cap
  let lam := mnlLPObj u z
  let c : I_c → ℝ := fun i ↦ v i * (u i - lam)
  have hlam_eq : ∑ i : I_c, c i * x i = lam := by
    have hmul : z none * ∑ i : I_c, c i * x i = z none * lam := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : I_c, z none * (c i * x i) = u i * z (some i) - lam * z (some i) := by
        intro i
        have hv0 : v i ≠ 0 := (hv_pos i).ne'
        have hz0 : z none ≠ 0 := hz0_pos.ne'
        simp only [c, x]
        field_simp [hv0, hz0]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, eq_sub_of_add_eq hz_sum]
      change lam - lam * (1 - z none) = z none * lam
      ring
    exact mul_left_cancel₀ hz0_pos.ne' hmul
  let S : Finset I_c := Finset.univ.filter (fun i ↦ 0 ≤ c i)
  have hS_le : lam ≤ ∑ i ∈ S, c i * x i := by
    rw [← hlam_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 ≤ c i)]
    have hneg : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ 0 ≤ c i), c i * x i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦
        mul_nonpos_of_nonpos_of_nonneg (not_le.mp (Finset.mem_filter.mp hi).2).le (hx0 i)
    linarith
  obtain ⟨k, _, hk_card, hk_sum⟩ := knapsack_box_sup_subset S cap c x
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun i _ ↦ hx0 i) (fun i _ ↦ hx1 i)
    ((Finset.sum_le_univ_sum_of_nonneg fun i ↦ hx0 i).trans hx_sum)
  refine ⟨⟨k, hk_card⟩, ?_⟩
  have hlin : lam * (1 + ∑ ℓ ∈ k, v ℓ) ≤ ∑ i ∈ k, u i * v i := by
    have h1 : lam ≤ ∑ i ∈ k, v i * (u i - lam) := hS_le.trans hk_sum
    have h2 : ∑ i ∈ k, v i * (u i - lam) = (∑ i ∈ k, u i * v i) - lam * ∑ ℓ ∈ k, v ℓ := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1 <;> [exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _; ring]
    linarith
  have hden_pos : 0 < 1 + ∑ ℓ ∈ k, v ℓ := mnlDenom_pos f b j k
  refine ((le_div_iff₀ hden_pos).mpr hlin).trans_eq ?_
  have hsub : ∑ i : I_c, u i * mnlLPVec f b j k (some i) =
      ∑ i ∈ k, u i * mnlChoiceProb f b j k i :=
    (Finset.sum_subset (Finset.subset_univ k) fun i _ hi ↦ by
      simp [mnlLPVec_some, mnlChoiceProb_of_notMem f b j hi]).symm
  rw [mnlLPObj, hsub, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mnlChoiceProb_of_mem f b j hi]
  dsimp only [v]
  ring

/-- The supremum of the Davis–Gallego–Topaloglu MNL LP equals the maximum Section 6
assortment optimization oracle objective over `{k : Finset I_c // k.card ≤ cap}`. -/
theorem mnlLP_val_eq_oracle_val {I_c J : Type*} [Fintype I_c] [DecidableEq I_c]
    [MeasurableSpace I_c] [DiscreteMeasurableSpace I_c] [DecidableEq J] {m : ℕ}
    (j_null : J) (cap : ℕ) (c : I_c → ℝ) (p : PMF J)
    (f : I_c → Fin m → ℝ) (b : I_c → J → Fin m → ℝ)
    (durDist : J → I_c → Measure ℕ) (hdurProb : ∀ j i, IsProbabilityMeasure (durDist j i))
    (r : I_c → ℝ) (σ : Fin 3 → ℝ) (cat : I_c → Bool) (wMax : ℝ) (dMax : ℕ)
    (φ : Fin 3 → ℝ) (ψ : I_c → ℝ) {j : J} (hj : j ≠ j_null) :
    let inst :=
      assortmentInstance j_null cap c p f b durDist (section6RewardMat r σ cat) wMax dMax
    let u := fun i : I_c ↦
      r i * φ 0 / σ 0 + kpiCatWeight φ cat i / kpiCatSigma σ cat i -
        (∫ n, (n : ℝ) ∂(durDist j i)) * ψ i
    sSup (mnlLPObj u '' {z | IsMNLCardinalityLPFeasible f b j cap z}) =
      Finset.univ.sup'
        (⟨⟨∅, Nat.zero_le cap⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset {k : Finset I_c // k.card ≤ cap}).Nonempty)
        (fun k ↦ oracleObjective inst φ ψ j k) := by
  intro inst u
  let hne : (Finset.univ : Finset {k : Finset I_c // k.card ≤ cap}).Nonempty :=
    ⟨⟨∅, Nat.zero_le cap⟩, Finset.mem_univ _⟩
  let supVal := Finset.univ.sup' hne (fun k ↦ oracleObjective inst φ ψ j k)
  have hub : ∀ z, IsMNLCardinalityLPFeasible f b j cap z → mnlLPObj u z ≤ supVal := by
    intro z hz
    obtain ⟨k, hk⟩ := mnlLP_exists_assortment_ge f b j cap u hz
    have hobj := mnlLP_objective_eq j_null cap c p f b durDist hdurProb r σ cat wMax dMax
      φ ψ hj k
    exact hk.trans (hobj.symm ▸ Finset.le_sup' (fun k ↦ oracleObjective inst φ ψ j k)
      (Finset.mem_univ k))
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨mnlLPObj u (mnlLPVec f b j ∅),
      ⟨mnlLPVec f b j ∅, mnlLPVec_feasible f b j (Nat.zero_le cap), rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hub z hz
  · refine Finset.sup'_le hne _ fun k _ ↦ le_csSup ?_ ?_
    · exact ⟨supVal, by rintro _ ⟨z, hz, rfl⟩; exact hub z hz⟩
    · refine ⟨mnlLPVec f b j k.1, mnlLPVec_feasible f b j k.2, ?_⟩
      exact (mnlLP_objective_eq j_null cap c p f b durDist hdurProb r σ cat wMax dMax
        φ ψ hj k).symm

end Section6LP

end Papers.arxiv_2212_02855
