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

public import Mathlib.Probability.Independence.Conditional
public import Papers.arxiv_2212_02855.Algorithm
public import Papers.arxiv_2212_02855.SamplePathBridges

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Phase-`q` Step/Block Factorizations and Conditional Independence

This module establishes the finite-prefix phase-`q` step/block factorizations and conditional
independence theorems given `historySigma (inst.phaseStart q)` for Zhang and Cheung
(`arXiv:2212.02855v1`, Section 4.2 and Appendices C.5–C.6):

- **Phase-`q` step factorizations**: `AllocationInstance.phasePrefixArr`,
  `AllocationInstance.phasePrefixPad`, `AllocationInstance.virtualWeight_eq_phasePrefixPad`,
  `AllocationInstance.stepVirtualIdx`, `AllocationInstance.stepAcceptFlag`,
  `AllocationInstance.tildeOutcomeStep`, `AllocationInstance.hatOutcomeStep`.
- **Conditional independence**: `AllocationInstance.iCondIndepFun_stepBlocks_historySigma`,
  `AllocationInstance.condIndepFun_hatReward_acceptInd`,
  `AllocationInstance.iCondIndepFun_hatActiveUsage_window`, and
  `AllocationInstance.iCondIndepFun_hatReward_mul_acceptInd_stride`.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 4.2 (`lines 602–608`): conditional independence of `\hat{W}_i(t)` and `L(t)` given
    `\mathcal{H}(\tau^{(q-1)})`.
  - Appendix C.5 (`lines 1014–1026`): conditional independence of active usage terms across the
    window `[t - d_{\max}, t)` given `\mathcal{H}(\tau^{(q-1)})`.
  - Appendix C.6 (`lines 1055–1070`): stride `(d_{\max} + 1)` conditional independence of
    `L(t) \hat{W}_i(t)`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

namespace AllocationInstance

section PhaseFactorizations

variable {I_r I_c J K : Type*}

private lemma measurable_pi_custom {Ω ι : Type*} {α : ι → Type*} {mΩ : MeasurableSpace Ω}
    [∀ i, MeasurableSpace (α i)] {f : Ω → ∀ i, α i}
    (hf : ∀ i, Measurable[mΩ] (fun ω ↦ f ω i)) : Measurable[mΩ] f := by
  rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact (hf i).comap_le

private lemma measurable_prod_of_finite_left {D α β : Type*} [Finite D] [MeasurableSpace D]
    [MeasurableSingletonClass D] [MeasurableSpace α] [MeasurableSpace β]
    {f : D × α → β} (hf : ∀ d, Measurable (fun a ↦ f (d, a))) : Measurable f := by
  intro S hS
  have heq : f ⁻¹' S = ⋃ d : D, ({d} : Set D) ×ˢ ((fun a ↦ f (d, a)) ⁻¹' S) := by
    ext ⟨d, a⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun d ↦ (MeasurableSet.singleton d).prod (hf d hS)

/-- Phase-`q` arrival prefix `Fin (phaseStart q) → J`. -/
def phasePrefixArr (inst : AllocationInstance I_r I_c J K) (q : ℕ)
    (ω : SamplePath I_r I_c J K) : Fin (inst.phaseStart q) → J :=
  fun r ↦ arrivalRV r.1 ω

theorem phasePrefixArr_def (inst : AllocationInstance I_r I_c J K) (q : ℕ)
    (ω : SamplePath I_r I_c J K) (r : Fin (inst.phaseStart q)) :
    inst.phasePrefixArr q ω r = arrivalRV r.1 ω := rfl

/-- Sample-path reconstruction from a phase-`q` arrival prefix `Fin (phaseStart q) → J`. -/
def phasePrefixPad (inst : AllocationInstance I_r I_c J K) (q : ℕ)
    (arr : Fin (inst.phaseStart q) → J) : SamplePath I_r I_c J K := fun t ↦
  if ht : t < inst.phaseStart q then (arr ⟨t, ht⟩, (fun _ ↦ (0, 0, 0)), 0, 0)
  else (inst.nullCustomer, (fun _ ↦ (0, 0, 0)), 0, 0)

theorem phasePrefixPad_def (inst : AllocationInstance I_r I_c J K) (q : ℕ)
    (arr : Fin (inst.phaseStart q) → J) (t : ℕ) :
    inst.phasePrefixPad q arr t =
      if ht : t < inst.phaseStart q then (arr ⟨t, ht⟩, (fun _ ↦ (0, 0, 0)), 0, 0)
      else (inst.nullCustomer, (fun _ ↦ (0, 0, 0)), 0, 0) := rfl

theorem virtualWeight_eq_phasePrefixPad [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q s : ℕ) (hs : s ≤ inst.phaseHalf q)
    (ω : SamplePath I_r I_c J K) :
    inst.virtualWeight κ δ q ω s =
      inst.virtualWeight κ δ q (inst.phasePrefixPad q (inst.phasePrefixArr q ω)) s :=
  inst.virtualWeight_eq_of_eqOn κ δ q s
    (fun r hr ↦ by
      have hlt : r < inst.phaseStart q :=
        hr.trans_le (hs.trans (inst.phaseHalf_lt_phaseStart q).le)
      simp [arrivalRV_def, phasePrefixPad_def, phasePrefixArr_def, hlt])
    (fun t ht ↦ by
      have ht' := Finset.mem_Ico.mp ht
      simp [arrivalRV_def, phasePrefixPad_def, phasePrefixArr_def, ht'.2])

/-- Virtual weight index selected by a step sample `y : StepSample`. -/
noncomputable def stepVirtualIdx (inst : AllocationInstance I_r I_c J K) (q : ℕ)
    (y : StepSample I_r I_c J K) : Fin (inst.phaseHalf q) :=
  ⟨min (Nat.floor (max y.2.2.1 0 * (inst.phaseHalf q : ℝ))) (inst.phaseHalf q - 1), by
    have := inst.one_le_phaseHalf q; omega⟩

theorem stepVirtualIdx_val (inst : AllocationInstance I_r I_c J K) (q : ℕ)
    (y : StepSample I_r I_c J K) :
    (inst.stepVirtualIdx q y).1 =
      min (Nat.floor (max y.2.2.1 0 * (inst.phaseHalf q : ℝ))) (inst.phaseHalf q - 1) := rfl

theorem stepVirtualIdx_eq_sampledVirtualIdx (inst : AllocationInstance I_r I_c J K) (q t : ℕ)
    (ω : SamplePath I_r I_c J K) :
    inst.stepVirtualIdx q (ω t) = inst.sampledVirtualIdx q t ω := rfl

/-- Acceptance-coin indicator flag at a single step sample `y : StepSample`. -/
@[no_expose] noncomputable def stepAcceptFlag [Fintype I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K) (δ η : ℝ) (q : ℕ)
    (y : StepSample I_r I_c J K) : Bool := by
  classical exact decide (y.2.2.2 ≤ 1 / (1 + inst.barEpsD δ q + η))

theorem stepAcceptFlag_eq_true_iff [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J]
    [Fintype K] (inst : AllocationInstance I_r I_c J K) (δ η : ℝ) (q : ℕ)
    (y : StepSample I_r I_c J K) :
    inst.stepAcceptFlag δ η q y = true ↔ y.2.2.2 ≤ 1 / (1 + inst.barEpsD δ q + η) := by
  classical simp [stepAcceptFlag]

theorem stepAcceptFlag_eq_acceptCoinFlag [Fintype I_r] [Fintype I_c] [Nonempty I_c] [Fintype J]
    [Fintype K] (inst : AllocationInstance I_r I_c J K) (δ η : ℝ) (q t : ℕ)
    (ω : SamplePath I_r I_c J K) :
    inst.stepAcceptFlag δ η q (ω t) = inst.acceptCoinFlag δ η q t ω := by
  apply Bool.eq_iff_iff.mpr
  rw [stepAcceptFlag_eq_true_iff, acceptCoinFlag_eq_true_iff, acceptCoinRV_def]

/-- Coupled `\tilde{O}(t)` outcome evaluated from `(arr_prefix, ω t)`. -/
noncomputable def tildeOutcomeStep [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (arr : Fin (inst.phaseStart q) → J) (y : StepSample I_r I_c J K) : Outcome I_r I_c :=
  y.2.1 (y.1, κ (inst.virtualWeight κ δ q (inst.phasePrefixPad q arr)
    (inst.stepVirtualIdx q y).1) y.1)

theorem tildeOutcomeStep_def [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (arr : Fin (inst.phaseStart q) → J) (y : StepSample I_r I_c J K) :
    inst.tildeOutcomeStep κ δ q arr y =
      y.2.1 (y.1, κ (inst.virtualWeight κ δ q (inst.phasePrefixPad q arr)
        (inst.stepVirtualIdx q y).1) y.1) := rfl

theorem tildeOutcomeStep_eq [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) {q t : ℕ}
    (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q)
    (ω : SamplePath I_r I_c J K) :
    inst.tildeOutcomeStep κ δ q (inst.phasePrefixArr q ω) (ω t) =
      tildeOutcome inst κ δ t ω := by
  rw [tildeOutcomeStep, tildeOutcome_def, policyOutcome_def,
    tildeAction_phase inst κ δ ht1 ht2, arrivalRV_def, outcomeRV_def,
    stepVirtualIdx_eq_sampledVirtualIdx]
  have hs := (inst.sampledVirtualIdx q t ω).isLt.le
  rw [← inst.virtualWeight_eq_phasePrefixPad κ δ q _ hs ω]

/-- Coupled `\hat{O}(t)` outcome evaluated from `(arr_prefix, ω t)`. -/
noncomputable def hatOutcomeStep [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ η : ℝ) (q : ℕ)
    (arr : Fin (inst.phaseStart q) → J) (y : StepSample I_r I_c J K) : Outcome I_r I_c :=
  if inst.stepAcceptFlag δ η q y then inst.tildeOutcomeStep κ δ q arr y
  else y.2.1 (y.1, inst.nullAction)

theorem hatOutcomeStep_eq [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) {q t : ℕ}
    (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q)
    (ω : SamplePath I_r I_c J K) :
    inst.hatOutcomeStep κ δ η q (inst.phasePrefixArr q ω) (ω t) =
      hatOutcome inst κ warmup δ η t ω := by
  rw [hatOutcomeStep, hatOutcome_def, policyOutcome_def,
    hatAction_phase inst κ warmup δ η ht1 ht2, stepAcceptFlag_eq_acceptCoinFlag]
  cases inst.acceptCoinFlag δ η q t ω
  · simp [arrivalRV_def, outcomeRV_def]
  · simp [inst.tildeOutcomeStep_eq κ δ ht1 ht2, tildeOutcome_def, policyOutcome_def]

/-- Pairwise disjoint blocks of steps from `[phaseStart q, ∞)` together with the phase-`q`
arrival prefix `Fin (phaseStart q) → J` induce conditionally independent observables given
`historySigma (inst.phaseStart q)`. -/
theorem iCondIndepFun_stepBlocks_historySigma {κ : Type*} {γ : κ → Type*}
    [Countable I_r] [Countable I_c] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    [Fintype J] [Fintype K] [∀ k, MeasurableSpace (γ k)]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (q : ℕ)
    {S : κ → Set ℕ} (hS_ge : ∀ k, ∀ t ∈ S k, inst.phaseStart q ≤ t)
    (hS_disj : Pairwise fun k₁ k₂ ↦ Disjoint (S k₁) (S k₂))
    {f : ∀ k, (Fin (inst.phaseStart q) → J) × (S k → StepSample I_r I_c J K) → γ k}
    (hf_meas : ∀ k, Measurable (f k)) :
    @iCondIndepFun (SamplePath I_r I_c J K) κ
      (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      MeasurableSpace.pi standardBorelSpace_samplePath (historySigma_le _) γ _
      (fun k ω ↦ f k (inst.phasePrefixArr q ω, fun t : S k ↦ ω t.1))
      inst.pathMeasure _ := by
  have hSB : @StandardBorelSpace (SamplePath I_r I_c J K) MeasurableSpace.pi :=
    standardBorelSpace_samplePath
  let X : SamplePath I_r I_c J K → (Fin (inst.phaseStart q) → J) := inst.phasePrefixArr q
  have hX : Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K)
      (inst.phaseStart q)] X := measurable_pi_custom fun r ↦ by
    have hstep : Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K)
        (inst.phaseStart q)] (fun ω : SamplePath I_r I_c J K ↦ ω r.1) := by
      rw [historySigma_def]
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun s (ω : SamplePath I_r I_c J K) ↦ ω s) (Set.mem_Iio.mpr r.isLt)
    exact measurable_fst.comp hstep
  let Z : ∀ k, SamplePath I_r I_c J K → (S k → StepSample I_r I_c J K) :=
    fun k ω t ↦ ω t.1
  have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
  have hZ_indep : iIndepFun Z inst.pathMeasure := by
    rw [iIndepFun_iff_iIndep]
    have hfun : (fun k ↦ MeasurableSpace.pi.comap (Z k)) = fun k ↦
        TauCeti.Probability.blockSigma (fun r (ω : SamplePath I_r I_c J K) ↦ ω r) (S k) :=
      funext fun k ↦ (TauCeti.Probability.blockSigma_eq_comap_restrict
        (fun r (ω : SamplePath I_r I_c J K) ↦ ω r) (S k)).symm
    rw [hfun]
    exact iIndep_blockSigma_of_pairwiseDisjoint inst.iIndepFun_stepEval measurable_pi_apply hS_disj
  have hZmH : Indep (⨆ k, MeasurableSpace.pi.comap (Z k))
      (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      inst.pathMeasure := by
    have hle : (⨆ k, MeasurableSpace.pi.comap (Z k)) ≤
        TauCeti.Probability.blockSigma
          (fun r (ω : SamplePath I_r I_c J K) ↦ ω r) (Set.Ici (inst.phaseStart q)) := by
      refine iSup_le fun k ↦ ?_
      rw [← TauCeti.Probability.blockSigma_eq_comap_restrict
        (fun r (ω : SamplePath I_r I_c J K) ↦ ω r) (S k)]
      exact TauCeti.Probability.blockSigma_mono fun t ht ↦ Set.mem_Ici.mpr (hS_ge k t ht)
    have hdisj : Disjoint (Set.Ici (inst.phaseStart q)) (Set.Iio (inst.phaseStart q)) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦
        (not_lt_of_ge (Set.mem_Ici.mp h1)) (Set.mem_Iio.mp h2)
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
      inst.iIndepFun_stepEval measurable_pi_apply hdisj
    rw [← historySigma_def] at hind
    exact indep_of_indep_of_le_left hind hle
  exact @iCondIndepFun_comp_of_indep _ _ _ _ _ _ _ hSB _ _ _ _ _ (historySigma_le _)
    X hX Z hZ_meas hZ_indep hZmH f hf_meas

private lemma measurable_hatOutcomeStep [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) (κ : PMF (I_r ⊕ I_c) → J → K)
    (δ η : ℝ) (q : ℕ) :
    Measurable (fun p : (Fin (inst.phaseStart q) → J) × StepSample I_r I_c J K ↦
      inst.hatOutcomeStep κ δ η q p.1 p.2) := by
  refine measurable_prod_of_finite_left fun arr ↦ ?_
  let idx : StepSample I_r I_c J K → J × Fin (inst.phaseHalf q) × Bool :=
    fun y ↦ (y.1, inst.stepVirtualIdx q y, inst.stepAcceptFlag δ η q y)
  have hidx : Measurable idx := by
    refine measurable_fst.prodMk (Measurable.prodMk ?_ ?_)
    · have h1 : Measurable (fun y : StepSample I_r I_c J K ↦
          min (Nat.floor (max y.2.2.1 0 * (inst.phaseHalf q : ℝ))) (inst.phaseHalf q - 1)) :=
        (Nat.measurable_floor.comp ((Measurable.max
          (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_const).mul
          measurable_const)).min measurable_const
      intro S _
      have heq : inst.stepVirtualIdx q ⁻¹' S =
          (fun y ↦ (inst.stepVirtualIdx q y).1) ⁻¹' (Fin.val '' S) := by
        ext y; exact Fin.val_injective.mem_set_image.symm
      rw [heq]; exact h1 MeasurableSet.of_discrete
    · have hset : MeasurableSet
          {y : StepSample I_r I_c J K | y.2.2.2 ≤ 1 / (1 + inst.barEpsD δ q + η)} :=
        (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurableSet_Iic
      have heq : inst.stepAcceptFlag δ η q = fun y ↦
          if y.2.2.2 ≤ 1 / (1 + inst.barEpsD δ q + η) then true else false := by
        ext y; split_ifs with h
        · exact (inst.stepAcceptFlag_eq_true_iff δ η q y).mpr h
        · by_contra hne
          have htf : inst.stepAcceptFlag δ η q y = true := by
            cases hval : inst.stepAcceptFlag δ η q y <;> simp_all
          exact h ((inst.stepAcceptFlag_eq_true_iff δ η q y).mp htf)
      rw [heq]; exact Measurable.ite hset measurable_const measurable_const
  let act : J × Fin (inst.phaseHalf q) × Bool → J × K := fun d ↦
    (d.1, if d.2.2 then κ (inst.virtualWeight κ δ q (inst.phasePrefixPad q arr) d.2.1.1) d.1
      else inst.nullAction)
  intro S hS
  have heq : (fun y : StepSample I_r I_c J K ↦ inst.hatOutcomeStep κ δ η q arr y) ⁻¹' S =
      ⋃ d : J × Fin (inst.phaseHalf q) × Bool,
        (idx ⁻¹' {d}) ∩ ((fun y : StepSample I_r I_c J K ↦ y.2.1 (act d)) ⁻¹' S) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ⟨idx y, rfl, ?_⟩, fun ⟨d, hd, hy⟩ ↦ ?_⟩
    · cases hfl : inst.stepAcceptFlag δ η q y <;>
        simpa [hatOutcomeStep, tildeOutcomeStep, act, idx, hfl] using hy
    · have hact : act (idx y) = act d := congrArg act hd
      rw [← hact] at hy
      cases hfl : inst.stepAcceptFlag δ η q y <;>
        simpa [hatOutcomeStep, tildeOutcomeStep, act, idx, hfl] using hy
  rw [heq]
  exact MeasurableSet.iUnion fun d ↦
    (hidx (MeasurableSet.singleton d)).inter
      (((measurable_pi_apply (act d)).comp (measurable_fst.comp measurable_snd)) hS)

private noncomputable def acceptIndBlock [Fintype I_r] [Nonempty I_r] [Fintype I_c]
    [Nonempty I_c] [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ η : ℝ) (q t : ℕ)
    (p : (Fin (inst.phaseStart q) → J) × (↥(Set.Ico (t - inst.dMax) t) → StepSample I_r I_c J K)) :
    ℝ := by
  classical
  exact if ∀ i : I_c,
      (∑ τ ∈ Finset.Ico (t - inst.dMax) t,
        if hτ : τ ∈ Set.Ico (t - inst.dMax) t then
          if t - τ + 1 ≤ (inst.hatOutcomeStep κ δ η q p.1 (p.2 ⟨τ, hτ⟩)).2.2 i
          then (inst.hatOutcomeStep κ δ η q p.1 (p.2 ⟨τ, hτ⟩)).2.1 i else 0
        else 0) ≤ inst.capacity i - inst.aMax
    then 1 else 0

private lemma acceptIndBlock_eq [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) {q t : ℕ}
    (ht1 : inst.barTauStart q ≤ t) (ht2 : t < inst.phaseEnd q)
    (ω : SamplePath I_r I_c J K) :
    acceptIndBlock inst κ δ η q t
        (inst.phasePrefixArr q ω, fun τ : ↥(Set.Ico (t - inst.dMax) t) ↦ ω τ.1) =
      acceptInd inst κ warmup δ η t ω := by
  classical
  have hbar : inst.barTauStart q = inst.phaseStart q + inst.dMax := inst.barTauStart_eq q
  have hsum : ∀ i : I_c,
      (∑ τ ∈ Finset.Ico (t - inst.dMax) t,
        if hτ : τ ∈ Set.Ico (t - inst.dMax) t then
          if t - τ + 1 ≤ (inst.hatOutcomeStep κ δ η q (inst.phasePrefixArr q ω) (ω τ)).2.2 i
          then (inst.hatOutcomeStep κ δ η q (inst.phasePrefixArr q ω) (ω τ)).2.1 i else 0
        else 0) =
      ∑ τ ∈ Finset.Ico (t - inst.dMax) t,
        if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω
          then hatUsage inst κ warmup δ η τ i ω else 0 := fun i ↦ by
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτ' := Finset.mem_Ico.mp hτ
    have hτ_mem : τ ∈ Set.Ico (t - inst.dMax) t := Set.mem_Ico.mpr hτ'
    have hτ1 : inst.phaseStart q ≤ τ := by omega
    have hτ2 : τ < inst.phaseEnd q := hτ'.2.trans ht2
    simp only [hτ_mem, ↓reduceDIte, inst.hatOutcomeStep_eq κ warmup δ η hτ1 hτ2 ω]
    rfl
  by_cases hcond : ∀ i : I_c,
      (∑ τ ∈ Finset.Ico (t - inst.dMax) t,
        if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω
          then hatUsage inst κ warmup δ η τ i ω else 0) ≤ inst.capacity i - inst.aMax
  · rw [(acceptInd_eq_one_iff inst κ warmup δ η t ω).mpr hcond]
    simp only [acceptIndBlock]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (fun i ↦ (hsum i).symm ▸ hcond i) h
  · rw [(acceptInd_eq_zero_iff inst κ warmup δ η t ω).mpr hcond]
    simp only [acceptIndBlock]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (fun i ↦ (hsum i) ▸ h i) hcond

private lemma measurable_acceptIndBlock [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) (κ : PMF (I_r ⊕ I_c) → J → K)
    (δ η : ℝ) (q t : ℕ) :
    Measurable (acceptIndBlock inst κ δ η q t) := by
  classical
  refine measurable_prod_of_finite_left fun arr ↦ ?_
  have hhat : Measurable (fun y : StepSample I_r I_c J K ↦ inst.hatOutcomeStep κ δ η q arr y) :=
    (inst.measurable_hatOutcomeStep κ δ η q).comp (measurable_const.prodMk measurable_id)
  have hterm : ∀ i : I_c, Measurable (fun blk : ↥(Set.Ico (t - inst.dMax) t) →
      StepSample I_r I_c J K ↦ ∑ τ ∈ Finset.Ico (t - inst.dMax) t,
        if hτ : τ ∈ Set.Ico (t - inst.dMax) t then
          if t - τ + 1 ≤ (inst.hatOutcomeStep κ δ η q arr (blk ⟨τ, hτ⟩)).2.2 i
          then (inst.hatOutcomeStep κ δ η q arr (blk ⟨τ, hτ⟩)).2.1 i else 0
        else 0) := fun i ↦ by
    refine Finset.measurable_sum _ fun τ hτ ↦ ?_
    have hτ' : τ ∈ Set.Ico (t - inst.dMax) t := Set.mem_Ico.mpr (Finset.mem_Ico.mp hτ)
    simp only [hτ', ↓reduceDIte]
    have hblk : Measurable (fun blk : ↥(Set.Ico (t - inst.dMax) t) → StepSample I_r I_c J K ↦
        inst.hatOutcomeStep κ δ η q arr (blk ⟨τ, hτ'⟩)) :=
      hhat.comp (measurable_pi_apply (⟨τ, hτ'⟩ : ↥(Set.Ico (t - inst.dMax) t)))
    exact Measurable.ite
      (((measurable_outcome_duration i).comp hblk)
        (MeasurableSet.of_discrete (s := Set.Ici (t - τ + 1))))
      ((measurable_outcome_usage i).comp hblk) measurable_const
  have hset : MeasurableSet {blk : ↥(Set.Ico (t - inst.dMax) t) → StepSample I_r I_c J K |
      ∀ i : I_c, (∑ τ ∈ Finset.Ico (t - inst.dMax) t,
        if hτ : τ ∈ Set.Ico (t - inst.dMax) t then
          if t - τ + 1 ≤ (inst.hatOutcomeStep κ δ η q arr (blk ⟨τ, hτ⟩)).2.2 i
          then (inst.hatOutcomeStep κ δ η q arr (blk ⟨τ, hτ⟩)).2.1 i else 0
        else 0) ≤ inst.capacity i - inst.aMax} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ (hterm i) measurableSet_Iic
  have heq : (fun blk ↦ acceptIndBlock inst κ δ η q t (arr, blk)) = fun blk ↦
      if ∀ i : I_c, (∑ τ ∈ Finset.Ico (t - inst.dMax) t,
          if hτ : τ ∈ Set.Ico (t - inst.dMax) t then
            if t - τ + 1 ≤ (inst.hatOutcomeStep κ δ η q arr (blk ⟨τ, hτ⟩)).2.2 i
            then (inst.hatOutcomeStep κ δ η q arr (blk ⟨τ, hτ⟩)).2.1 i else 0
          else 0) ≤ inst.capacity i - inst.aMax
      then (1 : ℝ) else 0 := by
    ext blk; simp only [acceptIndBlock]
  rw [heq]
  exact Measurable.ite hset measurable_const measurable_const

theorem condIndepFun_hatReward_acceptInd [Fintype I_r]
    [Nonempty I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) {q t : ℕ}
    (ht1 : inst.barTauStart q ≤ t) (ht2 : t < inst.phaseEnd q) (i : I_r) :
    @CondIndepFun (SamplePath I_r I_c J K)
      (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      MeasurableSpace.pi standardBorelSpace_samplePath (historySigma_le _) ℝ ℝ _ _
      (hatReward inst κ warmup δ η t i) (acceptInd inst κ warmup δ η t) inst.pathMeasure _ := by
  let S : Bool → Set ℕ := fun b ↦ if b then {t} else Set.Ico (t - inst.dMax) t
  have hS_ge : ∀ b, ∀ τ ∈ S b, inst.phaseStart q ≤ τ := fun b τ hτ ↦ by
    have hbar := inst.barTauStart_eq q
    cases b
    · have := Set.mem_Ico.mp hτ; omega
    · have := Set.mem_singleton_iff.mp hτ; subst this; omega
  have hS_disj : Pairwise fun b₁ b₂ ↦ Disjoint (S b₁) (S b₂) := fun b₁ b₂ hne ↦ by
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simp only [S, Bool.false_eq_true, ↓reduceIte]; rw [Set.disjoint_singleton_right]
      exact fun h ↦ by have := Set.mem_Ico.mp h; omega
    · simp only [S, Bool.false_eq_true, ↓reduceIte]; rw [Set.disjoint_singleton_left]
      exact fun h ↦ by have := Set.mem_Ico.mp h; omega
    · exact absurd rfl hne
  let f : ∀ b, (Fin (inst.phaseStart q) → J) × (S b → StepSample I_r I_c J K) → ℝ
    | true, p => (inst.hatOutcomeStep κ δ η q p.1 (p.2 ⟨t, by simp [S]⟩)).1 i
    | false, p => acceptIndBlock inst κ δ η q t
        (p.1, fun τ ↦ p.2 ⟨τ.1, by simp [S, τ.2]⟩)
  have hf_meas : ∀ b, Measurable (f b) := fun b ↦ by
    cases b
    · exact (inst.measurable_acceptIndBlock κ δ η q t).comp (measurable_fst.prodMk
        (measurable_pi_iff.mpr fun τ ↦ (measurable_pi_apply _).comp measurable_snd))
    · have hproj : Measurable (fun p : (Fin (inst.phaseStart q) → J) ×
          (S true → StepSample I_r I_c J K) ↦ (p.1, p.2 ⟨t, by simp [S]⟩)) :=
        measurable_fst.prodMk ((measurable_pi_apply (⟨t, by simp [S]⟩ : ↥(S true))).comp
          measurable_snd)
      exact (measurable_outcome_reward i).comp
        ((inst.measurable_hatOutcomeStep κ δ η q).comp hproj)
  have hci := inst.iCondIndepFun_stepBlocks_historySigma q hS_ge hS_disj hf_meas
  have hci_pair : @CondIndepFun (SamplePath I_r I_c J K)
      (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      MeasurableSpace.pi standardBorelSpace_samplePath (historySigma_le _) ℝ ℝ _ _
      (fun ω ↦ f true (inst.phasePrefixArr q ω, fun τ : S true ↦ ω τ.1))
      (fun ω ↦ f false (inst.phasePrefixArr q ω, fun τ : S false ↦ ω τ.1))
      inst.pathMeasure _ :=
    Kernel.iIndepFun.indepFun hci (show (true : Bool) ≠ false by decide)
  have ht_ge : inst.phaseStart q ≤ t := (inst.phaseStart_le_barTauStart q).trans ht1
  have hleft : (fun ω ↦ f true (inst.phasePrefixArr q ω, fun τ : S true ↦ ω τ.1)) =
      hatReward inst κ warmup δ η t i := by
    ext ω
    change (inst.hatOutcomeStep κ δ η q (inst.phasePrefixArr q ω) (ω t)).1 i = _
    rw [inst.hatOutcomeStep_eq κ warmup δ η ht_ge ht2 ω]
    rfl
  have hright : (fun ω ↦ f false (inst.phasePrefixArr q ω, fun τ : S false ↦ ω τ.1)) =
      acceptInd inst κ warmup δ η t := by
    ext ω
    change acceptIndBlock inst κ δ η q t (inst.phasePrefixArr q ω, fun τ ↦ ω τ.1) = _
    exact acceptIndBlock_eq inst κ warmup δ η ht1 ht2 ω
  rwa [← hleft, ← hright]

theorem iCondIndepFun_hatActiveUsage_window [Fintype I_r]
    [Nonempty I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) {q t : ℕ}
    (ht1 : inst.barTauStart q ≤ t) (ht2 : t < inst.phaseEnd q) (i : I_c) :
    @iCondIndepFun (SamplePath I_r I_c J K) ↥(Finset.Ico (t - inst.dMax) t)
      (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      MeasurableSpace.pi standardBorelSpace_samplePath (historySigma_le _)
      (fun _ ↦ ℝ) _
      (fun (τ : ↥(Finset.Ico (t - inst.dMax) t)) ω ↦
        (hatUsage inst κ warmup δ η τ.1 i ω / inst.aMax) *
          (if t - τ.1 + 1 ≤ hatDuration inst κ warmup δ η τ.1 i ω then (1 : ℝ) else 0))
      inst.pathMeasure _ := by
  let S : ↥(Finset.Ico (t - inst.dMax) t) → Set ℕ := fun τ ↦ {τ.1}
  have hS_ge : ∀ τ : ↥(Finset.Ico (t - inst.dMax) t), ∀ r ∈ S τ, inst.phaseStart q ≤ r :=
    fun τ r hr ↦ by
      have hbar := inst.barTauStart_eq q
      have hτ := Finset.mem_Ico.mp τ.2
      have := Set.mem_singleton_iff.mp hr
      subst this; omega
  have hS_disj : Pairwise fun τ₁ τ₂ ↦ Disjoint (S τ₁) (S τ₂) := fun τ₁ τ₂ hne ↦ by
    dsimp only [S]; rw [Set.disjoint_singleton]
    exact fun h ↦ hne (Subtype.ext h)
  let f : ∀ τ : ↥(Finset.Ico (t - inst.dMax) t),
      (Fin (inst.phaseStart q) → J) × (S τ → StepSample I_r I_c J K) → ℝ := fun τ p ↦
    let out := inst.hatOutcomeStep κ δ η q p.1 (p.2 ⟨τ.1, Set.mem_singleton _⟩)
    (out.2.1 i / inst.aMax) * (if t - τ.1 + 1 ≤ out.2.2 i then (1 : ℝ) else 0)
  have hf_meas : ∀ τ, Measurable (f τ) := fun τ ↦ by
    have hproj : Measurable (fun p : (Fin (inst.phaseStart q) → J) ×
        (S τ → StepSample I_r I_c J K) ↦ (p.1, p.2 ⟨τ.1, Set.mem_singleton _⟩)) :=
      measurable_fst.prodMk
        ((measurable_pi_apply (⟨τ.1, Set.mem_singleton _⟩ : ↥(S τ))).comp measurable_snd)
    have hout := (inst.measurable_hatOutcomeStep κ δ η q).comp hproj
    exact (((measurable_outcome_usage i).comp hout).div_const _).mul
      (Measurable.ite (((measurable_outcome_duration i).comp hout)
        (MeasurableSet.of_discrete (s := Set.Ici (t - τ.1 + 1))))
        measurable_const measurable_const)
  have hci := inst.iCondIndepFun_stepBlocks_historySigma q hS_ge hS_disj hf_meas
  have heq : (fun τ (ω : SamplePath I_r I_c J K) ↦
        f τ (inst.phasePrefixArr q ω, fun r : S τ ↦ ω r.1)) =
      (fun (τ : ↥(Finset.Ico (t - inst.dMax) t)) ω ↦
        (hatUsage inst κ warmup δ η τ.1 i ω / inst.aMax) *
          (if t - τ.1 + 1 ≤ hatDuration inst κ warmup δ η τ.1 i ω then (1 : ℝ) else 0)) := by
    ext τ ω
    have hτ := Finset.mem_Ico.mp τ.2
    have hbar := inst.barTauStart_eq q
    have hτ1 : inst.phaseStart q ≤ τ.1 := by omega
    have hτ2 : τ.1 < inst.phaseEnd q := hτ.2.trans ht2
    change ((inst.hatOutcomeStep κ δ η q (inst.phasePrefixArr q ω) (ω τ.1)).2.1 i / inst.aMax) *
        (if t - τ.1 + 1 ≤ (inst.hatOutcomeStep κ δ η q (inst.phasePrefixArr q ω)
          (ω τ.1)).2.2 i then (1 : ℝ) else 0) = _
    rw [inst.hatOutcomeStep_eq κ warmup δ η hτ1 hτ2 ω]
    rfl
  rwa [heq] at hci

theorem iCondIndepFun_hatReward_mul_acceptInd_stride
    [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (q ℓ : ℕ) (i : I_r) :
    @iCondIndepFun (SamplePath I_r I_c J K)
      {t : ℕ // t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q) ∧
          (t - inst.barTauStart q) % (inst.dMax + 1) = ℓ}
      (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      MeasurableSpace.pi standardBorelSpace_samplePath (historySigma_le _)
      (fun _ ↦ ℝ) _
      (fun (t : {t : ℕ // t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q) ∧
          (t - inst.barTauStart q) % (inst.dMax + 1) = ℓ}) ω ↦
        hatReward inst κ warmup δ η t.1 i ω * acceptInd inst κ warmup δ η t.1 ω)
      inst.pathMeasure _ := by
  let ι := {t : ℕ // t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q) ∧
    (t - inst.barTauStart q) % (inst.dMax + 1) = ℓ}
  let S : ι → Set ℕ := fun t ↦ Set.Icc (t.1 - inst.dMax) t.1
  have hS_ge : ∀ t : ι, ∀ τ ∈ S t, inst.phaseStart q ≤ τ := fun t τ hτ ↦ by
    have hbar := inst.barTauStart_eq q
    have ht := Finset.mem_Ico.mp t.2.1
    have hτ' := Set.mem_Icc.mp hτ
    omega
  have hS_disj : Pairwise fun t₁ t₂ ↦ Disjoint (S t₁) (S t₂) := fun t₁ t₂ hne ↦ by
    dsimp only [S]; rw [Set.disjoint_left]
    intro τ h1 h2
    have h1' := Set.mem_Icc.mp h1
    have h2' := Set.mem_Icc.mp h2
    have hm1 := Finset.mem_Ico.mp t₁.2.1
    have hm2 := Finset.mem_Ico.mp t₂.2.1
    have hmod1 : (t₁.1 - inst.barTauStart q) % (inst.dMax + 1) = ℓ := t₁.2.2
    have hmod2 : (t₂.1 - inst.barTauStart q) % (inst.dMax + 1) = ℓ := t₂.2.2
    have hne_val : t₁.1 ≠ t₂.1 := fun h ↦ hne (Subtype.ext h)
    have hdiv1 := Nat.div_add_mod (t₁.1 - inst.barTauStart q) (inst.dMax + 1)
    have hdiv2 := Nat.div_add_mod (t₂.1 - inst.barTauStart q) (inst.dMax + 1)
    rw [hmod1] at hdiv1; rw [hmod2] at hdiv2
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hsub : t₁.1 - inst.barTauStart q < t₂.1 - inst.barTauStart q := by omega
      have hq : (t₁.1 - inst.barTauStart q) / (inst.dMax + 1) <
          (t₂.1 - inst.barTauStart q) / (inst.dMax + 1) := by
        by_contra hle; have hle' := Nat.le_of_not_lt hle
        have := Nat.mul_le_mul_left (inst.dMax + 1) hle'; omega
      have hmul := Nat.mul_le_mul_left (inst.dMax + 1) (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at hmul; omega
    · have hsub : t₂.1 - inst.barTauStart q < t₁.1 - inst.barTauStart q := by omega
      have hq : (t₂.1 - inst.barTauStart q) / (inst.dMax + 1) <
          (t₁.1 - inst.barTauStart q) / (inst.dMax + 1) := by
        by_contra hle; have hle' := Nat.le_of_not_lt hle
        have := Nat.mul_le_mul_left (inst.dMax + 1) hle'; omega
      have hmul := Nat.mul_le_mul_left (inst.dMax + 1) (Nat.succ_le_of_lt hq)
      rw [Nat.mul_succ] at hmul; omega
  let f : ∀ t : ι, (Fin (inst.phaseStart q) → J) × (S t → StepSample I_r I_c J K) → ℝ :=
    fun t p ↦
      (inst.hatOutcomeStep κ δ η q p.1 (p.2 ⟨t.1, Set.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩)).1
        i * acceptIndBlock inst κ δ η q t.1
          (p.1, fun τ ↦ p.2 ⟨τ.1, by
            have hτ := Set.mem_Ico.mp τ.2
            exact Set.mem_Icc.mpr ⟨hτ.1, hτ.2.le⟩⟩)
  have hf_meas : ∀ t : ι, Measurable (f t) := fun t ↦ by
    have h1 : Measurable (fun p : (Fin (inst.phaseStart q) → J) ×
        (S t → StepSample I_r I_c J K) ↦
        (inst.hatOutcomeStep κ δ η q p.1
          (p.2 ⟨t.1, Set.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩)).1 i) :=
      (measurable_outcome_reward i).comp ((inst.measurable_hatOutcomeStep κ δ η q).comp
        (measurable_fst.prodMk ((measurable_pi_apply
          (⟨t.1, Set.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩ : ↥(S t))).comp measurable_snd)))
    have h2 : Measurable (fun p : (Fin (inst.phaseStart q) → J) ×
        (S t → StepSample I_r I_c J K) ↦
        acceptIndBlock inst κ δ η q t.1 (p.1, fun τ ↦ p.2 ⟨τ.1, by
          have hτ := Set.mem_Ico.mp τ.2
          exact Set.mem_Icc.mpr ⟨hτ.1, hτ.2.le⟩⟩)) :=
      (inst.measurable_acceptIndBlock κ δ η q t.1).comp (measurable_fst.prodMk
        (measurable_pi_iff.mpr fun τ ↦ (measurable_pi_apply _).comp measurable_snd))
    exact h1.mul h2
  have hci := inst.iCondIndepFun_stepBlocks_historySigma q hS_ge hS_disj hf_meas
  have heq : (fun t : ι ↦ fun ω : SamplePath I_r I_c J K ↦
        f t (inst.phasePrefixArr q ω, fun τ : S t ↦ ω τ.1)) =
      fun t : ι ↦ fun ω ↦ hatReward inst κ warmup δ η t.1 i ω *
        acceptInd inst κ warmup δ η t.1 ω := by
    ext t ω
    have hm := Finset.mem_Ico.mp t.2.1
    have ht_ge : inst.phaseStart q ≤ t.1 := (inst.phaseStart_le_barTauStart q).trans hm.1
    change (inst.hatOutcomeStep κ δ η q (inst.phasePrefixArr q ω) (ω t.1)).1 i *
        acceptIndBlock inst κ δ η q t.1 (inst.phasePrefixArr q ω, fun τ ↦ ω τ.1) = _
    rw [inst.hatOutcomeStep_eq κ warmup δ η ht_ge hm.2 ω,
      acceptIndBlock_eq inst κ warmup δ η hm.1 hm.2 ω]
    rfl
  rwa [heq] at hci

end PhaseFactorizations

end AllocationInstance

end Papers.arxiv_2212_02855
