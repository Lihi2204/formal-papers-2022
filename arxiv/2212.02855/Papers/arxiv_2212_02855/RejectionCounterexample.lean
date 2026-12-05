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

public import Papers.arxiv_2212_02855.Algorithm
public import Papers.arxiv_2212_02855.RejectionCounterexampleInstance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2212_02855.AppendixBridges
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Phase Rejection Counterexample under `AssCap` and `etaPaper` (`lem:bounding_reject`, Erratum 2)

This module proves that `lem:bounding_reject` (`iMWU_v7.tex`,
lines 589–593) fails under `AssCap` and `etaPaper` on the regular `60`-resource
independent Bernoulli instance `rejCounterInstance` (`RejectionCounterexampleInstance.lean`):

- `lem_bounding_reject_paper_counterexample`: at `δ = 1 / 100`, `q = 80`, and
  `t = barTauStart 80` (satisfying `4096 * (gamma / cMin)^2 * log((|I_r| + |I_c|) / δ) ≤
  phaseStart 80` and `t < phaseEnd 80`), for every optimization oracle `κ` and warm-up action
  `warmup`, the conditional acceptance probability given `historySigma (phaseStart 80)` under
  `etaPaper` is strictly below `1 - 2 * √ξ` with probability `1 > 3 * δ`.

## Formalization Notes

Documents Erratum 2 (`lem:bounding_reject`); see `Papers/arxiv_2212_02855/PhaseRejection.lean`
(`AllocationInstance.lem_bounding_reject_repaired`) for the repaired bound under `RepairedAssCap`
and `etaRepaired`, and `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

section RejectionCounterexample

private noncomputable def rejPA : ℝ :=
  1 / (1 + rejCounterInstance.barEpsD (1 / 100) 80 + rejCounterInstance.etaPaper)

private noncomputable def rejSWin : Finset ℕ :=
  Finset.Ico (rejCounterInstance.phaseStart 80 + 1) (rejCounterInstance.barTauStart 80)

private lemma measurable_decide_of_measurableSet {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet[m] {ω | P ω}) :
    Measurable[m] (fun ω ↦ decide (P ω)) := by
  intro S _
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · have heq : (fun ω ↦ decide (P ω)) ⁻¹' S = Set.univ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      cases decide (P ω)
      · exact hf
      · exact ht
    rw [heq]; exact MeasurableSet.univ
  · have heq : (fun ω ↦ decide (P ω)) ⁻¹' S = {ω | P ω} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      by_cases h : P ω
      · simp [h, ht]
      · simp [h, hf]
    rw [heq]; exact hP
  · have heq : (fun ω ↦ decide (P ω)) ⁻¹' S = {ω | P ω}ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
      by_cases h : P ω
      · simp [h, ht]
      · simp [h, hf]
    rw [heq]; exact hP.compl
  · have heq : (fun ω ↦ decide (P ω)) ⁻¹' S = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      cases decide (P ω)
      · exact hf
      · exact ht
    rw [heq]; exact MeasurableSet.empty

private noncomputable def rejACoin (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2))
    (τ : rejSWin) : Bool := by
  classical exact decide (acceptCoinRV τ.1 ω ≤ rejPA)

private noncomputable def rejBOut (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2))
    (τ : rejSWin) (i : Fin 60) : Bool := by
  classical exact decide ((outcomeRV τ.1 1 1 ω).2.1 i = 1)

private noncomputable def rejGPure (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)) : ℝ := by
  classical
  exact if ∀ i : Fin 60,
      (Finset.univ.filter (fun τ : rejSWin ↦ rejACoin ω τ = true ∧ rejBOut ω τ i = true)).card ≤ 5
    then 1 else 0

private lemma rejPA_gt : (0.498 : ℝ) < rejPA := by
  dsimp only [rejPA]
  have h1 : 1 + rejCounterInstance.barEpsD (1 / 100) 80 + rejCounterInstance.etaPaper < 2.004 := by
    linarith [rej_barEpsD_lt, rej_etaPaper_bounds.2]
  exact (by norm_num : (0.498 : ℝ) < 1 / 2.004).trans
    (div_lt_div_of_pos_left zero_lt_one (by
      linarith [rejCounterInstance.barEpsD_nonneg (1 / 100) 80,
        rejCounterInstance.etaPaper_nonneg]) h1)

private lemma rejPA_lt : rejPA < (0.506 : ℝ) := by
  dsimp only [rejPA]
  have h1 : (1.98 : ℝ) < 1 + rejCounterInstance.barEpsD (1 / 100) 80 +
      rejCounterInstance.etaPaper := by
    linarith [rejCounterInstance.barEpsD_nonneg (1 / 100) 80, rej_etaPaper_bounds.1]
  exact (div_lt_div_of_pos_left zero_lt_one (by norm_num) h1).trans (by norm_num)

private lemma rejSWin_card : rejSWin.card = 999999 := by
  rw [rejSWin, Nat.card_Ico, rejCounterInstance.barTauStart_eq, rejCounterInstance_dMax]
  omega

private lemma rej_acceptInd_le_GPure {κ : PMF (Unit ⊕ Fin 60) → Fin 2 → Fin 2}
    (hκ : rejCounterInstance.IsOptOracle κ) (warmup : Fin 2) :
    acceptInd rejCounterInstance κ warmup (1 / 100) rejCounterInstance.etaPaper
        (rejCounterInstance.barTauStart 80)
      ≤ᵐ[rejCounterInstance.pathMeasure] rejGPure := by
  classical
  let δ : ℝ := 1 / 100
  let q : ℕ := 80
  let t : ℕ := rejCounterInstance.barTauStart q
  have harr_pref : ∀ᵐ ω ∂rejCounterInstance.pathMeasure,
      ∀ r ∈ Finset.range (rejCounterInstance.phaseStart q), arrivalRV r ω = 1 :=
    (ae_ball_iff (Finset.range _).countable_toSet).mpr fun r _ ↦ rejCounter_ae_arrival_eq_one r
  have harr_win : ∀ᵐ ω ∂rejCounterInstance.pathMeasure, ∀ τ ∈ rejSWin, arrivalRV τ ω = 1 :=
    (ae_ball_iff rejSWin.countable_toSet).mpr fun τ _ ↦ rejCounter_ae_arrival_eq_one τ
  have husg_win : ∀ᵐ ω ∂rejCounterInstance.pathMeasure,
      ∀ τ ∈ Finset.Ico (t - rejCounterInstance.dMax) t, ∀ i : Fin 60,
        0 ≤ hatUsage rejCounterInstance κ warmup δ rejCounterInstance.etaPaper τ i ω :=
    (ae_ball_iff (Finset.Ico _ _).countable_toSet).mpr fun τ _ ↦
      ae_all_iff.mpr fun i ↦
        (rejCounterInstance.ae_policyUsage_mem_Icc
          (hatAction rejCounterInstance κ warmup δ rejCounterInstance.etaPaper) τ i).mono
          fun _ h ↦ h.1
  filter_upwards [harr_pref, harr_win, ae_rejCounter_outcome_rel, husg_win] with
      ω hω_pref hω_win hω_rel hω_usg
  rcases acceptInd_eq_zero_or_one rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t ω
      with h0 | h1
  · dsimp only [δ, q, t] at h0
    rw [h0]; dsimp only [rejGPure]; split_ifs <;> norm_num
  · have hcond := (acceptInd_eq_one_iff rejCounterInstance κ warmup δ
        rejCounterInstance.etaPaper t ω).mp h1
    have hG1 : rejGPure ω = 1 := by
      dsimp only [rejGPure]
      rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot; intro i
      let F_i : Finset rejSWin :=
        Finset.univ.filter (fun τ : rejSWin ↦ rejACoin ω τ = true ∧ rejBOut ω τ i = true)
      have hsub_win : Finset.map ⟨Subtype.val, Subtype.val_injective⟩ F_i ⊆
          Finset.Ico (t - rejCounterInstance.dMax) t := by
        intro τ hτ
        rcases Finset.mem_map.mp hτ with ⟨τ', _, rfl⟩
        have hm := Finset.mem_Ico.mp τ'.2
        simp only [Function.Embedding.coeFn_mk]
        refine Finset.mem_Ico.mpr ⟨?_, hm.2⟩
        dsimp only [t, q]; rw [rejCounterInstance.barTauStart_eq]; omega
      have hterm_1 : ∀ τ' ∈ F_i,
          (if t - τ'.1 + 1 ≤ hatDuration rejCounterInstance κ warmup δ
            rejCounterInstance.etaPaper τ'.1 i ω
          then hatUsage rejCounterInstance κ warmup δ rejCounterInstance.etaPaper τ'.1 i ω
          else 0) = 1 := fun τ' hτ' ↦ by
        have hmem := (Finset.mem_filter.mp hτ').2
        have hc : acceptCoinRV τ'.1 ω ≤ rejPA := by simpa [rejACoin] using hmem.1
        have hu : (outcomeRV τ'.1 1 1 ω).2.1 i = 1 := by simpa [rejBOut] using hmem.2
        have hd : (outcomeRV τ'.1 1 1 ω).2.2 i = 1000000 := hω_rel τ'.1 τ'.2 i hu
        have hm := Finset.mem_Ico.mp τ'.2
        have ht1 : rejCounterInstance.phaseStart q ≤ τ'.1 := by dsimp only [q]; omega
        have ht2 : τ'.1 < rejCounterInstance.phaseEnd q :=
          hm.2.trans rejCounterInstance_phase80_cond.2
        have hflag : rejCounterInstance.acceptCoinFlag δ rejCounterInstance.etaPaper q τ'.1 ω =
            true := (rejCounterInstance.acceptCoinFlag_eq_true_iff _ _ _ _ _).mpr hc
        have hvir : rejCounterInstance.virtualAction κ δ q ω
            (rejCounterInstance.sampledVirtualIdx q τ'.1 ω).1 = 1 :=
          rej_virtualAction_eq_one κ hκ
            (fun r hr ↦ hω_pref r (Finset.mem_range.mpr hr)) _
            (rejCounterInstance.sampledVirtualIdx q τ'.1 ω).isLt
        have hhat : hatAction rejCounterInstance κ warmup δ rejCounterInstance.etaPaper τ'.1 ω =
            1 := by
          rw [hatAction_phase _ _ _ _ _ ht1 ht2, hflag]
          simp only [↓reduceIte]
          rw [tildeAction_phase _ _ _ ht1 ht2, hω_win τ'.1 τ'.2]
          rwa [AllocationInstance.virtualAction_def,
            hω_pref _ (Finset.mem_range.mpr
              ((rejCounterInstance.sampledVirtualIdx q τ'.1 ω).isLt.trans
                (rejCounterInstance.phaseHalf_lt_phaseStart q)))] at hvir
        have hlag : t - τ'.1 + 1 ≤ hatDuration rejCounterInstance κ warmup δ
            rejCounterInstance.etaPaper τ'.1 i ω := by
          rw [hatDuration_def, policyDuration_def, policyOutcome_def, hω_win τ'.1 τ'.2, hhat, hd]
          dsimp only [t, q]; rw [rejCounterInstance.barTauStart_eq, rejCounterInstance_dMax]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlag h, hatUsage_def, policyUsage_def,
          policyOutcome_def, hω_win τ'.1 τ'.2, hhat, hu]
      have hsum_ge : (F_i.card : ℝ) ≤
          ∑ τ ∈ Finset.Ico (t - rejCounterInstance.dMax) t,
            if t - τ + 1 ≤ hatDuration rejCounterInstance κ warmup δ
              rejCounterInstance.etaPaper τ i ω
            then hatUsage rejCounterInstance κ warmup δ rejCounterInstance.etaPaper τ i ω
            else 0 := calc
        (F_i.card : ℝ) = ∑ _τ' ∈ F_i, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ τ' ∈ F_i, if t - τ'.1 + 1 ≤ hatDuration rejCounterInstance κ warmup δ
              rejCounterInstance.etaPaper τ'.1 i ω
            then hatUsage rejCounterInstance κ warmup δ rejCounterInstance.etaPaper τ'.1 i ω
            else 0 := (Finset.sum_congr rfl hterm_1).symm
        _ = ∑ τ ∈ F_i.map ⟨Subtype.val, Subtype.val_injective⟩,
              if t - τ + 1 ≤ hatDuration rejCounterInstance κ warmup δ
                rejCounterInstance.etaPaper τ i ω
              then hatUsage rejCounterInstance κ warmup δ rejCounterInstance.etaPaper τ i ω
              else 0 := (Finset.sum_map F_i ⟨Subtype.val, Subtype.val_injective⟩ fun τ ↦
                if t - τ + 1 ≤ hatDuration rejCounterInstance κ warmup δ
                  rejCounterInstance.etaPaper τ i ω
                then hatUsage rejCounterInstance κ warmup δ rejCounterInstance.etaPaper τ i ω
                else 0).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_win fun τ hτ _ ↦ by
            split_ifs
            · exact hω_usg τ hτ i
            · exact le_rfl
      have hcap5 : rejCounterInstance.capacity i - rejCounterInstance.aMax = 5 := by
        rw [rejCounterInstance_capacity, rejCounterInstance_aMax]; norm_num
      have hle5 : (F_i.card : ℝ) ≤ 5 := hsum_ge.trans ((hcond i).trans_eq hcap5)
      exact_mod_cast hle5
    dsimp only [δ, q, t] at h1
    rw [h1, hG1]

private lemma measurable_card_filter {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {P : ι → α → Prop} [∀ τ, DecidablePred (P τ)]
    (hP : ∀ τ ∈ s, MeasurableSet {a : α | P τ a}) :
    Measurable (fun a : α ↦ (s.filter (fun τ : ι ↦ P τ a)).card) := by
  have heq : (fun a : α ↦ (s.filter (fun τ : ι ↦ P τ a)).card) =
      fun a ↦ ∑ τ ∈ s, if P τ a then 1 else 0 := by
    ext a; exact Finset.card_filter _ _
  rw [heq]
  exact Finset.measurable_sum s fun τ hτ ↦
    Measurable.ite (hP τ hτ) measurable_const measurable_const

private lemma rej_ACoin_BOut_measurable_blockSigma :
    Measurable[TauCeti.Probability.blockSigma
      (fun r (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)) ↦ ω r) (rejSWin : Set ℕ)] rejACoin ∧
    Measurable[TauCeti.Probability.blockSigma
      (fun r (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)) ↦ ω r) (rejSWin : Set ℕ)] rejBOut := by
  classical
  let mB := TauCeti.Probability.blockSigma
    (fun r (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)) ↦ ω r) (rejSWin : Set ℕ)
  have hstep_m : ∀ τ : rejSWin, Measurable[mB] (fun ω ↦ ω τ.1) := fun τ ↦
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun r (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)) ↦ ω r) (Finset.mem_coe.mpr τ.2)
  have hA : Measurable[mB] rejACoin := by
    refine Measurable.of_comap_le ?_
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun τ ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hle : Measurable[mB] (fun ω ↦ acceptCoinRV τ.1 ω) :=
      (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (hstep_m τ)
    exact (measurable_decide_of_measurableSet (hle measurableSet_Iic)).comap_le
  have hB : Measurable[mB] rejBOut := by
    refine Measurable.of_comap_le ?_
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun τ ↦ ?_
    rw [MeasurableSpace.comap_comp, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hout : Measurable[mB] (fun ω ↦ (outcomeRV τ.1 1 1 ω).2.1 i) :=
      (measurable_outcome_usage i).comp
        ((measurable_pi_apply (1, 1)).comp ((measurable_fst.comp measurable_snd).comp (hstep_m τ)))
    exact (measurable_decide_of_measurableSet (hout (measurableSet_singleton 1))).comap_le
  exact ⟨hA, hB⟩

private lemma rej_meas_pair_joint (τ : rejSWin) (i : Fin 60) :
    MeasurableSet {p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) |
      p.1 τ = true ∧ p.2 τ i = true} := by
  have hm1 : Measurable (fun p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) ↦ p.1 τ) :=
    (measurable_pi_apply τ).comp measurable_fst
  have hm21 : Measurable (fun p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) ↦ p.2 τ) :=
    (measurable_pi_apply τ).comp measurable_snd
  have hm2 : Measurable (fun p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) ↦ p.2 τ i) :=
    (measurable_pi_apply i).comp hm21
  exact (hm1 (measurableSet_singleton true)).inter (hm2 (measurableSet_singleton true))

private lemma rej_GPure_measurable_blockSigma :
    Measurable[TauCeti.Probability.blockSigma
      (fun r (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)) ↦ ω r) (rejSWin : Set ℕ)] rejGPure := by
  let mB := TauCeti.Probability.blockSigma
    (fun r (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)) ↦ ω r) (rejSWin : Set ℕ)
  have hAB : Measurable[mB] (fun ω ↦ (rejACoin ω, rejBOut ω)) :=
    rej_ACoin_BOut_measurable_blockSigma.1.prodMk rej_ACoin_BOut_measurable_blockSigma.2
  have hS : MeasurableSet {p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) |
      ∀ i : Fin 60,
        (Finset.univ.filter (fun τ : rejSWin ↦ p.1 τ = true ∧ p.2 τ i = true)).card ≤ 5} := by
    have heq : {p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) |
        ∀ i : Fin 60,
          (Finset.univ.filter (fun τ : rejSWin ↦ p.1 τ = true ∧ p.2 τ i = true)).card ≤ 5} =
        ⋂ i : Fin 60, (fun p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) ↦
          (Finset.univ.filter (fun τ : rejSWin ↦ p.1 τ = true ∧ p.2 τ i = true)).card) ⁻¹'
          Set.Iic 5 := by ext p; simp
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    exact (measurable_card_filter Finset.univ fun τ _ ↦ rej_meas_pair_joint τ i) measurableSet_Iic
  have hpre : {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) |
      ∀ i : Fin 60,
        (Finset.univ.filter (fun τ : rejSWin ↦
          rejACoin ω τ = true ∧ rejBOut ω τ i = true)).card ≤ 5} =
      (fun ω ↦ (rejACoin ω, rejBOut ω)) ⁻¹'
        {p | ∀ i : Fin 60,
          (Finset.univ.filter (fun τ : rejSWin ↦ p.1 τ = true ∧ p.2 τ i = true)).card ≤ 5} := rfl
  have hset_mB : MeasurableSet[mB] {ω | ∀ i : Fin 60,
      (Finset.univ.filter (fun τ : rejSWin ↦
        rejACoin ω τ = true ∧ rejBOut ω τ i = true)).card ≤ 5} := by
    rw [hpre]; exact hAB hS
  have heq_G : rejGPure = {ω | ∀ i : Fin 60,
      (Finset.univ.filter (fun τ : rejSWin ↦
        rejACoin ω τ = true ∧ rejBOut ω τ i = true)).card ≤ 5}.indicator 1 := by
    ext ω; dsimp only [rejGPure]
    by_cases h : ∀ i : Fin 60,
        (Finset.univ.filter (fun τ : rejSWin ↦ rejACoin ω τ = true ∧ rejBOut ω τ i = true)).card ≤ 5
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, Set.indicator_of_mem h]; rfl
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, Set.indicator_of_notMem h]
  rw [heq_G]
  exact measurable_const.indicator hset_mB

private lemma rej_indep_blockSigma_sWin_history :
    Indep (TauCeti.Probability.blockSigma
      (fun r (ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)) ↦ ω r) (rejSWin : Set ℕ))
      (historySigma (I_r := Unit) (I_c := Fin 60) (J := Fin 2) (K := Fin 2)
        (rejCounterInstance.phaseStart 80))
      rejCounterInstance.pathMeasure := by
  have hdisj : Disjoint (rejSWin : Set ℕ) (Set.Iio (rejCounterInstance.phaseStart 80)) := by
    rw [Set.disjoint_left]; intro τ hτ1 hτ2
    have h1 : rejCounterInstance.phaseStart 80 + 1 ≤ τ :=
      (Finset.mem_Ico.mp (Finset.mem_coe.mp hτ1)).1
    have h2 : τ < rejCounterInstance.phaseStart 80 := Set.mem_Iio.mp hτ2
    omega
  rw [historySigma_def]
  exact TauCeti.Probability.indep_blockSigma_of_disjoint rejCounterInstance.iIndepFun_stepEval
    measurable_pi_apply hdisj

private lemma rej_Xc_bad_prob_le :
    rejCounterInstance.pathMeasure.real
      {ω | (Finset.univ.filter (fun τ : rejSWin ↦ rejACoin ω τ = true)).card < 490000} ≤
      1 / 1000 := by
  classical
  let Xc : ℕ → SamplePath Unit (Fin 60) (Fin 2) (Fin 2) → ℝ := fun τ ω ↦
    if acceptCoinRV τ ω ≤ rejPA then 1 else 0
  have hXc_meas : ∀ τ, Measurable (Xc τ) := fun τ ↦
    Measurable.ite ((measurable_acceptCoinRV τ) measurableSet_Iic) measurable_const measurable_const
  have hXc_indep : iIndepFun Xc rejCounterInstance.pathMeasure :=
    rejCounterInstance.iIndepFun_stepEval.comp
      (fun _ (y : StepSample Unit (Fin 60) (Fin 2) (Fin 2)) ↦ if y.2.2.2 ≤ rejPA then 1 else 0)
      fun _ ↦ Measurable.ite ((measurable_snd.comp (measurable_snd.comp measurable_snd))
        measurableSet_Iic) measurable_const measurable_const
  have hXc_mean : ∀ τ ∈ rejSWin, rejCounterInstance.pathMeasure[Xc τ] = rejPA := fun τ _ ↦ by
    change ∫ ω,
      (if acceptCoinRV τ ω ≤ rejPA then (1 : ℝ) else 0) ∂rejCounterInstance.pathMeasure = _
    have hm : Measurable (fun u : ℝ ↦ if u ≤ rejPA then (1 : ℝ) else 0) :=
      Measurable.ite (measurable_id measurableSet_Iic) measurable_const measurable_const
    rw [← integral_map (measurable_acceptCoinRV τ).aemeasurable hm.aestronglyMeasurable,
      rejCounterInstance.map_acceptCoinRV τ]
    have heq : (fun u : ℝ ↦ if u ≤ rejPA then (1 : ℝ) else 0) =
        (Set.Iic rejPA).indicator (1 : ℝ → ℝ) := by ext u; by_cases h : u ≤ rejPA <;> simp [h]
    rw [heq, integral_indicator_one measurableSet_Iic, Measure.real,
      unitUniformMeasure_Iic (rejPA_lt.le.trans (by norm_num)),
      ENNReal.toReal_ofReal (by linarith [rejPA_gt])]
  have hchern := prop_multi_Chernoff_lower (s := rejSWin) hXc_indep
    (fun τ _ ↦ (hXc_meas τ).aemeasurable) zero_le_one
    (fun τ _ ↦ ae_of_all _ fun ω ↦ by dsimp [Xc]; split_ifs <;> norm_num)
    (δ := 1 / 1000) (by norm_num) (by norm_num)
  have hsum_mean_gt : (497999 : ℝ) < ∑ τ ∈ rejSWin, rejCounterInstance.pathMeasure[Xc τ] := by
    rw [Finset.sum_congr rfl hXc_mean, Finset.sum_const, rejSWin_card, nsmul_eq_mul]
    push_cast; linarith [rejPA_gt]
  have hsum_mean_lt : ∑ τ ∈ rejSWin, rejCounterInstance.pathMeasure[Xc τ] < (506000 : ℝ) := by
    rw [Finset.sum_congr rfl hXc_mean, Finset.sum_const, rejSWin_card, nsmul_eq_mul]
    push_cast; linarith [rejPA_lt]
  have hlog1000 : Real.log (1 / (1 / 1000 : ℝ)) < (7 : ℕ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc
      (1 : ℝ) / (1 / 1000 : ℝ) < (2.7 : ℝ) ^ (7 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) he.le 7
      _ = Real.exp ((7 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have hdev_lt : Real.sqrt (2 * 1 * (∑ τ ∈ rejSWin, rejCounterInstance.pathMeasure[Xc τ]) *
      Real.log (1 / (1 / 1000 : ℝ))) < (2700 : ℝ) := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have h1 : Real.log (1 / (1 / 1000 : ℝ)) < 7 := by exact_mod_cast hlog1000
    have h2 : 0 ≤ ∑ τ ∈ rejSWin, rejCounterInstance.pathMeasure[Xc τ] := by linarith
    nlinarith
  have hM_card : ∀ ω, ((Finset.univ.filter (fun τ : rejSWin ↦ rejACoin ω τ = true)).card : ℝ) =
      ∑ τ ∈ rejSWin, Xc τ ω := fun ω ↦ by
    have h1 : (Finset.univ.filter (fun τ : rejSWin ↦ rejACoin ω τ = true)).card =
        (rejSWin.filter (fun τ ↦ acceptCoinRV τ ω ≤ rejPA)).card := by
      refine Finset.card_bij (fun τ _ ↦ τ.1) (fun τ hτ ↦ by
          simp only [Finset.mem_filter, rejACoin, decide_eq_true_eq] at hτ ⊢; exact ⟨τ.2, hτ.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun τ hτ ↦ by
          have h' := Finset.mem_filter.mp hτ
          exact ⟨⟨τ, h'.1⟩, by simp [rejACoin, h'.2], rfl⟩)
    rw [h1, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ by dsimp [Xc]; split_ifs <;> simp
  exact (measureReal_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hlt : ((Finset.univ.filter (fun τ : rejSWin ↦ rejACoin ω τ = true)).card : ℝ) <
        490000 := by exact_mod_cast hω
    rw [hM_card ω] at hlt
    linarith).trans hchern

private noncomputable def rejPAUnit : unitInterval :=
  ⟨rejPA, by linarith [rejPA_gt], by linarith [rejPA_lt]⟩

private noncomputable def rejNuC : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure (true : Bool) false rejPAUnit

private noncomputable def rejStepPair (y : StepSample Unit (Fin 60) (Fin 2) (Fin 2)) :
    Bool × (Fin 60 → Bool) := by
  classical exact (decide (y.2.2.2 ≤ rejPA), fun i ↦ decide ((y.2.1 (1, 1)).2.1 i = 1))

private lemma measurable_rejStepPair : Measurable rejStepPair := by
  classical
  refine Measurable.prodMk ?_ ?_
  · have hm : Measurable (fun y : StepSample Unit (Fin 60) (Fin 2) (Fin 2) ↦ y.2.2.2) :=
      measurable_snd.comp (measurable_snd.comp measurable_snd)
    exact measurable_decide_of_measurableSet (hm measurableSet_Iic)
  · refine measurable_pi_iff.mpr fun i ↦ ?_
    have hm : Measurable (fun y : StepSample Unit (Fin 60) (Fin 2) (Fin 2) ↦
        (y.2.1 (1, 1)).2.1 i) :=
      (measurable_outcome_usage i).comp
        ((measurable_pi_apply (1, 1)).comp (measurable_fst.comp measurable_snd))
    exact measurable_decide_of_measurableSet (hm (measurableSet_singleton 1))

private lemma rej_split_map :
    rejCounterInstance.pathMeasure.map (fun ω ↦ (rejACoin ω, rejBOut ω)) =
      (Measure.pi fun _ : rejSWin ↦ rejNuC).prod (Measure.pi fun _ : rejSWin ↦ rejProdMeasure) := by
  classical
  have hprob_nuC : IsProbabilityMeasure rejNuC := by dsimp [rejNuC]; infer_instance
  have hstep_map : rejCounterInstance.stepMeasure.map rejStepPair = rejNuC.prod rejProdMeasure := by
    refine rejCounter_discrete_finite_measure_eq fun x ↦ ?_
    rcases x with ⟨c, b⟩
    rw [Measure.map_apply measurable_rejStepPair (measurableSet_singleton (c, b)),
      ← Set.singleton_prod_singleton, Measure.prod_prod]
    have hpre : rejStepPair ⁻¹' ({c} ×ˢ {b}) = Set.univ ×ˢ
        (((fun tbl : Fin 2 × Fin 2 → Outcome Unit (Fin 60) ↦
          fun i ↦ decide ((tbl (1, 1)).2.1 i = 1)) ⁻¹' {b}) ×ˢ
          (Set.univ ×ˢ ((fun u : ℝ ↦ decide (u ≤ rejPA)) ⁻¹' {c}))) := by
      ext y; simp only [rejStepPair, Set.mem_preimage, Set.singleton_prod_singleton,
        Set.mem_singleton_iff, Prod.mk.injEq, funext_iff, Set.univ_prod, Set.mem_prod]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
    rw [AllocationInstance.stepMeasure_def, hpre, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]
    have hb_m : (Measure.pi fun p : Fin 2 × Fin 2 ↦ rejCounterInstance.outcomeDist p.1 p.2)
        ((fun tbl : Fin 2 × Fin 2 → Outcome Unit (Fin 60) ↦
          fun i ↦ decide ((tbl (1, 1)).2.1 i = 1)) ⁻¹' {b}) = rejProdMeasure {b} := by
      have hcomp : (Measure.pi fun p : Fin 2 × Fin 2 ↦
            rejCounterInstance.outcomeDist p.1 p.2).map
          (fun tbl : Fin 2 × Fin 2 → Outcome Unit (Fin 60) ↦ tbl (1, 1)) =
          rejProdMeasure.map rejOutcome := by
        rw [Measure.pi_map_eval]; simp [measure_univ, rejCounterInstance_outcomeDist_one_one]
      have hm1 : Measurable (fun tbl : Fin 2 × Fin 2 → Outcome Unit (Fin 60) ↦ tbl (1, 1)) :=
        measurable_pi_apply (1, 1)
      have hm2 : Measurable (fun o : Outcome Unit (Fin 60) ↦ fun i ↦ decide (o.2.1 i = 1)) :=
        measurable_pi_iff.mpr fun i ↦
          measurable_decide_of_measurableSet
            ((measurable_outcome_usage i) (measurableSet_singleton 1))
      have hmap_id : (rejProdMeasure.map rejOutcome).map
          (fun o : Outcome Unit (Fin 60) ↦ fun i ↦ decide (o.2.1 i = 1)) = rejProdMeasure := by
        rw [Measure.map_map hm2 measurable_rejOutcome]
        have hid : ((fun o : Outcome Unit (Fin 60) ↦ fun i ↦ decide (o.2.1 i = 1)) ∘
            rejOutcome) = id := by
          ext x i; simp [rejOutcome_def]
        rw [hid, Measure.map_id]
      have hpre_comp : ((fun tbl : Fin 2 × Fin 2 → Outcome Unit (Fin 60) ↦
            fun i ↦ decide ((tbl (1, 1)).2.1 i = 1)) ⁻¹' {b}) =
          (fun tbl : Fin 2 × Fin 2 → Outcome Unit (Fin 60) ↦ tbl (1, 1)) ⁻¹'
            ((fun o : Outcome Unit (Fin 60) ↦ fun i ↦ decide (o.2.1 i = 1)) ⁻¹' {b}) := rfl
      rw [hpre_comp, ← Measure.map_apply hm1 (hm2 (measurableSet_singleton b)), hcomp,
        ← Measure.map_apply hm2 (measurableSet_singleton b), hmap_id]
    have hc_m : unitUniformMeasure ((fun u : ℝ ↦ decide (u ≤ rejPA)) ⁻¹' {c}) = rejNuC {c} := by
      cases c
      · have hpre' : (fun u : ℝ ↦ decide (u ≤ rejPA)) ⁻¹' {false} = (Set.Iic rejPA)ᶜ := by
          ext u; simp
        rw [hpre', measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
          unitUniformMeasure_Iic (rejPA_lt.le.trans (by norm_num))]
        dsimp only [rejNuC]; rw [ProbabilityTheory.bernoulliMeasure_apply]
        · simp only [Set.mem_singleton_iff, ↓reduceIte, Bool.true_eq_false]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith [rejPA_gt]),
            show (1 - rejPA : ℝ) =
              ((unitInterval.toNNReal (unitInterval.symm rejPAUnit) : ℝ≥0) : ℝ) by
              rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; rfl,
            ENNReal.ofReal_coe_nnreal]
        · exact measurableSet_singleton false
      · have hpre' : (fun u : ℝ ↦ decide (u ≤ rejPA)) ⁻¹' {true} = Set.Iic rejPA := by
          ext u; simp
        rw [hpre', unitUniformMeasure_Iic (rejPA_lt.le.trans (by norm_num))]
        dsimp only [rejNuC]; rw [ProbabilityTheory.bernoulliMeasure_apply]
        · simp only [Set.mem_singleton_iff, ↓reduceIte, Bool.false_eq_true]
          rw [show rejPA = ((unitInterval.toNNReal rejPAUnit : ℝ≥0) : ℝ) by
              rw [unitInterval.coe_toNNReal]; rfl,
            ENNReal.ofReal_coe_nnreal]
        · exact measurableSet_singleton true
    rw [hb_m, hc_m, mul_comm]
  have hAB_indep : iIndepFun (fun (τ : rejSWin) ω ↦ (rejACoin ω τ, rejBOut ω τ))
      rejCounterInstance.pathMeasure :=
    (rejCounterInstance.iIndepFun_stepEval.precomp Subtype.val_injective).comp
      (fun _ ↦ rejStepPair) (fun _ ↦ measurable_rejStepPair)
  have hAB_meas : ∀ τ : rejSWin, Measurable (fun ω ↦ (rejACoin ω τ, rejBOut ω τ)) := fun τ ↦
    measurable_rejStepPair.comp (measurable_pi_apply τ.1)
  have hAB_map : rejCounterInstance.pathMeasure.map (fun ω (τ : rejSWin) ↦
      (rejACoin ω τ, rejBOut ω τ)) = Measure.pi (fun _ : rejSWin ↦ rejNuC.prod rejProdMeasure) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun τ ↦ (hAB_meas τ).aemeasurable).mp hAB_indep]
    congr 1; funext τ
    have hcomp_eval : (fun ω ↦ (rejACoin ω τ, rejBOut ω τ)) =
        rejStepPair ∘ (fun ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) ↦ ω τ.1) := rfl
    rw [hcomp_eval, ← Measure.map_map measurable_rejStepPair (measurable_pi_apply τ.1),
      rejCounterInstance.map_stepEval τ.1, hstep_map]
  symm
  refine Measure.prod_eq fun sA sB hsA hsB ↦ ?_
  have hmA : Measurable rejACoin := measurable_pi_iff.mpr fun τ ↦ measurable_fst.comp (hAB_meas τ)
  have hmB : Measurable rejBOut := measurable_pi_iff.mpr fun τ ↦ measurable_snd.comp (hAB_meas τ)
  rw [Measure.map_apply (hmA.prodMk hmB) (hsA.prod hsB)]
  let μAB := Measure.pi (fun _ : rejSWin ↦ rejNuC.prod rejProdMeasure)
  let πA : (rejSWin → Bool × (Fin 60 → Bool)) → (rejSWin → Bool) := fun p τ ↦ (p τ).1
  let πB : (rejSWin → Bool × (Fin 60 → Bool)) → (rejSWin → Fin 60 → Bool) := fun p τ ↦ (p τ).2
  have hπA : Measurable πA :=
    measurable_pi_iff.mpr fun τ ↦ measurable_fst.comp (measurable_pi_apply τ)
  have hπB : Measurable πB :=
    measurable_pi_iff.mpr fun τ ↦ measurable_snd.comp (measurable_pi_apply τ)
  have hpre : (fun ω ↦ (rejACoin ω, rejBOut ω)) ⁻¹' (sA ×ˢ sB) =
      (fun ω (τ : rejSWin) ↦ (rejACoin ω τ, rejBOut ω τ)) ⁻¹' ((fun p ↦ (πA p, πB p)) ⁻¹'
        (sA ×ˢ sB)) := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_iff.mpr hAB_meas)
    ((hπA.prodMk hπB) (hsA.prod hsB)), hAB_map,
    ← Measure.map_apply (hπA.prodMk hπB) (hsA.prod hsB)]
  suffices hprod_pi : (Measure.pi fun _ : rejSWin ↦ rejNuC).prod
      (Measure.pi fun _ : rejSWin ↦ rejProdMeasure) = μAB.map (fun p ↦ (πA p, πB p)) by
    rw [← hprod_pi, Measure.prod_prod]
  let νA := μAB.map πA
  let νB := μAB.map πB
  have hνA : Measure.pi (fun _ : rejSWin ↦ rejNuC) = νA := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hπA (MeasurableSet.univ_pi hs)]
    have hp : πA ⁻¹' Set.univ.pi s = Set.univ.pi (fun τ : rejSWin ↦ s τ ×ˢ Set.univ) := by
      ext p; simp [πA]
    rw [hp, Measure.pi_pi]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [Measure.prod_prod, measure_univ, mul_one]
  have hνB : Measure.pi (fun _ : rejSWin ↦ rejProdMeasure) = νB := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hπB (MeasurableSet.univ_pi hs)]
    have hp : πB ⁻¹' Set.univ.pi s = Set.univ.pi (fun τ : rejSWin ↦ Set.univ ×ˢ s τ) := by
      ext p; simp [πB]
    rw [hp, Measure.pi_pi]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [Measure.prod_prod, measure_univ, one_mul]
  have hprob_μAB : IsProbabilityMeasure μAB := by dsimp [μAB]; infer_instance
  have hspanA : (Measure.pi fun _ : rejSWin ↦ rejNuC).FiniteSpanningSetsIn
      (Set.univ.pi '' Set.univ.pi fun _ : rejSWin ↦ {s : Set Bool | MeasurableSet s}) :=
    Measure.FiniteSpanningSetsIn.pi fun _ ↦ rejNuC.toFiniteSpanningSetsIn
  have hspanB : (Measure.pi fun _ : rejSWin ↦ rejProdMeasure).FiniteSpanningSetsIn
      (Set.univ.pi '' Set.univ.pi
        fun _ : rejSWin ↦ {s : Set (Fin 60 → Bool) | MeasurableSet s}) :=
    Measure.FiniteSpanningSetsIn.pi fun _ ↦ rejProdMeasure.toFiniteSpanningSetsIn
  rw [hνA] at hspanA
  rw [hνB] at hspanB
  rw [hνA, hνB]
  refine Measure.prod_eq_generateFrom
    (C := Set.univ.pi '' Set.univ.pi fun _ : rejSWin ↦ {s : Set Bool | MeasurableSet s})
    (D := Set.univ.pi '' Set.univ.pi
      fun _ : rejSWin ↦ {s : Set (Fin 60 → Bool) | MeasurableSet s})
    generateFrom_pi generateFrom_pi isPiSystem_pi isPiSystem_pi hspanA hspanB ?_
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
  have hm1 : ∀ τ, MeasurableSet (s₁ τ) := fun τ ↦ hs₁ τ (Set.mem_univ τ)
  have hm2 : ∀ τ, MeasurableSet (s₂ τ) := fun τ ↦ hs₂ τ (Set.mem_univ τ)
  rw [Measure.map_apply (hπA.prodMk hπB)
    ((MeasurableSet.univ_pi hm1).prod (MeasurableSet.univ_pi hm2)),
    Measure.map_apply hπA (MeasurableSet.univ_pi hm1),
    Measure.map_apply hπB (MeasurableSet.univ_pi hm2)]
  have hp12 : (fun p ↦ (πA p, πB p)) ⁻¹' (Set.univ.pi s₁ ×ˢ Set.univ.pi s₂) =
      Set.univ.pi (fun τ : rejSWin ↦ s₁ τ ×ˢ s₂ τ) :=
    Set.ext fun p ↦ ⟨fun h τ _ ↦ ⟨h.1 τ (Set.mem_univ τ), h.2 τ (Set.mem_univ τ)⟩,
      fun h ↦ ⟨fun τ _ ↦ (h τ (Set.mem_univ τ)).1, fun τ _ ↦ (h τ (Set.mem_univ τ)).2⟩⟩
  have hp1 : πA ⁻¹' Set.univ.pi s₁ = Set.univ.pi (fun τ : rejSWin ↦ s₁ τ ×ˢ Set.univ) := by
    ext p; simp [πA]
  have hp2 : πB ⁻¹' Set.univ.pi s₂ = Set.univ.pi (fun τ : rejSWin ↦ Set.univ ×ˢ s₂ τ) := by
    ext p; simp [πB]
  rw [hp12, hp1, hp2, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    mul_one, one_mul]

private lemma rej_Fa_bound (a : rejSWin → Bool)
    (ha : 490000 ≤ (Finset.univ.filter (fun τ ↦ a τ = true)).card) :
    (Measure.pi fun _ : rejSWin ↦ rejProdMeasure).real
      {b : rejSWin → Fin 60 → Bool |
        ∀ i : Fin 60, (Finset.univ.filter (fun τ ↦ a τ = true ∧ b τ i = true)).card ≤ 5} ≤
      (0.072 : ℝ) := by
  classical
  obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq ha
  let μB := Measure.pi (fun _ : rejSWin ↦ rejProdMeasure)
  have hsub_F : {b : rejSWin → Fin 60 → Bool |
      ∀ i : Fin 60, (Finset.univ.filter (fun τ ↦ a τ = true ∧ b τ i = true)).card ≤ 5} ⊆
      ⋂ i : Fin 60, {b : rejSWin → Fin 60 → Bool |
        (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5} := by
    intro b hb; rw [Set.mem_iInter]; intro i
    have hsub' : T₀.filter (fun τ ↦ b τ i = true) ⊆
        Finset.univ.filter (fun τ ↦ a τ = true ∧ b τ i = true) := fun τ hτ ↦ by
      have hτ' := Finset.mem_filter.mp hτ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hT₀_sub hτ'.1)).2,
        hτ'.2⟩
    exact (Finset.card_le_card hsub').trans (hb i)
  let B_row : Fin 60 → (rejSWin → Fin 60 → Bool) → (rejSWin → Bool) := fun i b τ ↦ b τ i
  have hB_row_meas : ∀ i, Measurable (B_row i) := fun i ↦
    measurable_pi_iff.mpr fun τ ↦ (measurable_pi_apply i).comp (measurable_pi_apply τ)
  have hB_row_map : μB.map (fun b i ↦ B_row i b) =
      Measure.pi (fun _ : Fin 60 ↦ Measure.pi (fun _ : rejSWin ↦ rejBernMeasure)) := by
    let C_i : Set (Set (rejSWin → Bool)) :=
      Set.pi Set.univ '' Set.pi Set.univ (fun _ : rejSWin ↦ {t : Set Bool | MeasurableSet t})
    have hgen_i : MeasurableSpace.generateFrom C_i = MeasurableSpace.pi := generateFrom_pi
    have hpi_i : IsPiSystem C_i := isPiSystem_pi
    have hspan_i : (Measure.pi fun _ : rejSWin ↦ rejBernMeasure).FiniteSpanningSetsIn C_i :=
      Measure.FiniteSpanningSetsIn.pi fun _ ↦ rejBernMeasure.toFiniteSpanningSetsIn
    symm
    refine Measure.pi_eq_generateFrom (C := fun _ : Fin 60 ↦ C_i) (fun _ ↦ hgen_i) (fun _ ↦ hpi_i)
      (fun _ ↦ hspan_i) ?_
    intro s' hs'
    choose t ht ht_eq using fun i ↦ hs' i
    have ht_m : ∀ i τ, MeasurableSet (t i τ) := fun i τ ↦ ht i τ (Set.mem_univ τ)
    have hs'_m : ∀ i, MeasurableSet (s' i) := fun i ↦ by
      rw [← ht_eq i]; exact MeasurableSet.univ_pi (ht_m i)
    rw [Measure.map_apply (measurable_pi_iff.mpr hB_row_meas) (MeasurableSet.univ_pi hs'_m)]
    have hpre : (fun (b : rejSWin → Fin 60 → Bool) i ↦ B_row i b) ⁻¹' Set.univ.pi s' =
        Set.univ.pi (fun τ : rejSWin ↦ Set.univ.pi (fun i : Fin 60 ↦ t i τ)) := by
      ext b; simp only [Set.mem_preimage, Set.mem_univ_pi, B_row]
      constructor
      · intro hb τ i; have hi := hb i
        rw [← ht_eq i] at hi; exact hi τ (Set.mem_univ τ)
      · intro hb i; rw [← ht_eq i]; intro τ _; exact hb τ i
    rw [hpre, Measure.pi_pi]
    simp_rw [rejProdMeasure_def, Measure.pi_pi]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← ht_eq i, Measure.pi_pi]
  have hrow_indep : iIndepFun B_row μB :=
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hB_row_meas i).aemeasurable).mpr (by
      rw [hB_row_map]; congr 1; funext i
      have h1 : (μB.map (B_row i)) =
          (μB.map (fun b i ↦ B_row i b)).map (fun f : Fin 60 → rejSWin → Bool ↦ f i) := by
        rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hB_row_meas)]; rfl
      rw [h1, hB_row_map, Measure.pi_map_eval]; simp [measure_univ])
  have hm_res : ∀ i : Fin 60, Measurable (fun (b : rejSWin → Fin 60 → Bool) (τ : T₀) ↦ b τ.1 i) :=
    fun i ↦ measurable_pi_iff.mpr fun τ ↦ (measurable_pi_apply i).comp (measurable_pi_apply τ.1)
  have hrow_res_map : ∀ i : Fin 60, (μB.map (fun b (τ : T₀) ↦ b τ.1 i)) =
      Measure.pi (fun _ : T₀ ↦ rejBernMeasure) := fun i ↦ by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (hm_res i) (MeasurableSet.univ_pi hs)]
    have hpre : (fun (b : rejSWin → Fin 60 → Bool) (τ : T₀) ↦ b τ.1 i) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun τ : rejSWin ↦ Set.univ.pi (fun j : Fin 60 ↦
          if h : j = i ∧ τ ∈ T₀ then s ⟨τ, h.2⟩ else Set.univ)) := by
      ext b; simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hb τ j; split_ifs with h
        · rcases h with ⟨hji, hτ⟩; subst hji; exact hb ⟨τ, hτ⟩
        · exact Set.mem_univ _
      · intro hb ⟨τ, hτ⟩; exact by simpa [hτ] using hb τ i
    rw [hpre, Measure.pi_pi]
    simp_rw [rejProdMeasure_def, Measure.pi_pi]
    have hrow_prod : ∀ τ : rejSWin, (∏ j : Fin 60, rejBernMeasure
        (if h : j = i ∧ τ ∈ T₀ then s ⟨τ, h.2⟩ else Set.univ)) =
        if h : τ ∈ T₀ then rejBernMeasure (s ⟨τ, h⟩) else 1 := fun τ ↦ by
      by_cases hτ : τ ∈ T₀
      · simp only [hτ, and_true, ↓reduceDIte]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji; simp only [hji, ↓reduceDIte, measure_univ]
        · intro hni; exact absurd (Finset.mem_univ i) hni
      · simp only [hτ, and_false, ↓reduceDIte]
        exact Finset.prod_eq_one fun _ _ ↦ measure_univ
    simp_rw [hrow_prod]
    rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
    symm
    refine Finset.prod_bij (fun (τ : T₀) _ ↦ (⟨τ.1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, τ.2⟩⟩ : {x : rejSWin // x ∈ Finset.univ.filter (· ∈ T₀)}))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun τ₁ _ τ₂ _ h ↦ Subtype.ext
        (congrArg (Subtype.val : {x : rejSWin // x ∈ Finset.univ.filter (· ∈ T₀)} → rejSWin) h))
      (fun y _ ↦ ⟨⟨y.1, (Finset.mem_filter.mp y.2).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      fun _ _ ↦ rfl
  have hmeas_le5_T0 : MeasurableSet
      {c : T₀ → Bool | (Finset.univ.filter (fun τ ↦ c τ = true)).card ≤ 5} :=
    (measurable_card_filter Finset.univ fun τ _ ↦
      (measurable_pi_apply τ) (measurableSet_singleton true)) measurableSet_Iic
  have hterm_le : ∀ i : Fin 60, μB.real {b | (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5} ≤
      (957 / 1000 : ℝ) := fun i ↦ by
    have hpre : {b : rejSWin → Fin 60 → Bool | (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5} =
        (fun (b : rejSWin → Fin 60 → Bool) (τ : T₀) ↦ b τ.1 i) ⁻¹'
          {c : T₀ → Bool | (Finset.univ.filter (fun τ ↦ c τ = true)).card ≤ 5} := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have hceq : (T₀.filter (fun τ ↦ b τ i = true)).card =
          (Finset.univ.filter (fun τ : T₀ ↦ b τ.1 i = true)).card := by
        refine Finset.card_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_filter.mp hτ).1⟩)
          (fun τ hτ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2⟩)
          (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
          (fun τ hτ ↦ ⟨τ.1, Finset.mem_filter.mpr ⟨τ.2, (Finset.mem_filter.mp hτ).2⟩, rfl⟩)
      rw [hceq]
    rw [hpre, measureReal_def, ← Measure.map_apply (hm_res i) hmeas_le5_T0, hrow_res_map i]
    change (Measure.pi fun _ : T₀ ↦ rejBernMeasure).real
        {c : T₀ → Bool | (Finset.univ.filter (fun τ ↦ c τ = true)).card ≤ 5} ≤ _
    have hcomp_eq : {c : T₀ → Bool | (Finset.univ.filter (fun τ ↦ c τ = true)).card ≤ 5}ᶜ =
        {c : T₀ → Bool | 6 ≤ (Finset.univ.filter (fun τ ↦ c τ = true)).card} := by
      ext c; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega
    have h1 : (Measure.pi fun _ : T₀ ↦ rejBernMeasure).real
        {c : T₀ → Bool | (Finset.univ.filter (fun τ ↦ c τ = true)).card ≤ 5} =
        1 - (Measure.pi fun _ : T₀ ↦ rejBernMeasure).real
          {c : T₀ → Bool | 6 ≤ (Finset.univ.filter (fun τ ↦ c τ = true)).card} := by
      rw [← hcomp_eq, measureReal_compl hmeas_le5_T0, probReal_univ]; ring
    have hT0 : Fintype.card T₀ = 490000 := by rw [Fintype.card_coe, hT₀_card]
    linarith [rejCounter_binomial_six_ge_prob hT0]
  have hmeas_le5_row : MeasurableSet
      {c : rejSWin → Bool | (T₀.filter (fun τ ↦ c τ = true)).card ≤ 5} :=
    (measurable_card_filter T₀ fun τ _ ↦
      (measurable_pi_apply τ) (measurableSet_singleton true)) measurableSet_Iic
  have hinter_meas : μB (⋂ i : Fin 60, {b | (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5}) =
      ∏ i : Fin 60, μB {b | (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5} := by
    have heq_set : ∀ i : Fin 60, {b : rejSWin → Fin 60 → Bool |
        (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5} =
        B_row i ⁻¹' {c : rejSWin → Bool |
          (T₀.filter (fun τ ↦ c τ = true)).card ≤ 5} := fun _ ↦ rfl
    simp_rw [heq_set]
    have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hrow_indep) Finset.univ
      (sets := fun _ ↦ {c : rejSWin → Bool | (T₀.filter (fun τ ↦ c τ = true)).card ≤ 5})
      fun _ _ ↦ hmeas_le5_row
    simpa using hprod
  have hreal_prod : μB.real (⋂ i : Fin 60, {b | (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5}) =
      ∏ i : Fin 60, μB.real {b | (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5} := by
    rw [measureReal_def, hinter_meas, ENNReal.toReal_prod]; rfl
  have hpow_le : (∏ i : Fin 60, μB.real {b | (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5}) ≤
      (0.072 : ℝ) := calc
    ∏ i : Fin 60, μB.real {b | (T₀.filter (fun τ ↦ b τ i = true)).card ≤ 5}
      ≤ ∏ _i : Fin 60, (957 / 1000 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) (fun i _ ↦ hterm_le i)
    _ = (957 / 1000 : ℝ) ^ 60 := by rw [Finset.prod_const, Finset.card_fin]
    _ ≤ (0.072 : ℝ) := by norm_num
  exact (measureReal_mono hsub_F).trans (hreal_prod ▸ hpow_le)

private lemma rej_GPure_prob_le :
    rejCounterInstance.pathMeasure.real {ω | rejGPure ω = 1} ≤ (0.073 : ℝ) := by
  have hprob_nuC : IsProbabilityMeasure rejNuC := by dsimp [rejNuC]; infer_instance
  have hmA : Measurable rejACoin := rej_ACoin_BOut_measurable_blockSigma.1.mono
    (TauCeti.Probability.blockSigma_le _ fun r _ ↦ measurable_pi_apply r) le_rfl
  have hmB : Measurable rejBOut := rej_ACoin_BOut_measurable_blockSigma.2.mono
    (TauCeti.Probability.blockSigma_le _ fun r _ ↦ measurable_pi_apply r) le_rfl
  let S : Set ((rejSWin → Bool) × (rejSWin → Fin 60 → Bool)) :=
    {p | 490000 ≤ (Finset.univ.filter (fun τ ↦ p.1 τ = true)).card ∧
      ∀ i : Fin 60, (Finset.univ.filter (fun τ ↦ p.1 τ = true ∧ p.2 τ i = true)).card ≤ 5}
  have hS_meas : MeasurableSet S := by
    have hS1 : MeasurableSet
        {p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) |
          490000 ≤ (Finset.univ.filter (fun τ ↦ p.1 τ = true)).card} := by
      refine (measurable_card_filter Finset.univ fun τ _ ↦ ?_) measurableSet_Ici
      have hm1 : Measurable (fun p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) ↦ p.1 τ) :=
        (measurable_pi_apply τ).comp measurable_fst
      exact hm1 (measurableSet_singleton true)
    have hS2 : MeasurableSet
        {p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) |
          ∀ i : Fin 60,
            (Finset.univ.filter (fun τ ↦ p.1 τ = true ∧ p.2 τ i = true)).card ≤ 5} := by
      have heq : {p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) |
          ∀ i : Fin 60,
            (Finset.univ.filter (fun τ ↦ p.1 τ = true ∧ p.2 τ i = true)).card ≤ 5} =
          ⋂ i : Fin 60, (fun p : (rejSWin → Bool) × (rejSWin → Fin 60 → Bool) ↦
            (Finset.univ.filter (fun τ ↦ p.1 τ = true ∧ p.2 τ i = true)).card) ⁻¹'
            Set.Iic 5 := by ext p; simp
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      exact (measurable_card_filter Finset.univ fun τ _ ↦ rej_meas_pair_joint τ i)
        measurableSet_Iic
    exact hS1.inter hS2
  have hsplit_ev : {ω | rejGPure ω = 1} ⊆
      {ω | (Finset.univ.filter (fun τ : rejSWin ↦ rejACoin ω τ = true)).card < 490000} ∪
      (fun ω ↦ (rejACoin ω, rejBOut ω)) ⁻¹' S := by
    intro ω hω
    rcases lt_or_ge (Finset.univ.filter (fun τ : rejSWin ↦ rejACoin ω τ = true)).card 490000
        with hcard | hcard
    · exact Or.inl hcard
    · refine Or.inr ⟨hcard, ?_⟩
      change rejGPure ω = 1 at hω
      dsimp only [rejGPure] at hω
      split_ifs at hω with hc
      · exact hc
      · norm_num at hω
  let μA := Measure.pi (fun _ : rejSWin ↦ rejNuC)
  let μB := Measure.pi (fun _ : rejSWin ↦ rejProdMeasure)
  have hgood_prob : rejCounterInstance.pathMeasure.real
      ((fun ω ↦ (rejACoin ω, rejBOut ω)) ⁻¹' S) ≤ 0.072 := by
    have hmap_eq : rejCounterInstance.pathMeasure ((fun ω ↦ (rejACoin ω, rejBOut ω)) ⁻¹' S) =
        (μA.prod μB) S := by
      rw [← Measure.map_apply (hmA.prodMk hmB) hS_meas, rej_split_map]
    have hprod_le : (μA.prod μB) S ≤ ENNReal.ofReal 0.072 := by
      rw [Measure.prod_apply hS_meas]
      calc
        ∫⁻ a, μB (Prod.mk a ⁻¹' S) ∂μA ≤ ∫⁻ _a, ENNReal.ofReal 0.072 ∂μA := by
          refine lintegral_mono fun a ↦ ?_
          by_cases ha : 490000 ≤ (Finset.univ.filter (fun τ ↦ a τ = true)).card
          · have hsec : Prod.mk a ⁻¹' S = {b : rejSWin → Fin 60 → Bool |
                ∀ i : Fin 60,
                  (Finset.univ.filter (fun τ ↦ a τ = true ∧ b τ i = true)).card ≤ 5} :=
              Set.ext fun b ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨ha, h⟩⟩
            rw [hsec, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal (rej_Fa_bound a ha)
          · have hsec : Prod.mk a ⁻¹' S = ∅ :=
              Set.ext fun b ↦ ⟨fun h ↦ absurd h.1 ha, False.elim⟩
            rw [hsec, measure_empty]; exact bot_le
        _ = ENNReal.ofReal 0.072 := by simp [measure_univ]
    rw [measureReal_def, hmap_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hu := (measureReal_mono hsplit_ev).trans
    (measureReal_union_le (μ := rejCounterInstance.pathMeasure) _ _)
  linarith [rej_Xc_bad_prob_le]

/-- **Erratum 2 counterexample (`lem:bounding_reject`, `iMWU_v7.tex`, lines 589–593)**:
On the regular `AssCap` instance `rejCounterInstance` (`|I_c| = 60`, `ξ = 1 / 6`), at `δ = 1 / 100`,
`q = 80`, and `t = barTauStart 80` (satisfying both the paper `384` and repaired `4096`
phase-length hypotheses and `t < phaseEnd 80`), for every optimization oracle `κ` and warm-up
action `warmup`, the conditional acceptance probability given `historySigma (phaseStart 80)` under
the paper's `etaPaper` is strictly below `1 - 2 * √ξ` with probability `1 > 3 * δ`. -/
theorem lem_bounding_reject_paper_counterexample
    {κ : PMF (Unit ⊕ Fin 60) → Fin 2 → Fin 2} (hκ : rejCounterInstance.IsOptOracle κ)
    (warmup : Fin 2) :
    let δ : ℝ := 1 / 100
    let q : ℕ := 80
    let t : ℕ := rejCounterInstance.barTauStart q
    3 * δ < rejCounterInstance.pathMeasure.real
      {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) |
        rejCounterInstance.pathMeasure[
          acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t |
          historySigma (I_r := Unit) (I_c := Fin 60) (J := Fin 2) (K := Fin 2)
            (rejCounterInstance.phaseStart q)] ω < 1 - 2 * Real.sqrt rejCounterInstance.xi} := by
  intro δ q t
  have hG_meas_blk := rej_GPure_measurable_blockSigma
  have hG_meas : Measurable rejGPure :=
    hG_meas_blk.mono (TauCeti.Probability.blockSigma_le _ fun r _ ↦ measurable_pi_apply r) le_rfl
  have hL_meas :
      Measurable (acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t) :=
    measurable_acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t
  have hL_int : Integrable (acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t)
      rejCounterInstance.pathMeasure :=
    Integrable.of_bound hL_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rcases acceptInd_eq_zero_or_one rejCounterInstance κ warmup δ
        rejCounterInstance.etaPaper t ω with h | h <;> simp [h])
  have hG_int : Integrable rejGPure rejCounterInstance.pathMeasure :=
    Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [rejGPure]; split_ifs <;> norm_num)
  have hce_mono := condExp_mono
    (m := historySigma (I_r := Unit) (I_c := Fin 60) (J := Fin 2) (K := Fin 2)
      (rejCounterInstance.phaseStart q)) hL_int hG_int (rej_acceptInd_le_GPure hκ warmup)
  have hce_ind := condExp_indep_eq
    (TauCeti.Probability.blockSigma_le _ fun r _ ↦ measurable_pi_apply r)
    (historySigma_le _)
    hG_meas_blk.stronglyMeasurable rej_indep_blockSigma_sWin_history
  have hG_int_eq : ∫ ω, rejGPure ω ∂rejCounterInstance.pathMeasure =
      rejCounterInstance.pathMeasure.real {ω | rejGPure ω = 1} := by
    have hind : rejGPure = {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) |
        rejGPure ω = 1}.indicator (1 : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) → ℝ) := by
      ext ω
      by_cases h1 : rejGPure ω = 1
      · simp [h1]
      · have h0 : rejGPure ω = 0 := by
          dsimp only [rejGPure] at h1 ⊢
          split_ifs at h1 ⊢
          · exact absurd rfl h1
          · rfl
        simp [h0]
    have hms : MeasurableSet {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) | rejGPure ω = 1} :=
      hG_meas (measurableSet_singleton 1)
    conv_lhs => rw [hind]
    rw [integral_indicator_one hms]
  have h1m_gt : (0.18 : ℝ) < 1 - 2 * Real.sqrt rejCounterInstance.xi := by
    rw [rejCounter_xi]
    have hsq : Real.sqrt (1 / 6 : ℝ) < (0.41 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hae_bad : ∀ᵐ ω ∂rejCounterInstance.pathMeasure,
      rejCounterInstance.pathMeasure[
        acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t |
        historySigma (I_r := Unit) (I_c := Fin 60) (J := Fin 2) (K := Fin 2)
          (rejCounterInstance.phaseStart q)] ω <
      1 - 2 * Real.sqrt rejCounterInstance.xi := by
    filter_upwards [hce_mono, hce_ind] with ω hm hind
    have hle : rejCounterInstance.pathMeasure[
        acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t |
        historySigma (I_r := Unit) (I_c := Fin 60) (J := Fin 2) (K := Fin 2)
          (rejCounterInstance.phaseStart q)] ω ≤ 0.073 := by
      linarith [hm, hind, hG_int_eq, rej_GPure_prob_le]
    linarith
  have hmeas : MeasurableSet
      {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) |
        rejCounterInstance.pathMeasure[
          acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t |
          historySigma (I_r := Unit) (I_c := Fin 60) (J := Fin 2) (K := Fin 2)
            (rejCounterInstance.phaseStart q)] ω <
        1 - 2 * Real.sqrt rejCounterInstance.xi} := by
    change MeasurableSet (rejCounterInstance.pathMeasure[
        acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t |
        historySigma (I_r := Unit) (I_c := Fin 60) (J := Fin 2) (K := Fin 2)
          (rejCounterInstance.phaseStart q)] ⁻¹'
      Set.Iio (1 - 2 * Real.sqrt rejCounterInstance.xi))
    exact (stronglyMeasurable_condExp.mono (historySigma_le _)).measurable measurableSet_Iio
  have hcompl0 : rejCounterInstance.pathMeasure.real
      {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) |
        rejCounterInstance.pathMeasure[
          acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t |
          historySigma (I_r := Unit) (I_c := Fin 60) (J := Fin 2) (K := Fin 2)
            (rejCounterInstance.phaseStart q)] ω <
        1 - 2 * Real.sqrt rejCounterInstance.xi}ᶜ = 0 := by
    rw [measureReal_def, Set.compl_ofPred, ae_iff.mp hae_bad, ENNReal.toReal_zero]
  have hprob_eq : rejCounterInstance.pathMeasure.real
      {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) |
        rejCounterInstance.pathMeasure[
          acceptInd rejCounterInstance κ warmup δ rejCounterInstance.etaPaper t |
          historySigma (I_r := Unit) (I_c := Fin 60) (J := Fin 2) (K := Fin 2)
            (rejCounterInstance.phaseStart q)] ω <
        1 - 2 * Real.sqrt rejCounterInstance.xi} = 1 := by
    rw [measureReal_compl hmeas, probReal_univ] at hcompl0
    linarith
  rw [hprob_eq]
  dsimp only [δ]; norm_num

end RejectionCounterexample

end Papers.arxiv_2212_02855
