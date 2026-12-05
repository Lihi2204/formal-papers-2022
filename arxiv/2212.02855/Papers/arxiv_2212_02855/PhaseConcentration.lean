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

public import Papers.arxiv_2212_02855.AppendixBridges
public import Papers.arxiv_2212_02855.PhaseRejection

import PaperLib.Probability.Concentration.ConditionalChernoff
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Phase-`q` Coupled Reward (`claim:bound_hat_W`) and Stride Concentration (`lem:correlated`)

This module formalizes the phase-`q` coupled expected reward lower bounds and stride-partitioned
conditional multiplicative Chernoff concentration theorems of Zhang and Cheung
(`arXiv:2212.02855v1`, Section 4.2 and Appendix C.6), under standard Lean axioms and repaired
parameters:

- `AllocationInstance.claim_bound_hat_W_repaired_ae` and
  `AllocationInstance.claim_bound_hat_W_repaired`: standalone repaired Claim 1 bounding
  `P[hatReward t i | historySigma (phaseStart q)]` for any
  `η ≥ 0` (without `RepairedAssCap` or phase-length thresholds) with probability `≥ 1 - 6 * δ`.
- `AllocationInstance.bound_hat_W_and_L_repaired_ae` and
  `AllocationInstance.bound_hat_W_and_L_repaired`: repaired Eq.
  bounding `P[hatReward t i * acceptInd t | historySigma (phaseStart q)]` simultaneously across
  `t ∈ [barTauStart q, phaseEnd q)` and `i : I_r` with probability `≥ 1 - 7 * δ`.
- `AllocationInstance.phase_eq12_repaired_upto`, `AllocationInstance.phase_eq12_repaired`,
  `AllocationInstance.lem_correlated_repaired_upto`, `AllocationInstance.lem_correlated_repaired`,
  and `AllocationInstance.lem_correlated_repaired_fullPhase`: repaired Lemma 6.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 4.2 (`lines 594–625`).
  - Appendix C.6 (`lines 1054–1090`): stride `(d_max + 1)` partition, Cauchy–Schwarz, and
    `lem:multi_AZ` concentration.

## Formalization Notes

See `Papers/arxiv_2212_02855/ClaimCounterexample.lean`,
`Papers/arxiv_2212_02855/MainCounterexample.lean`, and `README.md#formalization-notes` for
compiling counterexamples to the unscaled statements of `claim:bound_hat_W` and `lem:correlated`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

namespace AllocationInstance

section CoupledRewardBound

variable {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Fintype I_c]
  [Nonempty I_c] [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
  [Fintype K]

private lemma measureReal_goodPhaseEvent_le_of_ae_restrict
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    {S : Set (SamplePath I_r I_c J K)}
    (hS : ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseEvent κ δ q)), ω ∈ S) :
    inst.pathMeasure.real (inst.goodPhaseEvent κ δ q) ≤ inst.pathMeasure.real S := by
  let G := inst.goodPhaseEvent κ δ q
  have hG_meas : MeasurableSet G :=
    historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodPhaseEvent κ δ q)
  have hdiff_zero : inst.pathMeasure (G \ S) = 0 := by
    have hae := (ae_restrict_iff' hG_meas).mp hS
    exact measure_mono_null (fun ω hω ↦ fun h ↦ hω.2 (h hω.1)) (ae_iff.mp hae)
  have hsub : G ⊆ (G ∩ S) ∪ (G \ S) := fun ω hω ↦ by
    by_cases hs : ω ∈ S
    · exact Or.inl ⟨hω, hs⟩
    · exact Or.inr ⟨hω, hs⟩
  have hm1 := (measureReal_mono hsub).trans
    (measureReal_union_le (μ := inst.pathMeasure) (G ∩ S) (G \ S))
  have hz : inst.pathMeasure.real (G \ S) = 0 := by
    rw [measureReal_def, hdiff_zero, ENNReal.toReal_zero]
  have hm2 : inst.pathMeasure.real (G ∩ S) ≤ inst.pathMeasure.real S :=
    measureReal_mono Set.inter_subset_right
  linarith

/-- Per-`(t, i)` `a.e.` form of **Repaired Claim `claim:bound_hat_W` (`iMWU_v7.tex`,
lines 594–616)**:
For any `η ≥ 0`, `t ∈ [phaseStart q, phaseEnd q)`, and `i : I_r`, on `goodPhaseEvent κ δ q` the
conditional expected reward `P[hatReward t i | historySigma (phaseStart q)]` is at least
`(1 - η) * lpSVal - lpSVal * epsA - epsB - epsC - (1 + lpSVal / cMin) * epsD` almost everywhere. -/
theorem claim_bound_hat_W_repaired_ae (inst : AllocationInstance I_r I_c J K)
    [inst.IsRegular] (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η)
    {q t : ℕ} (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q) (i : I_r) :
    ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseEvent κ δ q)),
      (1 - η) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
          inst.epsB δ q - inst.epsC δ q -
          (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q ≤
        inst.pathMeasure[hatReward inst κ warmup δ η t i |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω := by
  have hce_W := inst.condExp_hatReward_ae_eq κ warmup δ η hη ht1 ht2 i
  have hG : MeasurableSet (inst.goodPhaseEvent κ δ q) :=
    historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodPhaseEvent κ δ q)
  filter_upwards [ae_restrict_of_ae hce_W, ae_restrict_mem hG] with ω hω_W hωG
  rw [hω_W]
  let R : ℝ := (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
    inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s.1) j)) / (inst.phaseHalf q : ℝ)
  have hR_ge : (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
      inst.epsC δ q - inst.epsD δ q ≤ R := hωG.2 i
  let pAcc : ℝ := 1 / (1 + inst.barEpsD δ q + η)
  have hbarD : 0 ≤ inst.barEpsD δ q := inst.barEpsD_nonneg δ q
  have hεA : 0 ≤ inst.epsA δ q := inst.epsA_nonneg hδ0 hδ1 q
  have hεB : 0 ≤ inst.epsB δ q := inst.epsB_nonneg δ q
  have hεC : 0 ≤ inst.epsC δ q := inst.epsC_nonneg hδ0 hδ1 q
  have hεD : 0 ≤ inst.epsD δ q := inst.epsD_nonneg δ q
  have hp_pos : 0 < pAcc := by dsimp only [pAcc]; positivity
  have hp_le1 : pAcc ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have h_inv_prod : (1 - (inst.barEpsD δ q + η) - inst.epsA δ q) * inst.lpSVal ≤
      pAcc * (inst.lpSVal / (1 + inst.epsA δ q)) := by
    have h1 : 1 - (inst.barEpsD δ q + η) - inst.epsA δ q ≤
        1 / ((1 + inst.barEpsD δ q + η) * (1 + inst.epsA δ q)) := by
      have hden : 0 < (1 + inst.barEpsD δ q + η) * (1 + inst.epsA δ q) := by positivity
      rw [le_div_iff₀ hden]
      set u := inst.barEpsD δ q + η
      set v := inst.epsA δ q
      have hu : 0 ≤ u := add_nonneg hbarD hη
      have hid : 1 - (1 - u - v) * ((1 + u) * (1 + v)) =
          u ^ 2 + u * v + v ^ 2 + (u + v) * (u * v) := by ring
      have hrem : 0 ≤ u ^ 2 + u * v + v ^ 2 + (u + v) * (u * v) := by positivity
      linarith
    refine (mul_le_mul_of_nonneg_right h1 inst.lpSVal_nonneg).trans_eq ?_
    have hd1 : 1 + inst.barEpsD δ q + η ≠ 0 := by linarith
    have hd2 : 1 + inst.epsA δ q ≠ 0 := by linarith
    dsimp only [pAcc]; field_simp [hd1, hd2]
  have h_err_le : pAcc * (inst.epsB δ q / (1 + inst.epsA δ q) +
      inst.epsC δ q + inst.epsD δ q) ≤ inst.epsB δ q + inst.epsC δ q + inst.epsD δ q := by
    have hb_le : inst.epsB δ q / (1 + inst.epsA δ q) ≤ inst.epsB δ q :=
      div_le_self hεB (by linarith)
    nlinarith
  have hp_R : pAcc * ((inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
      inst.epsC δ q - inst.epsD δ q) ≤ pAcc * R :=
    mul_le_mul_of_nonneg_left hR_ge hp_pos.le
  have hsplit : pAcc * ((inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
        inst.epsC δ q - inst.epsD δ q) =
      pAcc * (inst.lpSVal / (1 + inst.epsA δ q)) -
        pAcc * (inst.epsB δ q / (1 + inst.epsA δ q) + inst.epsC δ q + inst.epsD δ q) := by ring
  have hbar_lp : inst.barEpsD δ q * inst.lpSVal = (inst.lpSVal / inst.cMin) * inst.epsD δ q := by
    rw [barEpsD_def]; ring
  linarith [hp_R, hsplit, h_inv_prod, h_err_le, hbar_lp]

/-- **Repaired Claim `claim:bound_hat_W` (`iMWU_v7.tex`, lines 594–600,
Eq. `\label{eq:bound_hat_W}`)**:
For any discount parameter `η ≥ 0` and `0 < δ ≤ 1` (requiring neither `RepairedAssCap` nor a
phase-length lower bound), with probability at least `1 - 6 * δ`, simultaneously for all
`t ∈ [barTauStart q, phaseEnd q)` and all `i : I_r`,
`P[hatReward t i | historySigma (phaseStart q)] ≥ (1 - η) * lpSVal - lpSVal * epsA - epsB - epsC -
(1 + lpSVal / cMin) * epsD`. -/
theorem claim_bound_hat_W_repaired (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ) (warmup : K)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (q : ℕ) :
    1 - 6 * δ ≤ inst.pathMeasure.real {ω : SamplePath I_r I_c J K |
      ∀ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q), ∀ i : I_r,
        (1 - η) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
            inst.epsB δ q - inst.epsC δ q -
            (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q ≤
          inst.pathMeasure[hatReward inst κ warmup δ η t i |
            historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω} := by
  let S : Set (SamplePath I_r I_c J K) := {ω |
    ∀ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q), ∀ i : I_r,
      (1 - η) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
          inst.epsB δ q - inst.epsC δ q -
          (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q ≤
        inst.pathMeasure[hatReward inst κ warmup δ η t i |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω}
  have hall_ae : ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseEvent κ δ q)), ω ∈ S :=
    (Filter.eventually_all_finset (Finset.Ico (inst.barTauStart q) (inst.phaseEnd q))).mpr
      fun t ht ↦ ae_all_iff.mpr fun i ↦
        inst.claim_bound_hat_W_repaired_ae κ warmup hδ0 hδ1 hη
          ((inst.phaseStart_le_barTauStart q).trans (Finset.mem_Ico.mp ht).1)
          (Finset.mem_Ico.mp ht).2 i
  exact (inst.lem_iMWU_reward hκ hδ0 hδ1 q).trans
    (inst.measureReal_goodPhaseEvent_le_of_ae_restrict κ δ q hall_ae)

/-- Per-`(t, i)` `a.e.` form of **Repaired Eq. `eq:bound_hat_W_and_L` (`iMWU_v7.tex`,
lines 617–621)**: for `t ∈ [barTauStart q, phaseEnd q)` and `i : I_r`, on `goodPhaseEvent κ δ q`
the conditional expected coupled reward
`P[hatReward t i * acceptInd t | historySigma (phaseStart q)]` is at least
`(1 - etaRepaired - 2 * √ξ) * lpSVal - lpSVal * epsA - epsB - epsC - (1 + lpSVal / cMin) * epsD`
almost everywhere. -/
theorem bound_hat_W_and_L_repaired_ae (inst : AllocationInstance I_r I_c J K)
    [hreg : inst.IsRegular] (hcap : inst.RepairedAssCap) (κ : PMF (I_r ⊕ I_c) → J → K)
    (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q t : ℕ} (ht1 : inst.barTauStart q ≤ t)
    (ht2 : t < inst.phaseEnd q)
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ))
    (i : I_r) :
    ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseEvent κ δ q)),
      (1 - inst.etaRepaired - 2 * Real.sqrt inst.xi) * inst.lpSVal -
          inst.lpSVal * inst.epsA δ q - inst.epsB δ q - inst.epsC δ q -
          (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q ≤
        inst.pathMeasure[fun ω' ↦
          hatReward inst κ warmup δ inst.etaRepaired t i ω' *
            acceptInd inst κ warmup δ inst.etaRepaired t ω' |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω := by
  let η := inst.etaRepaired
  have hη : 0 ≤ η := inst.etaRepaired_nonneg
  let hdmK : @DiscreteMeasurableSpace K ⊤ := @DiscreteMeasurableSpace.mk K ⊤ (fun _ ↦ trivial)
  have hW_meas : Measurable (hatReward inst κ warmup δ η t i) :=
    @measurable_hatReward I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η t i
  have hL_meas : Measurable (acceptInd inst κ warmup δ η t) :=
    @measurable_acceptInd I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η t
  have hW_bdd : ∀ᵐ ω ∂inst.pathMeasure, |hatReward inst κ warmup δ η t i ω| ≤ inst.wMax :=
    (inst.ae_policyReward_mem_Icc (hatAction inst κ warmup δ η) t i).mono fun ω hω ↦ by
      rw [← hatReward_def] at hω
      exact abs_le.mpr ⟨by linarith [hω.1, hreg.wMax_nonneg], hω.2⟩
  have hL_bdd : ∀ᵐ ω ∂inst.pathMeasure, |acceptInd inst κ warmup δ η t ω| ≤ 1 :=
    ae_of_all _ fun ω ↦ by
      rcases acceptInd_eq_zero_or_one inst κ warmup δ η t ω with h | h <;> simp [h]
  have hci := inst.condIndepFun_hatReward_acceptInd κ warmup δ η ht1 ht2 i
  let : StandardBorelSpace (SamplePath I_r I_c J K) := standardBorelSpace_samplePath
  have hfac := hci.condExp_mul_ae_eq_mul hW_meas hL_meas hW_bdd hL_bdd
  have ht_ge : inst.phaseStart q ≤ t := (inst.phaseStart_le_barTauStart q).trans ht1
  have hce_W := inst.condExp_hatReward_ae_eq κ warmup δ η hη ht_ge ht2 i
  have hC : MeasurableSet (inst.goodPhaseCapEvent κ δ q) :=
    historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodPhaseCapEvent κ δ q)
  have hG : MeasurableSet (inst.goodPhaseEvent κ δ q) :=
    historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodPhaseEvent κ δ q)
  have hce_L_rej : ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseEvent κ δ q)),
      1 - 2 * Real.sqrt inst.xi ≤
        inst.pathMeasure[acceptInd inst κ warmup δ η t |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω := by
    have h0 := (ae_restrict_iff' hC).mp
      (inst.lem_bounding_reject_repaired_ae hcap κ warmup hδ0 hδ1 ht1 ht2 hq)
    exact (ae_restrict_iff' hG).mpr
      (h0.mono fun ω hω hωG ↦ hω (inst.goodPhaseEvent_subset_goodPhaseCapEvent κ δ q hωG))
  have hce_L_le1 : ∀ᵐ ω ∂inst.pathMeasure,
      inst.pathMeasure[acceptInd inst κ warmup δ η t |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω ≤ 1 := by
    have hL_int : Integrable (acceptInd inst κ warmup δ η t) inst.pathMeasure :=
      Integrable.of_bound hL_meas.aestronglyMeasurable 1 (by
        filter_upwards [hL_bdd] with ω hω; simpa [Real.norm_eq_abs] using hω)
    have hm := condExp_mono
      (m := historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      hL_int (integrable_const (1 : ℝ)) (ae_of_all _ fun ω ↦ by
        rcases acceptInd_eq_zero_or_one inst κ warmup δ η t ω with h | h <;> simp [h])
    rw [condExp_const (historySigma_le _)] at hm
    exact hm
  have hce_L_nn : ∀ᵐ ω ∂inst.pathMeasure,
      0 ≤ inst.pathMeasure[acceptInd inst κ warmup δ η t |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω :=
    condExp_nonneg (ae_of_all _ fun ω ↦ by
      rcases acceptInd_eq_zero_or_one inst κ warmup δ η t ω with h | h <;> simp [h])
  filter_upwards [ae_restrict_of_ae hfac, ae_restrict_of_ae hce_W, hce_L_rej,
    ae_restrict_of_ae hce_L_le1, ae_restrict_of_ae hce_L_nn, ae_restrict_mem hG]
    with ω hω_fac hω_W hω_L_ge hω_L_le hω_L_nn hωG
  rw [hω_fac, hω_W]
  let R : ℝ := (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
    inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s.1) j)) / (inst.phaseHalf q : ℝ)
  have hR_nn : 0 ≤ R := div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg ENNReal.toReal_nonneg (inst.expectedReward_nonneg i _ _)) (Nat.cast_nonneg _)
  have hR_ge : (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
      inst.epsC δ q - inst.epsD δ q ≤ R := hωG.2 i
  let pAcc : ℝ := 1 / (1 + inst.barEpsD δ q + η)
  have hp_pos : 0 < pAcc := by dsimp only [pAcc]; positivity [inst.barEpsD_nonneg δ q]
  have hp_le1 : pAcc ≤ 1 := div_le_one_of_le₀
    (by linarith [inst.barEpsD_nonneg δ q, hη]) (by linarith [inst.barEpsD_nonneg δ q, hη])
  have hW_nn : 0 ≤ pAcc * R := mul_nonneg hp_pos.le hR_nn
  have h2sq_le1 : 2 * Real.sqrt inst.xi ≤ 1 := by
    have hsq : Real.sqrt inst.xi ≤ 1 / 2 :=
      (Real.sqrt_le_sqrt hcap.1).trans_eq
        (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    linarith
  have h2sq_nn : 0 ≤ 2 * Real.sqrt inst.xi := by positivity
  have h1m2sq_nn : 0 ≤ 1 - 2 * Real.sqrt inst.xi := sub_nonneg.mpr h2sq_le1
  have hL_drop : (1 - 2 * Real.sqrt inst.xi) * (pAcc * R) ≤
      (pAcc * R) * inst.pathMeasure[acceptInd inst κ warmup δ η t |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω := by
    nlinarith
  have hεA : 0 ≤ inst.epsA δ q := inst.epsA_nonneg hδ0 hδ1 q
  have hεB : 0 ≤ inst.epsB δ q := inst.epsB_nonneg δ q
  have hεC : 0 ≤ inst.epsC δ q := inst.epsC_nonneg hδ0 hδ1 q
  have hεD : 0 ≤ inst.epsD δ q := inst.epsD_nonneg δ q
  have hbarD : 0 ≤ inst.barEpsD δ q := inst.barEpsD_nonneg δ q
  have h_inv_prod : (1 - (inst.barEpsD δ q + η) - 2 * Real.sqrt inst.xi - inst.epsA δ q) *
        inst.lpSVal ≤
      (1 - 2 * Real.sqrt inst.xi) * (pAcc * (inst.lpSVal / (1 + inst.epsA δ q))) := by
    have h1 : 1 - (inst.barEpsD δ q + η) - 2 * Real.sqrt inst.xi - inst.epsA δ q ≤
        (1 - 2 * Real.sqrt inst.xi) / ((1 + inst.barEpsD δ q + η) * (1 + inst.epsA δ q)) := by
      have hden : 0 < (1 + inst.barEpsD δ q + η) * (1 + inst.epsA δ q) := by positivity
      rw [le_div_iff₀ hden]
      set u := inst.barEpsD δ q + η
      set v := inst.epsA δ q
      set s := 2 * Real.sqrt inst.xi
      have hu : 0 ≤ u := add_nonneg hbarD hη
      have hid : (1 - s) - (1 - u - s - v) * ((1 + u) * (1 + v)) =
          s * (u + v + u * v) + u ^ 2 + u * v + v ^ 2 + (u + v) * (u * v) := by ring
      have hrem : 0 ≤ s * (u + v + u * v) + u ^ 2 + u * v + v ^ 2 + (u + v) * (u * v) := by
        positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 inst.lpSVal_nonneg
    refine hmul.trans_eq ?_
    dsimp only [pAcc]; rw [div_mul_eq_div_div, mul_div_assoc', div_eq_mul_inv, one_div]; ring
  have h_err_le : (1 - 2 * Real.sqrt inst.xi) *
        (pAcc * (inst.epsB δ q / (1 + inst.epsA δ q) + inst.epsC δ q + inst.epsD δ q)) ≤
      inst.epsB δ q + inst.epsC δ q + inst.epsD δ q := by
    have hb_le : inst.epsB δ q / (1 + inst.epsA δ q) ≤ inst.epsB δ q :=
      div_le_self hεB (by linarith)
    have hp_err : pAcc * (inst.epsB δ q / (1 + inst.epsA δ q) + inst.epsC δ q + inst.epsD δ q) ≤
        inst.epsB δ q + inst.epsC δ q + inst.epsD δ q := by nlinarith
    have hsum_nn : 0 ≤ pAcc * (inst.epsB δ q / (1 + inst.epsA δ q) +
        inst.epsC δ q + inst.epsD δ q) := by positivity
    nlinarith
  have hp_R : (1 - 2 * Real.sqrt inst.xi) * (pAcc * ((inst.lpSVal - inst.epsB δ q) /
      (1 + inst.epsA δ q) - inst.epsC δ q - inst.epsD δ q)) ≤
      (1 - 2 * Real.sqrt inst.xi) * (pAcc * R) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_ge hp_pos.le) h1m2sq_nn
  have hsplit : (1 - 2 * Real.sqrt inst.xi) * (pAcc * ((inst.lpSVal - inst.epsB δ q) /
        (1 + inst.epsA δ q) - inst.epsC δ q - inst.epsD δ q)) =
      (1 - 2 * Real.sqrt inst.xi) * (pAcc * (inst.lpSVal / (1 + inst.epsA δ q))) -
        (1 - 2 * Real.sqrt inst.xi) *
          (pAcc * (inst.epsB δ q / (1 + inst.epsA δ q) + inst.epsC δ q + inst.epsD δ q)) := by
    ring
  have hbar_lp : inst.barEpsD δ q * inst.lpSVal = (inst.lpSVal / inst.cMin) * inst.epsD δ q := by
    rw [barEpsD_def]; ring
  linarith [hL_drop, hp_R, hsplit, h_inv_prod, h_err_le, hbar_lp]

/-- **Repaired Eq. `eq:bound_hat_W_and_L` (`iMWU_v7.tex`, lines 617–621)**:
Under `RepairedAssCap`, `IsOptOracle κ`, `etaRepaired`, and `4096 * (gamma / cMin)^2 *
log((|I_r| + |I_c|) / δ) ≤ phaseStart q`, with probability at least `1 - 7 * δ` (in fact
`1 - 6 * δ`), simultaneously for all `t ∈ [barTauStart q, phaseEnd q)` and `i : I_r`,
`P[hatReward t i * acceptInd t | historySigma (phaseStart q)]` is at least
`(1 - etaRepaired - 2 * √ξ) * lpSVal - lpSVal * epsA - epsB - epsC -
(1 + lpSVal / cMin) * epsD`. -/
theorem bound_hat_W_and_L_repaired (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (hcap : inst.RepairedAssCap) {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ)
    (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q : ℕ}
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ)) :
    1 - 7 * δ ≤ inst.pathMeasure.real {ω : SamplePath I_r I_c J K |
      ∀ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q), ∀ i : I_r,
        (1 - inst.etaRepaired - 2 * Real.sqrt inst.xi) * inst.lpSVal -
            inst.lpSVal * inst.epsA δ q - inst.epsB δ q - inst.epsC δ q -
            (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q ≤
          inst.pathMeasure[fun ω' ↦
            hatReward inst κ warmup δ inst.etaRepaired t i ω' *
              acceptInd inst κ warmup δ inst.etaRepaired t ω' |
            historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω} := by
  let S : Set (SamplePath I_r I_c J K) := {ω |
    ∀ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q), ∀ i : I_r,
      (1 - inst.etaRepaired - 2 * Real.sqrt inst.xi) * inst.lpSVal -
          inst.lpSVal * inst.epsA δ q - inst.epsB δ q - inst.epsC δ q -
          (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q ≤
        inst.pathMeasure[fun ω' ↦
          hatReward inst κ warmup δ inst.etaRepaired t i ω' *
            acceptInd inst κ warmup δ inst.etaRepaired t ω' |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω}
  have hall_ae : ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseEvent κ δ q)), ω ∈ S :=
    (Filter.eventually_all_finset (Finset.Ico (inst.barTauStart q) (inst.phaseEnd q))).mpr
      fun t ht ↦ ae_all_iff.mpr fun i ↦
        inst.bound_hat_W_and_L_repaired_ae hcap κ warmup hδ0 hδ1
          (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2 hq i
  have h6 : 1 - 6 * δ ≤ inst.pathMeasure.real (inst.goodPhaseEvent κ δ q) :=
    inst.lem_iMWU_reward hκ hδ0 hδ1 q
  have hle := inst.measureReal_goodPhaseEvent_le_of_ae_restrict κ δ q hall_ae
  linarith

end CoupledRewardBound

private lemma phaseStepRate_le_wMax {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r]
    [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    (1 - inst.etaRepaired - 2 * Real.sqrt inst.xi) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
      inst.epsB δ q - inst.epsC δ q - (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q ≤
      inst.wMax := by
  have hη : 0 ≤ inst.etaRepaired := inst.etaRepaired_nonneg
  have hlp : inst.lpSVal ≤ inst.wMax := inst.lpSVal_le_wMax
  have hlp0 : 0 ≤ inst.lpSVal := inst.lpSVal_nonneg
  have h1 : 0 ≤ inst.lpSVal * inst.epsA δ q := mul_nonneg hlp0 (inst.epsA_nonneg hδ0 hδ1 q)
  have h2 : 0 ≤ inst.epsB δ q := inst.epsB_nonneg δ q
  have h3 : 0 ≤ inst.epsC δ q := inst.epsC_nonneg hδ0 hδ1 q
  have h4 : 0 ≤ (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q :=
    mul_nonneg (by positivity [inst.cMin_pos]) (inst.epsD_nonneg δ q)
  have h5 : 0 ≤ 2 * Real.sqrt inst.xi * inst.lpSVal := by positivity
  have h6 : (1 - inst.etaRepaired - 2 * Real.sqrt inst.xi) * inst.lpSVal ≤ inst.lpSVal := by
    nlinarith
  linarith

section PhaseCorrelatedConcentration

variable {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Fintype I_c]
  [Nonempty I_c] [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
  [Fintype K]

/-- Prefix-truncated Eq. (12) stride-partitioned conditional multiplicative Chernoff concentration
(`iMWU_v7.tex`, lines 622–625, 1054–1090) up to any cutoff `U ≤ inst.phaseEnd q`. -/
theorem phase_eq12_repaired_upto (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    (hcap : inst.RepairedAssCap) (κ : PMF (I_r ⊕ I_c) → J → K)
    (warmup : K) {δ δ' : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    {q U : ℕ} (hU : U ≤ inst.phaseEnd q)
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ))
    (i : I_r) (ℓ : Fin (inst.dMax + 1)) :
    let η := inst.etaRepaired
    let r := max ((1 - η - 2 * Real.sqrt inst.xi) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
      inst.epsB δ q - inst.epsC δ q - (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q) 0
    let I_l := (Finset.Ico (inst.barTauStart q) U).filter
      (fun t ↦ (t - inst.barTauStart q) % (inst.dMax + 1) = ℓ.1)
    let μ_l := (I_l.card : ℝ) * r
    inst.pathMeasure.real (inst.goodPhaseEvent κ δ q ∩
      {ω | ∑ t ∈ I_l, hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω <
        μ_l - Real.sqrt (2 * inst.wMax * μ_l * Real.log (1 / δ'))}) ≤ δ' := by
  intro η r I_l μ_l
  let hdmK : @DiscreteMeasurableSpace K ⊤ := @DiscreteMeasurableSpace.mk K ⊤ (fun _ ↦ trivial)
  let ι := {t : ℕ // t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q) ∧
    (t - inst.barTauStart q) % (inst.dMax + 1) = ℓ.1}
  let s_l : Finset ι :=
    (Finset.Ico (inst.barTauStart q) U).subtype
      (fun t ↦ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q) ∧
        (t - inst.barTauStart q) % (inst.dMax + 1) = ℓ.1)
  let X : ι → SamplePath I_r I_c J K → ℝ := fun t ω ↦
    hatReward inst κ warmup δ η t.1 i ω * acceptInd inst κ warmup δ η t.1 ω
  have hI_eq : ∀ t : ℕ, (t ∈ Finset.Ico (inst.barTauStart q) U ∧
      t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q) ∧
      (t - inst.barTauStart q) % (inst.dMax + 1) = ℓ.1) ↔ t ∈ I_l := fun t ↦ by
    simp only [I_l, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun ⟨htU, _, hm⟩ ↦ ⟨htU, hm⟩, fun ⟨htU, hm⟩ ↦
      ⟨htU, ⟨htU.1, htU.2.trans_le hU⟩, hm⟩⟩
  have hsum_eq : ∀ ω, ∑ t ∈ s_l, X t ω = ∑ t ∈ I_l,
      hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω := fun ω ↦
    Finset.sum_bij (fun t _ ↦ t.1) (fun t ht ↦ (hI_eq t.1).mp ⟨Finset.mem_subtype.mp ht, t.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun n hn ↦ let hn' := (hI_eq n).mpr hn; ⟨⟨n, hn'.2⟩, Finset.mem_subtype.mpr hn'.1, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcard_eq : s_l.card = I_l.card := by
    rw [Finset.card_subtype]; congr 1; ext t; simp only [Finset.mem_filter]; exact hI_eq t
  have hX_meas : ∀ t ∈ s_l, Measurable (X t) := fun t _ ↦
    (@measurable_hatReward I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η t.1 i).mul
      (@measurable_acceptInd I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η t.1)
  have hX_mem : ∀ t ∈ s_l, ∀ᵐ ω ∂inst.pathMeasure, X t ω ∈ Set.Icc 0 inst.wMax :=
    fun t _ ↦ ae_hatReward_mul_acceptInd_mem_Icc inst κ warmup δ η t.1 i
  have hX_int : ∀ t ∈ s_l, Integrable (X t) inst.pathMeasure := fun t ht ↦
    Integrable.of_mem_Icc 0 inst.wMax (hX_meas t ht).aemeasurable (hX_mem t ht)
  have hcond_t : ∀ t ∈ s_l, ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseEvent κ δ q)),
      r ≤ inst.pathMeasure[X t |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω :=
    fun t ht ↦ by
      have hm := Finset.mem_Ico.mp t.2.1
      have hclaim := inst.bound_hat_W_and_L_repaired_ae hcap κ warmup hδ0 hδ1 hm.1 hm.2 hq i
      have hnn := ae_restrict_of_ae (s := inst.goodPhaseEvent κ δ q)
        (condExp_nonneg (m := historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K)
          (inst.phaseStart q)) ((hX_mem t ht).mono fun _ h ↦ h.1))
      filter_upwards [hclaim, hnn] with ω hc h0
      exact max_le hc h0
  have hall_t : ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseEvent κ δ q)),
      ∀ t ∈ s_l, r ≤ inst.pathMeasure[X t |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω :=
    (Filter.eventually_all_finset s_l).2 hcond_t
  have hsum_ce : inst.pathMeasure[fun ω' ↦ ∑ t ∈ s_l, X t ω' |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
        =ᵐ[inst.pathMeasure]
      ∑ t ∈ s_l, inst.pathMeasure[X t |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] := by
    have hfun : (fun ω' ↦ ∑ t ∈ s_l, X t ω') = ∑ t ∈ s_l, X t := by
      ext ω'; simp [Finset.sum_apply]
    rw [hfun]
    exact condExp_finsetSum hX_int
      (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
  have hcond_sum : ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseEvent κ δ q)),
      μ_l ≤ inst.pathMeasure[fun ω' ↦ ∑ t ∈ s_l, X t ω' |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω := by
    filter_upwards [ae_restrict_of_ae hsum_ce, hall_t] with ω hce ht
    rw [hce, Finset.sum_apply]
    calc
      μ_l = ∑ _t ∈ s_l, r := by rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
      _ ≤ ∑ t ∈ s_l, inst.pathMeasure[X t |
            historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω :=
          Finset.sum_le_sum ht
  have hci := inst.iCondIndepFun_hatReward_mul_acceptInd_stride κ warmup δ η q ℓ.1 i
  have hbound := @lem_multi_AZ_lower_inter (SamplePath I_r I_c J K) ι
    (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
    MeasurableSpace.pi standardBorelSpace_samplePath inst.pathMeasure _ (historySigma_le _)
    X hci s_l hX_meas inst.wMax hreg.wMax_nonneg hX_mem (inst.goodPhaseEvent κ δ q)
    (inst.measurableSet_goodPhaseEvent κ δ q) μ_l δ'
    (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) hδ'0 hδ'1 hcond_sum
  simpa only [hsum_eq] using hbound

/-- Eq. (12) stride-partitioned conditional multiplicative Chernoff concentration (`iMWU_v7.tex`,
lines 622–625, 1055–1070) over the full phase `[barTauStart q, phaseEnd q)`. -/
theorem phase_eq12_repaired (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    (hcap : inst.RepairedAssCap) (κ : PMF (I_r ⊕ I_c) → J → K)
    (warmup : K) {δ δ' : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδ'0 : 0 < δ') (hδ'1 : δ' ≤ 1)
    {q : ℕ}
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ))
    (i : I_r) (ℓ : Fin (inst.dMax + 1)) :
    let η := inst.etaRepaired
    let r := max ((1 - η - 2 * Real.sqrt inst.xi) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
      inst.epsB δ q - inst.epsC δ q - (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q) 0
    let I_l := (Finset.Ico (inst.barTauStart q) (inst.phaseEnd q)).filter
      (fun t ↦ (t - inst.barTauStart q) % (inst.dMax + 1) = ℓ.1)
    let μ_l := (I_l.card : ℝ) * r
    inst.pathMeasure.real (inst.goodPhaseEvent κ δ q ∩
      {ω | ∑ t ∈ I_l, hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω <
        μ_l - Real.sqrt (2 * inst.wMax * μ_l * Real.log (1 / δ'))}) ≤ δ' :=
  inst.phase_eq12_repaired_upto hcap κ warmup hδ0 hδ1 hδ'0 hδ'1 le_rfl hq i ℓ

/-- Prefix-truncated **Repaired Lemma `lem:correlated` (`iMWU_v7.tex`, lines 622–625,
1054–1090)**: for any horizon cutoff `U ≤ phaseEnd q`, with probability at least `1 - 8 * δ`,
simultaneously for every `i : I_r` the coupled reward sum over `[barTauStart q, U)` is at least
`((U - barTauStart q : ℕ) : ℝ) * r_q - wMax * √(2 * (dMax + 1) * phaseStart q *
log(|I_r| * (dMax + 1) / δ))`. -/
theorem lem_correlated_repaired_upto (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    (hcap : inst.RepairedAssCap) {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ)
    (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q U : ℕ} (hU : U ≤ inst.phaseEnd q)
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ)) :
    let η := inst.etaRepaired
    let r := (1 - η - 2 * Real.sqrt inst.xi) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
      inst.epsB δ q - inst.epsC δ q - (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q
    let D1 : ℝ := ((inst.dMax + 1 : ℕ) : ℝ)
    1 - 8 * δ ≤ inst.pathMeasure.real {ω : SamplePath I_r I_c J K | ∀ i : I_r,
      ((U - inst.barTauStart q : ℕ) : ℝ) * r -
        inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) *
          Real.log ((Fintype.card I_r : ℝ) * D1 / δ)) ≤
        ∑ t ∈ Finset.Ico (inst.barTauStart q) U,
          hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω} := by
  intro η r D1
  let G := inst.goodPhaseEvent κ δ q
  let r_pos := max r 0
  let δ' := δ / ((Fintype.card I_r : ℝ) * D1)
  have hIr_pos : (0 : ℝ) < Fintype.card I_r := Nat.cast_pos.mpr Fintype.card_pos
  have hD1_pos : (0 : ℝ) < D1 := by dsimp only [D1]; positivity
  have hden_pos : 0 < (Fintype.card I_r : ℝ) * D1 := mul_pos hIr_pos hD1_pos
  have hden_ge1 : (1 : ℝ) ≤ (Fintype.card I_r : ℝ) * D1 := by
    have h1 : (1 : ℝ) ≤ Fintype.card I_r := by exact_mod_cast Fintype.card_pos (α := I_r)
    have h2 : (1 : ℝ) ≤ D1 := by dsimp only [D1]; exact_mod_cast (by omega : 1 ≤ inst.dMax + 1)
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hδ'0 : 0 < δ' := div_pos hδ0 hden_pos
  have hδ'1 : δ' ≤ 1 := (div_le_one hden_pos).mpr (hδ1.trans hden_ge1)
  let I_l : Fin (inst.dMax + 1) → Finset ℕ := fun ℓ ↦
    (Finset.Ico (inst.barTauStart q) U).filter
      (fun t ↦ (t - inst.barTauStart q) % (inst.dMax + 1) = ℓ.1)
  let B : I_r × Fin (inst.dMax + 1) → Set (SamplePath I_r I_c J K) := fun ⟨i, ℓ⟩ ↦
    G ∩ {ω | ∑ t ∈ I_l ℓ, hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω <
      ((I_l ℓ).card : ℝ) * r_pos -
        Real.sqrt (2 * inst.wMax * (((I_l ℓ).card : ℝ) * r_pos) * Real.log (1 / δ'))}
  let Good := {ω : SamplePath I_r I_c J K | ∀ i : I_r,
    ((U - inst.barTauStart q : ℕ) : ℝ) * r -
      inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) *
        Real.log ((Fintype.card I_r : ℝ) * D1 / δ)) ≤
      ∑ t ∈ Finset.Ico (inst.barTauStart q) U,
        hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω}
  have hr_le_wMax : r ≤ inst.wMax := inst.phaseStepRate_le_wMax hδ0 hδ1 q
  have hr_pos_le : r_pos ≤ inst.wMax := max_le hr_le_wMax hreg.wMax_nonneg
  have hpart_sum : ∀ i : I_r, ∀ ω,
      ∑ ℓ : Fin (inst.dMax + 1), ∑ t ∈ I_l ℓ,
        hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω =
      ∑ t ∈ Finset.Ico (inst.barTauStart q) U,
        hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω := fun i ω ↦ by
    have hmap : ∀ t ∈ Finset.Ico (inst.barTauStart q) U,
        (⟨(t - inst.barTauStart q) % (inst.dMax + 1),
          Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (inst.dMax + 1)) ∈
          (Finset.univ : Finset (Fin (inst.dMax + 1))) := fun _ _ ↦ Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmap
      (fun t ↦ hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω)]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr (by ext t; simp [I_l, Fin.ext_iff])
      fun _ _ ↦ rfl
  have hpart_card : ∑ ℓ : Fin (inst.dMax + 1), (I_l ℓ).card = U - inst.barTauStart q := by
    have hmap : ∀ t ∈ Finset.Ico (inst.barTauStart q) U,
        (⟨(t - inst.barTauStart q) % (inst.dMax + 1),
          Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (inst.dMax + 1)) ∈
          (Finset.univ : Finset (Fin (inst.dMax + 1))) := fun _ _ ↦ Finset.mem_univ _
    have hfib := Finset.sum_fiberwise_of_maps_to hmap (fun _ ↦ (1 : ℕ))
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr (by ext t; simp [I_l, Fin.ext_iff]) fun _ _ ↦ rfl
  have hcard_real : ∑ ℓ : Fin (inst.dMax + 1), ((I_l ℓ).card : ℝ) =
      ((U - inst.barTauStart q : ℕ) : ℝ) := by
    rw [← hpart_card]; push_cast; rfl
  have hcard_le_ps : ((U - inst.barTauStart q : ℕ) : ℝ) ≤ (inst.phaseStart q : ℝ) := by
    have hsub : U - inst.barTauStart q ≤ inst.phaseStart q := by
      have hpe := inst.phaseEnd_eq_two_mul_phaseStart q
      have hbar := inst.barTauStart_eq q
      omega
    exact_mod_cast hsub
  have hsqrt_sum : ∑ ℓ : Fin (inst.dMax + 1),
      Real.sqrt (2 * inst.wMax * (((I_l ℓ).card : ℝ) * r_pos) * Real.log (1 / δ')) ≤
      inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) *
        Real.log ((Fintype.card I_r : ℝ) * D1 / δ)) := by
    have hL'_eq : Real.log (1 / δ') = Real.log ((Fintype.card I_r : ℝ) * D1 / δ) := by
      dsimp only [δ']; rw [one_div_div]
    have hL'_nn : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ'0).mpr hδ'1)
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (inst.dMax + 1))))
      (f := fun ℓ ↦ Real.sqrt ((I_l ℓ).card : ℝ))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq_eq : ∑ ℓ : Fin (inst.dMax + 1), (Real.sqrt ((I_l ℓ).card : ℝ)) ^ 2 =
        ((U - inst.barTauStart q : ℕ) : ℝ) := by
      rw [← hcard_real]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    rw [hsq_eq] at hcs
    have hsum_rt : ∑ ℓ : Fin (inst.dMax + 1), Real.sqrt ((I_l ℓ).card : ℝ) ≤
        Real.sqrt (D1 * (inst.phaseStart q : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      exact hcs.trans (mul_le_mul_of_nonneg_left hcard_le_ps hD1_pos.le)
    have hterm_le : ∀ ℓ : Fin (inst.dMax + 1),
        Real.sqrt (2 * inst.wMax * (((I_l ℓ).card : ℝ) * r_pos) * Real.log (1 / δ')) ≤
        inst.wMax * Real.sqrt (2 * Real.log (1 / δ')) * Real.sqrt ((I_l ℓ).card : ℝ) := fun ℓ ↦ by
      have hr0 : 0 ≤ r_pos := le_max_right _ _
      have hw0 : 0 ≤ inst.wMax := hreg.wMax_nonneg
      calc
        Real.sqrt (2 * inst.wMax * (((I_l ℓ).card : ℝ) * r_pos) * Real.log (1 / δ'))
          ≤ Real.sqrt (2 * inst.wMax * (((I_l ℓ).card : ℝ) * inst.wMax) * Real.log (1 / δ')) := by
            gcongr
        _ = Real.sqrt ((inst.wMax ^ 2) * (2 * Real.log (1 / δ')) * ((I_l ℓ).card : ℝ)) := by
            congr 1; ring
        _ = inst.wMax * Real.sqrt (2 * Real.log (1 / δ')) * Real.sqrt ((I_l ℓ).card : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq hreg.wMax_nonneg]
    calc
      ∑ ℓ : Fin (inst.dMax + 1),
          Real.sqrt (2 * inst.wMax * (((I_l ℓ).card : ℝ) * r_pos) * Real.log (1 / δ'))
        ≤ ∑ ℓ : Fin (inst.dMax + 1),
            inst.wMax * Real.sqrt (2 * Real.log (1 / δ')) * Real.sqrt ((I_l ℓ).card : ℝ) :=
          Finset.sum_le_sum fun ℓ _ ↦ hterm_le ℓ
      _ = inst.wMax * Real.sqrt (2 * Real.log (1 / δ')) *
            ∑ ℓ : Fin (inst.dMax + 1), Real.sqrt ((I_l ℓ).card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ inst.wMax * Real.sqrt (2 * Real.log (1 / δ')) *
            Real.sqrt (D1 * (inst.phaseStart q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_rt (by positivity [hreg.wMax_nonneg])
      _ = inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) * Real.log (1 / δ')) := by
          rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
          congr 2; ring
      _ = _ := by rw [hL'_eq]
  have hsub : Goodᶜ ⊆ Gᶜ ∪ ⋃ p : I_r × Fin (inst.dMax + 1), B p := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, not_or, not_exists,
      not_not] at hnot
    obtain ⟨hωG, hωB⟩ := hnot
    apply hω; intro i
    have hnot_i : ∀ ℓ : Fin (inst.dMax + 1),
        ((I_l ℓ).card : ℝ) * r_pos -
          Real.sqrt (2 * inst.wMax * (((I_l ℓ).card : ℝ) * r_pos) * Real.log (1 / δ')) ≤
        ∑ t ∈ I_l ℓ, hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω :=
      fun ℓ ↦ by
        have h1 := hωB (i, ℓ)
        dsimp only [B] at h1
        rw [Set.mem_inter_iff] at h1
        rw [not_and_or] at h1
        exact not_lt.mp (h1.resolve_left (not_not.mpr hωG))
    have hsum1 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hnot_i ℓ
    rw [hpart_sum i ω, Finset.sum_sub_distrib, ← Finset.sum_mul, hcard_real] at hsum1
    have hsum_r : ((U - inst.barTauStart q : ℕ) : ℝ) * r ≤
        ((U - inst.barTauStart q : ℕ) : ℝ) * r_pos :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    linarith [hsum1, hsqrt_sum, hsum_r]
  let hdmK : @DiscreteMeasurableSpace K ⊤ := @DiscreteMeasurableSpace.mk K ⊤ (fun _ ↦ trivial)
  have hGood_meas : @MeasurableSet _ MeasurableSpace.pi Good := by
    dsimp only [Good]
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hm_sum : Measurable (fun ω ↦ ∑ t ∈ Finset.Ico (inst.barTauStart q) U,
        hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω) :=
      Finset.measurable_sum _ fun t _ ↦
        (@measurable_hatReward I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η t i).mul
          (@measurable_acceptInd I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η t)
    exact measurableSet_le measurable_const hm_sum
  have hGood_compl : inst.pathMeasure.real Goodᶜ ≤ 7 * δ := by
    have h1 : inst.pathMeasure.real Goodᶜ ≤
        inst.pathMeasure.real (Gᶜ ∪ ⋃ p : I_r × Fin (inst.dMax + 1), B p) :=
      measureReal_mono hsub
    have h2 := measureReal_union_le (μ := inst.pathMeasure) Gᶜ
      (⋃ p : I_r × Fin (inst.dMax + 1), B p)
    have hG_meas : @MeasurableSet _ MeasurableSpace.pi G :=
      historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodPhaseEvent κ δ q)
    have hG_compl : inst.pathMeasure.real Gᶜ ≤ 6 * δ := by
      have hlem := inst.lem_iMWU_reward hκ hδ0 hδ1 q
      rw [measureReal_compl hG_meas, probReal_univ]; linarith
    have hU_bound : inst.pathMeasure.real (⋃ p : I_r × Fin (inst.dMax + 1), B p) ≤ δ := by
      have h1' : inst.pathMeasure (⋃ p : I_r × Fin (inst.dMax + 1), B p) ≤
          ∑ p : I_r × Fin (inst.dMax + 1), inst.pathMeasure (B p) := by
        calc
          inst.pathMeasure (⋃ p, B p) ≤ ∑' p, inst.pathMeasure (B p) := measure_iUnion_le B
          _ = ∑ p, inst.pathMeasure (B p) := tsum_fintype _
      have htop : ∀ p ∈ (Finset.univ : Finset (I_r × Fin (inst.dMax + 1))),
          inst.pathMeasure (B p) ≠ ⊤ := fun p _ ↦ measure_ne_top _ _
      have hsum_real : inst.pathMeasure.real (⋃ p : I_r × Fin (inst.dMax + 1), B p) ≤
          ∑ p : I_r × Fin (inst.dMax + 1), inst.pathMeasure.real (B p) := by
        calc
          inst.pathMeasure.real (⋃ p, B p)
            ≤ (∑ p, inst.pathMeasure (B p)).toReal :=
              ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr htop) h1'
          _ = ∑ p, inst.pathMeasure.real (B p) := ENNReal.toReal_sum htop
      have hterm : ∀ p : I_r × Fin (inst.dMax + 1), inst.pathMeasure.real (B p) ≤ δ' :=
        fun ⟨i, ℓ⟩ ↦ inst.phase_eq12_repaired_upto hcap κ warmup hδ0 hδ1 hδ'0 hδ'1 hU hq i ℓ
      have hsum_bd : ∑ _p : I_r × Fin (inst.dMax + 1), δ' = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [δ', D1]
        push_cast
        have hne : (Fintype.card I_r : ℝ) * ((inst.dMax : ℝ) + 1) ≠ 0 := by positivity
        exact mul_div_cancel₀ _ hne
      exact hsum_real.trans ((Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq hsum_bd)
    linarith
  have hcompl_eq : 1 - inst.pathMeasure.real Good = inst.pathMeasure.real Goodᶜ := by
    rw [measureReal_compl hGood_meas, probReal_univ]
  linarith

/-- **Repaired Lemma `lem:correlated` (`iMWU_v7.tex`, lines 622–625, 1054–1090)**:
Under `RepairedAssCap`, `etaRepaired`, and `4096 * (gamma / cMin)^2 * log((|I_r| + |I_c|) / δ) ≤
phaseStart q`, with probability at least `1 - 8 * δ` (in fact `1 - 7 * δ`), simultaneously for every
`i : I_r` the total coupled reward over `[barTauStart q, phaseEnd q)` is at least
`((phaseStart q : ℝ) - dMax) * r_q - wMax * √(2 * (dMax + 1) * phaseStart q *
log(|I_r| * (dMax + 1) / δ))`. -/
theorem lem_correlated_repaired (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    (hcap : inst.RepairedAssCap) {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ)
    (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q : ℕ}
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ)) :
    let η := inst.etaRepaired
    let r := (1 - η - 2 * Real.sqrt inst.xi) * inst.lpSVal - inst.lpSVal * inst.epsA δ q -
      inst.epsB δ q - inst.epsC δ q - (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q
    let D1 : ℝ := ((inst.dMax + 1 : ℕ) : ℝ)
    1 - 8 * δ ≤ inst.pathMeasure.real {ω : SamplePath I_r I_c J K | ∀ i : I_r,
      ((inst.phaseStart q : ℝ) - (inst.dMax : ℝ)) * r -
        inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) *
          Real.log ((Fintype.card I_r : ℝ) * D1 / δ)) ≤
        ∑ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q),
          hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω} := by
  have h := inst.lem_correlated_repaired_upto hcap hκ warmup hδ0 hδ1
    (U := inst.phaseEnd q) le_rfl hq
  have hd_le : inst.dMax ≤ inst.phaseStart q :=
    inst.dMax_le_tauBase.trans (inst.tauBase_le_phaseStart q)
  have hsub_eq : ((inst.phaseEnd q - inst.barTauStart q : ℕ) : ℝ) =
      (inst.phaseStart q : ℝ) - (inst.dMax : ℝ) := by
    have hnat : inst.phaseEnd q - inst.barTauStart q = inst.phaseStart q - inst.dMax := by
      rw [inst.phaseEnd_eq_two_mul_phaseStart, inst.barTauStart_eq]; omega
    rw [hnat, Nat.cast_sub hd_le]
  simpa only [hsub_eq] using h

/-- Full-phase summation form of **Repaired Lemma `lem:correlated` (`iMWU_v7.tex`, lines 622–625,
1086–1090)**: summing `hatReward * acceptInd` over the entire phase
`Finset.Ico (inst.phaseStart q) (inst.phaseEnd q)` (of length `phaseEnd q - phaseStart q =
phaseStart q`), with probability at least `1 - 8 * δ`, simultaneously for every `i : I_r` the
coupled reward sum is at least `((phaseEnd q - phaseStart q : ℕ) : ℝ) * r_q - dMax * wMax -
wMax * √(2 * (dMax + 1) * phaseStart q * log(|I_r| * (dMax + 1) / δ))`. -/
theorem lem_correlated_repaired_fullPhase (inst : AllocationInstance I_r I_c J K)
    [inst.IsRegular] (hcap : inst.RepairedAssCap) {κ : PMF (I_r ⊕ I_c) → J → K}
    (hκ : inst.IsOptOracle κ) (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q : ℕ}
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ)) :
    let r := (1 - inst.etaRepaired - 2 * Real.sqrt inst.xi) * inst.lpSVal -
      inst.lpSVal * inst.epsA δ q - inst.epsB δ q - inst.epsC δ q -
      (1 + inst.lpSVal / inst.cMin) * inst.epsD δ q
    1 - 8 * δ ≤ inst.pathMeasure.real {ω : SamplePath I_r I_c J K | ∀ i : I_r,
      ((inst.phaseEnd q - inst.phaseStart q : ℕ) : ℝ) * r - (inst.dMax : ℝ) * inst.wMax -
        inst.wMax * Real.sqrt (2 * ((inst.dMax + 1 : ℕ) : ℝ) * (inst.phaseStart q : ℝ) *
          Real.log ((Fintype.card I_r : ℝ) * ((inst.dMax + 1 : ℕ) : ℝ) / δ)) ≤
        ∑ t ∈ Finset.Ico (inst.phaseStart q) (inst.phaseEnd q),
          hatReward inst κ warmup δ inst.etaRepaired t i ω *
            acceptInd inst κ warmup δ inst.etaRepaired t ω} := by
  intro r
  let η := inst.etaRepaired
  let D1 : ℝ := ((inst.dMax + 1 : ℕ) : ℝ)
  have hcorr := inst.lem_correlated_repaired hcap hκ warmup hδ0 hδ1 hq
  have hr_le_wMax : r ≤ inst.wMax := inst.phaseStepRate_le_wMax hδ0 hδ1 q
  have hlen_eq : ((inst.phaseEnd q - inst.phaseStart q : ℕ) : ℝ) = (inst.phaseStart q : ℝ) := by
    have hnat : inst.phaseEnd q - inst.phaseStart q = inst.phaseStart q := by
      rw [inst.phaseEnd_eq_two_mul_phaseStart]; omega
    rw [hnat]
  have hsub_bar : Finset.Ico (inst.barTauStart q) (inst.phaseEnd q) ⊆
      Finset.Ico (inst.phaseStart q) (inst.phaseEnd q) :=
    Finset.Ico_subset_Ico (inst.phaseStart_le_barTauStart q) le_rfl
  have hae_nn : ∀ᵐ ω ∂inst.pathMeasure,
      ∀ t ∈ Finset.Ico (inst.phaseStart q) (inst.phaseEnd q), ∀ i : I_r,
        0 ≤ hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω :=
    (Filter.eventually_all_finset _).mpr fun t _ ↦ ae_all_iff.mpr fun i ↦
      (ae_hatReward_mul_acceptInd_mem_Icc inst κ warmup δ η t i).mono fun _ h ↦ h.1
  let S₁ : Set (SamplePath I_r I_c J K) := {ω | ∀ i : I_r,
    ((inst.phaseStart q : ℝ) - (inst.dMax : ℝ)) * r -
      inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) *
        Real.log ((Fintype.card I_r : ℝ) * D1 / δ)) ≤
      ∑ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q),
        hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω}
  let S₂ : Set (SamplePath I_r I_c J K) := {ω | ∀ i : I_r,
    ((inst.phaseEnd q - inst.phaseStart q : ℕ) : ℝ) * r - (inst.dMax : ℝ) * inst.wMax -
      inst.wMax * Real.sqrt (2 * D1 * (inst.phaseStart q : ℝ) *
        Real.log ((Fintype.card I_r : ℝ) * D1 / δ)) ≤
      ∑ t ∈ Finset.Ico (inst.phaseStart q) (inst.phaseEnd q),
        hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω}
  have hdiff_null : inst.pathMeasure (S₁ \ S₂) = 0 := by
    let B0 : Set (SamplePath I_r I_c J K) :=
      {ω | ¬ ∀ t ∈ Finset.Ico (inst.phaseStart q) (inst.phaseEnd q),
        ∀ i : I_r, 0 ≤ hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω}
    have h0 : inst.pathMeasure B0 = 0 := ae_iff.mp hae_nn
    refine measure_mono_null (t := B0) (fun ω hω ↦ ?_) h0
    change ¬ ∀ t ∈ Finset.Ico (inst.phaseStart q) (inst.phaseEnd q),
      ∀ i : I_r, 0 ≤ hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω
    intro hnn
    refine hω.2 fun i ↦ ?_
    have hsum_le : ∑ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q),
          hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω ≤
        ∑ t ∈ Finset.Ico (inst.phaseStart q) (inst.phaseEnd q),
          hatReward inst κ warmup δ η t i ω * acceptInd inst κ warmup δ η t ω :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_bar fun t ht _ ↦ hnn t ht i
    have hd_mul : (inst.dMax : ℝ) * r ≤ (inst.dMax : ℝ) * inst.wMax :=
      mul_le_mul_of_nonneg_left hr_le_wMax (Nat.cast_nonneg _)
    have h1 := hω.1 i
    rw [hlen_eq]
    linarith
  have hsub : S₁ ⊆ (S₁ ∩ S₂) ∪ (S₁ \ S₂) := fun ω hω ↦ by
    by_cases hs : ω ∈ S₂
    · exact Or.inl ⟨hω, hs⟩
    · exact Or.inr ⟨hω, hs⟩
  have hm1 := (measureReal_mono hsub).trans
    (measureReal_union_le (μ := inst.pathMeasure) (S₁ ∩ S₂) (S₁ \ S₂))
  have hz : inst.pathMeasure.real (S₁ \ S₂) = 0 := by
    rw [measureReal_def, hdiff_null, ENNReal.toReal_zero]
  have hm2 : inst.pathMeasure.real (S₁ ∩ S₂) ≤ inst.pathMeasure.real S₂ :=
    measureReal_mono Set.inter_subset_right
  linarith

end PhaseCorrelatedConcentration

end AllocationInstance

end Papers.arxiv_2212_02855
