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
public import Papers.arxiv_2212_02855.EmpiricalMWU
public import Papers.arxiv_2212_02855.PhaseCouplingBridges
public import Papers.arxiv_2212_02855.StepExpectations

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.ConditionalChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Phase-`q` Rejection Probability Lower Bound (`lem:bounding_reject`)

This module formalizes the phase-`q` conditional acceptance probability lower bound of Zhang and
Cheung (`arXiv:2212.02855v1`, Section 4.2 and Appendix C.5), under standard Lean axioms and repaired
parameters:

- `AllocationInstance.lem_bounding_reject_repaired_ae` and
  `AllocationInstance.lem_bounding_reject_repaired`: under `RepairedAssCap`, `etaRepaired`, and
  `4096 * (gamma / cMin)^2 * log((|I_r| + |I_c|) / δ) ≤ phaseStart q`,
  `P[acceptInd t | historySigma (phaseStart q)] ≥ 1 - 2 * √ξ` holds a.e. on `goodPhaseCapEvent` and
  simultaneously across `t ∈ [barTauStart q, phaseEnd q)` with probability at least `1 - 3 * δ`.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 4.2 (`lines 589–593`).
  - Appendix C.5 (`lines 990–1050`): rejection probability via conditional MGF Chernoff bound.

## Formalization Notes

See `Papers/arxiv_2212_02855/RejectionCounterexample.lean` and `README.md#formalization-notes`
for a compiling counterexample to the un-repaired `AssCap` / `etaPaper` version of
`lem:bounding_reject` (Erratum 2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

namespace AllocationInstance

section AnalyticBounds

variable {I_r I_c J K : Type*}

private lemma repairedAssCap_bootstrap [Fintype I_c] [Nonempty I_c]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (hcap : inst.RepairedAssCap)
    (ha : 0 < inst.aMax) :
    3 < Real.log ((Fintype.card I_c : ℝ) / inst.xi) ∧
      inst.xi < 1 / 36 ∧
      10 * inst.xi < inst.etaPaper ∧
      inst.etaPaper < 3 / 10 ∧
      inst.etaRepaired < 3 / 4 := by
  have hxi_pos : 0 < inst.xi := inst.xi_pos ha
  have hIc_ge1 : (1 : ℝ) ≤ Fintype.card I_c := by exact_mod_cast Fintype.card_pos (α := I_c)
  set L : ℝ := Real.log ((Fintype.card I_c : ℝ) / inst.xi)
  have hratio_ge4 : 4 ≤ (Fintype.card I_c : ℝ) / inst.xi := by
    rw [le_div_iff₀ hxi_pos]; linarith [hcap.1]
  have hexp1 : Real.exp 1 < (Fintype.card I_c : ℝ) / inst.xi :=
    lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hratio_ge4
  have hL1 : 1 < L := (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp1
  have hxi12 : inst.xi < 1 / 12 := by
    have h12 : 12 * inst.xi < 12 * inst.xi * L :=
      lt_mul_of_one_lt_right (by positivity) hL1
    linarith [hcap.2]
  have hratio_gt12 : 12 < (Fintype.card I_c : ℝ) / inst.xi := by
    rw [lt_div_iff₀ hxi_pos]; linarith
  have hexp2 : Real.exp 2 < (Fintype.card I_c : ℝ) / inst.xi := by
    have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 2 < 2.72 ^ 2 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    linarith [h2, hpow, hratio_gt12, show (2.72 : ℝ) ^ 2 < 12 by norm_num]
  have hL2 : 2 < L := (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp2
  have hxi24 : inst.xi < 1 / 24 := by
    have h24 : 24 * inst.xi < 12 * inst.xi * L := by nlinarith
    linarith [hcap.2]
  have hratio_gt24 : 24 < (Fintype.card I_c : ℝ) / inst.xi := by
    rw [lt_div_iff₀ hxi_pos]; linarith
  have hexp3 : Real.exp 3 < (Fintype.card I_c : ℝ) / inst.xi := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : (Real.exp 1) ^ 3 < 2.72 ^ 3 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    linarith [h3, hpow, hratio_gt24, show (2.72 : ℝ) ^ 3 < 24 by norm_num]
  have hL3 : 3 < L := (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp3
  have hxi36 : inst.xi < 1 / 36 := by
    have h36 : 36 * inst.xi < 12 * inst.xi * L := by nlinarith
    linarith [hcap.2]
  have h10 : 10 * inst.xi < inst.etaPaper := by
    rw [etaPaper_def]
    refine (Real.lt_sqrt (by positivity)).mpr ?_
    have : (10 * inst.xi) ^ 2 < inst.xi * L := by nlinarith
    exact this
  have hu310 : inst.etaPaper < 3 / 10 := by
    rw [etaPaper_def]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have : inst.xi * L ≤ 1 / 12 := by linarith [hcap.2]
    linarith
  have heta : inst.etaRepaired < 3 / 4 := by
    rw [etaRepaired_def]; linarith
  exact ⟨hL3, hxi36, h10, hu310, heta⟩

private lemma barEpsD_le_one_eighth [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q : ℕ}
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ)) :
    inst.barEpsD δ q ≤ 1 / 8 := by
  have hcpos : 0 < inst.cMin := inst.cMin_pos
  have hps : (0 : ℝ) < inst.phaseStart q := Nat.cast_pos.mpr (inst.phaseStart_pos q)
  have hcard : (2 : ℝ) ≤ ((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) := by
    have h1 : 1 ≤ Fintype.card I_r := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card I_c := Fintype.card_pos
    exact_mod_cast (by omega : 2 ≤ Fintype.card I_r + Fintype.card I_c)
  have hL : 0 ≤ Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hsq : inst.barEpsD δ q ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [barEpsD_def, epsD_def, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg hL hps.le)]
    rw [div_le_iff₀ (by positivity)]
    have hprod : 64 * inst.gamma ^ 2 *
        Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) * 64 ≤
        (inst.phaseStart q : ℝ) * inst.cMin ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg inst.cMin)
      have hne : inst.cMin ^ 2 ≠ 0 := (pow_pos hcpos 2).ne'
      have heq : (4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
          Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ)) * inst.cMin ^ 2 =
          64 * inst.gamma ^ 2 *
            Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) * 64 := by
        field_simp [hne]; ring
      linarith
    nlinarith [div_mul_cancel₀ (Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ))
      hps.ne']
  have hpos : 0 ≤ inst.barEpsD δ q := inst.barEpsD_nonneg δ q
  nlinarith

end AnalyticBounds

section RejectionBound

variable {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Fintype I_c]
  [Nonempty I_c] [Fintype J] [MeasurableSpace J] [DiscreteMeasurableSpace J]
  [Fintype K]

private lemma ae_restrict_condExp_activeSum_le (inst : AllocationInstance I_r I_c J K)
    [hreg : inst.IsRegular] (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ : ℝ) {q t : ℕ}
    (ht1 : inst.barTauStart q ≤ t) (ht2 : t < inst.phaseEnd q) (ha : 0 < inst.aMax) (i : I_c) :
    let η := inst.etaRepaired
    let sWin := Finset.Ico (t - inst.dMax) t
    let X : sWin → SamplePath I_r I_c J K → ℝ := fun τ ω ↦
      (hatUsage inst κ warmup δ η τ.1 i ω / inst.aMax) *
        (if t - τ.1 + 1 ≤ hatDuration inst κ warmup δ η τ.1 i ω then (1 : ℝ) else 0)
    let μ := (inst.capacity i / inst.aMax) * (1 + inst.barEpsD δ q) /
      (1 + inst.barEpsD δ q + η)
    ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseCapEvent κ δ q)),
      ∑ τ ∈ sWin.attach, inst.pathMeasure[fun ω' ↦ X τ ω' / 1 |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω ≤ μ := by
  intro η sWin X μ
  have hη : 0 ≤ η := inst.etaRepaired_nonneg
  have hce_tau : ∀ τ : sWin,
      inst.pathMeasure[fun ω' ↦ X τ ω' / 1 |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
        =ᵐ[inst.pathMeasure] fun ω ↦
          ((1 / (1 + inst.barEpsD δ q + η)) / inst.aMax) *
            ((∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
              inst.activeUsageProb i j (κ (inst.virtualWeight κ δ q ω s.1) j) (t - τ.1 + 1)) /
                (inst.phaseHalf q : ℝ)) := fun τ ↦ by
    have hτ := Finset.mem_Ico.mp τ.2
    have hbar := inst.barTauStart_eq q
    have hτ1 : inst.phaseStart q ≤ τ.1 := by omega
    have hτ2 : τ.1 < inst.phaseEnd q := hτ.2.trans ht2
    have hlag : 1 ≤ t - τ.1 + 1 := by omega
    have hce := inst.condExp_hatActiveUsage_ae_eq κ warmup δ η hη hτ1 hτ2 hlag i
    have hfn : (fun ω' ↦ X τ ω' / 1) = (inst.aMax)⁻¹ • (fun ω' ↦
        hatUsage inst κ warmup δ η τ.1 i ω' *
          (if t - τ.1 + 1 ≤ hatDuration inst κ warmup δ η τ.1 i ω' then (1 : ℝ) else 0)) := by
      ext ω'; dsimp only [X, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfn]
    filter_upwards [condExp_smul
      (m := historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      (μ := inst.pathMeasure) (inst.aMax)⁻¹
      (fun ω' ↦ hatUsage inst κ warmup δ η τ.1 i ω' *
        (if t - τ.1 + 1 ≤ hatDuration inst κ warmup δ η τ.1 i ω' then (1 : ℝ) else 0)), hce]
      with ω hsm hω
    simp only [Pi.smul_apply, smul_eq_mul] at hsm
    rw [hsm, hω]; ring
  have hall : ∀ᵐ ω ∂inst.pathMeasure, ∀ τ : sWin,
      inst.pathMeasure[fun ω' ↦ X τ ω' / 1 |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω =
        ((1 / (1 + inst.barEpsD δ q + η)) / inst.aMax) *
          ((∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
            inst.activeUsageProb i j (κ (inst.virtualWeight κ δ q ω s.1) j) (t - τ.1 + 1)) /
              (inst.phaseHalf q : ℝ)) :=
    ae_all_iff.mpr hce_tau
  have hG : MeasurableSet (inst.goodPhaseCapEvent κ δ q) :=
    historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodPhaseCapEvent κ δ q)
  filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hG] with ω hω hωG
  rw [Finset.sum_congr rfl fun τ _ ↦ hω τ]
  rw [← Finset.mul_sum, ← Finset.sum_div]
  have hlag_sum : ∀ θ : PMF (I_r ⊕ I_c), ∀ j : J,
      ∑ τ ∈ sWin.attach, inst.activeUsageProb i j (κ θ j) (t - τ.1 + 1) ≤
        inst.expectedVolume i j (κ θ j) := fun θ j ↦ by
    have h_inj : ∀ τ₁ ∈ sWin.attach, ∀ τ₂ ∈ sWin.attach,
        t - τ₁.1 + 1 = t - τ₂.1 + 1 → τ₁ = τ₂ := fun τ₁ _ τ₂ _ heq ↦ by
      have h1 := Finset.mem_Ico.mp τ₁.2; have h2 := Finset.mem_Ico.mp τ₂.2
      exact Subtype.ext (by omega)
    have h_mem : ∀ τ ∈ sWin.attach, t - τ.1 + 1 ∈ Finset.Icc 1 (inst.dMax + 1) := fun τ _ ↦ by
      have h1 := Finset.mem_Ico.mp τ.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let φ : sWin → ℕ := fun τ ↦ t - τ.1 + 1
    have h_img : ∑ τ ∈ sWin.attach, inst.activeUsageProb i j (κ θ j) (φ τ) =
        ∑ lag ∈ sWin.attach.image φ, inst.activeUsageProb i j (κ θ j) lag :=
      (Finset.sum_image h_inj).symm
    have h_sub : sWin.attach.image φ ⊆ Finset.Icc 1 (inst.dMax + 1) :=
      Finset.image_subset_iff.mpr h_mem
    calc
      ∑ τ ∈ sWin.attach, inst.activeUsageProb i j (κ θ j) (t - τ.1 + 1)
        = ∑ lag ∈ sWin.attach.image φ, inst.activeUsageProb i j (κ θ j) lag := h_img
      _ ≤ ∑ lag ∈ Finset.Icc 1 (inst.dMax + 1), inst.activeUsageProb i j (κ θ j) lag :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub
            fun lag _ _ ↦ inst.activeUsageProb_nonneg i j (κ θ j) lag
      _ ≤ inst.expectedVolume i j (κ θ j) :=
          inst.sum_activeUsageProb_range_le_expectedVolume i j (κ θ j) (inst.dMax + 1)
  have havg_le : (∑ τ ∈ sWin.attach, ∑ s : Fin (inst.phaseHalf q), ∑ j : J,
      (inst.arrivalProb j).toReal *
        inst.activeUsageProb i j (κ (inst.virtualWeight κ δ q ω s.1) j) (t - τ.1 + 1)) /
      (inst.phaseHalf q : ℝ) ≤ inst.capacity i + inst.epsD δ q := by
    rw [Finset.sum_comm]
    have hsum1 : ∑ s : Fin (inst.phaseHalf q), ∑ τ ∈ sWin.attach, ∑ j : J,
        (inst.arrivalProb j).toReal *
          inst.activeUsageProb i j (κ (inst.virtualWeight κ δ q ω s.1) j) (t - τ.1 + 1) ≤
        ∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
          inst.expectedVolume i j (κ (inst.virtualWeight κ δ q ω s.1) j) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hlag_sum (inst.virtualWeight κ δ q ω s.1) j)
        ENNReal.toReal_nonneg
    have hNpos : (0 : ℝ) < inst.phaseHalf q := Nat.cast_pos.mpr (inst.one_le_phaseHalf q)
    exact (div_le_div_of_nonneg_right hsum1 hNpos.le).trans (hωG i)
  have hcap_bound : inst.capacity i + inst.epsD δ q ≤
      inst.capacity i * (1 + inst.barEpsD δ q) := by
    have hci : inst.epsD δ q / inst.capacity i ≤ inst.barEpsD δ q :=
      div_le_div_of_nonneg_left (inst.epsD_nonneg δ q) inst.cMin_pos (inst.cMin_le_capacity i)
    have hcp := hreg.capacity_pos i
    rw [mul_add, mul_one]
    linarith [(div_le_iff₀' hcp).mp hci]
  have hcoeff_nn : 0 ≤ (1 / (1 + inst.barEpsD δ q + η)) / inst.aMax := by
    positivity [inst.barEpsD_nonneg δ q, hη]
  calc
    ((1 / (1 + inst.barEpsD δ q + η)) / inst.aMax) *
        ((∑ τ ∈ sWin.attach, ∑ s : Fin (inst.phaseHalf q), ∑ j : J,
          (inst.arrivalProb j).toReal *
            inst.activeUsageProb i j (κ (inst.virtualWeight κ δ q ω s.1) j) (t - τ.1 + 1)) /
          (inst.phaseHalf q : ℝ))
      ≤ ((1 / (1 + inst.barEpsD δ q + η)) / inst.aMax) *
          (inst.capacity i * (1 + inst.barEpsD δ q)) :=
        mul_le_mul_of_nonneg_left (havg_le.trans hcap_bound) hcoeff_nn
    _ = μ := by dsimp only [μ]; ring

private lemma perResource_reject_condExp_le (inst : AllocationInstance I_r I_c J K)
    [hreg : inst.IsRegular] (hcap : inst.RepairedAssCap) (κ : PMF (I_r ⊕ I_c) → J → K)
    (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q t : ℕ} (ht1 : inst.barTauStart q ≤ t)
    (ht2 : t < inst.phaseEnd q)
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ))
    (ha : 0 < inst.aMax) (i : I_c) :
    let η := inst.etaRepaired
    let E_i : Set (SamplePath I_r I_c J K) :=
      {ω | inst.capacity i - inst.aMax < ∑ τ ∈ Finset.Ico (t - inst.dMax) t,
        if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
          hatUsage inst κ warmup δ η τ i ω else 0}
    ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseCapEvent κ δ q)),
      inst.pathMeasure[E_i.indicator (fun _ ↦ (1 : ℝ)) |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω ≤
        inst.xi / (Fintype.card I_c : ℝ) := by
  intro η E_i
  let hdmK : @DiscreteMeasurableSpace K ⊤ := @DiscreteMeasurableSpace.mk K ⊤ (fun _ ↦ trivial)
  obtain ⟨hL3, hxi36, h10, hu310, heta⟩ := inst.repairedAssCap_bootstrap hcap ha
  have hbar := inst.barEpsD_le_one_eighth hδ0 hδ1 hq
  have hbar_nn : 0 ≤ inst.barEpsD δ q := inst.barEpsD_nonneg δ q
  have hη_nn : 0 ≤ η := inst.etaRepaired_nonneg
  have hxi_pos : 0 < inst.xi := inst.xi_pos ha
  have hIc_pos : (0 : ℝ) < Fintype.card I_c := Nat.cast_pos.mpr Fintype.card_pos
  have hξi_le : inst.aMax / inst.capacity i ≤ inst.xi := inst.aMax_div_capacity_le_xi i
  have hξi_pos : 0 < inst.aMax / inst.capacity i := div_pos ha (hreg.capacity_pos i)
  have hξi_lt1 : inst.aMax / inst.capacity i < 1 := hξi_le.trans_lt (hxi36.trans (by norm_num))
  let sWin := Finset.Ico (t - inst.dMax) t
  let X : sWin → SamplePath I_r I_c J K → ℝ := fun τ ω ↦
    (hatUsage inst κ warmup δ η τ.1 i ω / inst.aMax) *
      (if t - τ.1 + 1 ≤ hatDuration inst κ warmup δ η τ.1 i ω then (1 : ℝ) else 0)
  have hX_meas : ∀ τ ∈ sWin.attach, Measurable (X τ) := fun τ _ ↦
    ((@measurable_hatUsage I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η τ.1 i).div_const
      _).mul
      (Measurable.ite
        ((@measurable_hatDuration I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η τ.1 i)
          (MeasurableSet.of_discrete (s := Set.Ici (t - τ.1 + 1))))
        measurable_const measurable_const)
  have hX_mem : ∀ τ ∈ sWin.attach, ∀ᵐ ω ∂inst.pathMeasure, X τ ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun τ _ ↦ (inst.ae_policyUsage_mem_Icc (hatAction inst κ warmup δ η) τ.1 i).mono fun ω hω ↦ by
      dsimp only [X]; split_ifs
      · rw [mul_one]; exact ⟨div_nonneg hω.1 ha.le, (div_le_one ha).mpr hω.2⟩
      · rw [mul_zero]; exact ⟨le_rfl, zero_le_one⟩
  have h_indep := inst.iCondIndepFun_hatActiveUsage_window κ warmup δ η ht1 ht2 i
  let μ : ℝ := (inst.capacity i / inst.aMax) * (1 + inst.barEpsD δ q) /
    (1 + inst.barEpsD δ q + η)
  have hμ_pos : 0 < μ := by
    have hcp := hreg.capacity_pos i
    positivity
  let ε : ℝ := (1 - inst.aMax / inst.capacity i) * (1 + inst.barEpsD δ q + η) /
    (1 + inst.barEpsD δ q) - 1
  have hε_gt : (37 / 16 : ℝ) * inst.etaPaper / (1 + inst.barEpsD δ q) < ε := by
    have hnum_gt : (37 / 16 : ℝ) * inst.etaPaper <
        (1 - inst.aMax / inst.capacity i) * η - (inst.aMax / inst.capacity i) *
          (1 + inst.barEpsD δ q) := by
      have h1 : (35 / 36 : ℝ) < 1 - inst.aMax / inst.capacity i := by linarith
      have h2 : (35 / 36 : ℝ) * ((5 / 2 : ℝ) * inst.etaPaper) ≤
          (1 - inst.aMax / inst.capacity i) * η := by
        rw [← etaRepaired_def]
        exact mul_le_mul_of_nonneg_right h1.le hη_nn
      have h3 : (inst.aMax / inst.capacity i) * (1 + inst.barEpsD δ q) <
          (inst.etaPaper / 10) * (9 / 8 : ℝ) := by
        have hxi_lt_u : inst.aMax / inst.capacity i < inst.etaPaper / 10 := by linarith
        exact mul_lt_mul_of_nonneg_of_pos hxi_lt_u (by linarith) hξi_pos.le (by norm_num)
      linarith
    have heq : ε = ((1 - inst.aMax / inst.capacity i) * η -
        (inst.aMax / inst.capacity i) * (1 + inst.barEpsD δ q)) / (1 + inst.barEpsD δ q) := by
      dsimp only [ε]; field_simp [(by linarith : 0 < 1 + inst.barEpsD δ q).ne']; ring
    rw [heq]
    exact div_lt_div_of_pos_right hnum_gt (by linarith)
  have hu_pos : 0 < inst.etaPaper := lt_of_le_of_lt (by positivity) h10
  have hε_pos : 0 < ε := lt_trans (by positivity) hε_gt
  have h1ε_eq : (1 + ε) * μ = inst.capacity i / inst.aMax - 1 := by
    have heq1 : 1 + ε = (1 - inst.aMax / inst.capacity i) * (1 + inst.barEpsD δ q + η) /
        (1 + inst.barEpsD δ q) := by dsimp only [ε]; ring
    rw [heq1]; dsimp only [μ]
    have hc_ne : inst.capacity i ≠ 0 := (hreg.capacity_pos i).ne'
    have ha_ne : inst.aMax ≠ 0 := ha.ne'
    have hden1 : 1 + inst.barEpsD δ q ≠ 0 := by linarith
    have hden2 : 1 + inst.barEpsD δ q + η ≠ 0 := by linarith
    field_simp [hc_ne, ha_ne, hden1, hden2]
  let s_exp : ℝ := Real.log (1 + ε)
  have hs_pos : 0 < s_exp := Real.log_pos (by linarith)
  have hsum_X : ∀ ω, ∑ τ ∈ sWin.attach, X τ ω =
      (∑ τ ∈ sWin, if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
        hatUsage inst κ warmup δ η τ i ω else 0) / inst.aMax := fun ω ↦ by
    rw [Finset.sum_attach sWin (fun τ ↦ (hatUsage inst κ warmup δ η τ i ω / inst.aMax) *
      (if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then (1 : ℝ) else 0))]
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs <;> simp [div_eq_mul_inv]
  have hE_meas : MeasurableSet E_i := by
    have hm_sum : Measurable (fun ω ↦ ∑ τ ∈ sWin,
        if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
          hatUsage inst κ warmup δ η τ i ω else 0) :=
      Finset.measurable_sum sWin fun τ _ ↦ Measurable.ite
        ((@measurable_hatDuration I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η τ i)
          (MeasurableSet.of_discrete (s := Set.Ici (t - τ + 1))))
        (@measurable_hatUsage I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η τ i)
        measurable_const
    exact measurableSet_lt measurable_const hm_sum
  have hdom : ∀ ω, E_i.indicator (fun _ ↦ (1 : ℝ)) ω ≤
      Real.exp (-(s_exp * (1 + ε) * μ)) *
        Real.exp (s_exp * ∑ τ ∈ sWin.attach, X τ ω / 1) := fun ω ↦ by
    by_cases hmem : ω ∈ E_i
    · rw [Set.indicator_of_mem hmem]
      have hgt : (1 + ε) * μ < ∑ τ ∈ sWin.attach, X τ ω / 1 := by
        have hdiv := div_lt_div_of_pos_right (hmem : inst.capacity i - inst.aMax < _) ha
        rw [sub_div, div_self ha.ne'] at hdiv
        simpa only [div_one, hsum_X, h1ε_eq] using hdiv
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : 0 < s_exp * ((∑ τ ∈ sWin.attach, X τ ω / 1) - (1 + ε) * μ) :=
        mul_pos hs_pos (sub_pos.mpr hgt)
      linarith
    · rw [Set.indicator_of_notMem hmem]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hint_ind : Integrable (E_i.indicator (fun _ ↦ (1 : ℝ))) inst.pathMeasure :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  have hint_mgf : Integrable (fun ω ↦ Real.exp (s_exp * ∑ τ ∈ sWin.attach, X τ ω / 1))
      inst.pathMeasure := by
    have hmeas : Measurable (fun ω ↦ Real.exp (s_exp * ∑ τ ∈ sWin.attach, X τ ω / 1)) :=
      Real.measurable_exp.comp ((Finset.measurable_sum sWin.attach fun τ hτ ↦
        (hX_meas τ hτ).div_const 1).const_mul s_exp)
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (s_exp * sWin.attach.card)) ?_
    filter_upwards [(Filter.eventually_all_finset sWin.attach).2 hX_mem] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hs_le : ∑ τ ∈ sWin.attach, X τ ω / 1 ≤ (sWin.attach.card : ℝ) := by
      simpa using Finset.sum_le_card_nsmul sWin.attach (fun τ ↦ X τ ω / 1) 1 fun τ hτ ↦ by
        rw [div_one]; exact (hω τ hτ).2
    exact mul_le_mul_of_nonneg_left hs_le hs_pos.le
  have hmono := condExp_mono (m := historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K)
    (inst.phaseStart q)) hint_ind (hint_mgf.const_mul _) (ae_of_all _ hdom)
  let : StandardBorelSpace (SamplePath I_r I_c J K) := standardBorelSpace_samplePath
  have hmgf := h_indep.condExp_exp_mul_sum_div_le sWin.attach hX_meas one_pos hX_mem s_exp
  have hce_sum := ae_restrict_condExp_activeSum_le inst κ warmup δ ht1 ht2 ha i
  have hrate : (1369 / 1350 : ℝ) * Real.log ((Fintype.card I_c : ℝ) / inst.xi) ≤
      μ * bennettRate ε := by
    let u₀ : ℝ := (37 / 16 : ℝ) * inst.etaPaper / (1 + inst.barEpsD δ q)
    have hu₀_pos : 0 < u₀ := by positivity [h10]
    have hu₀_lt : u₀ < 3 / 4 := by
      dsimp only [u₀]
      have hnum : (37 / 16 : ℝ) * inst.etaPaper < 3 / 4 := by linarith
      exact (div_le_self (by positivity) (by linarith : 1 ≤ 1 + inst.barEpsD δ q)).trans_lt hnum
    have hbern_mono : u₀ ^ 2 / (2 * (1 + u₀ / 3)) ≤ ε ^ 2 / (2 * (1 + ε / 3)) := by
      have h1 : 0 ≤ u₀ * ε := mul_nonneg hu₀_pos.le hε_pos.le
      have h2 : (ε - u₀) * (ε + u₀ + u₀ * ε / 3) ≥ 0 := by nlinarith [hε_gt]
      have hden1 : 0 < 2 * (1 + u₀ / 3) := by positivity
      have hden2 : 0 < 2 * (1 + ε / 3) := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      linarith
    have hben := (hbern_mono.trans (bernstein_rate_le_bennettRate hε_pos.le))
    have hμ_ge : (1 / inst.xi) * (1 + inst.barEpsD δ q) / (1 + inst.barEpsD δ q + η) ≤ μ := by
      dsimp only [μ]
      have hc_le : 1 / inst.xi ≤ inst.capacity i / inst.aMax := by
        rw [one_div_le hxi_pos (div_pos (hreg.capacity_pos i) ha), one_div_div]
        exact hξi_le
      gcongr
    have hcomb := mul_le_mul hμ_ge hben (by positivity) (by positivity)
    have hden_ub : (1 + inst.barEpsD δ q) * (1 + inst.barEpsD δ q + η) * (1 + u₀ / 3) ≤
        (9 / 8 : ℝ) * (15 / 8) * (5 / 4) := by
      have h1 : 1 + inst.barEpsD δ q ≤ 9 / 8 := by linarith
      have h2 : 1 + inst.barEpsD δ q + η ≤ 15 / 8 := by linarith
      have h3 : 1 + u₀ / 3 ≤ 5 / 4 := by linarith
      exact mul_le_mul (mul_le_mul h1 h2 (by linarith) (by norm_num)) h3
        (by linarith) (by norm_num)
    have hsq_u : inst.etaPaper ^ 2 = inst.xi * Real.log ((Fintype.card I_c : ℝ) / inst.xi) := by
      rw [etaPaper_def, Real.sq_sqrt (mul_nonneg hxi_pos.le (by linarith))]
    have h_alg : ((1 / inst.xi) * (1 + inst.barEpsD δ q) / (1 + inst.barEpsD δ q + η)) *
        (u₀ ^ 2 / (2 * (1 + u₀ / 3))) =
        ((37 / 16 : ℝ) ^ 2 * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) /
          (2 * ((1 + inst.barEpsD δ q) * (1 + inst.barEpsD δ q + η) * (1 + u₀ / 3))) := by
      dsimp only [u₀]
      have hd1 : 1 + inst.barEpsD δ q ≠ 0 := by linarith
      have hd2 : 1 + inst.barEpsD δ q + η ≠ 0 := by linarith
      have hd3 : 1 + (37 / 16 : ℝ) * inst.etaPaper / (1 + inst.barEpsD δ q) / 3 ≠ 0 := by
        linarith
      field_simp [hxi_pos.ne', hd1, hd2, hd3]
      rw [hsq_u]
    have hratio_le : (1369 / 1350 : ℝ) * Real.log ((Fintype.card I_c : ℝ) / inst.xi) ≤
        ((37 / 16 : ℝ) ^ 2 * Real.log ((Fintype.card I_c : ℝ) / inst.xi)) /
          (2 * ((1 + inst.barEpsD δ q) * (1 + inst.barEpsD δ q + η) * (1 + u₀ / 3))) := by
      have hden_pos : 0 < 2 * ((1 + inst.barEpsD δ q) * (1 + inst.barEpsD δ q + η) *
          (1 + u₀ / 3)) := by positivity
      rw [le_div_iff₀ hden_pos]
      have : (1369 / 1350 : ℝ) * (2 * ((9 / 8 : ℝ) * (15 / 8) * (5 / 4))) = (37 / 16 : ℝ) ^ 2 := by
        norm_num
      nlinarith [mul_le_mul_of_nonneg_left hden_ub (by norm_num : (0 : ℝ) ≤ 2 * (1369 / 1350))]
    linarith [hcomb, h_alg, hratio_le]
  have hL_ge : Real.log ((Fintype.card I_c : ℝ) / inst.xi) ≤ μ * bennettRate ε := by
    have : Real.log ((Fintype.card I_c : ℝ) / inst.xi) ≤
        (1369 / 1350 : ℝ) * Real.log ((Fintype.card I_c : ℝ) / inst.xi) := by nlinarith
    exact this.trans hrate
  have hsmul := condExp_smul
    (m := historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
    (μ := inst.pathMeasure) (Real.exp (-(s_exp * (1 + ε) * μ)))
    (fun ω ↦ Real.exp (s_exp * ∑ τ ∈ sWin.attach, X τ ω / 1))
  filter_upwards [ae_restrict_of_ae hmono, ae_restrict_of_ae hsmul,
    ae_restrict_of_ae hmgf, hce_sum] with ω h1 h2 h3 hsum
  have hsum' : ∑ τ ∈ sWin.attach, inst.pathMeasure[fun ω' ↦ X τ ω' / 1 |
      historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω ≤ μ :=
    hsum
  have hexp_sub : Real.exp s_exp - 1 = ε := by
    dsimp only [s_exp]; rw [Real.exp_log (by linarith)]; ring
  have hbound1 : inst.pathMeasure[E_i.indicator (fun _ ↦ (1 : ℝ)) |
      historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω ≤
      Real.exp (-(s_exp * (1 + ε) * μ) + ε * μ) := by
    calc
      inst.pathMeasure[E_i.indicator (fun _ ↦ (1 : ℝ)) |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω
        ≤ inst.pathMeasure[fun ω' ↦ Real.exp (-(s_exp * (1 + ε) * μ)) *
            Real.exp (s_exp * ∑ τ ∈ sWin.attach, X τ ω' / 1) |
            historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω := h1
      _ = Real.exp (-(s_exp * (1 + ε) * μ)) *
            inst.pathMeasure[fun ω' ↦ Real.exp (s_exp * ∑ τ ∈ sWin.attach, X τ ω' / 1) |
              historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω := h2
      _ ≤ Real.exp (-(s_exp * (1 + ε) * μ)) *
            Real.exp ((Real.exp s_exp - 1) * ∑ τ ∈ sWin.attach,
              inst.pathMeasure[fun ω' ↦ X τ ω' / 1 |
                historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = Real.exp (-(s_exp * (1 + ε) * μ) +
            ε * ∑ τ ∈ sWin.attach, inst.pathMeasure[fun ω' ↦ X τ ω' / 1 |
              historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω) := by
          rw [← Real.exp_add, hexp_sub]
      _ ≤ Real.exp (-(s_exp * (1 + ε) * μ) + ε * μ) :=
          Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum' hε_pos.le))
  have hexp_eq : -(s_exp * (1 + ε) * μ) + ε * μ = -(μ * bennettRate ε) := by
    dsimp only [s_exp]; rw [bennettRate_def]; ring
  rw [hexp_eq] at hbound1
  have hfinal : Real.exp (-(μ * bennettRate ε)) ≤ inst.xi / (Fintype.card I_c : ℝ) := by
    have heq : inst.xi / (Fintype.card I_c : ℝ) =
        Real.exp (-Real.log ((Fintype.card I_c : ℝ) / inst.xi)) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hIc_pos hxi_pos), inv_div]
    rw [heq]
    exact Real.exp_le_exp.mpr (neg_le_neg hL_ge)
  exact hbound1.trans hfinal

/-- Per-step `a.e.` form of **Repaired Lemma `lem:bounding_reject` (`iMWU_v7.tex`, lines 589–593,
990–1050)**: under `RepairedAssCap`, `etaRepaired`, and `4096 * (gamma / cMin)^2 *
log((|I_r| + |I_c|) / δ) ≤ phaseStart q`, for every step `t ∈ [barTauStart q, phaseEnd q)`, the
conditional acceptance probability given `historySigma (phaseStart q)` is at least `1 - 2 * √ξ`
almost everywhere on `goodPhaseCapEvent`. -/
theorem lem_bounding_reject_repaired_ae (inst : AllocationInstance I_r I_c J K)
    [hreg : inst.IsRegular] (hcap : inst.RepairedAssCap) (κ : PMF (I_r ⊕ I_c) → J → K)
    (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q t : ℕ} (ht1 : inst.barTauStart q ≤ t)
    (ht2 : t < inst.phaseEnd q)
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ)) :
    ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseCapEvent κ δ q)),
      1 - 2 * Real.sqrt inst.xi ≤
        inst.pathMeasure[acceptInd inst κ warmup δ inst.etaRepaired t |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω := by
  let η := inst.etaRepaired
  let hdmK : @DiscreteMeasurableSpace K ⊤ := @DiscreteMeasurableSpace.mk K ⊤ (fun _ ↦ trivial)
  have hL_meas : Measurable (acceptInd inst κ warmup δ η t) :=
    @measurable_acceptInd I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η t
  have hL_int : Integrable (acceptInd inst κ warmup δ η t) inst.pathMeasure :=
    Integrable.of_bound hL_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rcases acceptInd_eq_zero_or_one inst κ warmup δ η t ω with h | h <;> simp [h])
  rcases hreg.aMax_nonneg.eq_or_lt with ha0 | ha_pos
  · have hξ0 : inst.xi = 0 := by rw [xi_def, ← ha0, zero_div]
    have ha_ae : ∀ᵐ ω ∂inst.pathMeasure, acceptInd inst κ warmup δ η t ω = 1 := by
      have husg : ∀ᵐ ω ∂inst.pathMeasure, ∀ τ ∈ Finset.Ico (t - inst.dMax) t, ∀ i : I_c,
          hatUsage inst κ warmup δ η τ i ω = 0 :=
        (ae_ball_iff (Finset.Ico (t - inst.dMax) t).countable_toSet).mpr fun τ _ ↦
          ae_all_iff.mpr fun i ↦
            (inst.ae_policyUsage_mem_Icc (hatAction inst κ warmup δ η) τ i).mono fun ω hω ↦
              le_antisymm (ha0 ▸ hω.2) hω.1
      filter_upwards [husg] with ω hω
      refine (acceptInd_eq_one_iff inst κ warmup δ η t ω).mpr fun i ↦ ?_
      have hsum0 : ∑ τ ∈ Finset.Ico (t - inst.dMax) t,
          (if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
            hatUsage inst κ warmup δ η τ i ω else 0) = 0 :=
        Finset.sum_eq_zero fun τ hτ ↦ by split_ifs <;> simp [hω τ hτ i]
      rw [hsum0, ← ha0, sub_zero]
      exact (hreg.capacity_pos i).le
    have hce1 : inst.pathMeasure[acceptInd inst κ warmup δ η t |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
        =ᵐ[inst.pathMeasure] fun _ ↦ (1 : ℝ) :=
      (condExp_congr_ae ha_ae).trans (by rw [condExp_const (historySigma_le _)])
    filter_upwards [ae_restrict_of_ae hce1] with ω hω
    rw [hω, hξ0, Real.sqrt_zero, mul_zero, sub_zero]
  · obtain ⟨_, hxi36, _, _, _⟩ := inst.repairedAssCap_bootstrap hcap ha_pos
    let sWin := Finset.Ico (t - inst.dMax) t
    let E_i : I_c → Set (SamplePath I_r I_c J K) := fun i ↦
      {ω | inst.capacity i - inst.aMax < ∑ τ ∈ sWin,
        if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
          hatUsage inst κ warmup δ η τ i ω else 0}
    have hE_meas : ∀ i : I_c, MeasurableSet (E_i i) := fun i ↦ by
      have hm_sum : Measurable (fun ω ↦ ∑ τ ∈ sWin,
          if t - τ + 1 ≤ hatDuration inst κ warmup δ η τ i ω then
            hatUsage inst κ warmup δ η τ i ω else 0) :=
        Finset.measurable_sum sWin fun τ _ ↦ Measurable.ite
          ((@measurable_hatDuration I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η τ i)
            (MeasurableSet.of_discrete (s := Set.Ici (t - τ + 1))))
          (@measurable_hatUsage I_r I_c J K _ _ _ _ _ _ inst _ _ ⊤ hdmK κ warmup δ η τ i)
          measurable_const
      exact measurableSet_lt measurable_const hm_sum
    have hpt : ∀ ω, 1 - acceptInd inst κ warmup δ η t ω ≤
        ∑ i : I_c, (E_i i).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      rcases acceptInd_eq_zero_or_one inst κ warmup δ η t ω with h0 | h1
      · rw [h0, sub_zero]
        have hnot := (acceptInd_eq_zero_iff inst κ warmup δ η t ω).mp h0
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        calc
          (1 : ℝ) = (E_i i₀).indicator (fun _ ↦ (1 : ℝ)) ω :=
            (Set.indicator_of_mem (hi₀ : ω ∈ E_i i₀) (fun _ ↦ (1 : ℝ))).symm
          _ ≤ ∑ i : I_c, (E_i i).indicator (fun _ ↦ (1 : ℝ)) ω :=
            Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
              (Finset.mem_univ i₀)
      · rw [h1, sub_self]
        exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hint_1L : Integrable (fun ω ↦ 1 - acceptInd inst κ warmup δ η t ω) inst.pathMeasure :=
      (integrable_const (1 : ℝ)).sub hL_int
    have hint_ind : ∀ i : I_c, Integrable ((E_i i).indicator (fun _ ↦ (1 : ℝ))) inst.pathMeasure :=
      fun i ↦ (integrable_const (1 : ℝ)).indicator (hE_meas i)
    have hmono := condExp_mono
      (m := historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      hint_1L (integrable_finsetSum Finset.univ fun i _ ↦ hint_ind i) (ae_of_all _ hpt)
    have hsum_ce := condExp_finsetSum (s := Finset.univ)
      (m := historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      (fun i _ ↦ hint_ind i)
    have hsub_ce := condExp_sub (integrable_const (1 : ℝ)) hL_int
      (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
    rw [condExp_const (historySigma_le _)] at hsub_ce
    have hall_i : ∀ᵐ ω ∂(inst.pathMeasure.restrict (inst.goodPhaseCapEvent κ δ q)),
        ∀ i : I_c, inst.pathMeasure[(E_i i).indicator (fun _ ↦ (1 : ℝ)) |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω ≤
          inst.xi / (Fintype.card I_c : ℝ) :=
      ae_all_iff.mpr fun i ↦
        inst.perResource_reject_condExp_le hcap κ warmup hδ0 hδ1 ht1 ht2 hq ha_pos i
    filter_upwards [ae_restrict_of_ae hmono, ae_restrict_of_ae hsum_ce,
      ae_restrict_of_ae hsub_ce, hall_i] with ω hm hs hsub hi
    have h1 : 1 - inst.pathMeasure[acceptInd inst κ warmup δ η t |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω ≤
        ∑ i : I_c, inst.pathMeasure[(E_i i).indicator (fun _ ↦ (1 : ℝ)) |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω := by
      have h_eq1 : (fun ω' ↦ 1 - acceptInd inst κ warmup δ η t ω') =
          (fun _ ↦ (1 : ℝ)) - acceptInd inst κ warmup δ η t := rfl
      have h_eq2 : (fun a ↦ ∑ i : I_c, (E_i i).indicator (fun _ ↦ (1 : ℝ)) a) =
          ∑ i : I_c, (E_i i).indicator (fun _ ↦ (1 : ℝ)) := by
        ext a; simp [Finset.sum_apply]
      rw [h_eq1, h_eq2, hsub, hs] at hm
      simpa only [Pi.sub_apply, Finset.sum_apply] using hm
    have h2 : ∑ i : I_c, inst.pathMeasure[(E_i i).indicator (fun _ ↦ (1 : ℝ)) |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω ≤
        inst.xi := by
      calc
        ∑ i : I_c, inst.pathMeasure[(E_i i).indicator (fun _ ↦ (1 : ℝ)) |
            historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω
          ≤ ∑ _i : I_c, (inst.xi / (Fintype.card I_c : ℝ)) := Finset.sum_le_sum fun i _ ↦ hi i
        _ = inst.xi := by
            have hIc_pos : (0 : ℝ) < Fintype.card I_c := Nat.cast_pos.mpr Fintype.card_pos
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hIc_pos.ne']
    have hxi_le_sqrt : inst.xi ≤ 2 * Real.sqrt inst.xi := by
      have hxi_nn : 0 ≤ inst.xi := inst.xi_nonneg
      have hsq : Real.sqrt inst.xi ≤ 1 := (Real.sqrt_le_one).mpr (by linarith)
      have hmul : inst.xi ≤ 1 * Real.sqrt inst.xi := by
        calc
          inst.xi = Real.sqrt inst.xi * Real.sqrt inst.xi := (Real.mul_self_sqrt hxi_nn).symm
          _ ≤ 1 * Real.sqrt inst.xi := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
      linarith [Real.sqrt_nonneg inst.xi]
    linarith

/-- **Repaired Lemma `lem:bounding_reject` (`iMWU_v7.tex`, lines 589–593, 990–1050)**:
Under `RepairedAssCap`, `IsOptOracle κ`, `etaRepaired`, and `4096 * (gamma / cMin)^2 *
log((|I_r| + |I_c|) / δ) ≤ phaseStart q`, with probability at least `1 - 3 * δ`, simultaneously for
all `t ∈ [barTauStart q, phaseEnd q)` the conditional acceptance probability given
`historySigma (phaseStart q)` is at least `1 - 2 * √ξ`. -/
theorem lem_bounding_reject_repaired (inst : AllocationInstance I_r I_c J K) [hreg : inst.IsRegular]
    (hcap : inst.RepairedAssCap) {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ)
    (warmup : K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {q : ℕ}
    (hq : 4096 * inst.gamma ^ 2 / inst.cMin ^ 2 *
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) ≤ (inst.phaseStart q : ℝ)) :
    1 - 3 * δ ≤ inst.pathMeasure.real {ω : SamplePath I_r I_c J K |
      ∀ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q),
        1 - 2 * Real.sqrt inst.xi ≤
          inst.pathMeasure[acceptInd inst κ warmup δ inst.etaRepaired t |
            historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω} := by
  let G := inst.goodPhaseCapEvent κ δ q
  let S : Set (SamplePath I_r I_c J K) := {ω |
    ∀ t ∈ Finset.Ico (inst.barTauStart q) (inst.phaseEnd q),
      1 - 2 * Real.sqrt inst.xi ≤
        inst.pathMeasure[acceptInd inst κ warmup δ inst.etaRepaired t |
          historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)] ω}
  have hG_meas : MeasurableSet G :=
    historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodPhaseCapEvent κ δ q)
  have hall_ae : ∀ᵐ ω ∂(inst.pathMeasure.restrict G), ω ∈ S :=
    (Filter.eventually_all_finset (Finset.Ico (inst.barTauStart q) (inst.phaseEnd q))).mpr
      fun t ht ↦ inst.lem_bounding_reject_repaired_ae hcap κ warmup hδ0 hδ1
        (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2 hq
  have hdiff_zero : inst.pathMeasure (G \ S) = 0 := by
    have hae := (ae_restrict_iff' hG_meas).mp hall_ae
    exact measure_mono_null (fun ω hω ↦ fun h ↦ hω.2 (h hω.1)) (ae_iff.mp hae)
  have hG_le : inst.pathMeasure.real G ≤ inst.pathMeasure.real S := by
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
  exact (inst.lem_iMWU_cap hκ hδ0 hδ1 q).trans hG_le

end RejectionBound

end AllocationInstance

end Papers.arxiv_2212_02855
