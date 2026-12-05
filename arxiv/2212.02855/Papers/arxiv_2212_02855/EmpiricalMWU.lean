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
public import Papers.arxiv_2212_02855.EmpiricalLP
public import Papers.arxiv_2212_02855.PhaseCouplingBridges
public import Papers.arxiv_2212_02855.SamplePathBridges
public import Papers.arxiv_2212_02855.VirtualConcentration

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Virtual MWU Performance Guarantees (`lem:iMWU`)

This module formalizes the virtual MWU primal–dual performance bounds (`lem:iMWU`) of Zhang and
Cheung (`arXiv:2212.02855v1`, Section 4.2, Appendix C.4):

- `AllocationInstance.goodPhaseCapEvent`, `AllocationInstance.measurableSet_goodPhaseCapEvent`,
  and `AllocationInstance.lem_iMWU_cap`: `historySigma (phaseStart q)`-measurable capacity bound
  holding with probability `≥ 1 - 3 * δ`.
- `AllocationInstance.goodPhaseEvent`, `AllocationInstance.goodPhaseEvent_subset_goodPhaseCapEvent`,
  `AllocationInstance.measurableSet_goodPhaseEvent`, `AllocationInstance.lem_iMWU_reward`
  (`≥ 1 - 6 * δ`), and `AllocationInstance.lem_iMWU_reward_of_wMax_le_one`: joint capacity and
  repaired scale-free reward lower bound `(lpSVal - epsB) / (1 + epsA) - epsC - epsD`.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 4.2 (`lines 580–587`): virtual MWU performance guarantees.
  - Appendix C.4 (`lines 938–986`): proof via Anytime Hedge (`prop:MWU`),
    the sample-path filtration `ℱ_q(s)`, and conditional Hoeffding martingale concentration.

## Formalization Notes

None directly in `lem:iMWU`, though combining `lem:iMWU` with `lem:emp` requires the repaired
scale-free lower bound `(lpSVal - epsB) / (1 + epsA) - epsC - epsD` when `w_{\max} > 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

namespace AllocationInstance

section AuxiliaryMeasureHelpers

private lemma measureReal_iUnion_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ] [Fintype ι] (E : ι → Set Ω) :
    μ.real (⋃ i : ι, E i) ≤ ∑ i : ι, μ.real (E i) := by
  have h1 : μ (⋃ i : ι, E i) ≤ ∑ i : ι, μ (E i) := by
    calc
      μ (⋃ i : ι, E i) ≤ ∑' i : ι, μ (E i) := measure_iUnion_le E
      _ = ∑ i : ι, μ (E i) := tsum_fintype _
  have htop : ∀ i ∈ (Finset.univ : Finset ι), μ (E i) ≠ ⊤ := fun i _ ↦ measure_ne_top μ (E i)
  calc
    μ.real (⋃ i : ι, E i) ≤ (∑ i : ι, μ (E i)).toReal :=
      ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr htop) h1
    _ = ∑ i : ι, μ.real (E i) := ENNReal.toReal_sum htop

private lemma measureReal_compl_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {p : ℝ} (hp : μ.real Aᶜ ≤ p) : 1 - p ≤ μ.real A := by
  rw [measureReal_compl hA, probReal_univ] at hp; linarith

end AuxiliaryMeasureHelpers

section VirtualMWUAnalysis

private lemma phaseHalf_real_eq_half_phaseStart {I_r I_c J K : Type*}
    (inst : AllocationInstance I_r I_c J K) (q : ℕ) :
    (inst.phaseHalf q : ℝ) = (inst.phaseStart q : ℝ) / 2 := by
  have h2 := inst.two_mul_phaseHalf q
  have h2r : (2 : ℝ) * (inst.phaseHalf q : ℝ) = (inst.phaseStart q : ℝ) := by exact_mod_cast h2
  linarith

private lemma measurable_historySigma_phasePrefixFn {I_r I_c J K : Type*} [Finite J]
    [MeasurableSpace J] [DiscreteMeasurableSpace J] (inst : AllocationInstance I_r I_c J K)
    {α : Type*} [MeasurableSpace α] (q : ℕ) (f : (Fin (inst.phaseStart q) → J) → α) :
    Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      (fun ω : SamplePath I_r I_c J K ↦ f (inst.phasePrefixArr q ω)) := by
  intro S _
  have heq : (fun ω : SamplePath I_r I_c J K ↦ f (inst.phasePrefixArr q ω)) ⁻¹' S =
      ⋃ a ∈ f ⁻¹' S, ⋂ r : Fin (inst.phaseStart q),
        arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) r.1 ⁻¹' {a r} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨inst.phasePrefixArr q ω, h, fun _ ↦ rfl⟩, ?_⟩
    rintro ⟨a, ha, heq⟩
    have haeq : inst.phasePrefixArr q ω = a := funext heq
    rw [haeq]; exact ha
  rw [heq]
  refine MeasurableSet.biUnion (Set.toFinite _).countable fun a _ ↦ MeasurableSet.iInter fun r ↦ ?_
  have hr_meas : Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K)
      (inst.phaseStart q)]
      (arrivalRV (I_r := I_r) (I_c := I_c) (J := J) (K := K) r.1) := by
    rw [historySigma_def]
    exact measurable_fst.comp (TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun s (ω : SamplePath I_r I_c J K) ↦ ω s) (Set.mem_Iio.mpr r.isLt))
  exact hr_meas MeasurableSet.of_discrete

private lemma virtualWeight_phaseAvg_eq_phasePrefix {I_r I_c J K : Type*} [Fintype I_r]
    [Nonempty I_r] [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ)
    (g : PMF (I_r ⊕ I_c) → ℝ) (ω : SamplePath I_r I_c J K) :
    (∑ s : Fin (inst.phaseHalf q), g (inst.virtualWeight κ δ q ω s.1)) /
        (inst.phaseHalf q : ℝ) =
      (∑ s : Fin (inst.phaseHalf q),
          g (inst.virtualWeight κ δ q (inst.phasePrefixPad q (inst.phasePrefixArr q ω)) s.1)) /
        (inst.phaseHalf q : ℝ) := by
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inst.virtualWeight_eq_phasePrefixPad κ δ q s.1 s.isLt.le ω]

private lemma oracle_weighted_sum_ge_convex {I_r I_c J K : Type*} [Fintype I_r] [Fintype I_c]
    [Fintype K] (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ) (θ : PMF (I_r ⊕ I_c)) (j : J)
    (y : K → ℝ) (hy0 : ∀ k, 0 ≤ y k) (hy1 : ∑ k : K, y k ≤ 1) :
    ∑ ι : I_r, (θ (.inl ι)).toReal * (∑ k : K, inst.expectedReward ι j k * y k) -
        ∑ ι : I_c, (θ (.inr ι)).toReal * (∑ k : K, inst.expectedVolume ι j k * y k) ≤
      ∑ ι : I_r, (θ (.inl ι)).toReal * inst.expectedReward ι j (κ θ j) -
        ∑ ι : I_c, (θ (.inr ι)).toReal * inst.expectedVolume ι j (κ θ j) := by
  have hnull := hκ θ j inst.nullAction
  simp only [expectedReward_nullAction, expectedVolume_nullAction, mul_zero,
    Finset.sum_const_zero, sub_self] at hnull
  have hswap : ∑ ι : I_r, (θ (.inl ι)).toReal * (∑ k : K, inst.expectedReward ι j k * y k) -
      ∑ ι : I_c, (θ (.inr ι)).toReal * (∑ k : K, inst.expectedVolume ι j k * y k) =
      ∑ k : K, y k * (∑ ι : I_r, (θ (.inl ι)).toReal * inst.expectedReward ι j k -
        ∑ ι : I_c, (θ (.inr ι)).toReal * inst.expectedVolume ι j k) := by
    simp only [Finset.mul_sum, mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun ι _ ↦ ?_) ?_
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ι _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap]
  calc
    ∑ k : K, y k * (∑ ι : I_r, (θ (.inl ι)).toReal * inst.expectedReward ι j k -
        ∑ ι : I_c, (θ (.inr ι)).toReal * inst.expectedVolume ι j k)
      ≤ ∑ k : K, y k * (∑ ι : I_r, (θ (.inl ι)).toReal * inst.expectedReward ι j (κ θ j) -
          ∑ ι : I_c, (θ (.inr ι)).toReal * inst.expectedVolume ι j (κ θ j)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hκ θ j k) (hy0 k)
    _ = (∑ k : K, y k) * (∑ ι : I_r, (θ (.inl ι)).toReal * inst.expectedReward ι j (κ θ j) -
          ∑ ι : I_c, (θ (.inr ι)).toReal * inst.expectedVolume ι j (κ θ j)) := by
        rw [← Finset.sum_mul]
    _ ≤ 1 * (∑ ι : I_r, (θ (.inl ι)).toReal * inst.expectedReward ι j (κ θ j) -
          ∑ ι : I_c, (θ (.inr ι)).toReal * inst.expectedVolume ι j (κ θ j)) :=
        mul_le_mul_of_nonneg_right hy1 hnull
    _ = _ := one_mul _

private lemma mwu_regret_add_two_le_epsD {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r]
    [Fintype I_c] [Nonempty I_c] [Fintype J] [Fintype K]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (q : ℕ) {L : ℝ}
    (hL_le : L ≤ Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ)) :
    ((13 : ℝ) / 4) * inst.gamma * Real.sqrt
        (Real.log (Fintype.card (I_r ⊕ I_c)) / (inst.phaseHalf q : ℝ)) +
      inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ)) +
      inst.gamma * Real.sqrt (L / (inst.phaseStart q : ℝ)) ≤ inst.epsD δ q := by
  have hcard_ge2 : (2 : ℝ) ≤ (Fintype.card (I_r ⊕ I_c) : ℝ) := by
    have h1 : 1 ≤ Fintype.card I_r := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card I_c := Fintype.card_pos
    have : 2 ≤ Fintype.card (I_r ⊕ I_c) := by rw [Fintype.card_sum]; omega
    exact_mod_cast this
  have hcard_eq : (Fintype.card (I_r ⊕ I_c) : ℝ) =
      ((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) := by
    rw [Fintype.card_sum]
  have hlog_mwu : Real.log (Fintype.card (I_r ⊕ I_c)) ≤
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) := by
    rw [hcard_eq]
    exact Real.log_le_log (by positivity) (le_div_self (by positivity) hδ0 hδ1)
  have hlog_d : Real.log (1 / δ) ≤
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) := by
    rw [one_div]; refine Real.log_le_log (inv_pos.mpr hδ0) ?_
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hδ0.le) (by linarith [hcard_eq ▸ hcard_ge2])
  have hN_eq : (inst.phaseHalf q : ℝ) = (inst.phaseStart q : ℝ) / 2 :=
    inst.phaseHalf_real_eq_half_phaseStart q
  have hps_pos : (0 : ℝ) < inst.phaseStart q := Nat.cast_pos.mpr (inst.phaseStart_pos q)
  set U : ℝ := Real.sqrt (Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) /
    (inst.phaseStart q : ℝ))
  have hmwu_sq : Real.sqrt (Real.log (Fintype.card (I_r ⊕ I_c)) / (inst.phaseHalf q : ℝ)) ≤
      Real.sqrt 2 * U := by
    rw [hN_eq, div_div_eq_mul_div, mul_comm _ 2, mul_div_assoc, Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_mwu hps_pos.le)) (Real.sqrt_nonneg _)
  have hd_sq : Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ)) ≤ U :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_d hps_pos.le)
  have hL_sq : Real.sqrt (L / (inst.phaseStart q : ℝ)) ≤ U :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hL_le hps_pos.le)
  have hconst : ((13 : ℝ) / 4) * Real.sqrt 2 + 2 ≤ 8 := by
    have hsq : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hsum : ((13 : ℝ) / 4) * inst.gamma * Real.sqrt
        (Real.log (Fintype.card (I_r ⊕ I_c)) / (inst.phaseHalf q : ℝ)) +
      inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ)) +
      inst.gamma * Real.sqrt (L / (inst.phaseStart q : ℝ)) ≤
      (((13 : ℝ) / 4) * Real.sqrt 2 + 2) * inst.gamma * U := by
    have h1 := mul_le_mul_of_nonneg_left hmwu_sq
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 4) inst.gamma_nonneg)
    have h2 := mul_le_mul_of_nonneg_left hd_sq inst.gamma_nonneg
    have h3 := mul_le_mul_of_nonneg_left hL_sq inst.gamma_nonneg
    linarith
  refine hsum.trans ?_; rw [epsD_def]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst inst.gamma_nonneg)
    (Real.sqrt_nonneg _)

variable {I_r I_c J K : Type*} [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
  [Fintype J] [Fintype K] (inst : AllocationInstance I_r I_c J K)

private lemma phi_ge_neg_sqrt_on_good [inst.IsRegular] {κ : PMF (I_r ⊕ I_c) → J → K}
    (hκ : inst.IsOptOracle κ) (δ : ℝ) (q : ℕ) (y : J → K → ℝ)
    (hy : inst.IsLPSFeasible y) (hy_obj : inst.lpSObj y = inst.lpSVal)
    {ω : SamplePath I_r I_c J K} (h1 : inst.hatLambdaStar q ω - inst.epsC δ q ≤ inst.lpSVal)
    (h2 : inst.phiExpFun κ δ q y ω -
      inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ)) ≤
      inst.phiOracleFun κ δ q y ω) :
    -(inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ))) ≤
      (∑ s ∈ Finset.range (inst.phaseHalf q), ∑ e' : I_r ⊕ I_c,
        (inst.virtualWeight κ δ q ω s e').toReal * inst.virtualLoss κ δ q ω s e') /
          (inst.phaseHalf q : ℝ) := by
  let N : ℕ := inst.phaseHalf q
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (inst.one_le_phaseHalf q)
  let shift : ℕ → ℝ := fun s ↦
    -(inst.hatLambdaStar q ω - inst.epsC δ q) *
        ∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal +
      ∑ ι : I_c, min (inst.capacity ι) inst.vMax *
        (inst.virtualWeight κ δ q ω s (.inr ι)).toReal
  have hsplit : ∀ s : ℕ, ∑ e' : I_r ⊕ I_c,
      (inst.virtualWeight κ δ q ω s e').toReal * inst.virtualLoss κ δ q ω s e' =
      (∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal *
          inst.expectedReward ι (arrivalRV s ω) (inst.virtualAction κ δ q ω s) -
        ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
          inst.expectedVolume ι (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) +
      shift s := fun s ↦ by
    rw [Fintype.sum_sum_type]
    simp_rw [virtualLoss_inl, virtualLoss_inr, mul_sub, mul_add, mul_neg, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    dsimp only [shift]
    have hc : ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
        min (inst.capacity ι) inst.vMax =
        ∑ ι : I_c, min (inst.capacity ι) inst.vMax *
          (inst.virtualWeight κ δ q ω s (.inr ι)).toReal :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hc]; ring
  have hPhi_oracle : inst.phiOracleFun κ δ q y ω + (∑ s ∈ Finset.range N, shift s) / (N : ℝ) ≤
      (∑ s ∈ Finset.range N, ∑ e' : I_r ⊕ I_c,
        (inst.virtualWeight κ δ q ω s e').toReal * inst.virtualLoss κ δ q ω s e') / (N : ℝ) := by
    rw [phiOracleFun_def, ← add_div, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ ↦ ?_) hNr.le
    rw [hsplit s]
    have hor := inst.oracle_weighted_sum_ge_convex hκ
      (inst.virtualWeight κ δ q ω s) (arrivalRV s ω) (y (arrivalRV s ω)) (hy.1 _) (hy.2.1 _)
    have hact : κ (inst.virtualWeight κ δ q ω s) (arrivalRV s ω) =
        inst.virtualAction κ δ q ω s := rfl
    rw [hact] at hor
    linarith
  have hPhi_exp : 0 ≤ inst.phiExpFun κ δ q y ω + (∑ s ∈ Finset.range N, shift s) / (N : ℝ) := by
    rw [phiExpFun_def, ← add_div, ← Finset.sum_add_distrib]
    refine div_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) hNr.le
    dsimp only [shift]
    have hrew : ∀ ι : I_r, inst.hatLambdaStar q ω - inst.epsC δ q ≤
        ∑ j : J, (inst.arrivalProb j).toReal *
          ∑ k : K, inst.expectedReward ι j k * y j k := fun ι ↦ by
      have hi : inst.lpSVal ≤ inst.lpSReward y ι := by
        rw [← hy_obj, lpSObj_eq_lpRSObj, lpRSObj_def]
        exact Finset.inf'_le _ (Finset.mem_univ ι)
      have hre : inst.lpSReward y ι =
          ∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedReward ι j k * y j k := by
        simp [lpSReward_eq_lpRSReward, lpRSReward_def, Finset.mul_sum, mul_assoc]
      linarith
    have hvol : ∀ ι : I_c, ∑ j : J, (inst.arrivalProb j).toReal *
          ∑ k : K, inst.expectedVolume ι j k * y j k ≤ min (inst.capacity ι) inst.vMax := fun ι ↦ by
      refine le_min (by simpa [Finset.mul_sum, mul_assoc] using hy.2.2 ι) ?_
      calc
        ∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedVolume ι j k * y j k
          ≤ ∑ j : J, (inst.arrivalProb j).toReal * inst.vMax := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            calc
              ∑ k : K, inst.expectedVolume ι j k * y j k ≤ ∑ k : K, inst.vMax * y j k :=
                Finset.sum_le_sum fun k _ ↦
                  mul_le_mul_of_nonneg_right (inst.expectedVolume_le_vMax ι j k) (hy.1 j k)
              _ = inst.vMax * ∑ k : K, y j k := (Finset.mul_sum _ _ _).symm
              _ ≤ inst.vMax * 1 := mul_le_mul_of_nonneg_left (hy.2.1 j) inst.vMax_nonneg
              _ = inst.vMax := mul_one _
        _ = inst.vMax := by rw [← Finset.sum_mul, inst.arrivalProb.sum_toReal_eq_one, one_mul]
    have hr_nn : 0 ≤ ∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal *
        (∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedReward ι j k * y j k -
          (inst.hatLambdaStar q ω - inst.epsC δ q)) :=
      Finset.sum_nonneg fun ι _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hrew ι))
    have hc_nn : 0 ≤ ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
        (min (inst.capacity ι) inst.vMax -
          ∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedVolume ι j k * y j k) :=
      Finset.sum_nonneg fun ι _ ↦ mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hvol ι))
    have heq : (∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal *
          (∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedReward ι j k * y j k) -
        ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
          (∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedVolume ι j k * y j k)) +
        (-(inst.hatLambdaStar q ω - inst.epsC δ q) *
            ∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal +
          ∑ ι : I_c, min (inst.capacity ι) inst.vMax *
            (inst.virtualWeight κ δ q ω s (.inr ι)).toReal) =
        (∑ ι : I_r, (inst.virtualWeight κ δ q ω s (.inl ι)).toReal *
          (∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedReward ι j k * y j k -
            (inst.hatLambdaStar q ω - inst.epsC δ q))) +
        ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
          (min (inst.capacity ι) inst.vMax -
            ∑ j : J, (inst.arrivalProb j).toReal * ∑ k : K, inst.expectedVolume ι j k * y j k) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hcomm : ∑ ι : I_c, min (inst.capacity ι) inst.vMax *
            (inst.virtualWeight κ δ q ω s (.inr ι)).toReal =
          ∑ ι : I_c, (inst.virtualWeight κ δ q ω s (.inr ι)).toReal *
            min (inst.capacity ι) inst.vMax := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]; ring
    rw [heq]; exact add_nonneg hr_nn hc_nn
  linarith

/-- High-probability `historySigma (inst.phaseStart q)`-measurable capacity event for virtual MWU
weights (`lem:iMWU` capacity inequality). -/
def goodPhaseCapEvent (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ) :
    Set (SamplePath I_r I_c J K) :=
  {ω | ∀ i : I_c, (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
      inst.expectedVolume i j (κ (inst.virtualWeight κ δ q ω s.1) j)) / (inst.phaseHalf q : ℝ) ≤
    inst.capacity i + inst.epsD δ q}

theorem measurableSet_goodPhaseCapEvent [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ) :
    MeasurableSet[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      (inst.goodPhaseCapEvent κ δ q) := by
  let P : (Fin (inst.phaseStart q) → J) → Prop := fun arr ↦
    ∀ i : I_c, (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
      inst.expectedVolume i j
        (κ (inst.virtualWeight κ δ q (inst.phasePrefixPad q arr) s.1) j)) /
        (inst.phaseHalf q : ℝ) ≤ inst.capacity i + inst.epsD δ q
  have heq : inst.goodPhaseCapEvent κ δ q =
      (fun ω ↦ decide (P (inst.phasePrefixArr q ω))) ⁻¹' {true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, goodPhaseCapEvent, P]
    exact forall_congr' fun i ↦ by
      rw [inst.virtualWeight_phaseAvg_eq_phasePrefix κ δ q
        (fun θ ↦ ∑ j : J, (inst.arrivalProb j).toReal * inst.expectedVolume i j (κ θ j))]
  rw [heq]
  exact (inst.measurable_historySigma_phasePrefixFn q fun arr ↦ decide (P arr))
    MeasurableSet.of_discrete

private lemma goodPhaseCapEvent_eq_univ_of_gamma_eq_zero [hreg : inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ) (hγ0 : inst.gamma = 0) :
    inst.goodPhaseCapEvent κ δ q = Set.univ := by
  ext ω; simp only [goodPhaseCapEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro i
  have hvol0 : ∀ s : Fin (inst.phaseHalf q), ∀ j : J,
      inst.expectedVolume i j (κ (inst.virtualWeight κ δ q ω s.1) j) = 0 := fun s j ↦
    le_antisymm (by simpa [← hγ0] using inst.expectedVolume_le_gamma i j _)
      (inst.expectedVolume_nonneg i j _)
  simp_rw [hvol0, mul_zero, Finset.sum_const_zero, zero_div]
  linarith [(hreg.capacity_pos i).le, inst.epsD_nonneg δ q]

private lemma goodPhaseCap_of_not_bad [inst.IsRegular]
    {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (q : ℕ) (hγpos : 0 < inst.gamma) {y : J → K → ℝ} (hy : inst.IsLPSFeasible y)
    (hy_obj : inst.lpSObj y = inst.lpSVal) {ω : SamplePath I_r I_c J K}
    (h1 : inst.hatLambdaStar q ω - inst.epsC δ q ≤ inst.lpSVal)
    (h2 : inst.phiExpFun κ δ q y ω -
      inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ)) ≤
      inst.phiOracleFun κ δ q y ω)
    (h3 : ∀ i : I_c, (∑ s ∈ Finset.range (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
          inst.expectedVolume i j (κ (inst.virtualWeight κ δ q ω s) j)) /
          (inst.phaseHalf q : ℝ) -
        inst.gamma * Real.sqrt (Real.log ((Fintype.card I_c : ℝ) / δ) / (inst.phaseStart q : ℝ)) ≤
        (∑ s ∈ Finset.range (inst.phaseHalf q),
          inst.expectedVolume i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) /
          (inst.phaseHalf q : ℝ)) :
    ω ∈ inst.goodPhaseCapEvent κ δ q := by
  intro i
  let N : ℕ := inst.phaseHalf q
  have hNpos : 0 < N := inst.one_le_phaseHalf q
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hεC_le : inst.epsC δ q ≤ inst.gamma := (inst.epsC_le_wMax δ q).trans inst.wMax_le_gamma
  have hmwu := prop_MWU_of_mem_Icc hNpos
    (a := -inst.gamma) (b := inst.gamma + inst.epsC δ q) (W := 3 * inst.gamma)
    (by linarith [inst.epsC_nonneg hδ0 hδ1 q, hγpos]) (by linarith) hγpos
    (fun s _ ↦ inst.virtualLoss_mem_Icc κ hδ0 hδ1 q ω s) (.inr i)
  simp_rw [← inst.virtualWeight_eq_scheduledHedgeForecaster κ δ q ω hγpos] at hmwu
  have hcoeff : inst.gamma + (3 * inst.gamma) ^ 2 / (4 * inst.gamma) =
      ((13 : ℝ) / 4) * inst.gamma := by field_simp [hγpos.ne']; ring
  rw [hcoeff] at hmwu
  have hphi := inst.phi_ge_neg_sqrt_on_good hκ δ q y hy hy_obj h1 h2
  have hloss_inr : (∑ s ∈ Finset.range N, inst.virtualLoss κ δ q ω s (.inr i)) / (N : ℝ) ≤
      -((∑ s ∈ Finset.range N,
        inst.expectedVolume i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) / (N : ℝ)) +
        inst.capacity i := by
    simp_rw [virtualLoss_inr]
    rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hNr.ne', Finset.sum_neg_distrib, neg_div]
    linarith [min_le_left (inst.capacity i) inst.vMax]
  have hL_le : Real.log ((Fintype.card I_c : ℝ) / δ) ≤
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) := by
    refine Real.log_le_log (div_pos (by positivity) hδ0) (div_le_div_of_nonneg_right ?_ hδ0.le)
    exact_mod_cast (by omega : Fintype.card I_c ≤ Fintype.card I_r + Fintype.card I_c)
  have heps := inst.mwu_regret_add_two_le_epsD hδ0 hδ1 q hL_le
  have h3i := h3 i
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ ∑ j : J, (inst.arrivalProb j).toReal *
    inst.expectedVolume i j (κ (inst.virtualWeight κ δ q ω s) j)) N]
  linarith

private lemma goodPhaseRew_of_not_bad [inst.IsRegular]
    {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (q : ℕ) (hγpos : 0 < inst.gamma) {y : J → K → ℝ} (hy : inst.IsLPSFeasible y)
    (hy_obj : inst.lpSObj y = inst.lpSVal) {ω : SamplePath I_r I_c J K}
    (h1L : inst.hatLambdaStar q ω - inst.epsC δ q ≤ inst.lpSVal)
    (h1U : inst.lpSVal ≤ (1 + inst.epsA δ q) * inst.hatLambdaStar q ω + inst.epsB δ q)
    (h2 : inst.phiExpFun κ δ q y ω -
      inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ)) ≤
      inst.phiOracleFun κ δ q y ω)
    (h3 : ∀ i : I_r, (∑ s ∈ Finset.range (inst.phaseHalf q),
        inst.expectedReward i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) /
        (inst.phaseHalf q : ℝ) ≤
      (∑ s ∈ Finset.range (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
          inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s) j)) /
          (inst.phaseHalf q : ℝ) +
        inst.gamma * Real.sqrt (Real.log ((Fintype.card I_r : ℝ) / δ) / (inst.phaseStart q : ℝ))) :
    ∀ i : I_r, (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
        inst.epsC δ q - inst.epsD δ q ≤
      (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
        inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s.1) j)) /
        (inst.phaseHalf q : ℝ) := by
  intro i
  let N : ℕ := inst.phaseHalf q
  have hNpos : 0 < N := inst.one_le_phaseHalf q
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hεC_le : inst.epsC δ q ≤ inst.gamma := (inst.epsC_le_wMax δ q).trans inst.wMax_le_gamma
  have hmwu := prop_MWU_of_mem_Icc hNpos
    (a := -inst.gamma) (b := inst.gamma + inst.epsC δ q) (W := 3 * inst.gamma)
    (by linarith [inst.epsC_nonneg hδ0 hδ1 q, hγpos]) (by linarith) hγpos
    (fun s _ ↦ inst.virtualLoss_mem_Icc κ hδ0 hδ1 q ω s) (.inl i)
  simp_rw [← inst.virtualWeight_eq_scheduledHedgeForecaster κ δ q ω hγpos] at hmwu
  have hcoeff : inst.gamma + (3 * inst.gamma) ^ 2 / (4 * inst.gamma) =
      ((13 : ℝ) / 4) * inst.gamma := by field_simp [hγpos.ne']; ring
  rw [hcoeff] at hmwu
  have hphi := inst.phi_ge_neg_sqrt_on_good hκ δ q y hy hy_obj h1L h2
  have hloss_inl : (∑ s ∈ Finset.range N, inst.virtualLoss κ δ q ω s (.inl i)) / (N : ℝ) =
      (∑ s ∈ Finset.range N,
        inst.expectedReward i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) / (N : ℝ) -
        (inst.hatLambdaStar q ω - inst.epsC δ q) := by
    simp_rw [virtualLoss_inl]
    rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hNr.ne']
  rw [hloss_inl] at hmwu
  have hL_le : Real.log ((Fintype.card I_r : ℝ) / δ) ≤
      Real.log (((Fintype.card I_r + Fintype.card I_c : ℕ) : ℝ) / δ) := by
    refine Real.log_le_log (div_pos (by positivity) hδ0) (div_le_div_of_nonneg_right ?_ hδ0.le)
    exact_mod_cast (by omega : Fintype.card I_r ≤ Fintype.card I_r + Fintype.card I_c)
  have heps := inst.mwu_regret_add_two_le_epsD hδ0 hδ1 q hL_le
  have h1εA_pos : 0 < 1 + inst.epsA δ q := by linarith [inst.epsA_nonneg hδ0 hδ1 q]
  have hhat_ge : (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) ≤ inst.hatLambdaStar q ω :=
    (div_le_iff₀' h1εA_pos).mpr (sub_le_iff_le_add.mpr h1U)
  have h3i := h3 i
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ ∑ j : J, (inst.arrivalProb j).toReal *
    inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s) j)) N]
  linarith

private lemma sum_conc_volume_le [MeasurableSpace J] [DiscreteMeasurableSpace J] [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    ∑ i : I_c, inst.pathMeasure.real
      {ω : SamplePath I_r I_c J K | (∑ s ∈ Finset.range (inst.phaseHalf q),
          inst.expectedVolume i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) /
          (inst.phaseHalf q : ℝ) <
        (∑ s ∈ Finset.range (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
          inst.expectedVolume i j (κ (inst.virtualWeight κ δ q ω s) j)) /
          (inst.phaseHalf q : ℝ) -
        inst.gamma * Real.sqrt (Real.log ((Fintype.card I_c : ℝ) / δ) /
          (inst.phaseStart q : ℝ))} ≤ δ := by
  have hIc_pos : (0 : ℝ) < Fintype.card I_c := Nat.cast_pos.mpr Fintype.card_pos
  have hIc_ge1 : (1 : ℝ) ≤ Fintype.card I_c := by exact_mod_cast Fintype.card_pos (α := I_c)
  calc
    ∑ i : I_c, inst.pathMeasure.real
        {ω : SamplePath I_r I_c J K | (∑ s ∈ Finset.range (inst.phaseHalf q),
            inst.expectedVolume i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) /
            (inst.phaseHalf q : ℝ) <
          (∑ s ∈ Finset.range (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
            inst.expectedVolume i j (κ (inst.virtualWeight κ δ q ω s) j)) /
            (inst.phaseHalf q : ℝ) -
          inst.gamma * Real.sqrt (Real.log ((Fintype.card I_c : ℝ) / δ) /
            (inst.phaseStart q : ℝ))}
      ≤ ∑ _i : I_c, (δ / (Fintype.card I_c : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hc := inst.conc_virtualAction_avg_lower κ δ (div_pos hδ0 hIc_pos)
          ((div_le_one hIc_pos).mpr (hδ1.trans hIc_ge1)) q (fun j k ↦ inst.expectedVolume i j k)
          (fun j k ↦ ⟨inst.expectedVolume_nonneg i j k, inst.expectedVolume_le_gamma i j k⟩)
        simpa [one_div_div] using hc
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hIc_pos.ne']

private lemma sum_conc_reward_le [MeasurableSpace J] [DiscreteMeasurableSpace J] [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    ∑ i : I_r, inst.pathMeasure.real
      {ω : SamplePath I_r I_c J K | (∑ s ∈ Finset.range (inst.phaseHalf q), ∑ j : J,
            (inst.arrivalProb j).toReal *
              inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s) j)) /
            (inst.phaseHalf q : ℝ) +
          inst.gamma * Real.sqrt (Real.log ((Fintype.card I_r : ℝ) / δ) /
            (inst.phaseStart q : ℝ)) <
          (∑ s ∈ Finset.range (inst.phaseHalf q),
            inst.expectedReward i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) /
            (inst.phaseHalf q : ℝ)} ≤ δ := by
  have hIr_pos : (0 : ℝ) < Fintype.card I_r := Nat.cast_pos.mpr Fintype.card_pos
  have hIr_ge1 : (1 : ℝ) ≤ Fintype.card I_r := by exact_mod_cast Fintype.card_pos (α := I_r)
  calc
    ∑ i : I_r, inst.pathMeasure.real
        {ω : SamplePath I_r I_c J K | (∑ s ∈ Finset.range (inst.phaseHalf q), ∑ j : J,
              (inst.arrivalProb j).toReal *
                inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s) j)) /
              (inst.phaseHalf q : ℝ) +
            inst.gamma * Real.sqrt (Real.log ((Fintype.card I_r : ℝ) / δ) /
              (inst.phaseStart q : ℝ)) <
            (∑ s ∈ Finset.range (inst.phaseHalf q),
              inst.expectedReward i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) /
              (inst.phaseHalf q : ℝ)}
      ≤ ∑ _i : I_r, (δ / (Fintype.card I_r : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hc := inst.conc_virtualAction_avg_upper κ δ (div_pos hδ0 hIr_pos)
          ((div_le_one hIr_pos).mpr (hδ1.trans hIr_ge1)) q (fun j k ↦ inst.expectedReward i j k)
          (fun j k ↦ ⟨inst.expectedReward_nonneg i j k, inst.expectedReward_le_gamma i j k⟩)
        simpa [one_div_div] using hc
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hIr_pos.ne']

/-- **Lemma `lem:iMWU` capacity bound (`iMWU_v7.tex`, lines 584, 938–986)**:
For every `0 < δ ≤ 1`, optimization oracle `κ`, and phase `q : ℕ`, `goodPhaseCapEvent` holds with
probability at least `1 - 3 * δ`. -/
theorem lem_iMWU_cap [MeasurableSpace J] [DiscreteMeasurableSpace J] [inst.IsRegular]
    {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (q : ℕ) :
    1 - 3 * δ ≤ inst.pathMeasure.real (inst.goodPhaseCapEvent κ δ q) := by
  rcases inst.gamma_nonneg.eq_or_lt with hγ0 | hγpos
  · rw [inst.goodPhaseCapEvent_eq_univ_of_gamma_eq_zero κ δ q hγ0.symm, probReal_univ]; linarith
  · obtain ⟨y, hy, hy_obj⟩ := inst.exists_lpS_optimal
    let N : ℕ := inst.phaseHalf q
    let E_emp : Set (SamplePath I_r I_c J K) :=
      {ω | inst.lpSVal < inst.hatLambdaStar q ω - inst.epsC δ q}
    let E_phi : Set (SamplePath I_r I_c J K) :=
      {ω | inst.phiOracleFun κ δ q y ω < inst.phiExpFun κ δ q y ω -
        inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ))}
    let E_v : I_c → Set (SamplePath I_r I_c J K) := fun i ↦
      {ω | (∑ s ∈ Finset.range N,
          inst.expectedVolume i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) / (N : ℝ) <
        (∑ s ∈ Finset.range N, ∑ j : J, (inst.arrivalProb j).toReal *
          inst.expectedVolume i j (κ (inst.virtualWeight κ δ q ω s) j)) / (N : ℝ) -
        inst.gamma * Real.sqrt (Real.log ((Fintype.card I_c : ℝ) / δ) / (inst.phaseStart q : ℝ))}
    have hsub : (inst.goodPhaseCapEvent κ δ q)ᶜ ⊆ E_emp ∪ E_phi ∪ ⋃ i : I_c, E_v i := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
      dsimp only [E_emp, E_phi, E_v] at hnot
      simp only [Set.mem_ofPred_eq, not_lt] at hnot
      exact hω (inst.goodPhaseCap_of_not_bad hκ hδ0 hδ1 q hγpos hy hy_obj
        hnot.1.1 hnot.1.2 hnot.2)
    have hmeas : MeasurableSet (inst.goodPhaseCapEvent κ δ q) :=
      historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodPhaseCapEvent κ δ q)
    refine measureReal_compl_ge hmeas ?_
    have h1 : inst.pathMeasure.real (inst.goodPhaseCapEvent κ δ q)ᶜ ≤
        inst.pathMeasure.real (E_emp ∪ E_phi ∪ ⋃ i : I_c, E_v i) := measureReal_mono hsub
    have h2 := measureReal_union_le (μ := inst.pathMeasure) (E_emp ∪ E_phi) (⋃ i : I_c, E_v i)
    have h3 := measureReal_union_le (μ := inst.pathMeasure) E_emp E_phi
    have h4 := measureReal_iUnion_le inst.pathMeasure E_v
    have hE1 : inst.pathMeasure.real E_emp ≤ δ := inst.lem_emp_lower hδ0 hδ1 q
    have hE2 : inst.pathMeasure.real E_phi ≤ δ := inst.conc_Phi_event_prob κ hδ0 hδ1 q y hy
    have hE3 : ∑ i : I_c, inst.pathMeasure.real (E_v i) ≤ δ := inst.sum_conc_volume_le κ hδ0 hδ1 q
    linarith

/-- High-probability `historySigma (inst.phaseStart q)`-measurable good event for phase `q`
(`goodPhaseCapEvent` together with the repaired `lem:iMWU` reward lower bound), holding with
probability `≥ 1 - 6 * δ`. -/
def goodPhaseEvent (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ) :
    Set (SamplePath I_r I_c J K) :=
  inst.goodPhaseCapEvent κ δ q ∩
    {ω | ∀ i : I_r, (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
        inst.epsC δ q - inst.epsD δ q ≤
      (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
        inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s.1) j)) /
        (inst.phaseHalf q : ℝ)}

theorem goodPhaseEvent_subset_goodPhaseCapEvent (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ) :
    inst.goodPhaseEvent κ δ q ⊆ inst.goodPhaseCapEvent κ δ q :=
  Set.inter_subset_left

theorem measurableSet_goodPhaseEvent [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ : ℝ) (q : ℕ) :
    MeasurableSet[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      (inst.goodPhaseEvent κ δ q) := by
  let P : (Fin (inst.phaseStart q) → J) → Prop := fun arr ↦
    ∀ i : I_r, (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
        inst.epsC δ q - inst.epsD δ q ≤
      (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
        inst.expectedReward i j
          (κ (inst.virtualWeight κ δ q (inst.phasePrefixPad q arr) s.1) j)) /
        (inst.phaseHalf q : ℝ)
  have heq : {ω : SamplePath I_r I_c J K | ∀ i : I_r,
        (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
          inst.epsC δ q - inst.epsD δ q ≤
        (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
          inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s.1) j)) /
          (inst.phaseHalf q : ℝ)} =
      (fun ω ↦ decide (P (inst.phasePrefixArr q ω))) ⁻¹' {true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq, P]
    exact forall_congr' fun i ↦ by
      rw [inst.virtualWeight_phaseAvg_eq_phasePrefix κ δ q
        (fun θ ↦ ∑ j : J, (inst.arrivalProb j).toReal * inst.expectedReward i j (κ θ j))]
  refine (inst.measurableSet_goodPhaseCapEvent κ δ q).inter ?_
  rw [heq]
  exact (inst.measurable_historySigma_phasePrefixFn q fun arr ↦ decide (P arr))
    MeasurableSet.of_discrete

/-- **Lemma `lem:iMWU` full bound (`iMWU_v7.tex`, lines 580–586, 938–986)**:
For every `0 < δ ≤ 1`, optimization oracle `κ`, and phase `q : ℕ`, `goodPhaseEvent` holds with
probability at least `1 - 6 * δ`, simultaneously guaranteeing both the capacity inequality of
`lem_iMWU_cap` and the repaired scale-free reward lower bound
`(lpSVal - epsB) / (1 + epsA) - epsC - epsD`. -/
theorem lem_iMWU_reward [MeasurableSpace J] [DiscreteMeasurableSpace J] [inst.IsRegular]
    {κ : PMF (I_r ⊕ I_c) → J → K} (hκ : inst.IsOptOracle κ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (q : ℕ) :
    1 - 6 * δ ≤ inst.pathMeasure.real (inst.goodPhaseEvent κ δ q) := by
  rcases inst.gamma_nonneg.eq_or_lt with hγ0 | hγpos
  · have hcap_univ := inst.goodPhaseCapEvent_eq_univ_of_gamma_eq_zero κ δ q hγ0.symm
    have hlp0 : inst.lpSVal = 0 :=
      le_antisymm (inst.lpSVal_le_wMax.trans (hγ0 ▸ inst.wMax_le_gamma)) inst.lpSVal_nonneg
    have hrew_univ : {ω : SamplePath I_r I_c J K | ∀ i : I_r,
          (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
            inst.epsC δ q - inst.epsD δ q ≤
          (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
            inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s.1) j)) /
            (inst.phaseHalf q : ℝ)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro i
      have hεA : 0 ≤ inst.epsA δ q := inst.epsA_nonneg hδ0 hδ1 q
      have hεB : 0 ≤ inst.epsB δ q := inst.epsB_nonneg δ q
      have hεC : 0 ≤ inst.epsC δ q := inst.epsC_nonneg hδ0 hδ1 q
      have hεD : 0 ≤ inst.epsD δ q := inst.epsD_nonneg δ q
      have hr_nn : 0 ≤ (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
            inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s.1) j)) /
            (inst.phaseHalf q : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg ENNReal.toReal_nonneg (inst.expectedReward_nonneg i j _)) (Nat.cast_nonneg _)
      have hlhs : (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) -
          inst.epsC δ q - inst.epsD δ q ≤ 0 := by
        rw [hlp0, zero_sub]
        have hneg : -(inst.epsB δ q) / (1 + inst.epsA δ q) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hεB) (by linarith)
        linarith
      exact hlhs.trans hr_nn
    have huniv : inst.goodPhaseEvent κ δ q = Set.univ := by
      simp only [goodPhaseEvent, hcap_univ, hrew_univ, Set.inter_univ]
    rw [huniv, probReal_univ]; linarith
  · obtain ⟨y, hy, hy_obj⟩ := inst.exists_lpS_optimal
    let N : ℕ := inst.phaseHalf q
    let E_empL : Set (SamplePath I_r I_c J K) :=
      {ω | inst.lpSVal < inst.hatLambdaStar q ω - inst.epsC δ q}
    let E_empU : Set (SamplePath I_r I_c J K) :=
      {ω | (1 + inst.epsA δ q) * inst.hatLambdaStar q ω + inst.epsB δ q < inst.lpSVal}
    let E_phi : Set (SamplePath I_r I_c J K) :=
      {ω | inst.phiOracleFun κ δ q y ω < inst.phiExpFun κ δ q y ω -
        inst.gamma * Real.sqrt (Real.log (1 / δ) / (inst.phaseStart q : ℝ))}
    let E_v : I_c → Set (SamplePath I_r I_c J K) := fun i ↦
      {ω | (∑ s ∈ Finset.range N,
          inst.expectedVolume i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) / (N : ℝ) <
        (∑ s ∈ Finset.range N, ∑ j : J, (inst.arrivalProb j).toReal *
          inst.expectedVolume i j (κ (inst.virtualWeight κ δ q ω s) j)) / (N : ℝ) -
        inst.gamma * Real.sqrt (Real.log ((Fintype.card I_c : ℝ) / δ) / (inst.phaseStart q : ℝ))}
    let E_w : I_r → Set (SamplePath I_r I_c J K) := fun i ↦
      {ω | (∑ s ∈ Finset.range N, ∑ j : J, (inst.arrivalProb j).toReal *
            inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s) j)) / (N : ℝ) +
          inst.gamma * Real.sqrt (Real.log ((Fintype.card I_r : ℝ) / δ) / (inst.phaseStart q : ℝ)) <
          (∑ s ∈ Finset.range N,
            inst.expectedReward i (arrivalRV s ω) (inst.virtualAction κ δ q ω s)) / (N : ℝ)}
    have hsub : (inst.goodPhaseEvent κ δ q)ᶜ ⊆
        E_empL ∪ E_empU ∪ E_phi ∪ (⋃ i : I_c, E_v i) ∪ (⋃ i : I_r, E_w i) := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
      dsimp only [E_empL, E_empU, E_phi, E_v, E_w] at hnot
      simp only [Set.mem_ofPred_eq, not_lt] at hnot
      obtain ⟨⟨⟨⟨h1L, h1U⟩, h2⟩, h3v⟩, h3w⟩ := hnot
      exact hω ⟨inst.goodPhaseCap_of_not_bad hκ hδ0 hδ1 q hγpos hy hy_obj h1L h2 h3v,
        inst.goodPhaseRew_of_not_bad hκ hδ0 hδ1 q hγpos hy hy_obj h1L h1U h2 h3w⟩
    have hmeas : MeasurableSet (inst.goodPhaseEvent κ δ q) :=
      historySigma_le (inst.phaseStart q) _ (inst.measurableSet_goodPhaseEvent κ δ q)
    refine measureReal_compl_ge hmeas ?_
    have h1 : inst.pathMeasure.real (inst.goodPhaseEvent κ δ q)ᶜ ≤
        inst.pathMeasure.real
          (E_empL ∪ E_empU ∪ E_phi ∪ (⋃ i : I_c, E_v i) ∪ (⋃ i : I_r, E_w i)) :=
      measureReal_mono hsub
    have h2 := measureReal_union_le (μ := inst.pathMeasure)
      (E_empL ∪ E_empU ∪ E_phi ∪ ⋃ i : I_c, E_v i) (⋃ i : I_r, E_w i)
    have h3 := measureReal_union_le (μ := inst.pathMeasure)
      (E_empL ∪ E_empU ∪ E_phi) (⋃ i : I_c, E_v i)
    have h4 := measureReal_union_le (μ := inst.pathMeasure) (E_empL ∪ E_empU) E_phi
    have h5 := measureReal_union_le (μ := inst.pathMeasure) E_empL E_empU
    have h6 := measureReal_iUnion_le inst.pathMeasure E_v
    have h7 := measureReal_iUnion_le inst.pathMeasure E_w
    have hE1 : inst.pathMeasure.real E_empL ≤ δ := inst.lem_emp_lower hδ0 hδ1 q
    have hE2 : inst.pathMeasure.real E_empU ≤ 2 * δ := inst.lem_emp_upper hδ0 hδ1 q
    have hE3 : inst.pathMeasure.real E_phi ≤ δ := inst.conc_Phi_event_prob κ hδ0 hδ1 q y hy
    have hEv : ∑ i : I_c, inst.pathMeasure.real (E_v i) ≤ δ := inst.sum_conc_volume_le κ hδ0 hδ1 q
    have hEw : ∑ i : I_r, inst.pathMeasure.real (E_w i) ≤ δ := inst.sum_conc_reward_le κ hδ0 hδ1 q
    linarith

/-- Under `wMax ≤ 1`, `lem_iMWU_reward` specializes to the paper's additive lower bound
`\lambda_* - \epsilon_A^{(q)} - \epsilon_B^{(q)} - \epsilon_C^{(q)} - \epsilon_D^{(q)}`. -/
theorem lem_iMWU_reward_of_wMax_le_one [MeasurableSpace J] [DiscreteMeasurableSpace J]
    [inst.IsRegular] (hw : inst.wMax ≤ 1) {κ : PMF (I_r ⊕ I_c) → J → K}
    (hκ : inst.IsOptOracle κ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : ℕ) :
    1 - 6 * δ ≤ inst.pathMeasure.real (inst.goodPhaseCapEvent κ δ q ∩
      {ω | ∀ i : I_r, inst.lpSVal - inst.epsA δ q - inst.epsB δ q -
          inst.epsC δ q - inst.epsD δ q ≤
        (∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
          inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s.1) j)) /
          (inst.phaseHalf q : ℝ)}) := by
  refine (inst.lem_iMWU_reward hκ hδ0 hδ1 q).trans (measureReal_mono fun ω hω ↦ ⟨hω.1, fun i ↦ ?_⟩)
  have h1 : 0 ≤ inst.epsA δ q := inst.epsA_nonneg hδ0 hδ1 q
  have h2 : 0 ≤ inst.epsB δ q := inst.epsB_nonneg δ q
  have hlp : inst.lpSVal ≤ 1 := inst.lpSVal_le_wMax.trans hw
  have hden : 0 < 1 + inst.epsA δ q := by linarith
  have hscale : inst.lpSVal - inst.epsA δ q - inst.epsB δ q ≤
      (inst.lpSVal - inst.epsB δ q) / (1 + inst.epsA δ q) := by
    rw [le_div_iff₀ hden]
    nlinarith
  linarith [hω.2 i]

end VirtualMWUAnalysis

end AllocationInstance

end Papers.arxiv_2212_02855
