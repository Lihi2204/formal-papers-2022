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
public import Papers.arxiv_2212_02855.AppendixBridges
public import Papers.arxiv_2212_02855.SamplePathBridges

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2212_02855.PhaseCouplingBridges
import Papers.arxiv_2212_02855.VirtualConcentration
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical LP & Virtual MWU Counterexamples for Unscaled `w_{\max} > 1` (`lem:emp`, `lem:iMWU`)

This module constructs an explicit regular allocation instance `empCounterInstance` with
`50,000` resources (`Fin 50000`), uniform arrivals on `50,000` active customer types inside
`Fin 50001` (`nullCustomer = 0`), `c_i = 250`, `a_{\max} = 1`, `d_{\max} = 12500000`
(`tauBase = dMax = 12,500,000`), `w_{\max} = 12500000`, and `ξ = 1 / 250`, satisfying
`RepairedAssCap` (and hence `AssCap`), on which both the published additive upper bound of
Lemma `lem:emp` (`iMWU_v7.tex`, line 568 and proof line 887) and the published unscaled first
inequality of Lemma `lem:iMWU` (`iMWU_v7.tex`, line 582) fail at phase `q = 0`, `δ = 1 / 1000`:

- `empCounterInstance_isRegular`: full regularity witness.
- `empCounterInstance_repairedAssCap` and `empCounterInstance_assCap`: capacity assumption witness.
- `empCounterInstance_lpSVal`: `lpSVal = 12,500,000`.
- `lem_emp_paper_counterexample`:
  `2 * (1 / 1000) < pathMeasure.real {ω | hatLambdaStar 0 ω + epsA + epsB < lpSVal}`
  (with explicit probability `> 0.025 > 2 / 1000`).
- `lem_iMWU_paper_counterexample`: for every optimization oracle `κ` (`IsOptOracle κ`),
  `pathMeasure.real {ω | ∀ i, lpSVal - epsA - epsB - epsC - epsD ≤ (∑ s, ∑ j, p_j w) / N} <
  1 - 6 * (1 / 1000)` (failing with probability `> 0.015 > 6 / 1000`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

section EmpiricalCounterexample

private lemma real_log_lt_of_lt_exp_nat {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hpow : x < (2.7 : ℝ) ^ n) : Real.log x < (n : ℝ) := by
  rw [Real.log_lt_iff_lt_exp hx]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    x < (2.7 : ℝ) ^ n := hpow
    _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) he.le n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp

/-- Uniform arrival distribution over `50,000` active customer types `m.succ` inside `Fin 50001`
(zero mass on `0`). -/
noncomputable def empArrivalPMF : PMF (Fin 50001) :=
  PMF.ofFintype (fun j : Fin 50001 ↦
    if j = 0 then (0 : ℝ≥0∞) else ((1 / 50000 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fin.sum_univ_succ]
    simp only [↓reduceIte, Fin.succ_ne_zero, zero_add, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_eq_one]
    norm_num)

/-- Deterministic outcome assigning reward `12,500,000`, usage `1`, and duration `12,500,000` to
resource `m` and `0` to all other resources. -/
noncomputable def empOutcome (m : Fin 50000) : Outcome Unit (Fin 50000) :=
  (fun _ ↦ (12500000 : ℝ), fun i ↦ if i = m then (1 : ℝ) else 0,
    fun i ↦ if i = m then (12500000 : ℕ) else 0)

/-- 50,000-bin occupancy instance (`J = Fin 50001`, `dMax = 12,500,000`, `wMax = 12,500,000`)
witnessing failure of the unscaled additive bounds in `lem:emp` and `lem:iMWU` when `wMax > 1`. -/
noncomputable def empCounterInstance :
    AllocationInstance Unit (Fin 50000) (Fin 50001) (Fin 2) where
  nullCustomer := 0
  nullAction := 0
  capacity := fun _ ↦ (250 : ℝ)
  arrivalProb := empArrivalPMF
  outcomeDist j k :=
    if h : j ≠ 0 ∧ k = 1 then Measure.dirac (empOutcome (j.pred h.1))
    else Measure.dirac (0, 0, 0)
  wMax := (12500000 : ℝ)
  aMax := (1 : ℝ)
  dMax := 12500000

private lemma empArrivalPMF_zero : empArrivalPMF 0 = 0 := by simp [empArrivalPMF]

private lemma empArrivalPMF_succ (m : Fin 50000) :
    empArrivalPMF m.succ = ((1 / 50000 : ℝ≥0) : ℝ≥0∞) := by
  simp [empArrivalPMF, Fin.succ_ne_zero]

private lemma empArrivalPMF_succ_toReal (m : Fin 50000) :
    (empArrivalPMF m.succ).toReal = (1 / 50000 : ℝ) := by
  rw [empArrivalPMF_succ]; norm_num

@[simp] theorem empCounterInstance_wMax : empCounterInstance.wMax = 12500000 := rfl
@[simp] theorem empCounterInstance_aMax : empCounterInstance.aMax = 1 := rfl
@[simp] theorem empCounterInstance_dMax : empCounterInstance.dMax = 12500000 := rfl
@[simp] theorem empCounterInstance_capacity (i : Fin 50000) :
    empCounterInstance.capacity i = 250 := rfl

/-- Regularity witness for `empCounterInstance`. -/
instance empCounterInstance_isRegular : empCounterInstance.IsRegular where
  capacity_pos _ := by norm_num [empCounterInstance]
  outcomeDist_prob j k := by
    dsimp [empCounterInstance]; split_ifs <;> infer_instance
  wMax_nonneg := by norm_num [empCounterInstance]
  aMax_nonneg := by norm_num [empCounterInstance]
  nullCustomer_zero k := by simp [empCounterInstance]
  nullAction_zero j := by simp [empCounterInstance]
  reward_mem_Icc j k i := by
    dsimp [empCounterInstance, empOutcome]; split_ifs <;> simp
  usage_mem_Icc j k i := by
    dsimp only [empCounterInstance]
    split_ifs with h1
    · rw [ae_dirac_iff ((measurable_outcome_usage i) measurableSet_Icc)]
      dsimp only [empOutcome, Set.mem_Icc]
      by_cases hi : i = j.pred h1.1 <;> simp [hi]
    · simp
  duration_le j k i := by
    dsimp only [empCounterInstance]
    split_ifs with h1
    · refine (ae_dirac_iff ((measurable_outcome_duration i)
        (MeasurableSet.of_discrete (s := Set.Iic 12500000)))).mpr ?_
      dsimp only [empOutcome, Set.mem_Iic]
      by_cases hi : i = j.pred h1.1 <;> simp [hi]
    · simp

private lemma empCounter_expectedReward (j : Fin 50001) (k : Fin 2) :
    empCounterInstance.expectedReward () j k =
      if j ≠ 0 ∧ k = 1 then (12500000 : ℝ) else 0 := by
  rw [AllocationInstance.expectedReward_def]
  dsimp only [empCounterInstance]
  split_ifs with h
  · rw [integral_dirac' _ _ (measurable_outcome_reward ()).stronglyMeasurable]; rfl
  · rw [integral_dirac' _ _ (measurable_outcome_reward ()).stronglyMeasurable]; rfl

private lemma empCounter_expectedVolume (i : Fin 50000) (j : Fin 50001) (k : Fin 2) :
    empCounterInstance.expectedVolume i j k =
      if h : j ≠ 0 ∧ k = 1 then (if i = j.pred h.1 then (12500000 : ℝ) else 0) else 0 := by
  rw [AllocationInstance.expectedVolume_def]
  have hmeas : Measurable (fun u : Outcome Unit (Fin 50000) ↦ u.2.1 i * (u.2.2 i : ℝ)) :=
    (measurable_outcome_usage i).mul
      ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_outcome_duration i))
  dsimp only [empCounterInstance]
  split_ifs with h h2
  · rw [integral_dirac' _ _ hmeas.stronglyMeasurable]
    simp [empOutcome, h2]
  · rw [integral_dirac' _ _ hmeas.stronglyMeasurable]
    simp [empOutcome, h2]
  · change ∫ ω : Outcome Unit (Fin 50000), ω.2.1 i * (ω.2.2 i : ℝ) ∂Measure.dirac (0, 0, 0) = 0
    rw [integral_dirac' _ _ hmeas.stronglyMeasurable]; simp

private lemma empCounter_expectedVolume_succ (i m : Fin 50000) (k : Fin 2) :
    empCounterInstance.expectedVolume i m.succ k =
      if k = 1 ∧ i = m then (12500000 : ℝ) else 0 := by
  rw [empCounter_expectedVolume]
  by_cases hk : k = 1
  · subst hk; simp [Fin.succ_ne_zero]
  · simp [hk]

private lemma empCounter_cMin : empCounterInstance.cMin = 250 := by
  rw [AllocationInstance.cMin_def]
  exact le_antisymm
    ((Finset.inf'_le (empCounterInstance.capacity) (Finset.mem_univ (0 : Fin 50000))).trans_eq
      (empCounterInstance_capacity 0))
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦
      (empCounterInstance_capacity i).ge)

private lemma empCounter_vMax : empCounterInstance.vMax = 12500000 := by
  refine le_antisymm ?_ ?_
  · calc
      empCounterInstance.vMax ≤ empCounterInstance.aMax * (empCounterInstance.dMax : ℝ) :=
        empCounterInstance.vMax_le_aMax_mul_dMax
      _ = 12500000 := by norm_num [empCounterInstance]
  · have h := empCounterInstance.expectedVolume_le_vMax 0 ((0 : Fin 50000).succ) 1
    rwa [empCounter_expectedVolume_succ, ite_eq_left_iff.mpr fun h' ↦ (h' ⟨rfl, rfl⟩).elim] at h

private lemma empCounter_gamma : empCounterInstance.gamma = 12500000 := by
  rw [AllocationInstance.gamma_def, empCounter_vMax, empCounterInstance_wMax]; norm_num

private lemma empCounter_xi : empCounterInstance.xi = 1 / 250 := by
  rw [AllocationInstance.xi_def, empCounter_cMin, empCounterInstance_aMax]

private lemma empCounter_tauBase : empCounterInstance.tauBase = 12500000 := by
  norm_num [AllocationInstance.tauBase_def, empCounterInstance]

/-- Literal schedule consistency `tauBase = dMax = 12,500,000` on `empCounterInstance`. -/
theorem empCounterInstance_tauBase_eq_dMax :
    empCounterInstance.tauBase = empCounterInstance.dMax := by
  rw [empCounter_tauBase, empCounterInstance_dMax]

private lemma empCounter_phaseStart_zero : empCounterInstance.phaseStart 0 = 12500000 := by
  norm_num [AllocationInstance.phaseStart_def, empCounter_tauBase]

private lemma empCounter_phaseHalf_zero : empCounterInstance.phaseHalf 0 = 6250000 := by
  norm_num [AllocationInstance.phaseHalf_def, empCounter_tauBase]

/-- `empCounterInstance` satisfies the strengthened capacity assumption `RepairedAssCap` with
`ξ = 1 / 250` (`12 * ξ * log(50000 / ξ) < 12 * 17 / 250 < 1`). -/
theorem empCounterInstance_repairedAssCap : empCounterInstance.RepairedAssCap := by
  rw [AllocationInstance.repairedAssCap_def, empCounter_xi, Fintype.card_fin]
  refine ⟨by norm_num, ?_⟩
  have hlog : Real.log ((50000 : ℝ) / (1 / 250)) < (17 : ℕ) :=
    real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  norm_num at hlog ⊢
  linarith

/-- `empCounterInstance` satisfies the original capacity assumption `AssCap`. -/
theorem empCounterInstance_assCap : empCounterInstance.AssCap :=
  empCounterInstance_repairedAssCap.to_assCap

/-- Steady-state LP value `lpSVal = 12,500,000` on `empCounterInstance`. -/
theorem empCounterInstance_lpSVal : empCounterInstance.lpSVal = 12500000 := by
  refine le_antisymm (empCounterInstance.lpSVal_le_wMax.trans_eq empCounterInstance_wMax) ?_
  let y : Fin 50001 → Fin 2 → ℝ := fun j k ↦
    if j ≠ 0 then (if k = 1 then 1 else 0) else (if k = 0 then 1 else 0)
  have hy : empCounterInstance.IsLPSFeasible y := by
    refine ⟨fun j k ↦ by dsimp [y]; split_ifs <;> norm_num,
      fun j ↦ by rw [Fin.sum_univ_two]; dsimp [y]; split_ifs <;> norm_num, fun i ↦ ?_⟩
    rw [Fin.sum_univ_succ]
    have h0 : ∑ k : Fin 2, (empCounterInstance.arrivalProb 0).toReal *
        empCounterInstance.expectedVolume i 0 k * y 0 k = 0 := by
      simp [empCounterInstance, empArrivalPMF_zero]
    have hs : ∑ m : Fin 50000, ∑ k : Fin 2,
        (empCounterInstance.arrivalProb m.succ).toReal *
          empCounterInstance.expectedVolume i m.succ k * y m.succ k = 250 := by
      have hterm : ∀ m : Fin 50000, ∑ k : Fin 2,
          (empCounterInstance.arrivalProb m.succ).toReal *
            empCounterInstance.expectedVolume i m.succ k * y m.succ k =
          if m = i then (250 : ℝ) else 0 := fun m ↦ by
        rw [Fin.sum_univ_two]
        change (empArrivalPMF m.succ).toReal *
            empCounterInstance.expectedVolume i m.succ 0 * y m.succ 0 +
          (empArrivalPMF m.succ).toReal *
            empCounterInstance.expectedVolume i m.succ 1 * y m.succ 1 = _
        simp [empCounter_expectedVolume_succ, empArrivalPMF_succ_toReal, y, Fin.succ_ne_zero]
        by_cases hm : m = i
        · subst hm; simp; norm_num
        · simp [hm, Ne.symm hm]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h0, zero_add, hs, empCounterInstance_capacity]
  have hobj : empCounterInstance.lpSObj y = 12500000 := by
    rw [AllocationInstance.lpSObj_eq_lpRSObj, AllocationInstance.lpRSObj_def]
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (empCounterInstance.lpRSReward (fun j ↦ (empCounterInstance.arrivalProb j).toReal) y) =
        empCounterInstance.lpRSReward (fun j ↦ (empCounterInstance.arrivalProb j).toReal) y () :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ ()))
        ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun () _ ↦ le_rfl)
    rw [hinf, AllocationInstance.lpRSReward_def, Fin.sum_univ_succ]
    have h0 : ∑ k : Fin 2, (empCounterInstance.arrivalProb 0).toReal *
        empCounterInstance.expectedReward () 0 k * y 0 k = 0 := by
      simp [empCounterInstance, empArrivalPMF_zero]
    have hs : ∑ m : Fin 50000, ∑ k : Fin 2,
        (empCounterInstance.arrivalProb m.succ).toReal *
          empCounterInstance.expectedReward () m.succ k * y m.succ k = 12500000 := by
      have hterm : ∀ m : Fin 50000, ∑ k : Fin 2,
          (empCounterInstance.arrivalProb m.succ).toReal *
            empCounterInstance.expectedReward () m.succ k * y m.succ k = (250 : ℝ) := fun m ↦ by
        rw [Fin.sum_univ_two]
        change (empArrivalPMF m.succ).toReal *
            empCounterInstance.expectedReward () m.succ 0 * y m.succ 0 +
          (empArrivalPMF m.succ).toReal *
            empCounterInstance.expectedReward () m.succ 1 * y m.succ 1 = _
        simp [empCounter_expectedReward, empArrivalPMF_succ_toReal, y, Fin.succ_ne_zero]
        norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
    rw [h0, zero_add, hs]
  exact hobj ▸ empCounterInstance.lpSObj_le_lpSVal hy

private lemma empCounter_eps_bounds :
    empCounterInstance.epsA (1 / 1000) 0 < 2 ∧
    empCounterInstance.epsB (1 / 1000) 0 < 20000 ∧
    empCounterInstance.epsC (1 / 1000) 0 < 27000 ∧
    empCounterInstance.epsD (1 / 1000) 0 < 126000 := by
  have hlogA : Real.log ((Fintype.card (Fin 50000) : ℝ) / (1 / 1000 : ℝ)) < (18 : ℕ) := by
    rw [Fintype.card_fin]
    exact real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  norm_num at hlogA
  have hA : empCounterInstance.epsA (1 / 1000) 0 < 2 := by
    rw [AllocationInstance.epsA_def, empCounter_gamma, empCounter_cMin,
      empCounter_phaseStart_zero, Fintype.card_fin]
    norm_num
    have hrad : 2 * (12500000 : ℝ) / (250 * 12500000) *
        Real.log ((50000 : ℝ) / (1 / 1000 : ℝ)) < (0.4 : ℝ) ^ 2 := by nlinarith [hlogA]
    have hsq := (Real.sqrt_lt' (by norm_num)).mpr hrad
    have hlin : 4 * (12500000 : ℝ) / (250 * 12500000) *
        Real.log ((50000 : ℝ) / (1 / 1000 : ℝ)) < 0.3 := by norm_num at hlogA ⊢; linarith
    norm_num at hsq hlin ⊢
    linarith [hsq, hlin]
  have hlog1000 : Real.log ((1 : ℝ) / (1 / 1000 : ℝ)) < (7 : ℕ) :=
    real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  norm_num at hlog1000
  have hB : empCounterInstance.epsB (1 / 1000) 0 < 20000 := by
    rw [AllocationInstance.epsB_def, empCounterInstance_wMax, empCounter_phaseStart_zero,
      Fintype.card_unit]
    have hsq : Real.sqrt (Real.log ((1 : ℝ) / (1 / 1000 : ℝ)) / (12500000 : ℝ)) <
        (0.0008 : ℝ) := by
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      norm_num at hlog1000 ⊢; linarith
    norm_num at hsq ⊢; linarith
  have hC : empCounterInstance.epsC (1 / 1000) 0 < 27000 := by
    rw [AllocationInstance.epsC_def, empCounterInstance_wMax, empCounter_phaseStart_zero]
    have hsq : Real.sqrt (2 * Real.log (1 / (1 / 1000 : ℝ)) / (12500000 : ℝ)) <
        (0.00107 : ℝ) := by
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      norm_num at hlog1000 ⊢; linarith
    norm_num at hlog1000 hsq ⊢; linarith
  have hlogD : Real.log (((Fintype.card Unit + Fintype.card (Fin 50000) : ℕ) : ℝ) /
      (1 / 1000 : ℝ)) < (18 : ℕ) := by
    rw [Fintype.card_unit, Fintype.card_fin]
    exact real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  norm_num at hlogD
  have hD : empCounterInstance.epsD (1 / 1000) 0 < 126000 := by
    rw [AllocationInstance.epsD_def, empCounter_gamma, empCounter_phaseStart_zero,
      Fintype.card_unit, Fintype.card_fin]
    have hsq : Real.sqrt (Real.log (((1 + 50000 : ℕ) : ℝ) / (1 / 1000 : ℝ)) /
        (12500000 : ℝ)) < (0.00126 : ℝ) := by
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      norm_num at hlogD ⊢; linarith
    norm_num at hsq ⊢; linarith
  exact ⟨hA, hB, hC, hD⟩

private noncomputable def empBinErr (m : Fin 50000)
    (ω : SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2)) : ℝ :=
  ∑ t ∈ Finset.Ico 6250000 12500000,
    ((if arrivalRV t ω = m.succ then (1 : ℝ) else 0) - 1 / 50000)

private lemma ae_hatLambdaStar_eq_empBinErr :
    ∀ᵐ ω ∂empCounterInstance.pathMeasure,
      empCounterInstance.hatLambdaStar 0 ω =
        12500000 - ∑ m : Fin 50000, |empBinErr m ω| := by
  have hall : ∀ᵐ ω ∂empCounterInstance.pathMeasure,
      ∀ t ∈ Finset.Ico 6250000 12500000, arrivalRV t ω ≠ 0 := by
    refine (Filter.eventually_all_finset (Finset.Ico 6250000 12500000)).mpr fun t _ ↦ ?_
    have hnull : empCounterInstance.pathMeasure {ω | arrivalRV t ω = 0} = 0 := by
      change empCounterInstance.pathMeasure (arrivalRV t ⁻¹' {0}) = 0
      rw [← Measure.map_apply (measurable_arrivalRV t) MeasurableSet.of_discrete,
        empCounterInstance.map_arrivalRV t]
      change empArrivalPMF.toMeasure {0} = 0
      rw [empArrivalPMF.toMeasure_apply_singleton 0 MeasurableSet.of_discrete]
      exact empArrivalPMF_zero
    exact ae_iff.mpr (by simpa [ne_eq, not_not] using hnull)
  filter_upwards [hall] with ω hω
  have h0_emp : empCounterInstance.empiricalDist 0 ω 0 = 0 := by
    rw [empCounterInstance.empiricalDist_eq_ite 0 ω 0, empCounter_phaseHalf_zero,
      empCounter_phaseStart_zero]
    have hz : ∑ t ∈ Finset.Ico 6250000 12500000,
        (if arrivalRV t ω = 0 then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by simp [hω t ht]
    rw [hz]; simp
  have hsum_succ : ∑ m : Fin 50000, empCounterInstance.empiricalDist 0 ω m.succ = 1 := by
    have h1 := empCounterInstance.sum_empiricalDist_eq_one 0 ω
    rw [Fin.sum_univ_succ, h0_emp, zero_add] at h1
    exact h1
  have hmin_eq : ∀ m : Fin 50000,
      min (empCounterInstance.empiricalDist 0 ω m.succ) (1 / 50000 : ℝ) =
        (1 / 2 : ℝ) * (empCounterInstance.empiricalDist 0 ω m.succ + 1 / 50000 -
          |empCounterInstance.empiricalDist 0 ω m.succ - 1 / 50000|) := fun m ↦ by
    rcases le_total (empCounterInstance.empiricalDist 0 ω m.succ) (1 / 50000 : ℝ) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsum_min : 12500000 * ∑ m : Fin 50000,
        min (empCounterInstance.empiricalDist 0 ω m.succ) (1 / 50000 : ℝ) =
      12500000 - ∑ m : Fin 50000, |empBinErr m ω| := by
    simp_rw [hmin_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hsum_succ]
    have hconst : ∑ _m : Fin 50000, (1 / 50000 : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
    have habs_eq : ∀ m : Fin 50000,
        |empCounterInstance.empiricalDist 0 ω m.succ - 1 / 50000| =
          |empBinErr m ω| / 6250000 := fun m ↦ by
      have hd : empCounterInstance.empiricalDist 0 ω m.succ - 1 / 50000 =
          empBinErr m ω / 6250000 := by
        rw [empCounterInstance.empiricalDist_eq_ite 0 ω m.succ, empCounter_phaseHalf_zero,
          empCounter_phaseStart_zero, empBinErr]
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        norm_num; ring
      rw [hd, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6250000)]
    simp_rw [hconst, habs_eq, ← Finset.sum_div]
    ring
  rw [← hsum_min, AllocationInstance.hatLambdaStar_def]
  have hinf_eq : ∀ y : Fin 50001 → Fin 2 → ℝ,
      empCounterInstance.lpRSObj (empCounterInstance.empiricalDist 0 ω) y =
        empCounterInstance.lpRSReward (empCounterInstance.empiricalDist 0 ω) y () := fun y ↦
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ ()))
      ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun () _ ↦ le_rfl)
  refine le_antisymm ?_ ?_
  · refine empCounterInstance.lpRSVal_le_of_forall fun y hy ↦ ?_
    rw [hinf_eq y, AllocationInstance.lpRSReward_def, Fin.sum_univ_succ, Finset.mul_sum]
    have hz : ∑ k : Fin 2, empCounterInstance.empiricalDist 0 ω 0 *
        empCounterInstance.expectedReward () 0 k * y 0 k = 0 := by
      simp [empCounter_expectedReward]
    rw [hz, zero_add]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hrew0 : empCounterInstance.expectedReward () m.succ 0 = 0 := by
      rw [empCounter_expectedReward]; simp
    have hrew1 : empCounterInstance.expectedReward () m.succ 1 = 12500000 := by
      rw [empCounter_expectedReward]; simp [Fin.succ_ne_zero]
    rw [Fin.sum_univ_two, hrew0, hrew1]
    have hq_nn := empCounterInstance.empiricalDist_nonneg 0 ω m.succ
    have hy1 : y m.succ 1 ≤ 1 := (Finset.single_le_sum (fun k _ ↦ hy.1 m.succ k)
      (Finset.mem_univ 1)).trans (hy.2.1 m.succ)
    have hcap := hy.2.2 m
    rw [Fin.sum_univ_succ] at hcap
    have hc_le : empCounterInstance.empiricalDist 0 ω m.succ * 12500000 * y m.succ 1 ≤ 250 := by
      have hz0 : ∑ k : Fin 2, empCounterInstance.empiricalDist 0 ω 0 *
          empCounterInstance.expectedVolume m 0 k * y 0 k = 0 := by
        simp [empCounter_expectedVolume]
      have hsplit := Finset.add_sum_erase Finset.univ (fun n : Fin 50000 ↦ ∑ k : Fin 2,
          empCounterInstance.empiricalDist 0 ω n.succ *
            empCounterInstance.expectedVolume m n.succ k * y n.succ k) (Finset.mem_univ m)
      have hrem : 0 ≤ ∑ n ∈ Finset.univ.erase m, ∑ k : Fin 2,
          empCounterInstance.empiricalDist 0 ω n.succ *
            empCounterInstance.expectedVolume m n.succ k * y n.succ k :=
        Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg
          (empCounterInstance.empiricalDist_nonneg 0 ω _)
          (empCounterInstance.expectedVolume_nonneg m n.succ k)) (hy.1 _ _)
      have hm_t : ∑ k : Fin 2, empCounterInstance.empiricalDist 0 ω m.succ *
          empCounterInstance.expectedVolume m m.succ k * y m.succ k =
          empCounterInstance.empiricalDist 0 ω m.succ * 12500000 * y m.succ 1 := by
        rw [Fin.sum_univ_two]; simp [empCounter_expectedVolume_succ]
      rw [hz0, zero_add, ← hsplit, hm_t] at hcap
      linarith [empCounterInstance_capacity m]
    rcases le_total (empCounterInstance.empiricalDist 0 ω m.succ) (1 / 50000 : ℝ) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; linarith
  · let a : Fin 50000 → ℝ := fun m ↦
      if empCounterInstance.empiricalDist 0 ω m.succ ≤ 1 / 50000 then 1
      else (1 / 50000 : ℝ) / empCounterInstance.empiricalDist 0 ω m.succ
    let y : Fin 50001 → Fin 2 → ℝ := fun j k ↦
      if hj : j ≠ 0 then (if k = 1 then a (j.pred hj) else 1 - a (j.pred hj))
      else (if k = 0 then 1 else 0)
    have ha_mem : ∀ m : Fin 50000, a m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
      dsimp only [a]; split_ifs with h
      · exact ⟨zero_le_one, le_rfl⟩
      · have hpos : (1 / 50000 : ℝ) < empCounterInstance.empiricalDist 0 ω m.succ := not_le.mp h
        exact ⟨div_nonneg (by norm_num) (by linarith), (div_le_one (by linarith)).mpr hpos.le⟩
    have hqa : ∀ m : Fin 50000, empCounterInstance.empiricalDist 0 ω m.succ * a m =
        min (empCounterInstance.empiricalDist 0 ω m.succ) (1 / 50000 : ℝ) := fun m ↦ by
      dsimp only [a]; split_ifs with h
      · rw [mul_one, min_eq_left h]
      · have hpos : (1 / 50000 : ℝ) < empCounterInstance.empiricalDist 0 ω m.succ := not_le.mp h
        rw [mul_div_cancel₀ _ (by linarith), min_eq_right hpos.le]
    have hy_succ1 : ∀ m : Fin 50000, y m.succ 1 = a m := fun m ↦ by
      simp [y, Fin.succ_ne_zero]
    have hy : empCounterInstance.IsLPRSFeasible (empCounterInstance.empiricalDist 0 ω) y := by
      refine ⟨fun j k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [y]; split_ifs with hj hk
        · exact (ha_mem _).1
        · exact sub_nonneg.mpr (ha_mem _).2
        · norm_num
        · norm_num
      · rw [Fin.sum_univ_two]; dsimp only [y]
        by_cases hj : j ≠ 0
        · simp [hj]
        · simp [hj]
      · rw [Fin.sum_univ_succ]
        have hz0 : ∑ k : Fin 2, empCounterInstance.empiricalDist 0 ω 0 *
            empCounterInstance.expectedVolume i 0 k * y 0 k = 0 := by
          simp [empCounter_expectedVolume]
        have hterm : ∀ m : Fin 50000, ∑ k : Fin 2,
            empCounterInstance.empiricalDist 0 ω m.succ *
              empCounterInstance.expectedVolume i m.succ k * y m.succ k =
            if m = i then 12500000 * min (empCounterInstance.empiricalDist 0 ω m.succ)
              (1 / 50000 : ℝ) else 0 := fun m ↦ by
          have hv0 : empCounterInstance.expectedVolume i m.succ 0 = 0 := by
            rw [empCounter_expectedVolume_succ]; simp
          rw [Fin.sum_univ_two, hv0, hy_succ1 m]
          by_cases hm : m = i
          · subst hm
            have hv1 : empCounterInstance.expectedVolume m m.succ 1 = 12500000 := by
              rw [empCounter_expectedVolume_succ]; simp
            have hite : (if m = m then 12500000 * min (empCounterInstance.empiricalDist 0 ω m.succ)
                (1 / 50000 : ℝ) else 0) =
                12500000 * min (empCounterInstance.empiricalDist 0 ω m.succ) (1 / 50000 : ℝ) :=
              ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim
            rw [hv1, hite]
            calc
              empCounterInstance.empiricalDist 0 ω m.succ * 0 * y m.succ 0 +
                  empCounterInstance.empiricalDist 0 ω m.succ * 12500000 * a m =
                  12500000 * (empCounterInstance.empiricalDist 0 ω m.succ * a m) := by ring
              _ = 12500000 * min (empCounterInstance.empiricalDist 0 ω m.succ)
                    (1 / 50000 : ℝ) := by rw [hqa m]
          · simp [empCounter_expectedVolume_succ, Ne.symm hm, hm]
        rw [hz0, zero_add]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          empCounterInstance_capacity]
        have hmin_le : min (empCounterInstance.empiricalDist 0 ω i.succ) (1 / 50000 : ℝ) ≤
            1 / 50000 := min_le_right _ _
        linarith
    have hobj : empCounterInstance.lpRSObj (empCounterInstance.empiricalDist 0 ω) y =
        12500000 * ∑ m : Fin 50000,
          min (empCounterInstance.empiricalDist 0 ω m.succ) (1 / 50000 : ℝ) := by
      rw [hinf_eq y, AllocationInstance.lpRSReward_def, Fin.sum_univ_succ, Finset.mul_sum]
      have hz0 : ∑ k : Fin 2, empCounterInstance.empiricalDist 0 ω 0 *
          empCounterInstance.expectedReward () 0 k * y 0 k = 0 := by
        simp [empCounter_expectedReward]
      rw [hz0, zero_add]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hrew0 : empCounterInstance.expectedReward () m.succ 0 = 0 := by
        rw [empCounter_expectedReward]; simp
      have hrew1 : empCounterInstance.expectedReward () m.succ 1 = 12500000 := by
        rw [empCounter_expectedReward]; simp [Fin.succ_ne_zero]
      rw [Fin.sum_univ_two, hrew0, hrew1, hy_succ1 m]
      calc
        empCounterInstance.empiricalDist 0 ω m.succ * 0 * y m.succ 0 +
            empCounterInstance.empiricalDist 0 ω m.succ * 12500000 * a m =
            12500000 * (empCounterInstance.empiricalDist 0 ω m.succ * a m) := by ring
        _ = 12500000 * min (empCounterInstance.empiricalDist 0 ω m.succ) (1 / 50000 : ℝ) := by
            rw [hqa m]
    exact hobj ▸ empCounterInstance.lpRSObj_le_lpRSVal hy

private lemma empBinErr_moments (m : Fin 50000) :
    Measurable (empBinErr m) ∧
    Integrable (fun ω ↦ |empBinErr m ω|) empCounterInstance.pathMeasure ∧
    Integrable (fun ω ↦ empBinErr m ω ^ 2) empCounterInstance.pathMeasure ∧
    Integrable (fun ω ↦ empBinErr m ω ^ 4) empCounterInstance.pathMeasure ∧
    (5.7 : ℝ) ≤ ∫ ω, |empBinErr m ω| ∂empCounterInstance.pathMeasure ∧
    ∫ ω, empBinErr m ω ^ 2 ∂empCounterInstance.pathMeasure = 49999 / 400 := by
  let g : Fin 50001 → ℝ := fun j ↦ (if j = m.succ then (1 : ℝ) else 0) - 1 / 50000
  let X : ℕ → SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2) → ℝ :=
    fun t ω ↦ g (arrivalRV t ω)
  let s : Finset ℕ := Finset.Ico 6250000 12500000
  have hcard : s.card = 6250000 := by simp [s, Nat.card_Ico]
  have hX_meas : ∀ t, Measurable (X t) := fun t ↦
    (Measurable.of_discrete (f := g)).comp (measurable_arrivalRV t)
  have hZ_eq : empBinErr m = fun ω ↦ ∑ t ∈ s, X t ω := rfl
  have hZ_meas : Measurable (empBinErr m) := Finset.measurable_sum s fun t _ ↦ hX_meas t
  have hX_bdd : ∀ t ∈ s, ∀ᵐ ω ∂empCounterInstance.pathMeasure, |X t ω| ≤ 1 := fun t _ ↦
    ae_of_all _ fun ω ↦ by dsimp [X, g]; split_ifs <;> norm_num
  have hZ_bdd : ∀ ω, |empBinErr m ω| ≤ 6250000 := fun ω ↦ by
    calc
      |∑ t ∈ s, X t ω| ≤ ∑ t ∈ s, |X t ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ s, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by dsimp [X, g]; split_ifs <;> norm_num
      _ = 6250000 := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]; norm_num
  have hZ1_int : Integrable (fun ω ↦ |empBinErr m ω|) empCounterInstance.pathMeasure :=
    Integrable.of_bound (continuous_abs.measurable.comp hZ_meas).aestronglyMeasurable 6250000
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs, abs_abs] using hZ_bdd ω)
  have hZ2_int : Integrable (fun ω ↦ empBinErr m ω ^ 2) empCounterInstance.pathMeasure :=
    Integrable.of_bound (hZ_meas.pow_const 2).aestronglyMeasurable (6250000 ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd ω) 2)
  have hZ4_int : Integrable (fun ω ↦ empBinErr m ω ^ 4) empCounterInstance.pathMeasure :=
    Integrable.of_bound (hZ_meas.pow_const 4).aestronglyMeasurable (6250000 ^ 4)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h4 : empBinErr m ω ^ 4 = |empBinErr m ω| ^ 4 := by
          calc
            empBinErr m ω ^ 4 = (empBinErr m ω ^ 2) ^ 2 := by ring
            _ = (|empBinErr m ω| ^ 2) ^ 2 := by rw [sq_abs]
            _ = |empBinErr m ω| ^ 4 := by ring
        rw [h4]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd ω) 4)
  have hsum_fin : ∀ F : Fin 50001 → ℝ,
      ∑ j : Fin 50001, (empArrivalPMF j).toReal * F j =
        (1 / 50000 : ℝ) * F m.succ +
          ∑ n ∈ Finset.univ.erase m, (1 / 50000 : ℝ) * F n.succ := fun F ↦ by
    rw [Fin.sum_univ_succ, empArrivalPMF_zero, ENNReal.toReal_zero, zero_mul, zero_add,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
    simp only [empArrivalPMF_succ_toReal]
  have hcard_er : (Finset.univ.erase m : Finset (Fin 50000)).card = 49999 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
  have hmean : ∀ t ∈ s, ∫ ω, X t ω ∂empCounterInstance.pathMeasure = 0 := fun t _ ↦ by
    change ∫ ω, g (arrivalRV t ω) ∂empCounterInstance.pathMeasure = 0
    rw [empCounterInstance.integral_comp_arrivalRV t g]
    change ∑ j, (empArrivalPMF j).toReal * g j = 0
    rw [hsum_fin g]
    have he : ∑ n ∈ Finset.univ.erase m, (1 / 50000 : ℝ) * g n.succ =
        ∑ _n ∈ Finset.univ.erase m, (1 / 50000 : ℝ) * (-1 / 50000) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have hne : n.succ ≠ m.succ := Fin.succ_inj.not.mpr (Finset.mem_erase.mp hn).1
        simp [g, hne]; ring
    rw [he, Finset.sum_const, hcard_er, nsmul_eq_mul]; simp [g]; norm_num
  have hsq : ∀ t ∈ s, ∫ ω, X t ω ^ 2 ∂empCounterInstance.pathMeasure = 49999 / 2500000000 :=
    fun t _ ↦ by
      change ∫ ω, (fun j ↦ g j ^ 2) (arrivalRV t ω) ∂empCounterInstance.pathMeasure = _
      rw [empCounterInstance.integral_comp_arrivalRV t (fun j ↦ g j ^ 2)]
      change ∑ j, (empArrivalPMF j).toReal * g j ^ 2 = _
      rw [hsum_fin (fun j ↦ g j ^ 2)]
      have he : ∑ n ∈ Finset.univ.erase m, (1 / 50000 : ℝ) * g n.succ ^ 2 =
          ∑ _n ∈ Finset.univ.erase m, (1 / 50000 : ℝ) * (-1 / 50000) ^ 2 :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hne : n.succ ≠ m.succ := Fin.succ_inj.not.mpr (Finset.mem_erase.mp hn).1
          simp [g, hne]; ring
      rw [he, Finset.sum_const, hcard_er, nsmul_eq_mul]; simp [g]; norm_num
  have h4 : ∀ t ∈ s, ∫ ω, X t ω ^ 4 ∂empCounterInstance.pathMeasure ≤ 49999 / 2500000000 :=
    fun t _ ↦ by
      change ∫ ω, (fun j ↦ g j ^ 4) (arrivalRV t ω) ∂empCounterInstance.pathMeasure ≤ _
      rw [empCounterInstance.integral_comp_arrivalRV t (fun j ↦ g j ^ 4)]
      change ∑ j, (empArrivalPMF j).toReal * g j ^ 4 ≤ _
      rw [hsum_fin (fun j ↦ g j ^ 4)]
      have he : ∑ n ∈ Finset.univ.erase m, (1 / 50000 : ℝ) * g n.succ ^ 4 =
          ∑ _n ∈ Finset.univ.erase m, (1 / 50000 : ℝ) * (-1 / 50000) ^ 4 :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hne : n.succ ≠ m.succ := Fin.succ_inj.not.mpr (Finset.mem_erase.mp hn).1
          simp [g, hne]; ring
      rw [he, Finset.sum_const, hcard_er, nsmul_eq_mul]; simp [g]; norm_num
  have h_indep : iIndepFun X empCounterInstance.pathMeasure :=
    empCounterInstance.iIndepFun_comp_arrivalRV g
  have hE2 : ∫ ω, empBinErr m ω ^ 2 ∂empCounterInstance.pathMeasure = 49999 / 400 := by
    rw [hZ_eq, integral_sum_sq_eq_of_iIndepFun h_indep s (fun t _ ↦ hX_meas t) hX_bdd hmean,
      Finset.sum_congr rfl hsq, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have hE4 : ∫ ω, empBinErr m ω ^ 4 ∂empCounterInstance.pathMeasure ≤ 47000 := by
    have hpow := integral_sum_pow_four_le_of_iIndepFun h_indep s hX_meas hX_bdd hmean
    change ∫ ω, empBinErr m ω ^ 4 ∂empCounterInstance.pathMeasure ≤ _ at hpow
    have hs1 : ∑ t ∈ s, ∫ ω, X t ω ^ 4 ∂empCounterInstance.pathMeasure ≤ 125 := by
      calc
        ∑ t ∈ s, ∫ ω, X t ω ^ 4 ∂empCounterInstance.pathMeasure
          ≤ ∑ _t ∈ s, (49999 / 2500000000 : ℝ) := Finset.sum_le_sum h4
        _ = 49999 / 400 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
        _ ≤ 125 := by norm_num
    have hs2 : ∑ t ∈ s, ∫ ω, X t ω ^ 2 ∂empCounterInstance.pathMeasure = 49999 / 400 := by
      rw [Finset.sum_congr rfl hsq, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    rw [hs2] at hpow; linarith
  have hE1 : (5.7 : ℝ) ≤ ∫ ω, |empBinErr m ω| ∂empCounterInstance.pathMeasure := by
    have hpt : ∀ ω, 3 * empBinErr m ω ^ 2 ≤ 40 * |empBinErr m ω| + empBinErr m ω ^ 4 / 400 :=
      fun ω ↦ by
        have h := three_sq_le_two_abs_add_pow_four (s := 20) (by norm_num) (empBinErr m ω)
        norm_num at h; linarith
    have hsum_int : Integrable (fun ω ↦ 40 * |empBinErr m ω| + empBinErr m ω ^ 4 / 400)
        empCounterInstance.pathMeasure :=
      (hZ1_int.const_mul 40).add (hZ4_int.div_const 400)
    have hint := integral_mono (hZ2_int.const_mul 3) hsum_int hpt
    rw [integral_const_mul, integral_add (hZ1_int.const_mul 40) (hZ4_int.div_const 400),
      integral_const_mul, integral_div] at hint
    linarith
  exact ⟨hZ_meas, hZ1_int, hZ2_int, hZ4_int, hE1, hE2⟩

private lemma empTotalBinErr_tail_probs :
    let Y := fun ω ↦ ∑ m : Fin 50000, |empBinErr m ω|
    (0.025 : ℝ) < empCounterInstance.pathMeasure.real {ω | 195000 < Y ω} ∧
    empCounterInstance.pathMeasure.real {ω | 6000000 ≤ Y ω} < 0.009 := by
  intro Y
  have hm_all : ∀ m : Fin 50000,
      Measurable (empBinErr m) ∧
      Integrable (fun ω ↦ |empBinErr m ω|) empCounterInstance.pathMeasure ∧
      Integrable (fun ω ↦ empBinErr m ω ^ 2) empCounterInstance.pathMeasure ∧
      (5.7 : ℝ) ≤ ∫ ω, |empBinErr m ω| ∂empCounterInstance.pathMeasure ∧
      ∫ ω, empBinErr m ω ^ 2 ∂empCounterInstance.pathMeasure = 49999 / 400 := fun m ↦
    let h := empBinErr_moments m
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hY_int : Integrable Y empCounterInstance.pathMeasure :=
    integrable_finsetSum Finset.univ fun m _ ↦ (hm_all m).2.1
  have hY_sq_le : ∀ ω, Y ω ^ 2 ≤ (50000 : ℝ) * ∑ m : Fin 50000, empBinErr m ω ^ 2 := fun ω ↦ by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 50000)))
      (f := fun m ↦ |empBinErr m ω|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
    exact hcs
  have hY_meas : Measurable Y :=
    Finset.measurable_sum Finset.univ fun m _ ↦ continuous_abs.measurable.comp (hm_all m).1
  have hsum2_int : Integrable (fun ω ↦ (50000 : ℝ) * ∑ m : Fin 50000, empBinErr m ω ^ 2)
      empCounterInstance.pathMeasure :=
    (integrable_finsetSum Finset.univ fun m _ ↦ (hm_all m).2.2.1).const_mul 50000
  have hY_sq_int : Integrable (fun ω ↦ Y ω ^ 2) empCounterInstance.pathMeasure :=
    hsum2_int.mono (hY_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact hY_sq_le ω)
  have hY_mean : (285000 : ℝ) ≤ ∫ ω, Y ω ∂empCounterInstance.pathMeasure := by
    rw [show (∫ ω, Y ω ∂empCounterInstance.pathMeasure) =
        ∑ m : Fin 50000, ∫ ω, |empBinErr m ω| ∂empCounterInstance.pathMeasure from
      integral_finsetSum Finset.univ fun m _ ↦ (hm_all m).2.1]
    calc
      (285000 : ℝ) = ∑ _m : Fin 50000, (5.7 : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
      _ ≤ ∑ m : Fin 50000, ∫ ω, |empBinErr m ω| ∂empCounterInstance.pathMeasure :=
        Finset.sum_le_sum fun m _ ↦ (hm_all m).2.2.2.1
  have hY2_le : ∫ ω, Y ω ^ 2 ∂empCounterInstance.pathMeasure ≤ 312493750000 := by
    calc
      ∫ ω, Y ω ^ 2 ∂empCounterInstance.pathMeasure
        ≤ ∫ ω, (50000 : ℝ) * ∑ m : Fin 50000, empBinErr m ω ^ 2
            ∂empCounterInstance.pathMeasure := integral_mono hY_sq_int hsum2_int hY_sq_le
      _ = 50000 * ∑ m : Fin 50000, ∫ ω, empBinErr m ω ^ 2 ∂empCounterInstance.pathMeasure := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ (hm_all m).2.2.1]
      _ = 312493750000 := by
          simp_rw [fun m ↦ (hm_all m).2.2.2.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          norm_num
  have hY2_pos : 0 < ∫ ω, Y ω ^ 2 ∂empCounterInstance.pathMeasure := by
    have hmean_pos : 0 < ∫ ω, Y ω ∂empCounterInstance.pathMeasure := by linarith
    by_contra hnp
    have hz : ∫ ω, Y ω ^ 2 ∂empCounterInstance.pathMeasure = 0 :=
      le_antisymm (not_lt.mp hnp) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae0 : ∀ᵐ ω ∂empCounterInstance.pathMeasure, Y ω ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hY_sq_int).mp hz
    have hmi0 : ∫ ω, Y ω ∂empCounterInstance.pathMeasure = 0 :=
      integral_eq_zero_of_ae (hae0.mono fun _ h ↦ sq_eq_zero_iff.mp h)
    linarith
  have hpz := paley_zygmund_second_moment_prob hY_int hY_sq_int
    (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (θ := 195000)
    (by norm_num) (by linarith) hY2_pos
  have hlb : (0.025 : ℝ) < empCounterInstance.pathMeasure.real {ω | 195000 < Y ω} := by
    have hnum : ((285000 : ℝ) - 195000) ^ 2 / 312493750000 ≤
        (∫ ω, Y ω ∂empCounterInstance.pathMeasure - 195000) ^ 2 /
          ∫ ω, Y ω ^ 2 ∂empCounterInstance.pathMeasure :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by norm_num) (by linarith) 2) hY2_pos hY2_le
    have hnum_gt : (0.025 : ℝ) < ((285000 : ℝ) - 195000) ^ 2 / 312493750000 := by norm_num
    linarith
  have hub : empCounterInstance.pathMeasure.real {ω | 6000000 ≤ Y ω} < 0.009 := by
    let E6 : Set (SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2)) := {ω | 6000000 ≤ Y ω}
    have hmeasE : MeasurableSet E6 := hY_meas measurableSet_Ici
    have hind_le : ∀ ω, (6000000 : ℝ) ^ 2 *
        E6.indicator (fun _ ↦ (1 : ℝ)) ω ≤ Y ω ^ 2 := fun ω ↦ by
      by_cases h : ω ∈ E6
      · rw [Set.indicator_of_mem h, mul_one]
        exact pow_le_pow_left₀ (by norm_num) h 2
      · rw [Set.indicator_of_notMem h, mul_zero]; exact sq_nonneg _
    have hint_ind : Integrable (fun ω ↦ (6000000 : ℝ) ^ 2 * E6.indicator (fun _ ↦ (1 : ℝ)) ω)
        empCounterInstance.pathMeasure :=
      ((integrable_const (1 : ℝ)).indicator hmeasE).const_mul _
    have hm := integral_mono hint_ind hY_sq_int hind_le
    change (∫ ω, (6000000 : ℝ) ^ 2 * E6.indicator (1 : SamplePath Unit (Fin 50000) (Fin 50001)
      (Fin 2) → ℝ) ω ∂empCounterInstance.pathMeasure) ≤ _ at hm
    rw [integral_const_mul, integral_indicator_one hmeasE] at hm
    have hdiv : empCounterInstance.pathMeasure.real E6 ≤ 312493750000 / (6000000 : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact hdiv.trans_lt (by norm_num)
  exact ⟨hlb, hub⟩

/-- **Erratum 1 counterexample (`lem:emp`, `iMWU_v7.tex`, lines 568 and 887)**:
At `q = 0`, `δ = 1 / 1000`, `empCounterInstance` satisfies `IsRegular` and `RepairedAssCap`
(`ξ = 1 / 250`, `dMax = tauBase = 12,500,000`), yet the probability that
`\lambda_* > \hat{\lambda}_*^{(0)} + \epsilon_A^{(0)} + \epsilon_B^{(0)}`
exceeds `0.025 > 2 / 1000 = 2 * δ`. -/
theorem lem_emp_paper_counterexample :
    (2 * (1 / 1000 : ℝ)) < empCounterInstance.pathMeasure.real
      {ω : SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2) |
        empCounterInstance.hatLambdaStar 0 ω + empCounterInstance.epsA (1 / 1000) 0 +
          empCounterInstance.epsB (1 / 1000) 0 < empCounterInstance.lpSVal} := by
  let Y := fun ω ↦ ∑ m : Fin 50000, |empBinErr m ω|
  have htail := empTotalBinErr_tail_probs.1
  obtain ⟨hepsA, hepsB, _, _⟩ := empCounter_eps_bounds
  have hlp := empCounterInstance_lpSVal
  let bad := {ω | empCounterInstance.hatLambdaStar 0 ω + empCounterInstance.epsA (1 / 1000) 0 +
    empCounterInstance.epsB (1 / 1000) 0 < empCounterInstance.lpSVal}
  have hsub_ae : ∀ᵐ ω ∂empCounterInstance.pathMeasure, (195000 < Y ω → ω ∈ bad) := by
    filter_upwards [ae_hatLambdaStar_eq_empBinErr] with ω hω hY
    change empCounterInstance.hatLambdaStar 0 ω + empCounterInstance.epsA (1 / 1000) 0 +
      empCounterInstance.epsB (1 / 1000) 0 < empCounterInstance.lpSVal
    linarith
  have hnull : empCounterInstance.pathMeasure ({ω | 195000 < Y ω} \ bad) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hsub_ae)
    intro ω hω h
    exact hω.2 (h hω.1)
  have hdiff_sub : {ω | 195000 < Y ω} ⊆ ({ω | 195000 < Y ω} ∩ bad) ∪
      ({ω | 195000 < Y ω} \ bad) := fun ω hω ↦
    if hb : ω ∈ bad then Or.inl ⟨hω, hb⟩ else Or.inr ⟨hω, hb⟩
  have hm1 := (measureReal_mono hdiff_sub).trans
    (measureReal_union_le (μ := empCounterInstance.pathMeasure) _ _)
  have hn0 : empCounterInstance.pathMeasure.real ({ω | 195000 < Y ω} \ bad) = 0 := by
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hm2 : empCounterInstance.pathMeasure.real ({ω | 195000 < Y ω} ∩ bad) ≤
      empCounterInstance.pathMeasure.real bad := measureReal_mono Set.inter_subset_right
  linarith

/-- Deterministic Virtual MWU reward cap on `empCounterInstance`: whenever
`0 ≤ hatLambdaStar 0 ω - epsC (1 / 1000) 0`, the realized virtual reward average over
`[0, phaseHalf 0)` cannot exceed `hatLambdaStar 0 ω - epsC (1 / 1000) 0 + 252`. -/
private lemma empCounter_virtual_realized_reward_le
    {κ : PMF (Unit ⊕ Fin 50000) → Fin 50001 → Fin 2} (hκ : empCounterInstance.IsOptOracle κ)
    (ω : SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2))
    (htar_nn : 0 ≤ empCounterInstance.hatLambdaStar 0 ω - empCounterInstance.epsC (1 / 1000) 0) :
    (∑ s ∈ Finset.range (empCounterInstance.phaseHalf 0),
        empCounterInstance.expectedReward () (arrivalRV s ω)
          (empCounterInstance.virtualAction κ (1 / 1000) 0 ω s)) /
        (empCounterInstance.phaseHalf 0 : ℝ) ≤
      empCounterInstance.hatLambdaStar 0 ω - empCounterInstance.epsC (1 / 1000) 0 + 252 := by
  set δ : ℝ := 1 / 1000
  set N : ℕ := empCounterInstance.phaseHalf 0
  have hN_eq : N = 6250000 := empCounter_phaseHalf_zero
  set target : ℝ := empCounterInstance.hatLambdaStar 0 ω - empCounterInstance.epsC δ 0
  let ℓ := empCounterInstance.virtualLoss κ δ 0 ω
  have h_inr_le : ∀ s ≤ N, ∀ m : Fin 50000, cumExpertLoss ℓ s (.inr m) ≤ (N : ℝ) * 250 := by
    intro s hs m
    have hstep : ∀ r ∈ Finset.range s, ℓ r (.inr m) ≤ 250 := fun r _ ↦ by
      change empCounterInstance.virtualLoss κ δ 0 ω r (.inr m) ≤ 250
      rw [empCounterInstance.virtualLoss_inr, empCounterInstance_capacity, empCounter_vMax]
      have hv := empCounterInstance.expectedVolume_nonneg m (arrivalRV r ω)
        (empCounterInstance.virtualAction κ δ 0 ω r)
      have hm : min (250 : ℝ) 12500000 = 250 := by norm_num
      linarith
    calc
      cumExpertLoss ℓ s (.inr m) = ∑ r ∈ Finset.range s, ℓ r (.inr m) := cumExpertLoss_def _ _ _
      _ ≤ ∑ _r ∈ Finset.range s, (250 : ℝ) := Finset.sum_le_sum hstep
      _ = (s : ℝ) * 250 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N : ℝ) * 250 := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by norm_num)
  have h_inl_le : ∀ s ≤ N, cumExpertLoss ℓ s (.inl ()) ≤ (N : ℝ) * 250 + 12500000 := by
    intro s hs
    induction s with
    | zero => rw [cumExpertLoss_zero, hN_eq]; norm_num
    | succ r ih =>
      have hr_le : r ≤ N := Nat.le_of_succ_le hs
      rw [cumExpertLoss_succ]
      rcases le_or_gt (cumExpertLoss ℓ r (.inl ())) ((N : ℝ) * 250) with hle | hgt
      · have hstep : ℓ r (.inl ()) ≤ 12500000 := by
          change empCounterInstance.virtualLoss κ δ 0 ω r (.inl ()) ≤ 12500000
          rw [empCounterInstance.virtualLoss_inl]
          have hw := (empCounterInstance.expectedReward_mem_Icc () (arrivalRV r ω)
            (empCounterInstance.virtualAction κ δ 0 ω r)).2
          rw [empCounterInstance_wMax] at hw
          linarith [htar_nn]
        linarith
      · have hrew0 : empCounterInstance.expectedReward () (arrivalRV r ω)
            (empCounterInstance.virtualAction κ δ 0 ω r) = 0 := by
          by_cases hj0 : arrivalRV r ω = 0
          · rw [empCounter_expectedReward]; simp [hj0]
          · let m : Fin 50000 := (arrivalRV r ω).pred hj0
            have hj_eq : arrivalRV r ω = m.succ := (Fin.succ_pred _ hj0).symm
            let θ := empCounterInstance.virtualWeight κ δ 0 ω r
            have hγ : 0 < empCounterInstance.gamma := by rw [empCounter_gamma]; norm_num
            have hθ_eq := empCounterInstance.virtualWeight_eq_scheduledHedgeForecaster κ δ 0 ω hγ r
            have hrate_pos : 0 < anytimeHedgeRate (Fintype.card (Unit ⊕ Fin 50000))
                empCounterInstance.gamma r := by
              refine anytimeHedgeRate_pos ?_ hγ r
              rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega
            have hθ_lt : (θ (.inl ())).toReal < (θ (.inr m)).toReal := by
              dsimp only [θ]
              rw [hθ_eq, toReal_scheduledHedgeForecaster_apply,
                toReal_scheduledHedgeForecaster_apply, hedgeWeight_def, hedgeWeight_def,
                toReal_uniformPMF_apply, toReal_uniformPMF_apply]
              have hu_pos : (0 : ℝ) < (uniformPMF (Unit ⊕ Fin 50000) (Sum.inl ())).toReal := by
                rw [toReal_uniformPMF_apply, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
                norm_num
              let rate := anytimeHedgeRate (Fintype.card (Unit ⊕ Fin 50000))
                empCounterInstance.gamma r
              have hden : 0 < ∑ e : Unit ⊕ Fin 50000,
                  (uniformPMF (Unit ⊕ Fin 50000) e).toReal *
                    Real.exp (-rate * cumExpertLoss ℓ r e) :=
                Finset.sum_pos' (fun e _ ↦ mul_nonneg ENNReal.toReal_nonneg
                  (Real.exp_pos (-rate * cumExpertLoss ℓ r e)).le)
                  ⟨Sum.inl (), Finset.mem_univ _,
                    mul_pos hu_pos (Real.exp_pos (-rate * cumExpertLoss ℓ r (Sum.inl ())))⟩
              refine div_lt_div_of_pos_right ?_ hden
              have hinv_pos : (0 : ℝ) < (Fintype.card (Unit ⊕ Fin 50000) : ℝ)⁻¹ := by
                rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; norm_num
              refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hinv_pos
              have hm_le := h_inr_le r hr_le m
              dsimp only [rate, ℓ] at hrate_pos hm_le hgt ⊢
              nlinarith
            have hopt := hκ θ m.succ 0
            have hact0 : κ θ m.succ = 0 := by
              by_contra hne0
              have hact1 : κ θ m.succ = 1 := by
                rcases Fin.exists_fin_two.mp ⟨κ θ m.succ, rfl⟩ with h0 | h1
                · exact (hne0 h0).elim
                · exact h1
              rw [hact1] at hopt
              have h0_obj : ∑ i : Unit, (θ (.inl i)).toReal *
                    empCounterInstance.expectedReward i m.succ 0 -
                  ∑ i : Fin 50000, (θ (.inr i)).toReal *
                    empCounterInstance.expectedVolume i m.succ 0 = 0 := by
                simp [empCounter_expectedReward, empCounter_expectedVolume_succ]
              have h1_obj : ∑ i : Unit, (θ (.inl i)).toReal *
                    empCounterInstance.expectedReward i m.succ 1 -
                  ∑ i : Fin 50000, (θ (.inr i)).toReal *
                    empCounterInstance.expectedVolume i m.succ 1 =
                  12500000 * ((θ (.inl ())).toReal - (θ (.inr m)).toReal) := by
                rw [Fintype.sum_unique]
                have hsum_v : ∑ i : Fin 50000, (θ (.inr i)).toReal *
                    empCounterInstance.expectedVolume i m.succ 1 =
                    (θ (.inr m)).toReal * 12500000 := by
                  rw [Finset.sum_eq_single m]
                  · simp [empCounter_expectedVolume_succ]
                  · intro i _ hne; simp [empCounter_expectedVolume_succ, hne]
                  · intro hm'; exact (hm' (Finset.mem_univ m)).elim
                rw [hsum_v, empCounter_expectedReward]
                simp [Fin.succ_ne_zero]; ring
              rw [h0_obj, h1_obj] at hopt
              linarith
            rw [AllocationInstance.virtualAction_def, hj_eq, hact0, empCounter_expectedReward]
            simp
        have hstep_le : ℓ r (.inl ()) ≤ 0 := by
          change empCounterInstance.virtualLoss κ δ 0 ω r (.inl ()) ≤ 0
          rw [empCounterInstance.virtualLoss_inl, hrew0]
          linarith [htar_nn]
        linarith [ih hr_le]
  have hfin := h_inl_le N le_rfl
  have hcum_eq : cumExpertLoss ℓ N (.inl ()) =
      (∑ s ∈ Finset.range N, empCounterInstance.expectedReward () (arrivalRV s ω)
        (empCounterInstance.virtualAction κ δ 0 ω s)) - (N : ℝ) * target := by
    rw [cumExpertLoss_def]
    have hpt : ∀ s, ℓ s (.inl ()) = empCounterInstance.expectedReward () (arrivalRV s ω)
        (empCounterInstance.virtualAction κ δ 0 ω s) - target := fun s ↦
      empCounterInstance.virtualLoss_inl κ δ 0 ω s ()
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hcum_eq] at hfin
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_eq]; norm_num
  rw [div_le_iff₀ hN_pos]
  rw [hN_eq] at hfin ⊢
  norm_num at hfin ⊢
  linarith

/-- **Erratum 1 propagation counterexample (`lem:iMWU`, `iMWU_v7.tex`, line 582)**:
At `q = 0`, `δ = 1 / 1000`, on the regular `RepairedAssCap` instance `empCounterInstance`
(`wMax = 12,500,000 > 1`, `dMax = tauBase = 12,500,000`), for **every** optimization oracle `κ`
(`IsOptOracle κ`), the literal unscaled first inequality of Lemma 4 holds with probability strictly
less than `1 - 6 * δ` (failing with probability `> 0.015 > 0.006 = 6 * δ`). -/
theorem lem_iMWU_paper_counterexample
    {κ : PMF (Unit ⊕ Fin 50000) → Fin 50001 → Fin 2} (hκ : empCounterInstance.IsOptOracle κ) :
    let δ : ℝ := 1 / 1000
    empCounterInstance.pathMeasure.real
      {ω : SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2) | ∀ i : Unit,
        empCounterInstance.lpSVal - empCounterInstance.epsA δ 0 -
          empCounterInstance.epsB δ 0 - empCounterInstance.epsC δ 0 -
          empCounterInstance.epsD δ 0 ≤
        (∑ s : Fin (empCounterInstance.phaseHalf 0), ∑ j : Fin 50001,
          (empCounterInstance.arrivalProb j).toReal *
            empCounterInstance.expectedReward i j
              (κ (empCounterInstance.virtualWeight κ δ 0 ω s.1) j)) /
          (empCounterInstance.phaseHalf 0 : ℝ)} <
      1 - 6 * δ := by
  intro δ
  let Y := fun ω ↦ ∑ m : Fin 50000, |empBinErr m ω|
  obtain ⟨hY_gt, hY_ge6⟩ := empTotalBinErr_tail_probs
  obtain ⟨hepsA, hepsB, hepsC, hepsD⟩ := empCounter_eps_bounds
  have hlp := empCounterInstance_lpSVal
  have hconc := empCounterInstance.conc_virtualAction_avg_lower κ δ
    (δ' := δ) (by norm_num : (0 : ℝ) < δ) (by norm_num : δ ≤ 1) 0
    (empCounterInstance.expectedReward ())
    (fun j k ↦ ⟨empCounterInstance.expectedReward_nonneg () j k,
      empCounterInstance.expectedReward_le_gamma () j k⟩)
  have herr_lt : empCounterInstance.gamma *
      Real.sqrt (Real.log (1 / δ) / (empCounterInstance.phaseStart 0 : ℝ)) < 10000 := by
    rw [empCounter_gamma, empCounter_phaseStart_zero]
    have hlog : Real.log ((1 : ℝ) / δ) < (7 : ℕ) := by
      dsimp [δ]; exact real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
    norm_num at hlog
    have hsq : Real.sqrt (Real.log (1 / δ) / (12500000 : ℝ)) < (0.0008 : ℝ) := by
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      dsimp [δ] at hlog ⊢; norm_num at hlog ⊢; linarith
    linarith
  let fAvg : SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2) → ℝ := fun ω ↦
    (∑ s ∈ Finset.range (empCounterInstance.phaseHalf 0), ∑ j : Fin 50001,
      (empCounterInstance.arrivalProb j).toReal *
        empCounterInstance.expectedReward () j
          (κ (empCounterInstance.virtualWeight κ δ 0 ω s) j)) /
      (empCounterInstance.phaseHalf 0 : ℝ)
  let Good := {ω : SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2) | ∀ i : Unit,
    empCounterInstance.lpSVal - empCounterInstance.epsA δ 0 -
      empCounterInstance.epsB δ 0 - empCounterInstance.epsC δ 0 -
      empCounterInstance.epsD δ 0 ≤
    (∑ s : Fin (empCounterInstance.phaseHalf 0), ∑ j : Fin 50001,
      (empCounterInstance.arrivalProb j).toReal *
        empCounterInstance.expectedReward i j
          (κ (empCounterInstance.virtualWeight κ δ 0 ω s.1) j)) /
      (empCounterInstance.phaseHalf 0 : ℝ)}
  let OscBad := {ω : SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2) |
    (∑ s ∈ Finset.range (empCounterInstance.phaseHalf 0),
        empCounterInstance.expectedReward () (arrivalRV s ω)
          (empCounterInstance.virtualAction κ δ 0 ω s)) /
      (empCounterInstance.phaseHalf 0 : ℝ) <
    fAvg ω - empCounterInstance.gamma *
      Real.sqrt (Real.log (1 / δ) / (empCounterInstance.phaseStart 0 : ℝ))}
  let NullEq := {ω : SamplePath Unit (Fin 50000) (Fin 50001) (Fin 2) |
    empCounterInstance.hatLambdaStar 0 ω ≠ 12500000 - Y ω}
  have hNullEq_zero : empCounterInstance.pathMeasure.real NullEq = 0 := by
    have h0 : empCounterInstance.pathMeasure NullEq = 0 := ae_iff.mp ae_hatLambdaStar_eq_empBinErr
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hGood_meas : MeasurableSet Good := by
    let P : (Fin (empCounterInstance.phaseStart 0) → Fin 50001) → Prop := fun arr ↦ ∀ i : Unit,
      empCounterInstance.lpSVal - empCounterInstance.epsA δ 0 -
        empCounterInstance.epsB δ 0 - empCounterInstance.epsC δ 0 -
        empCounterInstance.epsD δ 0 ≤
      (∑ s : Fin (empCounterInstance.phaseHalf 0), ∑ j : Fin 50001,
        (empCounterInstance.arrivalProb j).toReal *
          empCounterInstance.expectedReward i j
            (κ (empCounterInstance.virtualWeight κ δ 0
              (empCounterInstance.phasePrefixPad 0 arr) s.1) j)) /
        (empCounterInstance.phaseHalf 0 : ℝ)
    classical
    have heq : Good = (fun ω ↦ decide (P (empCounterInstance.phasePrefixArr 0 ω))) ⁻¹' {true} := by
      ext ω; simp only [Good, P, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        decide_eq_true_eq]
      refine forall_congr' fun i ↦ ?_
      have hsum : ∀ s : Fin (empCounterInstance.phaseHalf 0),
          empCounterInstance.virtualWeight κ δ 0 ω s.1 =
          empCounterInstance.virtualWeight κ δ 0
            (empCounterInstance.phasePrefixPad 0 (empCounterInstance.phasePrefixArr 0 ω)) s.1 :=
        fun s ↦ empCounterInstance.virtualWeight_eq_phasePrefixPad κ δ 0 s.1 s.isLt.le ω
      simp_rw [hsum]
    have hm_arr : Measurable (empCounterInstance.phasePrefixArr 0) := by
      rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun r ↦ ?_
      rw [MeasurableSpace.comap_comp]
      exact (measurable_arrivalRV r.1).comap_le
    rw [heq]
    exact ((Measurable.of_discrete (f := fun arr ↦ decide (P arr))).comp hm_arr)
      MeasurableSet.of_discrete
  have hsub : {ω | 195000 < Y ω} ⊆ Goodᶜ ∪ {ω | 6000000 ≤ Y ω} ∪ OscBad ∪ NullEq := by
    intro ω hω
    by_cases hg : ω ∈ Good
    swap; · exact Or.inl (Or.inl (Or.inl hg))
    by_cases h6 : 6000000 ≤ Y ω
    · exact Or.inl (Or.inl (Or.inr h6))
    by_cases hosc : ω ∈ OscBad
    · exact Or.inl (Or.inr hosc)
    by_cases hneq : ω ∈ NullEq
    · exact Or.inr hneq
    exfalso
    have hY_gt195 : 195000 < Y ω := hω
    have hhat : empCounterInstance.hatLambdaStar 0 ω = 12500000 - Y ω := not_not.mp hneq
    have hY_lt6 : Y ω < 6000000 := not_le.mp h6
    have htar_nn : 0 ≤ empCounterInstance.hatLambdaStar 0 ω - empCounterInstance.epsC δ 0 := by
      dsimp [δ] at hepsC ⊢; linarith
    have hcap_r := empCounter_virtual_realized_reward_le hκ ω htar_nn
    have hnot_lt : fAvg ω - empCounterInstance.gamma *
        Real.sqrt (Real.log (1 / δ) / (empCounterInstance.phaseStart 0 : ℝ)) ≤
      (∑ s ∈ Finset.range (empCounterInstance.phaseHalf 0),
        empCounterInstance.expectedReward () (arrivalRV s ω)
          (empCounterInstance.virtualAction κ δ 0 ω s)) /
        (empCounterInstance.phaseHalf 0 : ℝ) := not_lt.mp hosc
    have hg0 : empCounterInstance.lpSVal - empCounterInstance.epsA δ 0 -
        empCounterInstance.epsB δ 0 - empCounterInstance.epsC δ 0 -
        empCounterInstance.epsD δ 0 ≤ fAvg ω := by
      have h0 := hg ()
      have hfin_sum := Fin.sum_univ_eq_sum_range (fun s ↦ ∑ j : Fin 50001,
        (empCounterInstance.arrivalProb j).toReal *
          empCounterInstance.expectedReward () j
            (κ (empCounterInstance.virtualWeight κ δ 0 ω s) j))
        (empCounterInstance.phaseHalf 0)
      rwa [hfin_sum] at h0
    have hLHS : 12326998 < empCounterInstance.lpSVal - empCounterInstance.epsA δ 0 -
        empCounterInstance.epsB δ 0 - empCounterInstance.epsC δ 0 -
        empCounterInstance.epsD δ 0 := by
      rw [hlp]; dsimp [δ]; linarith
    have hεC_nn : 0 ≤ empCounterInstance.epsC (1 / 1000) 0 :=
      empCounterInstance.epsC_nonneg (by norm_num) (by norm_num) 0
    have hRHS : fAvg ω < 12315252 := by
      dsimp [δ] at hg0 hnot_lt herr_lt ⊢
      linarith
    linarith
  have hm1 := (measureReal_mono hsub).trans
    (measureReal_union_le (μ := empCounterInstance.pathMeasure) _ _)
  have hm2 := measureReal_union_le (μ := empCounterInstance.pathMeasure)
    (Goodᶜ ∪ {ω | 6000000 ≤ Y ω}) OscBad
  have hm3 := measureReal_union_le (μ := empCounterInstance.pathMeasure)
    Goodᶜ {ω | 6000000 ≤ Y ω}
  have hcompl : empCounterInstance.pathMeasure.real Goodᶜ =
      1 - empCounterInstance.pathMeasure.real Good := by
    rw [measureReal_compl hGood_meas, probReal_univ]
  have hOsc_le : empCounterInstance.pathMeasure.real OscBad ≤ δ := hconc
  dsimp [δ] at hOsc_le ⊢
  linarith

end EmpiricalCounterexample

end Papers.arxiv_2212_02855
