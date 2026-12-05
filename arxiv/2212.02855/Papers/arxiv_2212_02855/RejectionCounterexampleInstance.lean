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

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2212_02855.Algorithm

import PaperLib.Probability.Decision.OnlineRegret.Hedge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic

/-!
# 60-Resource Bernoulli Counterexample Instance for `lem:bounding_reject` (Erratum 2)

This module constructs the regular `AssCap` allocation instance `rejCounterInstance` (`|I_c| = 60`,
`c_i = 6`, `a_{\max} = 1`, `d_{\max} = 10^6`, `w_{\max} = 10^{12}`, `p_1 = 1`, per-resource
Bernoulli consumption probability `6 / 10^6`, `ξ = 1 / 6`), and establishes its structural, LP,
virtual-action, and binomial lower-bound properties needed in
`Papers/arxiv_2212_02855/RejectionCounterexample.lean` to refute `lem:bounding_reject`
(`iMWU_v7.tex`, lines 589–593) under `etaPaper`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

section RejectionInstance

private lemma rej_real_log_lt_of_lt_exp_nat {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hpow : x < (2.7 : ℝ) ^ n) : Real.log x < (n : ℝ) := by
  rw [Real.log_lt_iff_lt_exp hx]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    x < (2.7 : ℝ) ^ n := hpow
    _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) he.le n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp

private lemma rej_nat_lt_real_log_of_exp_lt {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hpow : (2.72 : ℝ) ^ n < x) : (n : ℝ) < Real.log x := by
  rw [Real.lt_log_iff_exp_lt hx]
  have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc
    Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul]; simp
    _ ≤ (2.72 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he.le n
    _ < x := hpow

private lemma rej_inf'_unit {f : Unit → ℝ} : Finset.univ.inf' Finset.univ_nonempty f = f () :=
  le_antisymm (Finset.inf'_le f (Finset.mem_univ ()))
    ((Finset.le_inf'_iff Finset.univ_nonempty f).mpr fun () _ ↦ le_rfl)

/-- Single-resource Bernoulli activation parameter `6 / 10^6` in `unitInterval`. -/
noncomputable def rejBernP : unitInterval :=
  ⟨6 / 1000000, by norm_num, by norm_num⟩

/-- Single-resource Bernoulli law placing probability `6 / 10^6` on `true`. -/
noncomputable def rejBernMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure (true : Bool) false rejBernP

/-- Product measure of `60` independent `rejBernMeasure` coordinates. -/
noncomputable def rejProdMeasure : Measure (Fin 60 → Bool) :=
  Measure.pi (fun _ : Fin 60 ↦ rejBernMeasure)

instance instIsProbabilityMeasureRejBern : IsProbabilityMeasure rejBernMeasure := by
  dsimp [rejBernMeasure]; infer_instance

instance instIsProbabilityMeasureRejProd : IsProbabilityMeasure rejProdMeasure := by
  dsimp [rejProdMeasure]; infer_instance

/-- Outcome map sending a 60-bit consumption profile `b` to reward `10^{12}`, usage `1` and
duration `10^6` on active resources, and `0` elsewhere. -/
def rejOutcome (b : Fin 60 → Bool) : Outcome Unit (Fin 60) :=
  (fun _ ↦ (1000000000000 : ℝ), fun i ↦ if b i then (1 : ℝ) else 0,
    fun i ↦ if b i then (1000000 : ℕ) else 0)

@[fun_prop]
theorem measurable_rejOutcome : Measurable rejOutcome :=
  Measurable.of_discrete

/-- Deterministic arrival distribution placing unit mass on active customer type `1`. -/
noncomputable def rejArrivalPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun j : Fin 2 ↦ if j = 1 then (1 : ℝ≥0∞) else 0) (by simp)

/-- 60-resource independent Bernoulli allocation instance with `c_i = 6`, `aMax = 1`,
`dMax = 10^6`, `wMax = 10^{12}`, and `ξ = 1 / 6`, satisfying `AssCap` while violating
`lem:bounding_reject` (`iMWU_v7.tex`, lines 589–593) under `etaPaper`. -/
noncomputable def rejCounterInstance : AllocationInstance Unit (Fin 60) (Fin 2) (Fin 2) where
  nullCustomer := 0
  nullAction := 0
  capacity := fun _ ↦ (6 : ℝ)
  arrivalProb := rejArrivalPMF
  outcomeDist j k :=
    if j = 1 ∧ k = 1 then rejProdMeasure.map rejOutcome else Measure.dirac (0, 0, 0)
  wMax := 1000000000000
  aMax := 1
  dMax := 1000000

theorem rejBernP_coe : (rejBernP : ℝ) = 6 / 1000000 := rfl
theorem rejBernMeasure_def :
    rejBernMeasure = ProbabilityTheory.bernoulliMeasure (true : Bool) false rejBernP := rfl
theorem rejProdMeasure_def :
    rejProdMeasure = Measure.pi (fun _ : Fin 60 ↦ rejBernMeasure) := rfl
theorem rejOutcome_def (b : Fin 60 → Bool) :
    rejOutcome b = (fun _ ↦ (1000000000000 : ℝ), fun i ↦ if b i then (1 : ℝ) else 0,
      fun i ↦ if b i then (1000000 : ℕ) else 0) := rfl

theorem rejArrivalPMF_apply (j : Fin 2) :
    rejArrivalPMF j = if j = 1 then (1 : ℝ≥0∞) else 0 := by
  simp [rejArrivalPMF]

@[simp] theorem rejCounterInstance_wMax : rejCounterInstance.wMax = 1000000000000 := rfl
@[simp] theorem rejCounterInstance_aMax : rejCounterInstance.aMax = 1 := rfl
@[simp] theorem rejCounterInstance_dMax : rejCounterInstance.dMax = 1000000 := rfl
@[simp] theorem rejCounterInstance_capacity (i : Fin 60) :
    rejCounterInstance.capacity i = 6 := rfl
theorem rejCounterInstance_outcomeDist_one_one :
    rejCounterInstance.outcomeDist 1 1 = rejProdMeasure.map rejOutcome := rfl

/-- Regularity witness for `rejCounterInstance`. -/
instance rejCounterInstance_isRegular : rejCounterInstance.IsRegular where
  capacity_pos _ := by norm_num [rejCounterInstance]
  outcomeDist_prob j k := by
    dsimp [rejCounterInstance]
    split_ifs
    · exact (Measure.isProbabilityMeasure_map_iff measurable_rejOutcome.aemeasurable).mpr
        inferInstance
    · infer_instance
  wMax_nonneg := by norm_num [rejCounterInstance]
  aMax_nonneg := by norm_num [rejCounterInstance]
  nullCustomer_zero k := by simp [rejCounterInstance]
  nullAction_zero j := by simp [rejCounterInstance]
  reward_mem_Icc j k i := by
    dsimp [rejCounterInstance]; split_ifs
    · rw [ae_map_iff measurable_rejOutcome.aemeasurable
        (measurableSet_Icc.preimage (measurable_outcome_reward i))]
      exact ae_of_all _ fun b ↦ by dsimp [rejOutcome]; norm_num
    · simp
  usage_mem_Icc j k i := by
    dsimp [rejCounterInstance]; split_ifs
    · rw [ae_map_iff measurable_rejOutcome.aemeasurable
        (measurableSet_Icc.preimage (measurable_outcome_usage i))]
      exact ae_of_all _ fun b ↦ by dsimp [rejOutcome]; split_ifs <;> norm_num
    · simp
  duration_le j k i := by
    change ∀ᵐ ω ∂rejCounterInstance.outcomeDist j k, ω.2.2 i ∈ Set.Iic rejCounterInstance.dMax
    dsimp [rejCounterInstance]; split_ifs
    · rw [ae_map_iff measurable_rejOutcome.aemeasurable
        (measurableSet_Iic.preimage (measurable_outcome_duration i))]
      exact ae_of_all _ fun b ↦ by dsimp [rejOutcome]; split_ifs <;> simp
    · simp

theorem rejCounter_cMin : rejCounterInstance.cMin = 6 := by
  rw [AllocationInstance.cMin_def]
  exact le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ (0 : Fin 60))).trans_eq (rejCounterInstance_capacity 0))
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ (rejCounterInstance_capacity i).ge)

theorem rejCounter_xi : rejCounterInstance.xi = 1 / 6 := by
  rw [AllocationInstance.xi_def, rejCounter_cMin, rejCounterInstance_aMax]

theorem rejCounter_expectedReward (j k : Fin 2) :
    rejCounterInstance.expectedReward () j k =
      if j = 1 ∧ k = 1 then (1000000000000 : ℝ) else 0 := by
  rw [AllocationInstance.expectedReward_def]
  dsimp only [rejCounterInstance]
  split_ifs
  · rw [integral_map measurable_rejOutcome.aemeasurable
      (measurable_outcome_reward ()).aestronglyMeasurable]
    simp [rejOutcome]
  · rw [integral_dirac' _ _ (measurable_outcome_reward ()).stronglyMeasurable]; rfl

theorem rejCounter_expectedVolume (i : Fin 60) (j k : Fin 2) :
    rejCounterInstance.expectedVolume i j k = if j = 1 ∧ k = 1 then (6 : ℝ) else 0 := by
  rw [AllocationInstance.expectedVolume_def]
  have hmeas : Measurable (fun u : Outcome Unit (Fin 60) ↦ u.2.1 i * (u.2.2 i : ℝ)) :=
    (measurable_outcome_usage i).mul
      ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_outcome_duration i))
  dsimp only [rejCounterInstance]
  split_ifs
  · rw [integral_map measurable_rejOutcome.aemeasurable hmeas.aestronglyMeasurable]
    have hcomp : (fun b : Fin 60 → Bool ↦
          (rejOutcome b).2.1 i * ((rejOutcome b).2.2 i : ℝ)) =
        fun b : Fin 60 → Bool ↦ (fun x : Bool ↦ if x then (1000000 : ℝ) else 0) (b i) := by
      ext b; dsimp only [rejOutcome]; cases b i <;> norm_num
    change ∫ b : Fin 60 → Bool,
      ((rejOutcome b).2.1 i * ((rejOutcome b).2.2 i : ℝ)) ∂rejProdMeasure = 6
    let f : Bool → ℝ := fun x ↦ if x then (1000000 : ℝ) else 0
    have hf : Measurable f := Measurable.of_discrete
    have hpi : rejProdMeasure.map (Function.eval i) = rejBernMeasure :=
      (measurePreserving_eval (fun _ : Fin 60 ↦ rejBernMeasure) i).map_eq
    have him : ∫ b : Fin 60 → Bool, f (b i) ∂rejProdMeasure = ∫ x : Bool, f x ∂rejBernMeasure := by
      rw [← hpi]
      exact (integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable).symm
    rw [hcomp, him]
    dsimp only [rejBernMeasure, f]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    dsimp only [rejBernP]
    norm_num
  · rw [integral_dirac' _ _ hmeas.stronglyMeasurable]; simp

theorem rejCounter_vMax : rejCounterInstance.vMax = 6 := by
  refine le_antisymm ?_ ?_
  · have : Nonempty (Fin 60 × Fin 2 × Fin 2) := ⟨(0, 0, 0)⟩
    rw [AllocationInstance.vMax_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    rw [rejCounter_expectedVolume]; split_ifs <;> norm_num
  · have h := rejCounterInstance.expectedVolume_le_vMax 0 1 1
    simpa [rejCounter_expectedVolume] using h

theorem rejCounter_gamma : rejCounterInstance.gamma = 1000000000000 := by
  rw [AllocationInstance.gamma_def, rejCounter_vMax, rejCounterInstance_wMax]; norm_num

theorem rejCounter_tauBase : rejCounterInstance.tauBase = 1000000 := by
  rw [rejCounterInstance.tauBase_eq_of_even (by norm_num) ⟨500000, by norm_num⟩]; rfl

theorem rejCounter_phaseStart_80 :
    rejCounterInstance.phaseStart 80 = 2 ^ 80 * 1000000 := by
  rw [AllocationInstance.phaseStart_def, rejCounter_tauBase]

theorem rejCounter_phaseHalf_80 :
    rejCounterInstance.phaseHalf 80 = 2 ^ 80 * 500000 := by
  rw [AllocationInstance.phaseHalf_def, rejCounter_tauBase]

/-- `rejCounterInstance` satisfies the original capacity assumption `AssCap` (`ξ = 1 / 6`,
`ξ * log(60 / ξ) < 1`). -/
theorem rejCounterInstance_assCap : rejCounterInstance.AssCap := by
  rw [AllocationInstance.assCap_def, rejCounter_xi, Fintype.card_fin]
  have hlog : Real.log ((60 : ℝ) / (1 / 6 : ℝ)) < (6 : ℕ) :=
    rej_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  norm_num at hlog ⊢
  linarith

theorem rej_etaPaper_bounds :
    (0.98 : ℝ) < rejCounterInstance.etaPaper ∧ rejCounterInstance.etaPaper ≤ 1 := by
  rw [AllocationInstance.etaPaper_def, rejCounter_xi, Fintype.card_fin]
  have h1 : (29 : ℝ) / 5 < Real.log 360 := by
    have hlt : (29 : ℝ) < Real.log ((360 : ℝ) ^ 5) :=
      rej_nat_lt_real_log_of_exp_lt (by positivity) (by norm_num)
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have h2 : Real.log 360 < (6 : ℕ) := rej_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  have h2' : Real.log 360 < 6 := by exact_mod_cast h2
  have hcard : ((60 : ℝ) / (1 / 6 : ℝ)) = 360 := by norm_num
  push_cast
  rw [hcard]
  refine ⟨(Real.lt_sqrt (by norm_num)).mpr (by linarith),
    Real.sqrt_le_one.mpr (by linarith)⟩

/-- At `δ = 1 / 100` and `q = 80`, `rejCounterInstance` satisfies the repaired phase-length
condition `4096 * (gamma / cMin)^2 * log((|I_r| + |I_c|) / δ) ≤ phaseStart 80` (and hence the
paper's `384` condition) as well as `barTauStart 80 < phaseEnd 80`. -/
theorem rejCounterInstance_phase80_cond :
    4096 * rejCounterInstance.gamma ^ 2 / rejCounterInstance.cMin ^ 2 *
        Real.log (((Fintype.card Unit + Fintype.card (Fin 60) : ℕ) : ℝ) / (1 / 100 : ℝ)) ≤
      (rejCounterInstance.phaseStart 80 : ℝ) ∧
    rejCounterInstance.barTauStart 80 < rejCounterInstance.phaseEnd 80 := by
  refine ⟨?_, ?_⟩
  · have hlog : Real.log (6100 : ℝ) < (9 : ℕ) :=
      rej_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
    rw [rejCounter_gamma, rejCounter_cMin, rejCounter_phaseStart_80, Fintype.card_unit,
      Fintype.card_fin]
    have hps : ((1024 : ℝ) ^ 2) * (1000000 : ℝ) * 1000000 * 1000000 * 1000000 <
        ((2 ^ 80 * 1000000 : ℕ) : ℝ) := by
      push_cast; norm_num
    norm_num at hlog ⊢
    nlinarith
  · rw [rejCounterInstance.barTauStart_eq, rejCounter_phaseStart_80, rejCounterInstance_dMax,
      rejCounterInstance.phaseEnd_eq_two_mul_phaseStart, rejCounter_phaseStart_80]
    have h2 : 1000000 < 2 ^ 80 * 1000000 := by norm_num
    omega

theorem rej_barEpsD_lt : rejCounterInstance.barEpsD (1 / 100) 80 < (0.004 : ℝ) := by
  rw [AllocationInstance.barEpsD_def, AllocationInstance.epsD_def, rejCounter_gamma,
    rejCounter_cMin, rejCounter_phaseStart_80, Fintype.card_unit, Fintype.card_fin]
  have hlog : Real.log (((1 + 60 : ℕ) : ℝ) / (1 / 100 : ℝ)) < (9 : ℕ) :=
    rej_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  have hps : (12 : ℝ) * (10 : ℝ) ^ 29 < ((2 ^ 80 * 1000000 : ℕ) : ℝ) := by
    push_cast; norm_num
  have hrad : Real.log (((1 + 60 : ℕ) : ℝ) / (1 / 100 : ℝ)) / ((2 ^ 80 * 1000000 : ℕ) : ℝ) <
      ((0.004 * 6 / (8 * 1000000000000) : ℝ)) ^ 2 := by
    have hlog' : Real.log (((1 + 60 : ℕ) : ℝ) / (1 / 100 : ℝ)) < 9 := by exact_mod_cast hlog
    have h1 : Real.log (((1 + 60 : ℕ) : ℝ) / (1 / 100 : ℝ)) / ((2 ^ 80 * 1000000 : ℕ) : ℝ) <
        9 / ((12 : ℝ) * (10 : ℝ) ^ 29) :=
      (div_lt_div_of_pos_right hlog' (by positivity)).trans
        (div_lt_div_of_pos_left (by norm_num) (by positivity) hps)
    exact h1.trans (by norm_num)
  have hsq := (Real.sqrt_lt' (by norm_num)).mpr hrad
  linarith

private lemma rej_hatLambdaStar_of_all_one {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)}
    (harr : ∀ r < rejCounterInstance.phaseStart 80, arrivalRV r ω = 1) :
    rejCounterInstance.hatLambdaStar 80 ω = 1000000000000 := by
  refine le_antisymm
    ((rejCounterInstance.hatLambdaStar_le_wMax 80 ω).trans_eq rejCounterInstance_wMax) ?_
  have he1 : rejCounterInstance.empiricalDist 80 ω 1 = 1 := by
    rw [rejCounterInstance.empiricalDist_eq_ite 80 ω 1]
    have hsum : ∑ t ∈ Finset.Ico (rejCounterInstance.phaseHalf 80)
        (rejCounterInstance.phaseStart 80),
        (if arrivalRV t ω = 1 then (1 : ℝ) else 0) =
        (rejCounterInstance.phaseHalf 80 : ℝ) := by
      have hterm : ∀ t ∈ Finset.Ico (rejCounterInstance.phaseHalf 80)
          (rejCounterInstance.phaseStart 80),
          (if arrivalRV t ω = 1 then (1 : ℝ) else 0) = 1 := fun t ht ↦ by
        simp [harr t (Finset.mem_Ico.mp ht).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have h2 := rejCounterInstance.two_mul_phaseHalf 80
      have hsub : rejCounterInstance.phaseStart 80 - rejCounterInstance.phaseHalf 80 =
          rejCounterInstance.phaseHalf 80 := by omega
      rw [hsub]
    rw [hsum, div_self (Nat.cast_pos.mpr (rejCounterInstance.one_le_phaseHalf 80)).ne']
  have he0 : rejCounterInstance.empiricalDist 80 ω 0 = 0 := by
    have hsum := rejCounterInstance.sum_empiricalDist_eq_one 80 ω
    rw [Fin.sum_univ_two, he1] at hsum
    linarith
  let y : Fin 2 → Fin 2 → ℝ := fun j k ↦ if j = 1 ∧ k = 1 then 1 else 0
  have hy : rejCounterInstance.IsLPRSFeasible (rejCounterInstance.empiricalDist 80 ω) y := by
    refine ⟨fun j k ↦ by dsimp [y]; split_ifs <;> norm_num, fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j <;> simp [y]
    · simp [Fin.sum_univ_two, he1, rejCounter_expectedVolume, y]
  have hobj : rejCounterInstance.lpRSObj (rejCounterInstance.empiricalDist 80 ω) y =
      1000000000000 := by
    rw [AllocationInstance.lpRSObj_def, rej_inf'_unit, AllocationInstance.lpRSReward_def]
    simp [Fin.sum_univ_two, he1, rejCounter_expectedReward, y]
  rw [AllocationInstance.hatLambdaStar_def]
  exact hobj ▸ rejCounterInstance.lpRSObj_le_lpRSVal hy

theorem rej_virtualAction_eq_one (κ : PMF (Unit ⊕ Fin 60) → Fin 2 → Fin 2)
    (hκ : rejCounterInstance.IsOptOracle κ) {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2)}
    (harr : ∀ r < rejCounterInstance.phaseStart 80, arrivalRV r ω = 1) :
    ∀ s < rejCounterInstance.phaseHalf 80,
      rejCounterInstance.virtualAction κ (1 / 100) 80 ω s = 1 := by
  have hγ : 0 < rejCounterInstance.gamma := by rw [rejCounter_gamma]; norm_num
  have hhat : rejCounterInstance.hatLambdaStar 80 ω = 1000000000000 :=
    rej_hatLambdaStar_of_all_one harr
  have hlog61 : Real.log (Fintype.card (Unit ⊕ Fin 60) : ℝ) < (5 : ℕ) := by
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    exact rej_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  have hlog100 : Real.log (1 / (1 / 100 : ℝ)) < (5 : ℕ) :=
    rej_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  have hepsC_le : rejCounterInstance.epsC (1 / 100) 80 ≤
      2 * (1000000000000 : ℝ) * (Real.sqrt (10 / (rejCounterInstance.phaseStart 80 : ℝ)) +
        10 / (rejCounterInstance.phaseStart 80 : ℝ)) := by
    rw [AllocationInstance.epsC_def]
    refine (min_le_left _ _).trans ?_
    rw [rejCounterInstance_wMax]
    have h1 : 2 * Real.log (1 / (1 / 100 : ℝ)) ≤ 10 := by
      have : Real.log (1 / (1 / 100 : ℝ)) < 5 := by exact_mod_cast hlog100
      linarith
    have hps_nn : (0 : ℝ) ≤ rejCounterInstance.phaseStart 80 := Nat.cast_nonneg _
    have hsq : Real.sqrt (2 * Real.log (1 / (1 / 100 : ℝ)) /
          (rejCounterInstance.phaseStart 80 : ℝ)) ≤
        Real.sqrt (10 / (rejCounterInstance.phaseStart 80 : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h1 hps_nn)
    have hdiv : 2 * Real.log (1 / (1 / 100 : ℝ)) / (rejCounterInstance.phaseStart 80 : ℝ) ≤
        10 / (rejCounterInstance.phaseStart 80 : ℝ) := div_le_div_of_nonneg_right h1 hps_nn
    linarith
  intro s hs
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have hs_half : s < rejCounterInstance.phaseHalf 80 := hs
    have hs_full : s < rejCounterInstance.phaseStart 80 :=
      hs.trans (rejCounterInstance.phaseHalf_lt_phaseStart 80)
    have hloss_inl : ∀ r < s,
        rejCounterInstance.virtualLoss κ (1 / 100) 80 ω r (.inl ()) =
          rejCounterInstance.epsC (1 / 100) 80 := fun r hr ↦ by
      rw [rejCounterInstance.virtualLoss_inl, harr r (hr.trans hs_full),
        ih r hr (hr.trans hs_half), rejCounter_expectedReward 1 1, hhat]
      simp
    have hloss_inr : ∀ r < s, ∀ i : Fin 60,
        rejCounterInstance.virtualLoss κ (1 / 100) 80 ω r (.inr i) = 0 := fun r hr i ↦ by
      rw [rejCounterInstance.virtualLoss_inr, harr r (hr.trans hs_full),
        ih r hr (hr.trans hs_half), rejCounter_expectedVolume i 1 1,
        rejCounterInstance_capacity i, rejCounter_vMax]
      simp
    have hcum_inl : cumExpertLoss (rejCounterInstance.virtualLoss κ (1 / 100) 80 ω) s (.inl ()) =
        (s : ℝ) * rejCounterInstance.epsC (1 / 100) 80 := by
      rw [cumExpertLoss_def]
      rw [Finset.sum_congr rfl fun r hr ↦ hloss_inl r (Finset.mem_range.mp hr)]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hcum_inr : ∀ i : Fin 60,
        cumExpertLoss (rejCounterInstance.virtualLoss κ (1 / 100) 80 ω) s (.inr i) = 0 := fun i ↦ by
      rw [cumExpertLoss_def]
      exact Finset.sum_eq_zero fun r hr ↦ hloss_inr r (Finset.mem_range.mp hr) i
    let ηs : ℝ := anytimeHedgeRate (Fintype.card (Unit ⊕ Fin 60)) rejCounterInstance.gamma s
    let θ : PMF (Unit ⊕ Fin 60) := rejCounterInstance.virtualWeight κ (1 / 100) 80 ω s
    have hθ_eq : θ = scheduledHedgeForecaster (uniformPMF (Unit ⊕ Fin 60))
        (rejCounterInstance.virtualLoss κ (1 / 100) 80 ω)
        (anytimeHedgeRate (Fintype.card (Unit ⊕ Fin 60)) rejCounterInstance.gamma) s :=
      rejCounterInstance.virtualWeight_eq_scheduledHedgeForecaster κ (1 / 100) 80 ω hγ s
    have hθ_inl_pos : 0 < (θ (.inl ())).toReal := by
      rw [hθ_eq, toReal_scheduledHedgeForecaster_apply, hedgeWeight_def, toReal_uniformPMF_apply]
      have hZ : 0 < ∑ e' : Unit ⊕ Fin 60, (uniformPMF (Unit ⊕ Fin 60) e').toReal *
          Real.exp (-ηs * cumExpertLoss (rejCounterInstance.virtualLoss κ (1 / 100) 80 ω) s e') :=
        Finset.sum_pos (fun e _ ↦ by
          rw [toReal_uniformPMF_apply]; exact mul_pos (by positivity) (Real.exp_pos _))
          Finset.univ_nonempty
      exact div_pos (mul_pos (by positivity) (Real.exp_pos _)) hZ
    have hratio : ∀ i : Fin 60, (θ (.inr i)).toReal =
        Real.exp (ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80)) *
          (θ (.inl ())).toReal := fun i ↦ by
      rw [hθ_eq, toReal_scheduledHedgeForecaster_apply, toReal_scheduledHedgeForecaster_apply,
        hedgeWeight_def, hedgeWeight_def, toReal_uniformPMF_apply, toReal_uniformPMF_apply,
        hcum_inl, hcum_inr i, mul_zero, Real.exp_zero, mul_one, neg_mul, Real.exp_neg]
      set D := ∑ e' : Unit ⊕ Fin 60, (uniformPMF (Unit ⊕ Fin 60) e').toReal *
        Real.exp (-ηs * cumExpertLoss (rejCounterInstance.virtualLoss κ (1 / 100) 80 ω) s e')
      set c := ((Fintype.card (Unit ⊕ Fin 60) : ℝ)⁻¹)
      have hexp_ne : Real.exp (ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80)) ≠ 0 :=
        (Real.exp_pos _).ne'
      change c / D = Real.exp (ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80)) *
        (c * (Real.exp (ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80)))⁻¹ / D)
      rw [mul_div_assoc', mul_comm (Real.exp _) (c * _), mul_assoc,
        inv_mul_cancel₀ hexp_ne, mul_one]
    have hexp_arg : ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80) < 15 := by
      have hη_le : ηs * (s : ℝ) ≤ Real.sqrt 5 / (1000000000000 : ℝ) *
          Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ) := by
        dsimp only [ηs]
        rw [anytimeHedgeRate_def, rejCounter_gamma]
        have hlog5 : Real.sqrt (Real.log (Fintype.card (Unit ⊕ Fin 60) : ℝ)) ≤ Real.sqrt 5 :=
          Real.sqrt_le_sqrt (by exact_mod_cast hlog61.le)
        have hrt : (s : ℝ) / Real.sqrt ((s : ℝ) + 1) ≤
            Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ) := by
          have hs_lt : (s : ℝ) ≤ rejCounterInstance.phaseHalf 80 := by exact_mod_cast hs_half.le
          have hs1 : Real.sqrt (s : ℝ) ≤ Real.sqrt ((s : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith)
          calc
            (s : ℝ) / Real.sqrt ((s : ℝ) + 1)
              ≤ (s : ℝ) / Real.sqrt (s : ℝ) := by
                rcases eq_or_lt_of_le (Nat.cast_nonneg s : (0 : ℝ) ≤ s) with hs0 | hspos
                · rw [← hs0]; simp
                · exact div_le_div_of_nonneg_left hspos.le (Real.sqrt_pos.mpr hspos) hs1
            _ = Real.sqrt (s : ℝ) := by
                rcases eq_or_lt_of_le (Nat.cast_nonneg s : (0 : ℝ) ≤ s) with hs0 | hspos
                · rw [← hs0]; simp
                · rw [div_eq_iff (Real.sqrt_pos.mpr hspos).ne', Real.mul_self_sqrt hspos.le]
            _ ≤ Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ) := Real.sqrt_le_sqrt hs_lt
        have h1 : Real.sqrt (Real.log (Fintype.card (Unit ⊕ Fin 60) : ℝ)) /
            (1000000000000 * Real.sqrt ((s : ℝ) + 1)) * (s : ℝ) =
            (Real.sqrt (Real.log (Fintype.card (Unit ⊕ Fin 60) : ℝ)) / 1000000000000) *
              ((s : ℝ) / Real.sqrt ((s : ℝ) + 1)) := by ring
        rw [h1]
        exact mul_le_mul (div_le_div_of_nonneg_right hlog5 (by norm_num)) hrt (by positivity)
          (by positivity)
      have hps_pos : (0 : ℝ) < rejCounterInstance.phaseStart 80 :=
        Nat.cast_pos.mpr (rejCounterInstance.phaseStart_pos 80)
      have hprod_le : (Real.sqrt 5 / (1000000000000 : ℝ) *
            Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ)) *
          (2 * (1000000000000 : ℝ) *
            (Real.sqrt (10 / (rejCounterInstance.phaseStart 80 : ℝ)) +
              10 / (rejCounterInstance.phaseStart 80 : ℝ))) < 15 := by
        have hph : (rejCounterInstance.phaseHalf 80 : ℝ) =
            (rejCounterInstance.phaseStart 80 : ℝ) / 2 := by
          have h2 := rejCounterInstance.two_mul_phaseHalf 80
          have h2r : (2 : ℝ) * (rejCounterInstance.phaseHalf 80 : ℝ) =
              (rejCounterInstance.phaseStart 80 : ℝ) := by exact_mod_cast h2
          linarith
        have hid1 : Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ) *
            Real.sqrt (10 / (rejCounterInstance.phaseStart 80 : ℝ)) = Real.sqrt 5 := by
          rw [hph, ← Real.sqrt_mul (by positivity)]
          have : (rejCounterInstance.phaseStart 80 : ℝ) / 2 *
              (10 / (rejCounterInstance.phaseStart 80 : ℝ)) = 5 := by
            field_simp [hps_pos.ne']; norm_num
          rw [this]
        have hid2 : Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ) *
            (10 / (rejCounterInstance.phaseStart 80 : ℝ)) < 1 := by
          have h100 : (100 : ℝ) < rejCounterInstance.phaseStart 80 := by
            rw [rejCounter_phaseStart_80]; push_cast; norm_num
          have h10 : 10 * Real.sqrt (rejCounterInstance.phaseStart 80 : ℝ) <
              (rejCounterInstance.phaseStart 80 : ℝ) := by
            have h100' : 100 * (rejCounterInstance.phaseStart 80 : ℝ) <
                (rejCounterInstance.phaseStart 80 : ℝ) ^ 2 := by
              rw [sq]; exact mul_lt_mul_of_pos_right h100 hps_pos
            have hlt := Real.sqrt_lt_sqrt (by positivity) h100'
            rw [Real.sqrt_mul (by norm_num), show (100 : ℝ) = 10 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num), Real.sqrt_sq hps_pos.le] at hlt
            exact hlt
          have hhalf_le : (rejCounterInstance.phaseHalf 80 : ℝ) ≤
              (rejCounterInstance.phaseStart 80 : ℝ) := by linarith only [hph, hps_pos]
          calc
            Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ) *
                (10 / (rejCounterInstance.phaseStart 80 : ℝ))
              ≤ Real.sqrt (rejCounterInstance.phaseStart 80 : ℝ) *
                  (10 / (rejCounterInstance.phaseStart 80 : ℝ)) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhalf_le) (by positivity)
            _ = (10 * Real.sqrt (rejCounterInstance.phaseStart 80 : ℝ)) /
                  (rejCounterInstance.phaseStart 80 : ℝ) := by ring
            _ < (rejCounterInstance.phaseStart 80 : ℝ) /
                  (rejCounterInstance.phaseStart 80 : ℝ) := div_lt_div_of_pos_right h10 hps_pos
            _ = 1 := div_self hps_pos.ne'
        have hrt5_lt : Real.sqrt 5 < 2.25 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        calc
          (Real.sqrt 5 / (1000000000000 : ℝ) *
                Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ)) *
              (2 * (1000000000000 : ℝ) *
                (Real.sqrt (10 / (rejCounterInstance.phaseStart 80 : ℝ)) +
                  10 / (rejCounterInstance.phaseStart 80 : ℝ)))
            = 2 * (Real.sqrt 5 * Real.sqrt 5) + 2 * Real.sqrt 5 *
                (Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ) *
                  (10 / (rejCounterInstance.phaseStart 80 : ℝ))) := by
                rw [← hid1]; ring
          _ ≤ 2 * (Real.sqrt 5 * Real.sqrt 5) + 2 * Real.sqrt 5 * 1 := by
                gcongr
          _ = 10 + 2 * Real.sqrt 5 := by
                rw [Real.mul_self_sqrt (by norm_num)]; norm_num
          _ < 15 := by linarith only [hrt5_lt]
      have hepsC_nn : 0 ≤ rejCounterInstance.epsC (1 / 100) 80 :=
        rejCounterInstance.epsC_nonneg (by norm_num) (by norm_num) 80
      calc
        ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80)
          = (ηs * (s : ℝ)) * rejCounterInstance.epsC (1 / 100) 80 := by ring
        _ ≤ (Real.sqrt 5 / 1000000000000 * Real.sqrt (rejCounterInstance.phaseHalf 80 : ℝ)) *
              (2 * 1000000000000 * (Real.sqrt (10 / (rejCounterInstance.phaseStart 80 : ℝ)) +
                10 / (rejCounterInstance.phaseStart 80 : ℝ))) :=
            mul_le_mul hη_le hepsC_le hepsC_nn (by positivity)
        _ < 15 := hprod_le
    have hexp15 : Real.exp (ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80)) <
        (2.72 : ℝ) ^ 15 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      calc
        Real.exp (ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80))
          < Real.exp (15 : ℝ) := Real.exp_lt_exp.mpr hexp_arg
        _ = (Real.exp 1) ^ 15 := by rw [← Real.exp_nat_mul]; simp
        _ < (2.72 : ℝ) ^ 15 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
    have hopt := hκ θ 1 1
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      rejCounter_expectedReward, rejCounter_expectedVolume, true_and, ↓reduceIte] at hopt
    rw [rejCounterInstance.virtualAction_def, harr s hs_full]
    by_cases h1 : κ θ 1 = 1
    · exact h1
    · have h0 : κ θ 1 = 0 := Fin.ext (by
        have hlt := (κ θ 1).isLt
        have hne : (κ θ 1).1 ≠ 1 := fun he ↦ h1 (Fin.ext he)
        omega)
      simp only [h0, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
        Finset.sum_const_zero, sub_self] at hopt
      exfalso
      have hsum_v : ∑ i : Fin 60, (θ (.inr i)).toReal * 6 =
          360 * Real.exp (ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80)) *
            (θ (.inl ())).toReal := by
        simp_rw [hratio]
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      rw [hsum_v] at hopt
      have hcoef : 360 * Real.exp (ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80)) <
          1000000000000 := by
        have h272 : (2.72 : ℝ) ^ 5 < 150 := by norm_num
        have hnum : (360 : ℝ) * (2.72 : ℝ) ^ 15 < 1000000000000 := by
          calc
            (360 : ℝ) * (2.72 : ℝ) ^ 15 = 360 * ((2.72 : ℝ) ^ 5) ^ 3 := by ring
            _ < 360 * 150 ^ 3 := by gcongr
            _ < 1000000000000 := by norm_num
        linarith only [hexp15, hnum]
      have hpos_prod : 360 * Real.exp (ηs * ((s : ℝ) * rejCounterInstance.epsC (1 / 100) 80)) *
          (θ (.inl ())).toReal < (θ (.inl ())).toReal * 1000000000000 := by
        rw [mul_comm (θ (.inl ())).toReal]
        exact mul_lt_mul_of_pos_right hcoef hθ_inl_pos
      linarith only [hopt, hpos_prod]

theorem ae_rejCounter_outcome_rel :
    ∀ᵐ ω ∂rejCounterInstance.pathMeasure,
      ∀ τ ∈ Finset.Ico (rejCounterInstance.phaseStart 80 + 1) (rejCounterInstance.barTauStart 80),
        ∀ i : Fin 60,
          (outcomeRV τ 1 1 ω).2.1 i = 1 → (outcomeRV τ 1 1 ω).2.2 i = 1000000 := by
  have hall : ∀ τ, ∀ᵐ ω ∂rejCounterInstance.pathMeasure,
      ∀ i : Fin 60, (outcomeRV τ 1 1 ω).2.1 i = 1 → (outcomeRV τ 1 1 ω).2.2 i = 1000000 := by
    intro τ
    have hae : ∀ᵐ u : Outcome Unit (Fin 60) ∂rejCounterInstance.outcomeDist 1 1,
        ∀ i : Fin 60, u.2.1 i = 1 → u.2.2 i = 1000000 := by
      dsimp only [rejCounterInstance]
      simp only [Fin.isValue, and_self, ↓reduceIte]
      have hs : MeasurableSet {u : Outcome Unit (Fin 60) |
          ∀ i : Fin 60, u.2.1 i = 1 → u.2.2 i = 1000000} := by
        have heq : {u : Outcome Unit (Fin 60) |
              ∀ i : Fin 60, u.2.1 i = 1 → u.2.2 i = 1000000} =
            ⋂ i : Fin 60, (((fun u : Outcome Unit (Fin 60) ↦ u.2.1 i) ⁻¹' {1})ᶜ ∪
              ((fun u : Outcome Unit (Fin 60) ↦ u.2.2 i) ⁻¹' {1000000})) := by
          ext u; simp [imp_iff_not_or]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦ MeasurableSet.union
          ((measurable_outcome_usage i) (MeasurableSet.singleton 1)).compl
          ((measurable_outcome_duration i) (MeasurableSet.singleton 1000000))
      rw [ae_map_iff measurable_rejOutcome.aemeasurable hs]
      exact ae_of_all _ fun b i hi ↦ by
        dsimp only [rejOutcome] at hi ⊢; cases hbi : b i <;> simp [hbi] at hi ⊢
    rw [← rejCounterInstance.map_outcomeRV τ 1 1] at hae
    exact ae_of_ae_map (measurable_outcomeRV τ 1 1).aemeasurable hae
  exact (ae_ball_iff (Finset.Ico _ _).countable_toSet).mpr fun τ _ ↦ hall τ

theorem rejCounter_ae_arrival_eq_one (t : ℕ) :
    ∀ᵐ ω ∂rejCounterInstance.pathMeasure, arrivalRV t ω = 1 := by
  have hnull : rejCounterInstance.pathMeasure {ω | arrivalRV t ω ≠ 1} = 0 := by
    have heq : {ω : SamplePath Unit (Fin 60) (Fin 2) (Fin 2) | arrivalRV t ω ≠ 1} =
        arrivalRV t ⁻¹' {0} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      have ha := (arrivalRV t ω).isLt
      exact ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by simp [h]⟩
    rw [heq, ← Measure.map_apply (measurable_arrivalRV t) MeasurableSet.of_discrete,
      rejCounterInstance.map_arrivalRV t,
      rejCounterInstance.arrivalProb.toMeasure_apply_singleton 0 MeasurableSet.of_discrete]
    simp [rejCounterInstance, rejArrivalPMF_apply]
  exact ae_iff.mpr (by simpa [ne_eq, not_not] using hnull)

theorem rejCounter_discrete_finite_measure_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  have := Fintype.ofFinite α
  ext s _
  have hu : s = ⋃ x ∈ Finset.univ.filter (fun x ↦ x ∈ s), ({x} : Set α) := by ext; simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ.filter (fun x ↦ x ∈ s))
      (fun x : α ↦ ({x} : Set α)) := fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [hu, measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x),
    measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x)]
  exact Finset.sum_congr rfl fun x _ ↦ h x

theorem rejCounter_prod_finite_indep {Ω A B : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [Finite B] [MeasurableSpace B]
    {X : Ω → A} {Y : Ω → B} (hX : Measurable X) (hY : Measurable Y)
    {μA : Measure A} {μB : Measure B} (hmap : P.map (fun ω ↦ (X ω, Y ω)) = μA.prod μB) :
    (∀ a : A, ∀ T : Set B, MeasurableSet T →
      P.real (X ⁻¹' {a} ∩ Y ⁻¹' T) = μA.real {a} * μB.real T) := by
  intro a T hT
  have hpre : (X ⁻¹' {a} ∩ Y ⁻¹' T) = (fun ω ↦ (X ω, Y ω)) ⁻¹' ({a} ×ˢ T) := by
    ext ω; simp [Set.mem_prod]
  rw [hpre, measureReal_def, ← Measure.map_apply (hX.prodMk hY)
    ((measurableSet_singleton a).prod hT), hmap, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

theorem rejCounter_binomial_six_ge_prob {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 490000) :
    (43 / 1000 : ℝ) ≤ (Measure.pi (fun _ : α ↦ rejBernMeasure)).real
      {b : α → Bool | 6 ≤ (Finset.univ.filter (fun τ ↦ b τ = true)).card} := by
  classical
  let fam : Finset (Finset α) := Finset.univ.powersetCard 6
  let bOf : Finset α → (α → Bool) := fun s τ ↦ decide (τ ∈ s)
  have hb_inj : ∀ s₁ ∈ fam, ∀ s₂ ∈ fam, bOf s₁ = bOf s₂ → s₁ = s₂ := fun s₁ _ s₂ _ h ↦ by
    ext τ; have hτ := congrFun h τ; simpa [bOf] using hτ
  have hb_mem : ∀ s ∈ fam, bOf s ∈ {b : α → Bool |
      6 ≤ (Finset.univ.filter (fun τ ↦ b τ = true)).card} := fun s hs ↦ by
    have hsc : s.card = 6 := (Finset.mem_powersetCard.mp hs).2
    have hfilt : Finset.univ.filter (fun τ : α ↦ bOf s τ = true) = s := by
      ext τ; simp [bOf]
    simp only [Set.mem_ofPred_eq, hfilt, hsc, le_rfl]
  have hdisj : Set.PairwiseDisjoint (fam : Set (Finset α)) (fun s ↦ ({bOf s} : Set (α → Bool))) :=
    fun s₁ hs₁ s₂ hs₂ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (hb_inj s₁ hs₁ s₂ hs₂ h)
  have hsub : (⋃ s ∈ fam, ({bOf s} : Set (α → Bool))) ⊆
      {b : α → Bool | 6 ≤ (Finset.univ.filter (fun τ ↦ b τ = true)).card} :=
    Set.iUnion₂_subset fun s hs ↦ Set.singleton_subset_iff.mpr (hb_mem s hs)
  have hmeas_sing : ∀ s : Finset α, MeasurableSet ({bOf s} : Set (α → Bool)) := fun _ ↦
    MeasurableSet.singleton _
  have hterm : ∀ s ∈ fam, (Measure.pi (fun _ : α ↦ rejBernMeasure)) {bOf s} =
      ENNReal.ofReal ((6 / 1000000 : ℝ) ^ 6 * (1 - 6 / 1000000 : ℝ) ^ (490000 - 6)) := fun s hs ↦ by
    have hsc : s.card = 6 := (Finset.mem_powersetCard.mp hs).2
    have hbox : ({bOf s} : Set (α → Bool)) = Set.univ.pi (fun τ : α ↦ {bOf s τ}) := by
      ext b; simp [funext_iff]
    rw [hbox, Measure.pi_pi]
    have hpt : ∀ τ : α, rejBernMeasure {bOf s τ} =
        if τ ∈ s then ENNReal.ofReal (6 / 1000000 : ℝ) else
          ENNReal.ofReal (1 - 6 / 1000000 : ℝ) := fun τ ↦ by
      dsimp only [rejBernMeasure, bOf]
      by_cases hτ : τ ∈ s
      · simp only [hτ, ↓reduceIte, decide_true]
        rw [ProbabilityTheory.bernoulliMeasure_apply]
        · simp only [Set.mem_singleton_iff, ↓reduceIte, Bool.false_eq_true]
          rw [show (6 / 1000000 : ℝ) = ((unitInterval.toNNReal rejBernP : ℝ≥0) : ℝ) by
              rw [unitInterval.coe_toNNReal, rejBernP_coe],
            ENNReal.ofReal_coe_nnreal]
        · exact measurableSet_singleton true
      · simp only [hτ, ↓reduceIte, decide_false]
        rw [ProbabilityTheory.bernoulliMeasure_apply]
        · simp only [Set.mem_singleton_iff, ↓reduceIte, Bool.true_eq_false]
          rw [show (1 - 6 / 1000000 : ℝ) =
              ((unitInterval.toNNReal (unitInterval.symm rejBernP) : ℝ≥0) : ℝ) by
              rw [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, rejBernP_coe],
            ENNReal.ofReal_coe_nnreal]
        · exact measurableSet_singleton false
    simp_rw [hpt]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun τ : α ↦ τ ∈ s)).card = 6 := by
      rw [show Finset.univ.filter (fun τ : α ↦ τ ∈ s) = s by ext; simp]; exact hsc
    have h2 : (Finset.univ.filter (fun τ : α ↦ τ ∉ s)).card = 490000 - 6 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (· ∈ s)
      rw [Finset.card_univ, hcard, h1] at hsum; omega
    rw [h1, h2, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity)]
  have hsum_meas : (Measure.pi (fun _ : α ↦ rejBernMeasure))
      (⋃ s ∈ fam, ({bOf s} : Set (α → Bool))) =
      (fam.card : ℝ≥0∞) *
        ENNReal.ofReal ((6 / 1000000 : ℝ) ^ 6 * (1 - 6 / 1000000 : ℝ) ^ (490000 - 6)) := by
    rw [measure_biUnion_finset hdisj (fun s _ ↦ hmeas_sing s),
      Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard_fam : fam.card = Nat.choose 490000 6 := by
    simp [fam, Finset.card_powersetCard, Finset.card_univ, hcard]
  have hreal_ge : ((Nat.choose 490000 6 : ℕ) : ℝ) *
      ((6 / 1000000 : ℝ) ^ 6 * (1 - 6 / 1000000 : ℝ) ^ (490000 - 6)) ≤
      (Measure.pi (fun _ : α ↦ rejBernMeasure)).real
        {b : α → Bool | 6 ≤ (Finset.univ.filter (fun τ ↦ b τ = true)).card} := by
    have hm := measureReal_mono (μ := Measure.pi (fun _ : α ↦ rejBernMeasure)) hsub
    rw [measureReal_def, hsum_meas, ENNReal.toReal_mul, ENNReal.toReal_natCast, hcard_fam,
      ENNReal.toReal_ofReal (by positivity)] at hm
    exact hm
  have hbern : ((94 / 100 : ℝ) ^ 49) ≤ (1 - 6 / 1000000 : ℝ) ^ (490000 - 6) := by
    have hpow1 : (1 - 6 / 1000000 : ℝ) ^ (49 * 10000) ≤
        (1 - 6 / 1000000 : ℝ) ^ (490000 - 6) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hbern1 : (94 / 100 : ℝ) ≤ (1 - 6 / 1000000 : ℝ) ^ 10000 := by
      have h94 : (94 / 100 : ℝ) ≤ 1 + (10000 : ℕ) * (-(6 / 1000000 : ℝ)) := by norm_num
      have hbase : (1 : ℝ) + -(6 / 1000000 : ℝ) = 1 - 6 / 1000000 := by norm_num
      have hb := one_add_mul_le_pow (a := -(6 / 1000000 : ℝ)) (by norm_num) 10000
      rw [hbase] at hb
      exact h94.trans hb
    calc
      (94 / 100 : ℝ) ^ 49 ≤ ((1 - 6 / 1000000 : ℝ) ^ 10000) ^ 49 :=
        pow_le_pow_left₀ (by norm_num) hbern1 49
      _ = (1 - 6 / 1000000 : ℝ) ^ (49 * 10000) := by rw [← pow_mul, mul_comm]
      _ ≤ (1 - 6 / 1000000 : ℝ) ^ (490000 - 6) := hpow1
  have hdesc_nat : 489995 ^ 6 ≤ 720 * Nat.choose 490000 6 := by
    have hfac6 : Nat.factorial 6 = 720 := by decide
    rw [← hfac6, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hpow := Nat.pow_sub_le_descFactorial 490000 6
    norm_num at hpow ⊢
  have hchoose_ge : (489995 : ℝ) ^ 6 / 720 ≤ ((Nat.choose 490000 6 : ℕ) : ℝ) := by
    have hreal : (489995 : ℝ) ^ 6 ≤ 720 * ((Nat.choose 490000 6 : ℕ) : ℝ) := by
      exact_mod_cast hdesc_nat
    linarith
  have hnum : (43 / 1000 : ℝ) ≤ ((489995 : ℝ) ^ 6 / 720) *
      ((6 / 1000000 : ℝ) ^ 6 * (94 / 100 : ℝ) ^ 49) := by
    have h94 : (1621 / 2500 : ℝ) ≤ (94 / 100 : ℝ) ^ 7 := by norm_num
    have h49 : (481 / 10000 : ℝ) ≤ (94 / 100 : ℝ) ^ 49 := by
      calc
        (481 / 10000 : ℝ) ≤ (1621 / 2500 : ℝ) ^ 7 := by norm_num
        _ ≤ ((94 / 100 : ℝ) ^ 7) ^ 7 := pow_le_pow_left₀ (by norm_num) h94 7
        _ = (94 / 100 : ℝ) ^ 49 := by ring
    have hpre : (43 / 1000 : ℝ) ≤ ((4899 / 10000 : ℝ) ^ 6 * 6 ^ 6 / 720) * (481 / 10000) := by
      norm_num
    have hbase : (4899 / 10000 : ℝ) * 6 ≤ (489995 : ℝ) * (6 / 1000000) := by norm_num
    have hpow6 : ((4899 / 10000 : ℝ) * 6) ^ 6 ≤ (489995 * (6 / 1000000 : ℝ)) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) hbase 6
    calc
      (43 / 1000 : ℝ) ≤ ((4899 / 10000 : ℝ) ^ 6 * 6 ^ 6 / 720) * (481 / 10000) := hpre
      _ = (((4899 / 10000 : ℝ) * 6) ^ 6 / 720) * (481 / 10000) := by ring
      _ ≤ ((489995 * (6 / 1000000 : ℝ)) ^ 6 / 720) * (94 / 100 : ℝ) ^ 49 := by gcongr
      _ = ((489995 : ℝ) ^ 6 / 720) * ((6 / 1000000 : ℝ) ^ 6 * (94 / 100 : ℝ) ^ 49) := by ring
  have hcho_prod : (43 / 1000 : ℝ) ≤ ((Nat.choose 490000 6 : ℕ) : ℝ) *
      ((6 / 1000000 : ℝ) ^ 6 * (94 / 100 : ℝ) ^ 49) :=
    hnum.trans (mul_le_mul_of_nonneg_right hchoose_ge (by positivity))
  exact hcho_prod.trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbern (by positivity))
      (Nat.cast_nonneg _)).trans hreal_ge)

end RejectionInstance

end Papers.arxiv_2212_02855
