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

import PaperLib.Probability.Decision.OnlineRegret.Hedge
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2212_02855.StepExpectations

/-!
# Phase Reward Coupling Counterexample for `c_min < 1` (`claim:bound_hat_W`, Erratum 3)

This module constructs an explicit regular allocation instance `claimCounterInstance` witnessing
the failure of the unscaled `-(1 + λ_*) ε_D` error term in `claim:bound_hat_W`
(`iMWU_v7.tex`, line 597, `arXiv:2212.02855v1`) when `cMin < 1`:

- `claimCounterInstance`: deterministic single-reward, single-resource instance with
  `cMin = 1 / 100`, `aMax = 1 / 10^10`, `dMax = 2` (`tauBase = dMax = 2`), `wMax = 1`, and
  `ξ = 1 / 10^8`, satisfying `IsRegular` and `RepairedAssCap` (hence `AssCap`).
- `claim_bound_hat_W_paper_counterexample`: at `δ = 1 / 100`, `q = 28`, and `t = barTauStart 28`
  (satisfying `4096 * (gamma / cMin)^2 * log((|I_r| + |I_c|) / δ) ≤ phaseStart 28` and
  `t < phaseEnd 28`), for every optimization oracle `κ` and warm-up action `warmup`, the
  conditional expected coupled reward given `historySigma (phaseStart 28)` falls strictly below
  the paper's unscaled `(1 - etaPaper) * lpSVal - epsA - epsB - epsC - (1 + lpSVal) * epsD`
  bound with probability `1 > 6 * δ`.

## Formalization Notes

Documents Erratum 3 (`claim:bound_hat_W`); see `Papers/arxiv_2212_02855/PhaseConcentration.lean`
(`AllocationInstance.claim_bound_hat_W_repaired`) for the repaired bound with
`-(1 + lpSVal / cMin) * epsD`, and `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

section ClaimCounterexample

private lemma claim_real_log_lt_of_lt_exp_nat {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hpow : x < (2.7 : ℝ) ^ n) : Real.log x < (n : ℝ) := by
  rw [Real.log_lt_iff_lt_exp hx]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    x < (2.7 : ℝ) ^ n := hpow
    _ ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) he.le n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp

private lemma claim_nat_lt_real_log_of_exp_lt {x : ℝ} (hx : 0 < x) {n : ℕ}
    (hpow : (2.72 : ℝ) ^ n < x) : (n : ℝ) < Real.log x := by
  rw [Real.lt_log_iff_exp_lt hx]
  have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc
    Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_nat_mul]; simp
    _ ≤ (2.72 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos 1).le he.le n
    _ < x := hpow

private lemma claim_inf'_unit {f : Unit → ℝ} : Finset.univ.inf' Finset.univ_nonempty f = f () :=
  le_antisymm (Finset.inf'_le f (Finset.mem_univ ()))
    ((Finset.le_inf'_iff Finset.univ_nonempty f).mpr fun () _ ↦ le_rfl)

/-- Deterministic arrival distribution placing unit mass on active customer type `1`. -/
noncomputable def claimArrivalPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun j : Fin 2 ↦ if j = 1 then (1 : ℝ≥0∞) else 0) (by simp)

/-- Deterministic outcome yielding reward `1`, resource usage `1 / 10^10`, and duration `2`. -/
noncomputable def claimOutcome : Outcome Unit Unit :=
  (fun _ ↦ (1 : ℝ), fun _ ↦ (1 / 10000000000 : ℝ), fun _ ↦ 2)

/-- Regular allocation instance with `cMin = 1 / 100 < 1`, `dMax = 2`, and `ξ = 1 / 10^8`
witnessing failure of the unscaled `-(1 + λ_*) ε_D` bound in `claim:bound_hat_W` (`iMWU_v7.tex`,
line 597). -/
noncomputable def claimCounterInstance : AllocationInstance Unit Unit (Fin 2) (Fin 2) where
  nullCustomer := 0
  nullAction := 0
  capacity := fun _ ↦ (1 / 100 : ℝ)
  arrivalProb := claimArrivalPMF
  outcomeDist j k :=
    if j = 1 ∧ k = 1 then Measure.dirac claimOutcome else Measure.dirac (0, 0, 0)
  wMax := 1
  aMax := 1 / 10000000000
  dMax := 2

private lemma claimArrivalPMF_apply (j : Fin 2) :
    claimArrivalPMF j = if j = 1 then (1 : ℝ≥0∞) else 0 := by
  simp [claimArrivalPMF]

@[simp] theorem claimCounterInstance_wMax : claimCounterInstance.wMax = 1 := rfl
@[simp] theorem claimCounterInstance_aMax : claimCounterInstance.aMax = 1 / 10000000000 := rfl
@[simp] theorem claimCounterInstance_dMax : claimCounterInstance.dMax = 2 := rfl
@[simp] theorem claimCounterInstance_capacity (i : Unit) :
    claimCounterInstance.capacity i = 1 / 100 := rfl

/-- Regularity witness for `claimCounterInstance`. -/
instance claimCounterInstance_isRegular : claimCounterInstance.IsRegular where
  capacity_pos _ := by norm_num [claimCounterInstance]
  outcomeDist_prob j k := by dsimp [claimCounterInstance]; split_ifs <;> infer_instance
  wMax_nonneg := by norm_num [claimCounterInstance]
  aMax_nonneg := by norm_num [claimCounterInstance]
  nullCustomer_zero k := by simp [claimCounterInstance]
  nullAction_zero j := by simp [claimCounterInstance]
  reward_mem_Icc j k i := by
    dsimp [claimCounterInstance, claimOutcome]; split_ifs <;> simp
  usage_mem_Icc j k i := by
    dsimp [claimCounterInstance, claimOutcome]; split_ifs <;> simp
  duration_le j k i := by
    dsimp [claimCounterInstance, claimOutcome]; split_ifs <;> simp

private lemma claimCounter_cMin : claimCounterInstance.cMin = 1 / 100 := by
  rw [AllocationInstance.cMin_def]
  refine le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ ())).trans_eq (claimCounterInstance_capacity ())) ?_
  exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr
    fun _ _ ↦ (claimCounterInstance_capacity ()).ge

private lemma claimCounter_expectedReward (j k : Fin 2) :
    claimCounterInstance.expectedReward () j k = if j = 1 ∧ k = 1 then (1 : ℝ) else 0 := by
  rw [AllocationInstance.expectedReward_def]
  dsimp only [claimCounterInstance]
  split_ifs
  · rw [integral_dirac' _ _ (measurable_outcome_reward ()).stronglyMeasurable]; rfl
  · rw [integral_dirac' _ _ (measurable_outcome_reward ()).stronglyMeasurable]; rfl

private lemma claimCounter_expectedVolume (j k : Fin 2) :
    claimCounterInstance.expectedVolume () j k =
      if j = 1 ∧ k = 1 then (1 / 5000000000 : ℝ) else 0 := by
  rw [AllocationInstance.expectedVolume_def]
  have hmeas : Measurable (fun u : Outcome Unit Unit ↦ u.2.1 () * (u.2.2 () : ℝ)) :=
    (measurable_outcome_usage ()).mul
      ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_outcome_duration ()))
  dsimp only [claimCounterInstance]
  split_ifs
  · rw [integral_dirac' _ _ hmeas.stronglyMeasurable]; norm_num [claimOutcome]
  · rw [integral_dirac' _ _ hmeas.stronglyMeasurable]; simp

private lemma claimCounter_vMax : claimCounterInstance.vMax = 1 / 5000000000 := by
  refine le_antisymm ?_ ?_
  · calc
      claimCounterInstance.vMax ≤ claimCounterInstance.aMax * (claimCounterInstance.dMax : ℝ) :=
        claimCounterInstance.vMax_le_aMax_mul_dMax
      _ = 1 / 5000000000 := by norm_num [claimCounterInstance]
  · have h := claimCounterInstance.expectedVolume_le_vMax () 1 1
    simpa [claimCounter_expectedVolume] using h

private lemma claimCounter_gamma : claimCounterInstance.gamma = 1 := by
  rw [AllocationInstance.gamma_def, claimCounter_vMax, claimCounterInstance_wMax]; norm_num

private lemma claimCounter_xi : claimCounterInstance.xi = 1 / 100000000 := by
  rw [AllocationInstance.xi_def, claimCounter_cMin, claimCounterInstance_aMax]; norm_num

/-- `claimCounterInstance` satisfies `RepairedAssCap` (and hence `AssCap`) with `ξ = 1 / 10^8`. -/
theorem claimCounterInstance_repairedAssCap : claimCounterInstance.RepairedAssCap := by
  rw [AllocationInstance.repairedAssCap_def, claimCounter_xi]
  refine ⟨by norm_num, ?_⟩
  have hlog : Real.log ((Fintype.card Unit : ℝ) / (1 / 100000000 : ℝ)) < (20 : ℕ) := by
    rw [Fintype.card_unit]; exact claim_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  norm_num at hlog ⊢
  linarith

/-- `claimCounterInstance` satisfies `AssCap`. -/
theorem claimCounterInstance_assCap : claimCounterInstance.AssCap :=
  claimCounterInstance_repairedAssCap.to_assCap

/-- Steady-state LP optimal value `lpSVal = 1` on `claimCounterInstance`. -/
theorem claimCounterInstance_lpSVal : claimCounterInstance.lpSVal = 1 := by
  refine le_antisymm (claimCounterInstance.lpSVal_le_wMax.trans_eq claimCounterInstance_wMax) ?_
  let y : Fin 2 → Fin 2 → ℝ := fun j k ↦ if j = 1 ∧ k = 1 then 1 else 0
  have hrew : ∀ j k : Fin 2, claimCounterInstance.expectedReward () j k =
      if j = 1 ∧ k = 1 then (1 : ℝ) else 0 := claimCounter_expectedReward
  have hy : claimCounterInstance.IsLPSFeasible y := by
    refine ⟨fun j k ↦ by dsimp [y]; split_ifs <;> norm_num, fun j ↦ ?_, fun () ↦ ?_⟩
    · fin_cases j <;> simp [y]
    · simp_rw [claimCounter_expectedVolume]
      simp [Fin.sum_univ_two, claimCounterInstance, claimArrivalPMF_apply, y]
      norm_num
  have hobj : claimCounterInstance.lpSObj y = 1 := by
    rw [AllocationInstance.lpSObj_eq_lpRSObj, AllocationInstance.lpRSObj_def, claim_inf'_unit,
      AllocationInstance.lpRSReward_def]
    simp_rw [hrew]
    simp [Fin.sum_univ_two, claimCounterInstance, claimArrivalPMF_apply, y]
  exact hobj ▸ claimCounterInstance.lpSObj_le_lpSVal hy

/-- On `claimCounterInstance`, `dMax = 2` is positive and even so `tauBase = dMax = 2`. -/
theorem claimCounter_tauBase : claimCounterInstance.tauBase = claimCounterInstance.dMax :=
  claimCounterInstance.tauBase_eq_of_even (by norm_num [claimCounterInstance])
    (by decide)

private lemma claimCounter_tauBase_two : claimCounterInstance.tauBase = 2 := by
  rw [claimCounter_tauBase, claimCounterInstance_dMax]

private lemma claimCounter_phaseStart_28 : claimCounterInstance.phaseStart 28 = 536870912 := by
  norm_num [AllocationInstance.phaseStart_def, claimCounter_tauBase_two]

/-- `claimCounterInstance` at `δ = 1 / 100` and `q = 28` satisfies the phase-length lower bound
`4096 * (gamma / cMin)^2 * log((|I_r| + |I_c|) / δ) ≤ phaseStart q` and `barTauStart q <
phaseEnd q`. -/
theorem claimCounterInstance_phase28_cond :
    4096 * claimCounterInstance.gamma ^ 2 / claimCounterInstance.cMin ^ 2 *
        Real.log (((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) / (1 / 100 : ℝ)) ≤
      (claimCounterInstance.phaseStart 28 : ℝ) ∧
    claimCounterInstance.barTauStart 28 < claimCounterInstance.phaseEnd 28 := by
  refine ⟨?_, ?_⟩
  · have hlog : Real.log (200 : ℝ) < (6 : ℕ) :=
      claim_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
    rw [claimCounter_gamma, claimCounter_cMin, claimCounter_phaseStart_28, Fintype.card_unit]
    norm_num at hlog ⊢
    linarith
  · rw [claimCounterInstance.barTauStart_eq, claimCounterInstance.phaseEnd_eq_two_mul_phaseStart,
      claimCounter_phaseStart_28, claimCounterInstance_dMax]
    omega

private lemma claimCounter_oracle_eq_one {κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2}
    (hκ : claimCounterInstance.IsOptOracle κ) {θ : PMF (Unit ⊕ Unit)}
    (hgt : (1 / 5000000000 : ℝ) * (θ (.inr ())).toReal < (θ (.inl ())).toReal) : κ θ 1 = 1 := by
  have hopt := hκ θ 1 1
  simp only [Finset.univ_unique, Fin.isValue, PUnit.default_eq_unit, Finset.sum_singleton,
    claimCounter_expectedVolume, claimCounter_expectedReward, true_and, ↓reduceIte, mul_one]
    at hopt
  by_cases h1 : κ θ 1 = 1
  · exact h1
  · have h0 : κ θ 1 = 0 := Fin.ext (by
      have hlt := (κ θ 1).isLt
      have hne : (κ θ 1).1 ≠ 1 := fun he ↦ h1 (Fin.ext he)
      omega)
    simp [h0] at hopt; linarith

private lemma claimCounter_hatLambdaStar_eq_one {q : ℕ} {ω : SamplePath Unit Unit (Fin 2) (Fin 2)}
    (harr : ∀ r < claimCounterInstance.phaseStart q, arrivalRV r ω = 1) :
    claimCounterInstance.hatLambdaStar q ω = 1 := by
  have hemp : claimCounterInstance.empiricalDist q ω = fun j : Fin 2 ↦ if j = 1 then 1 else 0 := by
    ext j
    rw [claimCounterInstance.empiricalDist_eq_ite]
    have hconst : ∀ t ∈ Finset.Ico (claimCounterInstance.phaseHalf q)
        (claimCounterInstance.phaseStart q),
        (if arrivalRV t ω = j then (1 : ℝ) else 0) = if (1 : Fin 2) = j then 1 else 0 :=
      fun t ht ↦ by rw [harr t (Finset.mem_Ico.mp ht).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsub : claimCounterInstance.phaseStart q - claimCounterInstance.phaseHalf q =
        claimCounterInstance.phaseHalf q := by
      have := claimCounterInstance.two_mul_phaseHalf q; omega
    have hph : (claimCounterInstance.phaseHalf q : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (claimCounterInstance.one_le_phaseHalf q)).ne'
    rw [hsub]
    by_cases hj : j = 1
    · subst hj; simp [div_self hph]
    · have hj' : (1 : Fin 2) ≠ j := Ne.symm hj
      simp [hj, hj']
  refine le_antisymm
    ((claimCounterInstance.hatLambdaStar_le_wMax q ω).trans_eq claimCounterInstance_wMax) ?_
  rw [AllocationInstance.hatLambdaStar_def]
  let y : Fin 2 → Fin 2 → ℝ := fun j k ↦ if j = 1 ∧ k = 1 then 1 else 0
  have hy : claimCounterInstance.IsLPRSFeasible (claimCounterInstance.empiricalDist q ω) y := by
    refine ⟨fun j k ↦ by dsimp [y]; split_ifs <;> norm_num, fun j ↦ ?_, fun () ↦ ?_⟩
    · fin_cases j <;> simp [y]
    · simp_rw [hemp, claimCounter_expectedVolume]
      simp [Fin.sum_univ_two, claimCounterInstance, y]
      norm_num
  have hobj : claimCounterInstance.lpRSObj (claimCounterInstance.empiricalDist q ω) y = 1 := by
    rw [AllocationInstance.lpRSObj_def, claim_inf'_unit, AllocationInstance.lpRSReward_def]
    simp_rw [hemp, claimCounter_expectedReward]
    simp [Fin.sum_univ_two, y]
  exact hobj ▸ claimCounterInstance.lpRSObj_le_lpRSVal hy

private lemma claimCounter_phaseHalf_28 : claimCounterInstance.phaseHalf 28 = 268435456 := by
  norm_num [AllocationInstance.phaseHalf_def, claimCounter_tauBase_two]

private lemma claimCounter_virtualWeight_gt {κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2}
    (hκ : claimCounterInstance.IsOptOracle κ)
    {ω : SamplePath Unit Unit (Fin 2) (Fin 2)}
    (harr : ∀ r < claimCounterInstance.phaseStart 28, arrivalRV r ω = 1) :
    ∀ s ≤ claimCounterInstance.phaseHalf 28,
      cumExpertLoss (claimCounterInstance.virtualLoss κ (1 / 100) 28 ω) s (.inl ()) -
        cumExpertLoss (claimCounterInstance.virtualLoss κ (1 / 100) 28 ω) s (.inr ()) ≤
        (s : ℝ) * claimCounterInstance.epsC (1 / 100) 28 ∧
      (1 / 5000000000 : ℝ) *
          (claimCounterInstance.virtualWeight κ (1 / 100) 28 ω s (.inr ())).toReal <
        (claimCounterInstance.virtualWeight κ (1 / 100) 28 ω s (.inl ())).toReal := by
  let δ : ℝ := 1 / 100
  have hhat : claimCounterInstance.hatLambdaStar 28 ω = 1 := claimCounter_hatLambdaStar_eq_one harr
  have hlog100_lt : Real.log 100 < (5 : ℕ) :=
    claim_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  have hlog100' : Real.log 100 < 5 := by exact_mod_cast hlog100_lt
  have hεC_nn : 0 ≤ claimCounterInstance.epsC δ 28 :=
    claimCounterInstance.epsC_nonneg (by norm_num) (by norm_num) 28
  have hεC_sq_lt : claimCounterInstance.epsC δ 28 < 1 / 2000 := by
    rw [AllocationInstance.epsC_def]
    refine (min_le_left _ _).trans_lt ?_
    rw [claimCounterInstance_wMax, claimCounter_phaseStart_28]
    have heq : 1 / δ = 100 := by dsimp [δ]; norm_num
    rw [heq]
    push_cast
    have hsq : Real.sqrt (2 * Real.log 100 / 536870912) < (1 / 5000 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hlin : 2 * Real.log 100 / 536870912 < (1 / 25000 : ℝ) := by linarith
    linarith
  have hγ : 0 < claimCounterInstance.gamma := by rw [claimCounter_gamma]; norm_num
  have hcard2 : Fintype.card (Unit ⊕ Unit) = 2 := by decide
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    simpa using claim_real_log_lt_of_lt_exp_nat (x := 2) (n := 1) (by norm_num) (by norm_num)
  have hrt2 : Real.sqrt (Real.log (Fintype.card (Unit ⊕ Unit))) ≤ 1 := by
    rw [hcard2]; push_cast; exact Real.sqrt_le_one.mpr hlog2.le
  have hexp_neg9 : (1 / 5000000000 : ℝ) < Real.exp (-9) := by
    rw [Real.exp_neg]
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have he9 : Real.exp 9 ≤ (3 : ℝ) ^ 9 := by
      have h9 : (9 : ℝ) = ((9 : ℕ) : ℝ) * 1 := by norm_num
      rw [h9, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le he3.le 9
    have he9_pos : 0 < Real.exp 9 := Real.exp_pos 9
    have hinv : (1 / (3 : ℝ) ^ 9) ≤ (Real.exp 9)⁻¹ := by
      rw [one_div]; exact inv_anti₀ he9_pos he9
    linarith [show (1 / 5000000000 : ℝ) < 1 / (3 : ℝ) ^ 9 by norm_num]
  have hweight_of_cum : ∀ s ≤ claimCounterInstance.phaseHalf 28,
      cumExpertLoss (claimCounterInstance.virtualLoss κ δ 28 ω) s (.inl ()) -
        cumExpertLoss (claimCounterInstance.virtualLoss κ δ 28 ω) s (.inr ()) ≤
        (s : ℝ) * claimCounterInstance.epsC δ 28 →
      (1 / 5000000000 : ℝ) *
          (claimCounterInstance.virtualWeight κ δ 28 ω s (.inr ())).toReal <
        (claimCounterInstance.virtualWeight κ δ 28 ω s (.inl ())).toReal := by
    intro s hs hcum
    rw [claimCounterInstance.virtualWeight_eq_scheduledHedgeForecaster κ δ 28 ω hγ s,
      toReal_scheduledHedgeForecaster_apply, toReal_scheduledHedgeForecaster_apply,
      hedgeWeight_def, hedgeWeight_def, toReal_uniformPMF_apply, toReal_uniformPMF_apply]
    have hZ : 0 < ∑ e' : Unit ⊕ Unit, (uniformPMF (Unit ⊕ Unit) e').toReal *
        Real.exp (-(anytimeHedgeRate (Fintype.card (Unit ⊕ Unit)) claimCounterInstance.gamma s) *
          cumExpertLoss (claimCounterInstance.virtualLoss κ δ 28 ω) s e') := by
      refine Finset.sum_pos (fun e _ ↦ ?_) Finset.univ_nonempty
      rw [toReal_uniformPMF_apply]; exact mul_pos (by positivity) (Real.exp_pos _)
    have hu : 0 < (Fintype.card (Unit ⊕ Unit) : ℝ)⁻¹ := by positivity
    let ηs := anytimeHedgeRate (Fintype.card (Unit ⊕ Unit)) claimCounterInstance.gamma s
    let Li := cumExpertLoss (claimCounterInstance.virtualLoss κ δ 28 ω) s (.inl ())
    let Lr := cumExpertLoss (claimCounterInstance.virtualLoss κ δ 28 ω) s (.inr ())
    have hη_nn : 0 ≤ ηs := by
      dsimp only [ηs]; rw [anytimeHedgeRate_def]
      exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
    have hη_le : ηs ≤ 1 / Real.sqrt ((s : ℝ) + 1) := by
      dsimp only [ηs]; rw [anytimeHedgeRate_def, claimCounter_gamma, one_mul]
      exact div_le_div_of_nonneg_right hrt2 (Real.sqrt_nonneg _)
    have hprod_le : ηs * (Li - Lr) ≤ 9 := by
      have hs_le : (s : ℝ) ≤ 268435456 := by
        rw [claimCounter_phaseHalf_28] at hs; exact_mod_cast hs
      have h1 : ηs * (Li - Lr) ≤ ηs * ((s : ℝ) * claimCounterInstance.epsC δ 28) :=
        mul_le_mul_of_nonneg_left hcum hη_nn
      have h2 : ηs * ((s : ℝ) * claimCounterInstance.epsC δ 28) ≤
          ((s : ℝ) / Real.sqrt ((s : ℝ) + 1)) * (1 / 2000) := by
        calc
          ηs * ((s : ℝ) * claimCounterInstance.epsC δ 28)
            ≤ (1 / Real.sqrt ((s : ℝ) + 1)) * ((s : ℝ) * (1 / 2000)) :=
              mul_le_mul hη_le
                (mul_le_mul_of_nonneg_left hεC_sq_lt.le (Nat.cast_nonneg s))
                (mul_nonneg (Nat.cast_nonneg s) hεC_nn) (by positivity)
          _ = ((s : ℝ) / Real.sqrt ((s : ℝ) + 1)) * (1 / 2000) := by ring
      have h3 : (s : ℝ) / Real.sqrt ((s : ℝ) + 1) ≤ 16384 := by
        have hpos : 0 < Real.sqrt ((s : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
        rw [div_le_iff₀ hpos]
        have hrt_s : Real.sqrt (s : ℝ) ≤ 16384 := by
          refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
          have : (268435456 : ℝ) = 16384 ^ 2 := by norm_num
          linarith
        have hrt_le : Real.sqrt (s : ℝ) ≤ Real.sqrt ((s : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith)
        calc
          (s : ℝ) = Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) :=
            (Real.mul_self_sqrt (Nat.cast_nonneg s)).symm
          _ ≤ 16384 * Real.sqrt ((s : ℝ) + 1) :=
            mul_le_mul hrt_s hrt_le (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hexp_gt : (1 / 5000000000 : ℝ) * Real.exp (-ηs * Lr) < Real.exp (-ηs * Li) := by
      have h_le : Real.exp (-9) ≤ Real.exp (-(ηs * (Li - Lr))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h_id : Real.exp (-ηs * Li) = Real.exp (-(ηs * (Li - Lr))) * Real.exp (-ηs * Lr) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h_id]
      exact mul_lt_mul_of_pos_right (hexp_neg9.trans_le h_le) (Real.exp_pos _)
    calc
      (1 / 5000000000 : ℝ) *
          ((Fintype.card (Unit ⊕ Unit) : ℝ)⁻¹ * Real.exp (-ηs * Lr) / _)
        = (Fintype.card (Unit ⊕ Unit) : ℝ)⁻¹ *
            ((1 / 5000000000 : ℝ) * Real.exp (-ηs * Lr)) / _ := by ring
      _ < (Fintype.card (Unit ⊕ Unit) : ℝ)⁻¹ * Real.exp (-ηs * Li) / _ :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hexp_gt hu) hZ
  intro s
  induction s with
  | zero =>
    intro hs
    have h0 : cumExpertLoss (claimCounterInstance.virtualLoss κ δ 28 ω) 0 (.inl ()) -
        cumExpertLoss (claimCounterInstance.virtualLoss κ δ 28 ω) 0 (.inr ()) ≤
        ((0 : ℕ) : ℝ) * claimCounterInstance.epsC δ 28 := by simp
    exact ⟨h0, hweight_of_cum 0 hs h0⟩
  | succ s ih =>
    intro hs
    obtain ⟨hcum_s, hw_s⟩ := ih (Nat.le_of_succ_le hs)
    have hs_lt_ps : s < claimCounterInstance.phaseStart 28 := by
      have h2 := claimCounterInstance.two_mul_phaseHalf 28; omega
    have harr_s : arrivalRV s ω = 1 := harr s hs_lt_ps
    have hact_s : claimCounterInstance.virtualAction κ δ 28 ω s = 1 := by
      rw [claimCounterInstance.virtualAction_def, harr_s]
      exact claimCounter_oracle_eq_one hκ hw_s
    have hloss_inl : claimCounterInstance.virtualLoss κ δ 28 ω s (.inl ()) =
        claimCounterInstance.epsC δ 28 := by
      rw [claimCounterInstance.virtualLoss_inl, harr_s, hact_s, hhat,
        claimCounter_expectedReward 1 1]
      simp
    have hloss_inr : 0 ≤ claimCounterInstance.virtualLoss κ δ 28 ω s (.inr ()) := by
      rw [claimCounterInstance.virtualLoss_inr]
      have hv := claimCounterInstance.expectedVolume_le_vMax ()
        (arrivalRV s ω) (claimCounterInstance.virtualAction κ δ 28 ω s)
      have hm : min (claimCounterInstance.capacity ()) claimCounterInstance.vMax =
          claimCounterInstance.vMax := min_eq_right (by
        rw [claimCounterInstance_capacity, claimCounter_vMax]; norm_num)
      linarith
    have hcum_succ : cumExpertLoss (claimCounterInstance.virtualLoss κ δ 28 ω) (s + 1) (.inl ()) -
        cumExpertLoss (claimCounterInstance.virtualLoss κ δ 28 ω) (s + 1) (.inr ()) ≤
        ((s + 1 : ℕ) : ℝ) * claimCounterInstance.epsC δ 28 := by
      rw [cumExpertLoss_succ, cumExpertLoss_succ, hloss_inl]
      push_cast; linarith
    exact ⟨hcum_succ, hweight_of_cum (s + 1) hs hcum_succ⟩

/-- **Erratum 3 counterexample (`claim:bound_hat_W`, `iMWU_v7.tex`, line 597)**:
On the regular `RepairedAssCap` instance `claimCounterInstance` (`cMin = 1 / 100`, `dMax = 2`,
`tauBase = dMax = 2`, `ξ = 1 / 10^8`), at `δ = 1 / 100`, `q = 28`, and `t = barTauStart 28`
(satisfying `4096 * (gamma / cMin)^2 * log((|I_r| + |I_c|) / δ) ≤ phaseStart 28` and
`t < phaseEnd 28`), for every optimization oracle `κ` and warm-up action `warmup`, the
conditional expected reward `P[hatReward t () | historySigma (phaseStart 28)]` under `etaPaper`
falls strictly below the paper's unscaled RHS `(1 - etaPaper) * lpSVal - epsA - epsB - epsC -
(1 + lpSVal) * epsD` with probability `1 > 6 * δ`. -/
theorem claim_bound_hat_W_paper_counterexample
    {κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2} (hκ : claimCounterInstance.IsOptOracle κ)
    (warmup : Fin 2) :
    let δ : ℝ := 1 / 100
    let q : ℕ := 28
    let t : ℕ := claimCounterInstance.barTauStart q
    let rhs : ℝ := (1 - claimCounterInstance.etaPaper) * claimCounterInstance.lpSVal -
      claimCounterInstance.epsA δ q - claimCounterInstance.epsB δ q -
      claimCounterInstance.epsC δ q -
      (1 + claimCounterInstance.lpSVal) * claimCounterInstance.epsD δ q
    6 * δ < claimCounterInstance.pathMeasure.real
      {ω : SamplePath Unit Unit (Fin 2) (Fin 2) |
        claimCounterInstance.pathMeasure[
          fun ω' ↦ hatReward claimCounterInstance κ warmup δ claimCounterInstance.etaPaper t () ω' |
          historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
            (claimCounterInstance.phaseStart q)] ω < rhs} := by
  intro δ q t rhs
  have ht1 : claimCounterInstance.phaseStart q ≤ t :=
    claimCounterInstance.phaseStart_le_barTauStart q
  have ht2 : t < claimCounterInstance.phaseEnd q := claimCounterInstance_phase28_cond.2
  have hce := claimCounterInstance.condExp_hatReward_ae_eq κ warmup δ claimCounterInstance.etaPaper
    claimCounterInstance.etaPaper_nonneg ht1 ht2 ()
  have hae_arr : ∀ᵐ ω ∂claimCounterInstance.pathMeasure,
      ∀ r < claimCounterInstance.phaseStart q, arrivalRV r ω = 1 := by
    have hstep : ∀ r : ℕ, ∀ᵐ ω ∂claimCounterInstance.pathMeasure, arrivalRV r ω = 1 := fun r ↦ by
      have h0 : claimCounterInstance.arrivalProb.toMeasure ({(1 : Fin 2)} : Set (Fin 2))ᶜ = 0 := by
        have hc : ({(1 : Fin 2)} : Set (Fin 2))ᶜ = {(0 : Fin 2)} := by ext j; fin_cases j <;> simp
        rw [hc, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
        exact claimArrivalPMF_apply 0
      have hmap : (claimCounterInstance.pathMeasure.map (arrivalRV r))
          ({(1 : Fin 2)} : Set (Fin 2))ᶜ = 0 := by
        rwa [claimCounterInstance.map_arrivalRV r]
      exact (ae_of_ae_map (measurable_arrivalRV r).aemeasurable (ae_iff.mpr hmap)).mono
        fun _ h ↦ Set.mem_singleton_iff.mp h
    have hall :=
      (Filter.eventually_all_finset (Finset.range (claimCounterInstance.phaseStart q))).mpr
        fun r _ ↦ hstep r
    exact hall.mono fun ω hω r hr ↦ hω r (Finset.mem_range.mpr hr)
  have hsum_eq : ∀ {ω}, (∀ r < claimCounterInstance.phaseStart q, arrivalRV r ω = 1) →
      (∑ s : Fin (claimCounterInstance.phaseHalf q), ∑ j : Fin 2,
        (claimCounterInstance.arrivalProb j).toReal *
          claimCounterInstance.expectedReward () j
            (κ (claimCounterInstance.virtualWeight κ δ q ω s.1) j)) /
        (claimCounterInstance.phaseHalf q : ℝ) = 1 := fun {ω} harr ↦ by
    have hterm : ∀ s : Fin (claimCounterInstance.phaseHalf q), ∑ j : Fin 2,
        (claimCounterInstance.arrivalProb j).toReal *
          claimCounterInstance.expectedReward () j
            (κ (claimCounterInstance.virtualWeight κ δ q ω s.1) j) = 1 := fun s ↦ by
      rw [Fin.sum_univ_two]
      change (claimArrivalPMF 0).toReal * _ + (claimArrivalPMF 1).toReal * _ = 1
      rw [claimArrivalPMF_apply 0, claimArrivalPMF_apply 1]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, ENNReal.toReal_zero, zero_mul, zero_add,
        ENNReal.toReal_one, one_mul]
      have hw := (claimCounter_virtualWeight_gt hκ harr s.1 s.2.le).2
      rw [claimCounter_oracle_eq_one hκ hw, claimCounter_expectedReward 1 1]
      simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_pos.mpr (claimCounterInstance.one_le_phaseHalf q)).ne'
  have hlog200_gt : (5 : ℝ) < Real.log 200 := by
    simpa using claim_nat_lt_real_log_of_exp_lt (x := (200 : ℝ)) (n := 5)
      (by norm_num) (by norm_num)
  have hlog200_lt : Real.log 200 < (6 : ℕ) :=
    claim_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  have hlog100_lt : Real.log 100 < (5 : ℕ) :=
    claim_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
  have hlog100' : Real.log 100 < 5 := by exact_mod_cast hlog100_lt
  have hbar_gt : (0.077 : ℝ) < claimCounterInstance.barEpsD δ q := by
    rw [AllocationInstance.barEpsD_def, AllocationInstance.epsD_def, claimCounter_gamma,
      claimCounter_cMin, claimCounter_phaseStart_28, Fintype.card_unit]
    have heq : (((1 + 1 : ℕ) : ℝ) / δ) = 200 := by dsimp [δ]; norm_num
    rw [heq]
    have hsq : (0.077 / 800 : ℝ) < Real.sqrt (Real.log 200 / (536870912 : ℝ)) := by
      refine (Real.lt_sqrt (by norm_num)).mpr ?_
      have : (0.077 / 800 : ℝ) ^ 2 < 5 / 536870912 := by norm_num
      linarith [hlog200_gt]
    norm_num at hsq ⊢
    linarith
  have hlhs_lt : ∀ᵐ ω ∂claimCounterInstance.pathMeasure,
      claimCounterInstance.pathMeasure[
        fun ω' ↦ hatReward claimCounterInstance κ warmup δ claimCounterInstance.etaPaper t () ω' |
        historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
          (claimCounterInstance.phaseStart q)] ω < (0.93 : ℝ) := by
    filter_upwards [hce, hae_arr] with ω hω harr
    rw [hω, hsum_eq harr, mul_one]
    have hden : (1.077 : ℝ) < 1 + claimCounterInstance.barEpsD δ q +
        claimCounterInstance.etaPaper := by
      linarith [claimCounterInstance.etaPaper_nonneg]
    exact (div_lt_div_of_pos_left zero_lt_one (by norm_num) hden).trans (by norm_num)
  have heta_lt : claimCounterInstance.etaPaper < 1 / 2000 := by
    rw [AllocationInstance.etaPaper_def, claimCounter_xi, Fintype.card_unit]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hlog : Real.log ((1 : ℝ) / (1 / 100000000 : ℝ)) < (20 : ℕ) :=
      claim_real_log_lt_of_lt_exp_nat (by norm_num) (by norm_num)
    norm_num at hlog ⊢
    linarith
  have hepsD_lt : claimCounterInstance.epsD δ q < 1 / 1000 := by
    rw [AllocationInstance.epsD_def, claimCounter_gamma, claimCounter_phaseStart_28,
      Fintype.card_unit]
    have heq : (((1 + 1 : ℕ) : ℝ) / δ) = 200 := by dsimp [δ]; norm_num
    rw [heq]
    have hsq : Real.sqrt (Real.log 200 / (536870912 : ℝ)) < (1 / 8000 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num at hlog200_lt ⊢; linarith)
    linarith
  have hepsA_lt : claimCounterInstance.epsA δ q < 1 / 250 := by
    rw [AllocationInstance.epsA_def, claimCounter_gamma, claimCounter_cMin,
      claimCounter_phaseStart_28, Fintype.card_unit]
    have heq : ((1 : ℕ) : ℝ) / δ = 100 := by dsimp [δ]; norm_num
    rw [heq]
    push_cast
    have hrad : 2 * 1 / (1 / 100 * (536870912 : ℝ)) * Real.log 100 < (1 / 600 : ℝ) ^ 2 := by
      linarith
    have hsq : Real.sqrt (2 * 1 / (1 / 100 * (536870912 : ℝ)) * Real.log 100) < (1 / 600 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr hrad
    have hlin : 4 * 1 / (1 / 100 * (536870912 : ℝ)) * Real.log 100 < (1 / 10000 : ℝ) := by
      linarith
    linarith
  have hepsB_lt : claimCounterInstance.epsB δ q < 1 / 2000 := by
    rw [AllocationInstance.epsB_def, claimCounterInstance_wMax, claimCounter_phaseStart_28,
      Fintype.card_unit]
    have heq : ((1 : ℕ) : ℝ) / δ = 100 := by dsimp [δ]; norm_num
    rw [heq]
    push_cast
    have hsq : Real.sqrt (Real.log 100 / 536870912) < (1 / 4000 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    linarith
  have hepsC_lt : claimCounterInstance.epsC δ q < 1 / 2000 := by
    rw [AllocationInstance.epsC_def]
    refine (min_le_left _ _).trans_lt ?_
    rw [claimCounterInstance_wMax, claimCounter_phaseStart_28]
    have heq : 1 / δ = 100 := by dsimp [δ]; norm_num
    rw [heq]
    push_cast
    have hsq : Real.sqrt (2 * Real.log 100 / 536870912) < (1 / 5000 : ℝ) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hlin : 2 * Real.log 100 / 536870912 < (1 / 10000 : ℝ) := by linarith
    linarith
  have hrhs_gt : (0.99 : ℝ) < rhs := by
    dsimp only [rhs]; rw [claimCounterInstance_lpSVal]; linarith
  have hae_mem : ∀ᵐ ω ∂claimCounterInstance.pathMeasure,
      claimCounterInstance.pathMeasure[
        fun ω' ↦ hatReward claimCounterInstance κ warmup δ claimCounterInstance.etaPaper t () ω' |
        historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
          (claimCounterInstance.phaseStart q)] ω < rhs :=
    hlhs_lt.mono fun _ hω ↦ hω.trans (lt_trans (by norm_num) hrhs_gt)
  have hmeas : MeasurableSet
      {ω : SamplePath Unit Unit (Fin 2) (Fin 2) |
        claimCounterInstance.pathMeasure[
          fun ω' ↦ hatReward claimCounterInstance κ warmup δ claimCounterInstance.etaPaper t () ω' |
          historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
            (claimCounterInstance.phaseStart q)] ω < rhs} := by
    change MeasurableSet (claimCounterInstance.pathMeasure[
        fun ω' ↦ hatReward claimCounterInstance κ warmup δ claimCounterInstance.etaPaper t () ω' |
        historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
          (claimCounterInstance.phaseStart q)] ⁻¹' Set.Iio rhs)
    exact (stronglyMeasurable_condExp.mono (historySigma_le _)).measurable measurableSet_Iio
  have hcompl0 : claimCounterInstance.pathMeasure.real
      {ω : SamplePath Unit Unit (Fin 2) (Fin 2) |
        claimCounterInstance.pathMeasure[
          fun ω' ↦ hatReward claimCounterInstance κ warmup δ claimCounterInstance.etaPaper t () ω' |
          historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
            (claimCounterInstance.phaseStart q)] ω < rhs}ᶜ = 0 := by
    rw [measureReal_def, Set.compl_ofPred, ae_iff.mp hae_mem, ENNReal.toReal_zero]
  have hprob1 : claimCounterInstance.pathMeasure.real
      {ω : SamplePath Unit Unit (Fin 2) (Fin 2) |
        claimCounterInstance.pathMeasure[
          fun ω' ↦ hatReward claimCounterInstance κ warmup δ claimCounterInstance.etaPaper t () ω' |
          historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
            (claimCounterInstance.phaseStart q)] ω < rhs} = 1 := by
    rw [measureReal_compl hmeas, probReal_univ] at hcompl0
    linarith
  rw [hprob1]
  dsimp only [δ]; norm_num

end ClaimCounterexample

end Papers.arxiv_2212_02855
