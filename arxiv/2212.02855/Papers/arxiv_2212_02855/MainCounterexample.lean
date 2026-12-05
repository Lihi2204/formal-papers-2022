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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2212_02855.EmpiricalMWU
import Papers.arxiv_2212_02855.StepExpectations
import TauCeti.Probability.Independence.CondExp

/-!
# Main Regret & Phase Concentration Counterexamples under `AssCap` (`thm:main`, `lem:correlated`)

This module constructs an explicit regular allocation instance `mainCounterInstance` witnessing
that Lemma `lem:correlated` and Theorem `thm:main` (`iMWU_v7.tex`,
lines 622–625 and 373–381, `arXiv:2212.02855v1`) fail under Assumption 1 (`AssCap`) and the
paper's unscaled discount `etaPaper` for **every** choice of the hidden `O(·)` constant `C : ℝ`:

- `mainCounterInstance`: deterministic single-reward, single-resource instance (`|I_r| = |I_c| = 1`)
  with unit capacity `c_1 = 1`, `aMax = 9999 / 10000`, `dMax = 2`, `wMax = 1`, and
  `ξ = 9999 / 10000`, satisfying `IsRegular` and `AssCap` (`etaPaper ≤ 1 / 100`).
- `mainCounterInstance_ipCVal_even` and `mainCounterInstance_lpSVal`: `1 / 2 ≤ ipCVal (2 * m)` for
  all `m ≥ 1` and `lpSVal = 5000 / 9999`.
- `lem_correlated_paper_counterexample` and `thm_main_paper_counterexample`: for every `C : ℝ`,
  `iMWUPolicy` with `etaPaper` violates Lemma `lem:correlated` (even on phases satisfying the
  warm-up threshold) and Theorem `thm:main`.

## Formalization Notes

Documents Erratum 4 (`lem:correlated` and `thm:main`); see `Papers/arxiv_2212_02855/MainRegret.lean`
and `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

section MainCounterexample

/-- Deterministic arrival distribution placing unit mass on active customer type `1`. -/
noncomputable def mainArrivalPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun j : Fin 2 ↦ if j = 1 then (1 : ℝ≥0∞) else 0) (by simp)

/-- Deterministic outcome yielding reward `1`, resource usage `9999 / 10000`, and duration `2`. -/
noncomputable def mainOutcome : Outcome Unit Unit :=
  (fun _ ↦ (1 : ℝ), fun _ ↦ (9999 / 10000 : ℝ), fun _ ↦ 2)

/-- Regular single-reward, single-resource allocation instance (`ξ = 9999 / 10000`, `dMax = 2`)
satisfying `AssCap` on which Theorem `thm:main` (`iMWU_v7.tex`, lines 373–381) fails under
`etaPaper` for every constant `C : ℝ` in the `O(log T / √T)` term. -/
noncomputable def mainCounterInstance : AllocationInstance Unit Unit (Fin 2) (Fin 2) where
  nullCustomer := 0
  nullAction := 0
  capacity := fun _ ↦ 1
  arrivalProb := mainArrivalPMF
  outcomeDist j k :=
    if j = 1 ∧ k = 1 then Measure.dirac mainOutcome else Measure.dirac (0, 0, 0)
  wMax := 1
  aMax := 9999 / 10000
  dMax := 2

private lemma mainArrivalPMF_apply (j : Fin 2) :
    mainArrivalPMF j = if j = 1 then (1 : ℝ≥0∞) else 0 := by simp [mainArrivalPMF]

@[simp] theorem mainCounterInstance_wMax : mainCounterInstance.wMax = 1 := rfl
@[simp] theorem mainCounterInstance_aMax : mainCounterInstance.aMax = 9999 / 10000 := rfl
@[simp] theorem mainCounterInstance_dMax : mainCounterInstance.dMax = 2 := rfl
@[simp] theorem mainCounterInstance_capacity (i : Unit) : mainCounterInstance.capacity i = 1 := rfl

/-- Regularity witness for `mainCounterInstance`. -/
instance mainCounterInstance_isRegular : mainCounterInstance.IsRegular where
  capacity_pos _ := by norm_num [mainCounterInstance]
  outcomeDist_prob j k := by dsimp [mainCounterInstance]; split_ifs <;> infer_instance
  wMax_nonneg := by norm_num [mainCounterInstance]
  aMax_nonneg := by norm_num [mainCounterInstance]
  nullCustomer_zero k := by simp [mainCounterInstance]
  nullAction_zero j := by simp [mainCounterInstance]
  reward_mem_Icc j k i := by dsimp [mainCounterInstance, mainOutcome]; split_ifs <;> norm_num
  usage_mem_Icc j k i := by dsimp [mainCounterInstance, mainOutcome]; split_ifs <;> norm_num
  duration_le j k i := by dsimp [mainCounterInstance, mainOutcome]; split_ifs <;> simp

private lemma mainCounter_cMin : mainCounterInstance.cMin = 1 := by
  rw [AllocationInstance.cMin_def]
  exact le_antisymm
    ((Finset.inf'_le _ (Finset.mem_univ ())).trans_eq (mainCounterInstance_capacity ()))
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun _ _ ↦ (mainCounterInstance_capacity ()).ge)

private lemma mainCounter_xi : mainCounterInstance.xi = 9999 / 10000 := by
  rw [AllocationInstance.xi_def, mainCounter_cMin, mainCounterInstance_aMax]; norm_num

private lemma mainCounter_expectedReward (j k : Fin 2) :
    mainCounterInstance.expectedReward () j k = if j = 1 ∧ k = 1 then (1 : ℝ) else 0 := by
  rw [AllocationInstance.expectedReward_def]; dsimp only [mainCounterInstance]
  split_ifs <;> [rw [integral_dirac' _ _ (measurable_outcome_reward ()).stronglyMeasurable];
    rw [integral_dirac' _ _ (measurable_outcome_reward ()).stronglyMeasurable]] <;> rfl

private lemma mainCounter_expectedVolume (j k : Fin 2) :
    mainCounterInstance.expectedVolume () j k = if j = 1 ∧ k = 1 then (9999 / 5000 : ℝ) else 0 := by
  rw [AllocationInstance.expectedVolume_def]
  have hmeas : Measurable (fun u : Outcome Unit Unit ↦ u.2.1 () * (u.2.2 () : ℝ)) :=
    (measurable_outcome_usage ()).mul
      ((measurable_from_top (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_outcome_duration ()))
  dsimp only [mainCounterInstance]; split_ifs
  · rw [integral_dirac' _ _ hmeas.stronglyMeasurable]; norm_num [mainOutcome]
  · rw [integral_dirac' _ _ hmeas.stronglyMeasurable]; simp

private lemma mainCounter_vMax : mainCounterInstance.vMax = 9999 / 5000 :=
  le_antisymm (mainCounterInstance.vMax_le_aMax_mul_dMax.trans_eq
    (by norm_num [mainCounterInstance]))
    (by simpa [mainCounter_expectedVolume] using mainCounterInstance.expectedVolume_le_vMax () 1 1)

private lemma mainCounter_gamma : mainCounterInstance.gamma = 9999 / 5000 := by
  rw [AllocationInstance.gamma_def, mainCounter_vMax, mainCounterInstance_wMax]; norm_num

private lemma mainCounter_tauBase : mainCounterInstance.tauBase = 2 := by
  norm_num [AllocationInstance.tauBase_def, mainCounterInstance]

private lemma mainCounter_phaseStart (q : ℕ) :
    mainCounterInstance.phaseStart q = 2 ^ (q + 1) := by
  rw [AllocationInstance.phaseStart_def, mainCounter_tauBase, pow_succ, mul_comm]

private lemma mainCounter_phaseEnd (q : ℕ) :
    mainCounterInstance.phaseEnd q = 2 ^ (q + 2) := by
  rw [mainCounterInstance.phaseEnd_eq_two_mul_phaseStart, mainCounter_phaseStart,
    show q + 2 = (q + 1) + 1 by omega, pow_succ (2 : ℕ) (q + 1), mul_comm]

private lemma mainCounter_etaPaper_le : mainCounterInstance.etaPaper ≤ 1 / 100 := by
  rw [AllocationInstance.etaPaper_def, mainCounter_xi, Fintype.card_unit, Nat.cast_one]
  have hlog : Real.log ((1 : ℝ) / (9999 / 10000 : ℝ)) ≤ (1 : ℝ) / (9999 / 10000 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hprod : (9999 / 10000 : ℝ) * Real.log ((1 : ℝ) / (9999 / 10000 : ℝ)) ≤ (1 / 100 : ℝ) ^ 2 :=
    by nlinarith
  exact (Real.sqrt_le_sqrt hprod).trans_eq (Real.sqrt_sq (by norm_num))

/-- `mainCounterInstance` satisfies Assumption 1 (`AssCap`: `ξ * log(|I_c| / ξ) ≤ 1`). -/
theorem mainCounterInstance_assCap : mainCounterInstance.AssCap := by
  rw [AllocationInstance.assCap_def, mainCounter_xi, Fintype.card_unit]
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / (9999 / 10000 : ℝ))
  nlinarith

private lemma mainCounter_ae_arrival_eq_one (t : ℕ) :
    ∀ᵐ ω ∂mainCounterInstance.pathMeasure, arrivalRV t ω = 1 := by
  have h0 : mainCounterInstance.arrivalProb.toMeasure ({(1 : Fin 2)} : Set (Fin 2))ᶜ = 0 := by
    rw [show ({(1 : Fin 2)} : Set (Fin 2))ᶜ = {(0 : Fin 2)} by ext j; fin_cases j <;> simp,
      PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
    exact mainArrivalPMF_apply 0
  have hmap : (mainCounterInstance.pathMeasure.map (arrivalRV t))
      ({(1 : Fin 2)} : Set (Fin 2))ᶜ = 0 := by rwa [mainCounterInstance.map_arrivalRV t]
  exact (ae_of_ae_map (measurable_arrivalRV t).aemeasurable (ae_iff.mpr hmap)).mono
    fun _ h ↦ Set.mem_singleton_iff.mp h

private lemma measurableSet_singleton_outcome (u₀ : Outcome Unit Unit) :
    MeasurableSet ({u₀} : Set (Outcome Unit Unit)) := by
  have h1 : ∀ c : ℝ, MeasurableSet ({fun _ : Unit ↦ c} : Set (Unit → ℝ)) := fun c ↦ by
    have heq : ({fun _ : Unit ↦ c} : Set (Unit → ℝ)) = (fun f : Unit → ℝ ↦ f ()) ⁻¹' {c} := by
      ext f; exact ⟨fun hf ↦ by rw [Set.mem_singleton_iff.mp hf]; rfl,
        fun hf ↦ funext fun ⟨⟩ ↦ Set.mem_singleton_iff.mp hf⟩
    rw [heq]; exact (measurable_pi_apply ()) (measurableSet_singleton c)
  have h2 : ∀ n : ℕ, MeasurableSet ({fun _ : Unit ↦ n} : Set (Unit → ℕ)) := fun n ↦ by
    have heq : ({fun _ : Unit ↦ n} : Set (Unit → ℕ)) = (fun f : Unit → ℕ ↦ f ()) ⁻¹' {n} := by
      ext f; exact ⟨fun hf ↦ by rw [Set.mem_singleton_iff.mp hf]; rfl,
        fun hf ↦ funext fun ⟨⟩ ↦ Set.mem_singleton_iff.mp hf⟩
    rw [heq]; exact (measurable_pi_apply ()) (measurableSet_singleton n)
  convert (h1 (u₀.1 ())).prod ((h1 (u₀.2.1 ())).prod (h2 (u₀.2.2 ()))) using 1
  ext ⟨w, a, d⟩; constructor
  · intro h; rcases Prod.mk.inj (Set.mem_singleton_iff.mp h) with ⟨hw, hrest⟩
    rcases Prod.mk.inj hrest with ⟨ha, hd⟩
    exact ⟨Set.mem_singleton_iff.mpr (by ext ⟨⟩; rw [hw]),
      Set.mem_singleton_iff.mpr (by ext ⟨⟩; rw [ha]),
      Set.mem_singleton_iff.mpr (by ext ⟨⟩; rw [hd])⟩
  · rintro ⟨hw, ha, hd⟩; rw [Set.mem_singleton_iff] at hw ha hd ⊢
    exact Prod.ext hw (Prod.ext ha hd)

private lemma mainCounter_ae_outcome_one (t : ℕ) :
    ∀ᵐ ω ∂mainCounterInstance.pathMeasure, outcomeRV t 1 1 ω = mainOutcome := by
  have hae : ∀ᵐ u ∂(mainCounterInstance.outcomeDist 1 1), u = mainOutcome := by
    rw [ae_iff]; change (Measure.dirac mainOutcome) ({mainOutcome}ᶜ) = 0
    rw [Measure.dirac_apply' _ (measurableSet_singleton_outcome mainOutcome).compl]; simp
  rw [← mainCounterInstance.map_outcomeRV t 1 1] at hae
  exact ae_of_ae_map (measurable_outcomeRV t 1 1).aemeasurable hae

private lemma mainCounter_ae_outcome_zero (t : ℕ) (j k : Fin 2) (h : ¬ (j = 1 ∧ k = 1)) :
    ∀ᵐ ω ∂mainCounterInstance.pathMeasure, outcomeRV t j k ω = (0, 0, 0) := by
  let u0 : Outcome Unit Unit := (0, 0, 0)
  have hae : ∀ᵐ u ∂(mainCounterInstance.outcomeDist j k), u = u0 := by
    rw [ae_iff, show mainCounterInstance.outcomeDist j k = Measure.dirac u0 from
      by dsimp [mainCounterInstance]; exact ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    change (Measure.dirac u0) ({u0}ᶜ) = 0
    rw [Measure.dirac_apply' _ (measurableSet_singleton_outcome u0).compl]; simp
  rw [← mainCounterInstance.map_outcomeRV t j k] at hae
  exact ae_of_ae_map (measurable_outcomeRV t j k).aemeasurable hae

private lemma mainCounter_ae_step_det (t : ℕ) :
    ∀ᵐ ω ∂mainCounterInstance.pathMeasure,
      arrivalRV t ω = 1 ∧ outcomeRV t 1 1 ω = mainOutcome ∧ outcomeRV t 1 0 ω = (0, 0, 0) := by
  filter_upwards [mainCounter_ae_arrival_eq_one t, mainCounter_ae_outcome_one t,
    mainCounter_ae_outcome_zero t 1 0 (by decide)] with _ h1 h2 h3 using ⟨h1, h2, h3⟩

/-- On `mainCounterInstance`, the deterministic parity-alternating policy (`1` at even steps, `0`
at odd steps) is `(IP-C)`-feasible and achieves expected time-averaged reward `1 / 2` on every even
horizon `2 * m` (`m ≥ 1`). -/
theorem mainCounterInstance_ipCVal_even {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) ≤ mainCounterInstance.ipCVal (2 * m) := by
  let π : Policy Unit Unit (Fin 2) (Fin 2) := fun t _ ↦ if t % 2 = 0 then 1 else 0
  have hna : IsNonAnticipatory π := fun t ↦ by dsimp [π]; exact measurable_const
  have hall_det : ∀ᵐ ω ∂mainCounterInstance.pathMeasure, ∀ t ∈ Finset.range (2 * m),
      arrivalRV t ω = 1 ∧ outcomeRV t 1 1 ω = mainOutcome ∧ outcomeRV t 1 0 ω = (0, 0, 0) :=
    (ae_ball_iff (Finset.range (2 * m)).countable_toSet).mpr fun t _ ↦ mainCounter_ae_step_det t
  have hfeas : mainCounterInstance.IsIPCFeasible (2 * m) π := by
    refine ⟨hna, fun () t ht ↦ hall_det.mono fun ω hω ↦ ?_⟩
    have ht_lt : t < 2 * m := Finset.mem_range.mp ht
    rw [occupiedResources_def, mainCounterInstance_capacity]
    have hsub : ∑ τ ∈ Finset.range (t + 1),
          (if t - τ + 1 ≤ policyDuration π τ () ω then policyUsage π τ () ω else 0) =
        ∑ τ ∈ (Finset.range (t + 1)).filter (fun τ ↦ t ≤ τ + 1),
          (if t - τ + 1 ≤ policyDuration π τ () ω then policyUsage π τ () ω else 0) := by
      refine (Finset.sum_filter_of_ne fun τ hτ hne ↦ ?_).symm
      by_contra hle; apply hne
      have hτ_lt : τ < 2 * m := (Finset.mem_range.mp hτ).trans_le ht_lt
      obtain ⟨harr, ho1, ho0⟩ := hω τ (Finset.mem_range.mpr hτ_lt)
      have hd_le : policyDuration π τ () ω ≤ 2 := by
        rw [policyDuration_def, policyOutcome_def, harr]
        dsimp only [π]; split_ifs
        · rw [ho1]; norm_num [mainOutcome]
        · rw [ho0]; simp
      have : t - τ + 1 ≤ 2 := (ite_ne_right_iff.mp hne).1.trans hd_le
      omega
    rw [hsub]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hf0 : (Finset.range 1).filter (fun τ ↦ 0 ≤ τ + 1) = {0} := by decide
      rw [hf0, Finset.sum_singleton]
      obtain ⟨harr, ho1, _⟩ := hω 0 (Finset.mem_range.mpr (by omega))
      rw [policyDuration_def, policyUsage_def, policyOutcome_def, harr]
      dsimp only [π]; simp [ho1, mainOutcome]; norm_num
    · have hf2 : (Finset.range (t + 1)).filter (fun τ ↦ t ≤ τ + 1) = {t - 1, t} := by
        ext τ; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hf2, Finset.sum_pair (by omega : t - 1 ≠ t)]
      obtain ⟨ha1, ho11, ho10⟩ := hω (t - 1) (Finset.mem_range.mpr (by omega))
      obtain ⟨ha2, ho21, ho20⟩ := hω t (Finset.mem_range.mpr ht_lt)
      have hu : ∀ s, arrivalRV s ω = 1 → outcomeRV s 1 1 ω = mainOutcome →
          outcomeRV s 1 0 ω = (0, 0, 0) →
          (if t - s + 1 ≤ policyDuration π s () ω then policyUsage π s () ω else 0) ≤
            if s % 2 = 0 then (9999 / 10000 : ℝ) else 0 := fun s ha ho1 ho0 ↦ by
        rw [policyDuration_def, policyUsage_def, policyOutcome_def, ha]
        dsimp only [π]
        by_cases he : s % 2 = 0
        · simp only [he, ↓reduceIte, ho1, mainOutcome]; split_ifs <;> norm_num
        · simp [he, ho0]
      have hb1 := hu (t - 1) ha1 ho11 ho10
      have hb2 := hu t ha2 ho21 ho20
      by_cases hte : t % 2 = 0
      · have hto : (t - 1) % 2 ≠ 0 := by omega
        simp only [hte, hto, ↓reduceIte] at hb1 hb2; linarith
      · have hto : (t - 1) % 2 = 0 := by omega
        simp only [hte, hto, ↓reduceIte] at hb1 hb2; linarith
  have hobj : mainCounterInstance.policyObjective (2 * m) π = 1 / 2 := by
    rw [AllocationInstance.policyObjective_def]
    have hae_avg : ∀ᵐ ω ∂mainCounterInstance.pathMeasure,
        (Finset.univ.inf' Finset.univ_nonempty fun i : Unit ↦
          (∑ t ∈ Finset.range (2 * m), policyReward π t i ω) / ((2 * m : ℕ) : ℝ)) = 1 / 2 := by
      refine hall_det.mono fun ω hω ↦ ?_
      have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Unit ↦
          (∑ t ∈ Finset.range (2 * m), policyReward π t i ω) / ((2 * m : ℕ) : ℝ)) =
          (∑ t ∈ Finset.range (2 * m), policyReward π t () ω) / ((2 * m : ℕ) : ℝ) :=
        le_antisymm (Finset.inf'_le _ (Finset.mem_univ ()))
          ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun () _ ↦ le_rfl)
      rw [hinf]
      have hrew_t : ∀ t ∈ Finset.range (2 * m),
          policyReward π t () ω = if t % 2 = 0 then (1 : ℝ) else 0 := fun t ht ↦ by
        obtain ⟨ha, ho1, ho0⟩ := hω t ht
        rw [policyReward_def, policyOutcome_def, ha]
        dsimp only [π]; split_ifs with he
        · simp [ho1, mainOutcome]
        · simp [ho0]
      have hsum_m : ∀ k ≤ m,
          ∑ t ∈ Finset.range (2 * k), policyReward π t () ω = (k : ℝ) := by
        intro k hk
        induction k with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih (by omega),
            hrew_t (2 * n) (Finset.mem_range.mpr (by omega)),
            hrew_t (2 * n + 1) (Finset.mem_range.mpr (by omega))]
          have h1 : (2 * n) % 2 = 0 := by omega
          have h2 : ¬ ((2 * n + 1) % 2 = 0) := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          push_cast; ring
      rw [hsum_m m le_rfl]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      push_cast; field_simp [hm_pos.ne']
    rw [integral_congr_ae hae_avg, integral_const, probReal_univ, one_smul]
  exact hobj ▸ mainCounterInstance.policyObjective_le_ipCVal hfeas

/-- On any pair of adjacent steps `(t, t + 1)` with deterministic arrival `1` and outcome
`mainOutcome`, `iMWUPolicy` earns total reward at most `1` on `{t, t + 1}` because playing action
`1` at step `t` occupies `9999 / 10000 > 1 - 9999 / 10000` units at step `t + 1`. -/
private lemma mainCounter_pair_reward_le_one
    (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2) (warmup : Fin 2) (δ η : ℝ) (t : ℕ)
    (ω : SamplePath Unit Unit (Fin 2) (Fin 2))
    (hd0 : arrivalRV t ω = 1 ∧ outcomeRV t 1 1 ω = mainOutcome ∧ outcomeRV t 1 0 ω = (0, 0, 0))
    (hd1 : arrivalRV (t + 1) ω = 1 ∧ outcomeRV (t + 1) 1 1 ω = mainOutcome ∧
      outcomeRV (t + 1) 1 0 ω = (0, 0, 0))
    (husg_nn : ∀ τ < t + 1,
      0 ≤ policyUsage (iMWUPolicy mainCounterInstance κ warmup δ η) τ () ω) :
    policyReward (iMWUPolicy mainCounterInstance κ warmup δ η) t () ω +
      policyReward (iMWUPolicy mainCounterInstance κ warmup δ η) (t + 1) () ω ≤ 1 := by
  let π := iMWUPolicy mainCounterInstance κ warmup δ η
  have h01 : ∀ s, arrivalRV s ω = 1 → outcomeRV s 1 1 ω = mainOutcome →
      outcomeRV s 1 0 ω = (0, 0, 0) →
      policyReward π s () ω = if π s ω = 1 then (1 : ℝ) else 0 := fun s ha ho1 ho0 ↦ by
    rw [policyReward_def, policyOutcome_def, ha]
    have hv : ∀ v : Fin 2,
        (outcomeRV s 1 v ω).1 () = if v = 1 then (1 : ℝ) else 0 := fun v ↦ by
      fin_cases v
      · simp [ho0]
      · simp [ho1, mainOutcome]
    exact hv (π s ω)
  rw [h01 t hd0.1 hd0.2.1 hd0.2.2, h01 (t + 1) hd1.1 hd1.2.1 hd1.2.2]
  by_cases hp0 : π t ω = 1
  · have hnot_gate : ¬ ∀ i : Unit,
        preOccupiedResources π (t + 1) i ω ≤
          mainCounterInstance.capacity i - mainCounterInstance.aMax := by
      intro hg
      have hg0 := hg ()
      rw [mainCounterInstance_capacity, mainCounterInstance_aMax] at hg0
      have hge : (9999 / 10000 : ℝ) ≤ preOccupiedResources π (t + 1) () ω := by
        rw [preOccupiedResources_def]
        have hmem : t ∈ Finset.range (t + 1) := Finset.mem_range.mpr (Nat.lt_succ_self t)
        have hterm : (if t + 1 - t + 1 ≤ policyDuration π t () ω
            then policyUsage π t () ω else 0) = 9999 / 10000 := by
          rw [policyDuration_def, policyUsage_def, policyOutcome_def, hd0.1, hp0, hd0.2.1]
          simp [mainOutcome]
        have hnn : ∀ τ ∈ Finset.range (t + 1),
            0 ≤ (if t + 1 - τ + 1 ≤ policyDuration π τ () ω then policyUsage π τ () ω else 0) :=
          fun τ hτ ↦ by
            split_ifs
            · exact husg_nn τ (Finset.mem_range.mp hτ)
            · exact le_rfl
        exact hterm ▸ Finset.single_le_sum hnn hmem
      linarith
    have hp1 : π (t + 1) ω = 0 :=
      iMWUPolicy_eq_nullAction mainCounterInstance κ warmup δ η hnot_gate
    simp [hp0, hp1]
  · split_ifs <;> norm_num

/-- Furthermore, in phase `q`, if both `hatAction t = 0` and `hatAction (t + 1) = 0`, then
`iMWUPolicy` earns `0` on `{t, t + 1}`, so the pair reward is at most
`1 - 1_{hatAction t = 0 ∧ hatAction (t + 1) = 0}`. -/
private lemma mainCounter_phase_pair_reward_le
    (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2) (warmup : Fin 2) (δ η : ℝ) (t : ℕ)
    (ω : SamplePath Unit Unit (Fin 2) (Fin 2))
    (hd0 : arrivalRV t ω = 1 ∧ outcomeRV t 1 1 ω = mainOutcome ∧ outcomeRV t 1 0 ω = (0, 0, 0))
    (hd1 : arrivalRV (t + 1) ω = 1 ∧ outcomeRV (t + 1) 1 1 ω = mainOutcome ∧
      outcomeRV (t + 1) 1 0 ω = (0, 0, 0))
    (husg_nn : ∀ τ < t + 1,
      0 ≤ policyUsage (iMWUPolicy mainCounterInstance κ warmup δ η) τ () ω) :
    policyReward (iMWUPolicy mainCounterInstance κ warmup δ η) t () ω +
      policyReward (iMWUPolicy mainCounterInstance κ warmup δ η) (t + 1) () ω ≤
      1 - (if hatAction mainCounterInstance κ warmup δ η t ω = 0 ∧
          hatAction mainCounterInstance κ warmup δ η (t + 1) ω = 0 then (1 : ℝ) else 0) := by
  set π := iMWUPolicy mainCounterInstance κ warmup δ η
  split_ifs with hboth
  · rw [sub_self]
    have hact0 : ∀ s, hatAction mainCounterInstance κ warmup δ η s ω = 0 → π s ω = 0 :=
      fun s hs ↦ by
        by_cases hg : ∀ i : Unit, preOccupiedResources π s i ω ≤
            mainCounterInstance.capacity i - mainCounterInstance.aMax
        · change iMWUPolicy mainCounterInstance κ warmup δ η s ω = 0
          rw [iMWUPolicy_eq_hatAction mainCounterInstance κ warmup δ η hg, hs]
        · exact iMWUPolicy_eq_nullAction mainCounterInstance κ warmup δ η hg
    have hp0 := hact0 t hboth.1
    have hp1 := hact0 (t + 1) hboth.2
    rw [policyReward_def, policyReward_def, policyOutcome_def, policyOutcome_def,
      hd0.1, hd1.1, hp0, hp1, hd0.2.2, hd1.2.2]
    simp
  · rw [sub_zero]
    exact mainCounter_pair_reward_le_one κ warmup δ η t ω hd0 hd1 husg_nn

/-- Pure `(arr_prefix, ω t₀, ω t₁)` step-pair idle indicator `1_{hatAction = 0 at both steps}`
on `mainCounterInstance`. -/
private noncomputable def mainIdlePairFn (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2)
    (δ η : ℝ) (q : ℕ)
    (p : (Fin (mainCounterInstance.phaseStart q) → Fin 2) ×
      StepSample Unit Unit (Fin 2) (Fin 2) × StepSample Unit Unit (Fin 2) (Fin 2)) : ℝ := by
  classical
  let act (y : StepSample Unit Unit (Fin 2) (Fin 2)) : Fin 2 :=
    if mainCounterInstance.stepAcceptFlag δ η q y then
      κ (mainCounterInstance.virtualWeight κ δ q
        (mainCounterInstance.phasePrefixPad q p.1)
        (mainCounterInstance.stepVirtualIdx q y).1) y.1
    else 0
  exact if act p.2.1 = 0 ∧ act p.2.2 = 0 then 1 else 0

private lemma measurable_prod_of_finite_left_local {D α β : Type*} [Finite D] [MeasurableSpace D]
    [MeasurableSingletonClass D] [MeasurableSpace α] [MeasurableSpace β]
    {f : D × α → β} (hf : ∀ d, Measurable (fun a ↦ f (d, a))) : Measurable f := by
  intro S hS
  have heq : f ⁻¹' S = ⋃ d : D, ({d} : Set D) ×ˢ ((fun a ↦ f (d, a)) ⁻¹' S) := by
    ext ⟨d, a⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun d ↦ (MeasurableSet.singleton d).prod (hf d hS)

private lemma measurable_mainIdlePairFn (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2)
    (δ η : ℝ) (q : ℕ) : Measurable (mainIdlePairFn κ δ η q) := by
  classical
  refine measurable_prod_of_finite_left_local fun arr ↦ ?_
  let act1 : StepSample Unit Unit (Fin 2) (Fin 2) → Fin 2 := fun y ↦
    if mainCounterInstance.stepAcceptFlag δ η q y then
      κ (mainCounterInstance.virtualWeight κ δ q
        (mainCounterInstance.phasePrefixPad q arr)
        (mainCounterInstance.stepVirtualIdx q y).1) y.1
    else 0
  have hact : Measurable act1 := by
    have hv : Measurable (mainCounterInstance.stepVirtualIdx q) := by
      have h1 : Measurable (fun y : StepSample Unit Unit (Fin 2) (Fin 2) ↦
          min (Nat.floor (max y.2.2.1 0 * (mainCounterInstance.phaseHalf q : ℝ)))
            (mainCounterInstance.phaseHalf q - 1)) :=
        (Nat.measurable_floor.comp ((Measurable.max
          (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_const).mul
          measurable_const)).min measurable_const
      intro S _
      have heq : mainCounterInstance.stepVirtualIdx q ⁻¹' S =
          (fun y ↦ (mainCounterInstance.stepVirtualIdx q y).1) ⁻¹' (Fin.val '' S) := by
        ext y; exact Fin.val_injective.mem_set_image.symm
      rw [heq]; exact h1 MeasurableSet.of_discrete
    have hfl : Measurable (mainCounterInstance.stepAcceptFlag δ η q) := by
      have hset : MeasurableSet
          {y : StepSample Unit Unit (Fin 2) (Fin 2) |
            y.2.2.2 ≤ 1 / (1 + mainCounterInstance.barEpsD δ q + η)} :=
        (measurable_snd.comp (measurable_snd.comp measurable_snd)) measurableSet_Iic
      have heq : mainCounterInstance.stepAcceptFlag δ η q = fun y ↦
          if y.2.2.2 ≤ 1 / (1 + mainCounterInstance.barEpsD δ q + η) then true else false := by
        ext y; split_ifs with h
        · exact (mainCounterInstance.stepAcceptFlag_eq_true_iff δ η q y).mpr h
        · by_contra hne
          have htf : mainCounterInstance.stepAcceptFlag δ η q y = true := by
            cases hval : mainCounterInstance.stepAcceptFlag δ η q y <;> simp_all
          exact h ((mainCounterInstance.stepAcceptFlag_eq_true_iff δ η q y).mp htf)
      rw [heq]; exact Measurable.ite hset measurable_const measurable_const
    let idx : StepSample Unit Unit (Fin 2) (Fin 2) →
        Fin 2 × Fin (mainCounterInstance.phaseHalf q) × Bool :=
      fun y ↦ (y.1, mainCounterInstance.stepVirtualIdx q y,
        mainCounterInstance.stepAcceptFlag δ η q y)
    have hidx : Measurable idx := measurable_fst.prodMk (hv.prodMk hfl)
    let g : Fin 2 × Fin (mainCounterInstance.phaseHalf q) × Bool → Fin 2 := fun d ↦
      if d.2.2 then
        κ (mainCounterInstance.virtualWeight κ δ q
          (mainCounterInstance.phasePrefixPad q arr) d.2.1.1) d.1
      else 0
    exact (Measurable.of_discrete (f := g)).comp hidx
  have heq : (fun y : StepSample Unit Unit (Fin 2) (Fin 2) × StepSample Unit Unit (Fin 2) (Fin 2) ↦
      mainIdlePairFn κ δ η q (arr, y)) =
      fun y ↦ if act1 y.1 = 0 ∧ act1 y.2 = 0 then (1 : ℝ) else 0 := rfl
  rw [heq]
  have hset : MeasurableSet
      {y : StepSample Unit Unit (Fin 2) (Fin 2) × StepSample Unit Unit (Fin 2) (Fin 2) |
        act1 y.1 = 0 ∧ act1 y.2 = 0} :=
    ((hact.comp measurable_fst) (MeasurableSet.singleton 0)).inter
      ((hact.comp measurable_snd) (MeasurableSet.singleton 0))
  exact Measurable.ite hset measurable_const measurable_const

private lemma mainIdlePairFn_eq_hatAction (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2)
    (warmup : Fin 2) (δ η : ℝ) {q t₀ t₁ : ℕ}
    (h0a : mainCounterInstance.phaseStart q ≤ t₀) (h0b : t₀ < mainCounterInstance.phaseEnd q)
    (h1a : mainCounterInstance.phaseStart q ≤ t₁) (h1b : t₁ < mainCounterInstance.phaseEnd q)
    (ω : SamplePath Unit Unit (Fin 2) (Fin 2)) :
    mainIdlePairFn κ δ η q (mainCounterInstance.phasePrefixArr q ω, ω t₀, ω t₁) =
      if hatAction mainCounterInstance κ warmup δ η t₀ ω = 0 ∧
          hatAction mainCounterInstance κ warmup δ η t₁ ω = 0 then (1 : ℝ) else 0 := by
  classical
  have hstep : ∀ t, mainCounterInstance.phaseStart q ≤ t → t < mainCounterInstance.phaseEnd q →
      (if mainCounterInstance.stepAcceptFlag δ η q (ω t) then
        κ (mainCounterInstance.virtualWeight κ δ q
          (mainCounterInstance.phasePrefixPad q (mainCounterInstance.phasePrefixArr q ω))
          (mainCounterInstance.stepVirtualIdx q (ω t)).1) (ω t).1
      else (0 : Fin 2)) = hatAction mainCounterInstance κ warmup δ η t ω := fun t ha hb ↦ by
    rw [hatAction_phase mainCounterInstance κ warmup δ η ha hb,
      mainCounterInstance.stepAcceptFlag_eq_acceptCoinFlag,
      tildeAction_phase mainCounterInstance κ δ ha hb,
      mainCounterInstance.stepVirtualIdx_eq_sampledVirtualIdx, ← arrivalRV_def]
    have hs := (mainCounterInstance.sampledVirtualIdx q t ω).isLt.le
    rw [← mainCounterInstance.virtualWeight_eq_phasePrefixPad κ δ q _ hs ω]
    rfl
  dsimp only [mainIdlePairFn]
  simp only [hstep t₀ h0a h0b, hstep t₁ h1a h1b]

private lemma integral_stepMeasure_act_eq_zero (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2)
    (δ η : ℝ) (q : ℕ) (hδη : 0 ≤ mainCounterInstance.barEpsD δ q + η)
    (arr : Fin (mainCounterInstance.phaseStart q) → Fin 2) :
    (∫ y : StepSample Unit Unit (Fin 2) (Fin 2),
      (if (if mainCounterInstance.stepAcceptFlag δ η q y then
          κ (mainCounterInstance.virtualWeight κ δ q
            (mainCounterInstance.phasePrefixPad q arr)
            (mainCounterInstance.stepVirtualIdx q y).1) y.1
        else (0 : Fin 2)) = 0 then (1 : ℝ) else 0) ∂mainCounterInstance.stepMeasure) =
    1 - (1 / (1 + mainCounterInstance.barEpsD δ q + η)) *
      ((∑ s : Fin (mainCounterInstance.phaseHalf q),
        if κ (mainCounterInstance.virtualWeight κ δ q
          (mainCounterInstance.phasePrefixPad q arr) s.1) 1 = 1 then (1 : ℝ) else 0) /
        (mainCounterInstance.phaseHalf q : ℝ)) := by
  classical
  set N := mainCounterInstance.phaseHalf q
  let pAcc : ℝ := 1 / (1 + mainCounterInstance.barEpsD δ q + η)
  have hp0 : 0 ≤ pAcc := div_nonneg zero_le_one (by linarith)
  have hp1 : pAcc ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  let w : Fin N → PMF (Unit ⊕ Unit) :=
    fun s ↦ mainCounterInstance.virtualWeight κ δ q
      (mainCounterInstance.phasePrefixPad q arr) s.1
  let act1 : StepSample Unit Unit (Fin 2) (Fin 2) → ℝ := fun y ↦
    if (if mainCounterInstance.stepAcceptFlag δ η q y then
        κ (w (mainCounterInstance.stepVirtualIdx q y)) y.1 else (0 : Fin 2)) = 1 then 1 else 0
  have h1_sub : (fun y : StepSample Unit Unit (Fin 2) (Fin 2) ↦
      if (if mainCounterInstance.stepAcceptFlag δ η q y then
          κ (mainCounterInstance.virtualWeight κ δ q
            (mainCounterInstance.phasePrefixPad q arr)
            (mainCounterInstance.stepVirtualIdx q y).1) y.1
        else (0 : Fin 2)) = 0 then (1 : ℝ) else 0) = fun y ↦ 1 - act1 y := by
    ext y
    have hv : ∀ v : Fin 2,
        (if v = 0 then (1 : ℝ) else 0) = 1 - (if v = 1 then (1 : ℝ) else 0) := fun v ↦ by
      fin_cases v <;> norm_num
    exact hv _
  rw [h1_sub]
  -- Decompose `act1` over `s : Fin (phaseHalf q)`:
  have hNpos : 1 ≤ N := mainCounterInstance.one_le_phaseHalf q
  have hNr_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let idxNat : ℝ → ℕ := fun u ↦ min (Nat.floor (max u 0 * (N : ℝ))) (N - 1)
  have hidx_int : ∀ s : Fin N,
      ∫ u : ℝ, (if idxNat u = s.1 then (1 : ℝ) else 0) ∂unitUniformMeasure =
        1 / (N : ℝ) := fun s ↦ by
    have h_ae : (fun u : ℝ ↦ if idxNat u = s.1 then (1 : ℝ) else 0) =ᵐ[unitUniformMeasure]
        (Set.Ico ((s.1 : ℝ) / N) ((s.1 + 1 : ℝ) / N)).indicator (1 : ℝ → ℝ) := by
      by_cases hs : s.1 + 1 < N
      · filter_upwards [ae_mem_Icc_unitUniformMeasure] with u hu
        have hiff : idxNat u = s.1 ↔ (s.1 : ℝ) / N ≤ u ∧ u < ((s.1 + 1 : ℕ) : ℝ) / N := by
          dsimp only [idxNat]
          constructor
          · intro heq
            have hfl : Nat.floor (max u 0 * (N : ℝ)) = s.1 := by omega
            have h1 : (s.1 : ℝ) ≤ max u 0 * (N : ℝ) := by
              rw [← hfl]; exact Nat.floor_le (by positivity)
            have h2 : max u 0 * (N : ℝ) < (s.1 + 1 : ℕ) := by
              rw [← hfl]; exact Nat.lt_succ_floor _
            rw [max_eq_left hu.1] at h1 h2
            exact ⟨(div_le_iff₀ hNr_pos).mpr h1, (lt_div_iff₀ hNr_pos).mpr h2⟩
          · rintro ⟨h1, h2⟩
            have hfl1 : s.1 ≤ Nat.floor (max u 0 * (N : ℝ)) := by
              rw [Nat.le_floor_iff (by positivity), max_eq_left hu.1]
              exact (div_le_iff₀ hNr_pos).mp h1
            have hfl2 : Nat.floor (max u 0 * (N : ℝ)) < s.1 + 1 := by
              rw [Nat.floor_lt (by positivity), max_eq_left hu.1]
              exact (lt_div_iff₀ hNr_pos).mp h2
            have hfl : Nat.floor (max u 0 * (N : ℝ)) = s.1 := by omega
            rw [hfl]; exact min_eq_left (by omega)
        push_cast at hiff ⊢
        by_cases hmem : u ∈ Set.Ico ((s.1 : ℝ) / N) ((s.1 + 1 : ℝ) / N)
        · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hmem) h]; rfl
        · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hmem]
      · have hs_eq : s.1 = N - 1 := by have := s.isLt; omega
        have hnot1 : ∀ᵐ u : ℝ ∂unitUniformMeasure, u ≠ 1 := by
          rw [ae_iff, unitUniformMeasure_def]
          have hnull : volume.restrict (Set.Icc (0 : ℝ) 1) {(1 : ℝ)} = 0 :=
            le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (by simp))
          exact measure_mono_null (fun x hx ↦ by simpa using hx) hnull
        have hs1_eq : ((s.1 : ℝ) + 1) / N = 1 := by
          rw [hs_eq, Nat.cast_sub hNpos, Nat.cast_one, sub_add_cancel, div_self hNr_pos.ne']
        filter_upwards [ae_mem_Icc_unitUniformMeasure, hnot1] with u hu hu1
        have hiff : idxNat u = s.1 ↔ (s.1 : ℝ) / N ≤ u := by
          dsimp only [idxNat]; rw [hs_eq]
          constructor
          · intro heq
            have hge : N - 1 ≤ Nat.floor (max u 0 * (N : ℝ)) := by omega
            rw [Nat.le_floor_iff (by positivity), max_eq_left hu.1] at hge
            exact (div_le_iff₀ hNr_pos).mpr hge
          · intro hle
            have hge : N - 1 ≤ Nat.floor (max u 0 * (N : ℝ)) := by
              rw [Nat.le_floor_iff (by positivity), max_eq_left hu.1]
              exact (div_le_iff₀ hNr_pos).mp hle
            exact min_eq_right hge
        have hmem_Ico : u ∈ Set.Ico ((s.1 : ℝ) / N) ((s.1 + 1 : ℝ) / N) ↔ (s.1 : ℝ) / N ≤ u := by
          rw [hs1_eq]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_ne hu.2 hu1⟩⟩
        by_cases hmem : (s.1 : ℝ) / N ≤ u
        · rw [Set.indicator_of_mem (hmem_Ico.mpr hmem),
            ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hmem) h]; rfl
        · rw [Set.indicator_of_notMem (mt hmem_Ico.mp hmem),
            ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hmem]
    rw [integral_congr_ae h_ae, integral_indicator_one measurableSet_Ico, Measure.real,
      unitUniformMeasure_Ico (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast s.isLt) hNr_pos.le),
      ENNReal.toReal_ofReal (by
        rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by linarith) hNr_pos.le)]
    ring
  have hpAcc_int : ∫ u : ℝ, (if u ≤ pAcc then (1 : ℝ) else 0) ∂unitUniformMeasure = pAcc := by
    have heq : (fun u : ℝ ↦ if u ≤ pAcc then (1 : ℝ) else 0) =
        (Set.Iic pAcc).indicator (1 : ℝ → ℝ) := by ext u; by_cases h : u ≤ pAcc <;> simp [h]
    rw [heq, integral_indicator_one measurableSet_Iic, Measure.real, unitUniformMeasure_Iic hp1,
      ENNReal.toReal_ofReal hp0]
  let T_s : Fin N → StepSample Unit Unit (Fin 2) (Fin 2) → ℝ :=
    fun s y ↦ ({(1 : Fin 2)} : Set (Fin 2)).indicator (fun _ ↦ (1 : ℝ)) y.1 *
      ((1 : (Fin 2 × Fin 2 → Outcome Unit Unit) → ℝ) y.2.1 *
        (((if κ (w s) 1 = 1 then (1 : ℝ) else 0) *
          if idxNat y.2.2.1 = s.1 then (1 : ℝ) else 0) *
          if y.2.2.2 ≤ pAcc then (1 : ℝ) else 0))
  have hact_ae : act1 =ᵐ[mainCounterInstance.stepMeasure]
      fun y ↦ ∑ s : Fin N, T_s s y := by
    have harr1 : ∀ᵐ y : StepSample Unit Unit (Fin 2) (Fin 2) ∂mainCounterInstance.stepMeasure,
        y.1 = 1 := by
      have h0 : mainCounterInstance.arrivalProb.toMeasure ({(1 : Fin 2)} : Set (Fin 2))ᶜ = 0 := by
        have hc : ({(1 : Fin 2)} : Set (Fin 2))ᶜ = {(0 : Fin 2)} := by ext j; fin_cases j <;> simp
        rw [hc, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
        exact mainArrivalPMF_apply 0
      have hm : (mainCounterInstance.stepMeasure.map Prod.fst)
          ({(1 : Fin 2)} : Set (Fin 2))ᶜ = 0 := by
        rwa [AllocationInstance.stepMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
      exact (ae_of_ae_map measurable_fst.aemeasurable (ae_iff.mpr hm)).mono
        fun _ h ↦ Set.mem_singleton_iff.mp h
    filter_upwards [harr1] with y hy1
    rw [Finset.sum_eq_single (mainCounterInstance.stepVirtualIdx q y)
      (fun s _ hs ↦ by
        have hne : idxNat y.2.2.1 ≠ s.1 := fun he ↦ hs (Fin.ext he).symm
        simp [T_s, hne])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    have hid : idxNat y.2.2.1 = (mainCounterInstance.stepVirtualIdx q y).1 := rfl
    dsimp only [act1, T_s]
    rw [hy1, Set.indicator_of_mem (Set.mem_singleton 1), hid]
    simp only [Pi.one_apply, ↓reduceIte, mul_one, one_mul]
    by_cases hfl : mainCounterInstance.stepAcceptFlag δ η q y = true
    · have hu : y.2.2.2 ≤ pAcc := (mainCounterInstance.stepAcceptFlag_eq_true_iff δ η q y).mp hfl
      simp [hfl, hu]
    · have hfl_f : mainCounterInstance.stepAcceptFlag δ η q y = false := by
        cases hv : mainCounterInstance.stepAcceptFlag δ η q y <;> simp_all
      have hnu : ¬ y.2.2.2 ≤ pAcc := fun hu ↦
        hfl ((mainCounterInstance.stepAcceptFlag_eq_true_iff δ η q y).mpr hu)
      simp [hfl_f, hnu]
  have hint_Ts : ∀ s, Integrable (T_s s) mainCounterInstance.stepMeasure := fun s ↦ by
    rw [AllocationInstance.stepMeasure_def]
    have h1 : Integrable (({(1 : Fin 2)} : Set (Fin 2)).indicator (fun _ ↦ (1 : ℝ)))
        mainCounterInstance.arrivalProb.toMeasure :=
      (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
    have h2 : Integrable (1 : (Fin 2 × Fin 2 → Outcome Unit Unit) → ℝ)
        (Measure.pi fun p : Fin 2 × Fin 2 ↦ mainCounterInstance.outcomeDist p.1 p.2) :=
      integrable_const 1
    have h3 : Integrable (fun u₁ : ℝ ↦
        (if κ (w s) 1 = 1 then (1 : ℝ) else 0) * if idxNat u₁ = s.1 then (1 : ℝ) else 0)
        unitUniformMeasure :=
      (Integrable.of_bound (Measurable.ite ((Nat.measurable_floor.comp
        ((Measurable.max measurable_id measurable_const).mul measurable_const)).min
        measurable_const (MeasurableSet.singleton s.1))
        measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)).const_mul _
    have h4 : Integrable (fun u₂ : ℝ ↦ if u₂ ≤ pAcc then (1 : ℝ) else 0) unitUniformMeasure :=
      Integrable.of_bound (Measurable.ite (measurable_id measurableSet_Iic)
        measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
    exact Integrable.mul_prod h1 (Integrable.mul_prod h2 (Integrable.mul_prod h3 h4))
  have hint_act1 : Integrable act1 mainCounterInstance.stepMeasure :=
    (integrable_finsetSum Finset.univ fun s _ ↦ hint_Ts s).congr hact_ae.symm
  rw [integral_sub (integrable_const 1) hint_act1, integral_const, probReal_univ, one_smul,
    integral_congr_ae hact_ae, integral_finsetSum Finset.univ fun s _ ↦ hint_Ts s]
  congr 1
  have hterm : ∀ s : Fin N,
      ∫ y, T_s s y ∂mainCounterInstance.stepMeasure =
        pAcc * ((if κ (w s) 1 = 1 then (1 : ℝ) else 0) / (N : ℝ)) := fun s ↦ by
    have hp1_eq := integral_prod_mul (μ := mainCounterInstance.arrivalProb.toMeasure)
      (ν := (Measure.pi fun p : Fin 2 × Fin 2 ↦ mainCounterInstance.outcomeDist p.1 p.2).prod
        (unitUniformMeasure.prod unitUniformMeasure))
      (fun j : Fin 2 ↦ ({(1 : Fin 2)} : Set (Fin 2)).indicator (fun _ ↦ (1 : ℝ)) j)
      (fun x : (Fin 2 × Fin 2 → Outcome Unit Unit) × ℝ × ℝ ↦
        (1 : (Fin 2 × Fin 2 → Outcome Unit Unit) → ℝ) x.1 *
          (((if κ (w s) 1 = 1 then (1 : ℝ) else 0) * if idxNat x.2.1 = s.1 then (1 : ℝ) else 0) *
            if x.2.2 ≤ pAcc then (1 : ℝ) else 0))
    have hp2_eq := integral_prod_mul
      (μ := Measure.pi fun p : Fin 2 × Fin 2 ↦ mainCounterInstance.outcomeDist p.1 p.2)
      (ν := unitUniformMeasure.prod unitUniformMeasure)
      (1 : (Fin 2 × Fin 2 → Outcome Unit Unit) → ℝ)
      (fun u : ℝ × ℝ ↦
        ((if κ (w s) 1 = 1 then (1 : ℝ) else 0) * if idxNat u.1 = s.1 then (1 : ℝ) else 0) *
          (if u.2 ≤ pAcc then (1 : ℝ) else 0))
    have hp3_eq := integral_prod_mul (μ := unitUniformMeasure) (ν := unitUniformMeasure)
      (fun u₁ : ℝ ↦ (if κ (w s) 1 = 1 then (1 : ℝ) else 0) *
        if idxNat u₁ = s.1 then (1 : ℝ) else 0)
      (fun u₂ : ℝ ↦ if u₂ ≤ pAcc then (1 : ℝ) else 0)
    have hj : ∫ j : Fin 2, ({(1 : Fin 2)} : Set (Fin 2)).indicator (fun _ ↦ (1 : ℝ)) j
        ∂mainCounterInstance.arrivalProb.toMeasure = 1 := by
      change ∫ j : Fin 2, ({(1 : Fin 2)} : Set (Fin 2)).indicator (1 : Fin 2 → ℝ) j
        ∂mainCounterInstance.arrivalProb.toMeasure = 1
      rw [integral_indicator_one MeasurableSet.of_discrete, Measure.real,
        PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
      change (mainArrivalPMF 1).toReal = 1; rw [mainArrivalPMF_apply 1]; norm_num
    have htbl : ∫ x : Fin 2 × Fin 2 → Outcome Unit Unit,
        (1 : (Fin 2 × Fin 2 → Outcome Unit Unit) → ℝ) x
        ∂(Measure.pi fun p : Fin 2 × Fin 2 ↦ mainCounterInstance.outcomeDist p.1 p.2) = 1 := by
      change ∫ _tbl, (1 : ℝ) ∂_ = 1; rw [integral_const, probReal_univ, one_smul]
    rw [AllocationInstance.stepMeasure_def]
    change ∫ y, _ ∂(mainCounterInstance.arrivalProb.toMeasure.prod _) = _
    rw [hp1_eq, hp2_eq, hp3_eq, hj, htbl, integral_const_mul, hidx_int s, hpAcc_int]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div]
  dsimp only [pAcc, w, N]

private lemma condExp_mainIdlePair_ge_on_goodCap
    (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2)
    {δ : ℝ} {q : ℕ}
    (hepsD : mainCounterInstance.epsD δ q ≤ 1 / 100) (k : ℕ) :
    ∀ᵐ ω ∂(mainCounterInstance.pathMeasure.restrict (mainCounterInstance.goodPhaseCapEvent κ δ q)),
      (23 / 100 : ℝ) ≤ mainCounterInstance.pathMeasure[fun ω' ↦
        mainIdlePairFn κ δ mainCounterInstance.etaPaper q
          (mainCounterInstance.phasePrefixArr q ω',
            ω' (mainCounterInstance.phaseStart q + 2 * k),
            ω' (mainCounterInstance.phaseStart q + 2 * k + 1)) |
        historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
          (mainCounterInstance.phaseStart q)] ω := by
  classical
  let η := mainCounterInstance.etaPaper
  have hδη : 0 ≤ mainCounterInstance.barEpsD δ q + η :=
    add_nonneg (mainCounterInstance.barEpsD_nonneg δ q) mainCounterInstance.etaPaper_nonneg
  let t₀ := mainCounterInstance.phaseStart q + 2 * k
  let t₁ := mainCounterInstance.phaseStart q + 2 * k + 1
  let X : SamplePath Unit Unit (Fin 2) (Fin 2) → (Fin (mainCounterInstance.phaseStart q) → Fin 2) :=
    mainCounterInstance.phasePrefixArr q
  have hX : Measurable[historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
      (mainCounterInstance.phaseStart q)] X := by
    rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun r ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hstep : Measurable[historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
        (mainCounterInstance.phaseStart q)]
        (fun ω : SamplePath Unit Unit (Fin 2) (Fin 2) ↦ ω r.1) := by
      rw [historySigma_def]
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun s (ω : SamplePath Unit Unit (Fin 2) (Fin 2)) ↦ ω s) (Set.mem_Iio.mpr r.isLt)
    exact (measurable_fst.comp hstep).comap_le
  let Y : SamplePath Unit Unit (Fin 2) (Fin 2) →
      StepSample Unit Unit (Fin 2) (Fin 2) × StepSample Unit Unit (Fin 2) (Fin 2) :=
    fun ω ↦ (ω t₀, ω t₁)
  have hY : Measurable Y := (measurable_pi_apply t₀).prodMk (measurable_pi_apply t₁)
  have hY_map : mainCounterInstance.pathMeasure.map Y =
      mainCounterInstance.stepMeasure.prod mainCounterInstance.stepMeasure := by
    have hne : t₀ ≠ t₁ := by dsimp [t₀, t₁]; omega
    have hind : IndepFun (fun ω : SamplePath Unit Unit (Fin 2) (Fin 2) ↦ ω t₀)
        (fun ω : SamplePath Unit Unit (Fin 2) (Fin 2) ↦ ω t₁)
        mainCounterInstance.pathMeasure :=
      mainCounterInstance.iIndepFun_stepEval.indepFun hne
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply t₀).aemeasurable
      (measurable_pi_apply t₁).aemeasurable).mp hind,
      mainCounterInstance.map_stepEval t₀, mainCounterInstance.map_stepEval t₁]
  have hIndep : Indep (MeasurableSpace.comap Y inferInstance)
      (historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
        (mainCounterInstance.phaseStart q))
      mainCounterInstance.pathMeasure := by
    have hdisj : Disjoint ({t₀, t₁} : Set ℕ) (Set.Iio (mainCounterInstance.phaseStart q)) := by
      rw [Set.disjoint_left]; intro s hs hlt
      have hs' : s = t₀ ∨ s = t₁ := by simpa using hs
      have hlt' := Set.mem_Iio.mp hlt
      rcases hs' with rfl | rfl <;> dsimp [t₀, t₁] at hlt' <;> omega
    have hb := TauCeti.Probability.indep_blockSigma_of_disjoint
      mainCounterInstance.iIndepFun_stepEval measurable_pi_apply hdisj
    have hle : MeasurableSpace.comap Y inferInstance ≤
        TauCeti.Probability.blockSigma
          (fun r (ω : SamplePath Unit Unit (Fin 2) (Fin 2)) ↦ ω r) ({t₀, t₁} : Set ℕ) := by
      have hmY : Measurable[TauCeti.Probability.blockSigma
          (fun r (ω : SamplePath Unit Unit (Fin 2) (Fin 2)) ↦ ω r) ({t₀, t₁} : Set ℕ)] Y :=
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun r (ω : SamplePath Unit Unit (Fin 2) (Fin 2)) ↦ ω r) (by simp)).prodMk
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun r (ω : SamplePath Unit Unit (Fin 2) (Fin 2)) ↦ ω r) (by simp))
      exact hmY.comap_le
    rw [← historySigma_def] at hb
    exact indep_of_indep_of_le_left hb hle
  let φ := mainIdlePairFn κ δ η q
  have hφ_int : Integrable (fun ω ↦ φ (X ω, Y ω)) mainCounterInstance.pathMeasure :=
    Integrable.of_bound ((measurable_mainIdlePairFn κ δ η q).comp
      ((hX.mono (historySigma_le _) le_rfl).prodMk hY)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp [φ, mainIdlePairFn]; split_ifs <;> norm_num)
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (historySigma_le _) hX hY hIndep
    (measurable_mainIdlePairFn κ δ η q).stronglyMeasurable hφ_int
  have hce_restr : ∀ᵐ ω ∂(mainCounterInstance.pathMeasure.restrict
      (mainCounterInstance.goodPhaseCapEvent κ δ q)),
      mainCounterInstance.pathMeasure[fun ω' ↦ φ (X ω', Y ω') |
        historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
          (mainCounterInstance.phaseStart q)] ω =
      ∫ y, φ (X ω, y) ∂(mainCounterInstance.pathMeasure.map Y) :=
    ae_restrict_of_ae hce
  rw [ae_restrict_iff' (historySigma_le _ _
    (mainCounterInstance.measurableSet_goodPhaseCapEvent κ δ q))] at hce_restr ⊢
  filter_upwards [hce_restr] with ω hω_ce hω_cap
  rw [hω_ce hω_cap, hY_map]
  -- Factor the product integral `(∫ act = 0) * (∫ act = 0) = (∫ act = 0) ^ 2`:
  let g1 : StepSample Unit Unit (Fin 2) (Fin 2) → ℝ := fun y ↦
    if (if mainCounterInstance.stepAcceptFlag δ η q y then
        κ (mainCounterInstance.virtualWeight κ δ q
          (mainCounterInstance.phasePrefixPad q (X ω))
          (mainCounterInstance.stepVirtualIdx q y).1) y.1
      else (0 : Fin 2)) = 0 then 1 else 0
  have hprod_eq : (∫ y : StepSample Unit Unit (Fin 2) (Fin 2) ×
        StepSample Unit Unit (Fin 2) (Fin 2),
      φ (X ω, y) ∂(mainCounterInstance.stepMeasure.prod mainCounterInstance.stepMeasure)) =
      (∫ y₁, g1 y₁ ∂mainCounterInstance.stepMeasure) ^ 2 := by
    have hpt : ∀ y : StepSample Unit Unit (Fin 2) (Fin 2) × StepSample Unit Unit (Fin 2) (Fin 2),
        φ (X ω, y) = g1 y.1 * g1 y.2 := fun ⟨y₁, y₂⟩ ↦ by
      dsimp only [φ, mainIdlePairFn, g1]
      by_cases h1 : (if mainCounterInstance.stepAcceptFlag δ η q y₁ then
          κ (mainCounterInstance.virtualWeight κ δ q
            (mainCounterInstance.phasePrefixPad q (X ω))
            (mainCounterInstance.stepVirtualIdx q y₁).1) y₁.1 else 0) = 0 <;>
        by_cases h2 : (if mainCounterInstance.stepAcceptFlag δ η q y₂ then
          κ (mainCounterInstance.virtualWeight κ δ q
            (mainCounterInstance.phasePrefixPad q (X ω))
            (mainCounterInstance.stepVirtualIdx q y₂).1) y₂.1 else 0) = 0 <;>
        simp [h1, h2]
    simp_rw [hpt]
    rw [integral_prod_mul (μ := mainCounterInstance.stepMeasure)
      (ν := mainCounterInstance.stepMeasure) g1 g1, sq]
  rw [hprod_eq, integral_stepMeasure_act_eq_zero κ δ η q hδη (X ω)]
  -- Use `hω_cap : ω ∈ goodPhaseCapEvent κ δ q`!
  have hcap_ω := hω_cap ()
  rw [mainCounterInstance_capacity] at hcap_ω
  have hvol_eq : (∑ s : Fin (mainCounterInstance.phaseHalf q), ∑ j : Fin 2,
      (mainCounterInstance.arrivalProb j).toReal *
        mainCounterInstance.expectedVolume () j
          (κ (mainCounterInstance.virtualWeight κ δ q ω s.1) j)) =
      (9999 / 5000 : ℝ) * ∑ s : Fin (mainCounterInstance.phaseHalf q),
        if κ (mainCounterInstance.virtualWeight κ δ q
          (mainCounterInstance.phasePrefixPad q (X ω)) s.1) 1 = 1 then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fin.sum_univ_two]
    change (mainArrivalPMF 0).toReal * _ + (mainArrivalPMF 1).toReal * _ = _
    rw [mainArrivalPMF_apply 0, mainArrivalPMF_apply 1]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, ENNReal.toReal_zero, zero_mul, zero_add,
      ENNReal.toReal_one, one_mul, mainCounter_expectedVolume, true_and]
    rw [mainCounterInstance.virtualWeight_eq_phasePrefixPad κ δ q s.1 s.isLt.le ω]
    dsimp only [X]
    split_ifs <;> ring
  rw [hvol_eq, mul_div_assoc] at hcap_ω
  set frac : ℝ := (∑ s : Fin (mainCounterInstance.phaseHalf q),
      if κ (mainCounterInstance.virtualWeight κ δ q
        (mainCounterInstance.phasePrefixPad q (X ω)) s.1) 1 = 1 then (1 : ℝ) else 0) /
      (mainCounterInstance.phaseHalf q : ℝ)
  have hfrac_nn : 0 ≤ frac := div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  have hfrac_le : frac ≤ 5050 / 9999 := by linarith
  have hpAcc_le : 1 / (1 + mainCounterInstance.barEpsD δ q + η) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have hprod_le : (1 / (1 + mainCounterInstance.barEpsD δ q + η)) * frac ≤ 5050 / 9999 :=
    (mul_le_of_le_one_left hfrac_nn hpAcc_le).trans hfrac_le
  have h1m_ge : (49 / 100 : ℝ) ≤
      1 - (1 / (1 + mainCounterInstance.barEpsD δ q + η)) * frac := by linarith
  calc
    (23 / 100 : ℝ) ≤ (49 / 100 : ℝ) ^ 2 := by norm_num
    _ ≤ (1 - (1 / (1 + mainCounterInstance.barEpsD δ q + η)) * frac) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) h1m_ge 2

private lemma mainCounter_sum_Ico_pair_le
    (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2) (warmup : Fin 2)
    (δ : ℝ) (q M : ℕ) (ω : SamplePath Unit Unit (Fin 2) (Fin 2))
    (hpe : mainCounterInstance.phaseEnd q = mainCounterInstance.phaseStart q + 2 * M)
    (hstep_det : ∀ t ∈ Finset.range (mainCounterInstance.phaseStart q + 2 * M),
      arrivalRV t ω = 1 ∧ outcomeRV t 1 1 ω = mainOutcome ∧ outcomeRV t 1 0 ω = (0, 0, 0))
    (husg_nn : ∀ t ∈ Finset.range (mainCounterInstance.phaseStart q + 2 * M),
      0 ≤ policyUsage (iMWUPolicy mainCounterInstance κ warmup δ mainCounterInstance.etaPaper)
        t () ω) :
    ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q)
        (mainCounterInstance.phaseStart q + 2 * M),
      policyReward (iMWUPolicy mainCounterInstance κ warmup δ mainCounterInstance.etaPaper)
        t () ω ≤
      (M : ℝ) - ∑ k ∈ Finset.range M,
        mainIdlePairFn κ δ mainCounterInstance.etaPaper q
          (mainCounterInstance.phasePrefixArr q ω,
            ω (mainCounterInstance.phaseStart q + 2 * k),
            ω (mainCounterInstance.phaseStart q + 2 * k + 1)) := by
  have hind : ∀ m ≤ M,
      ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q)
          (mainCounterInstance.phaseStart q + 2 * m),
        policyReward (iMWUPolicy mainCounterInstance κ warmup δ mainCounterInstance.etaPaper)
          t () ω ≤
        (m : ℝ) - ∑ k ∈ Finset.range m,
          mainIdlePairFn κ δ mainCounterInstance.etaPaper q
            (mainCounterInstance.phasePrefixArr q ω,
              ω (mainCounterInstance.phaseStart q + 2 * k),
              ω (mainCounterInstance.phaseStart q + 2 * k + 1)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      set s₀ := mainCounterInstance.phaseStart q + 2 * m'
      have hs_eq : mainCounterInstance.phaseStart q + 2 * (m' + 1) = s₀ + 1 + 1 := by
        dsimp [s₀]; omega
      have hle_s0 : mainCounterInstance.phaseStart q ≤ s₀ := Nat.le_add_right _ _
      have hle_s1 : mainCounterInstance.phaseStart q ≤ s₀ + 1 := by dsimp [s₀]; omega
      rw [hs_eq, Finset.sum_Ico_succ_top hle_s1, Finset.sum_Ico_succ_top hle_s0,
        Finset.sum_range_succ]
      have hs0_top : s₀ < mainCounterInstance.phaseStart q + 2 * M := by dsimp [s₀]; omega
      have hs1_top : s₀ + 1 < mainCounterInstance.phaseStart q + 2 * M := by dsimp [s₀]; omega
      have hs0_pe : s₀ < mainCounterInstance.phaseEnd q := hpe ▸ hs0_top
      have hs1_pe : s₀ + 1 < mainCounterInstance.phaseEnd q := hpe ▸ hs1_top
      have hpair := mainCounter_phase_pair_reward_le κ warmup δ
        mainCounterInstance.etaPaper s₀ ω
        (hstep_det s₀ (Finset.mem_range.mpr hs0_top))
        (hstep_det (s₀ + 1) (Finset.mem_range.mpr hs1_top))
        (fun τ hτ ↦ husg_nn τ (Finset.mem_range.mpr (lt_trans hτ hs1_top)))
      have hidle := mainIdlePairFn_eq_hatAction κ warmup δ mainCounterInstance.etaPaper
        hle_s0 hs0_pe hle_s1 hs1_pe ω
      rw [← hidle] at hpair
      have hih := ih (by omega)
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  exact hind M le_rfl

private lemma phaseq_policyReward_sum_prob_le {q M : ℕ} (hM : M = 2 ^ q) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hepsD : mainCounterInstance.epsD δ q ≤ 1 / 100)
    (hdev : Real.sqrt (2 * 1 * ((23 / 100 : ℝ) * (M : ℝ)) * Real.log (1 / δ)) ≤
      (3 / 100 : ℝ) * (M : ℝ))
    {κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2} (hκ : mainCounterInstance.IsOptOracle κ)
    (warmup : Fin 2) :
    mainCounterInstance.pathMeasure.real {ω : SamplePath Unit Unit (Fin 2) (Fin 2) |
      (4 / 5 : ℝ) * (M : ℝ) <
        ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
          policyReward (iMWUPolicy mainCounterInstance κ warmup δ mainCounterInstance.etaPaper)
            t () ω} ≤ 4 * δ := by
  let π := iMWUPolicy mainCounterInstance κ warmup δ mainCounterInstance.etaPaper
  let S_pair : Fin M → Set ℕ := fun k ↦
    {mainCounterInstance.phaseStart q + 2 * k.1,
     mainCounterInstance.phaseStart q + 2 * k.1 + 1}
  have hS_ge : ∀ k : Fin M, ∀ t ∈ S_pair k, mainCounterInstance.phaseStart q ≤ t :=
    fun k t ht ↦ by
      have ht' : t = mainCounterInstance.phaseStart q + 2 * k.1 ∨
          t = mainCounterInstance.phaseStart q + 2 * k.1 + 1 := by simpa [S_pair] using ht
      rcases ht' with rfl | rfl <;> omega
  have hS_disj : Pairwise fun k₁ k₂ : Fin M ↦ Disjoint (S_pair k₁) (S_pair k₂) :=
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
      have h1 : t = mainCounterInstance.phaseStart q + 2 * k₁.1 ∨
          t = mainCounterInstance.phaseStart q + 2 * k₁.1 + 1 := by simpa [S_pair] using ht1
      have h2 : t = mainCounterInstance.phaseStart q + 2 * k₂.1 ∨
          t = mainCounterInstance.phaseStart q + 2 * k₂.1 + 1 := by simpa [S_pair] using ht2
      apply hne; apply Fin.ext
      rcases h1 with rfl | rfl <;> rcases h2 with heq | heq <;> omega
  let f_pair : ∀ k : Fin M,
      (Fin (mainCounterInstance.phaseStart q) → Fin 2) ×
        (↥(S_pair k) → StepSample Unit Unit (Fin 2) (Fin 2)) → ℝ :=
    fun k p ↦ mainIdlePairFn κ δ mainCounterInstance.etaPaper q
      (p.1,
       p.2 ⟨mainCounterInstance.phaseStart q + 2 * k.1, by simp [S_pair]⟩,
       p.2 ⟨mainCounterInstance.phaseStart q + 2 * k.1 + 1, by simp [S_pair]⟩)
  have hf_meas : ∀ k : Fin M, Measurable (f_pair k) := fun k ↦
    (measurable_mainIdlePairFn κ δ mainCounterInstance.etaPaper q).comp
      (measurable_fst.prodMk
        (((measurable_pi_apply _).comp measurable_snd).prodMk
          ((measurable_pi_apply _).comp measurable_snd)))
  let Z : Fin M → SamplePath Unit Unit (Fin 2) (Fin 2) → ℝ :=
    fun k ω ↦ f_pair k (mainCounterInstance.phasePrefixArr q ω, fun t : ↥(S_pair k) ↦ ω t.1)
  have hci := mainCounterInstance.iCondIndepFun_stepBlocks_historySigma q hS_ge hS_disj hf_meas
  have hZ_meas : ∀ k ∈ (Finset.univ : Finset (Fin M)), Measurable (Z k) := fun k _ ↦ by
    have hX : Measurable (mainCounterInstance.phasePrefixArr q) := by
      rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun r ↦ ?_
      rw [MeasurableSpace.comap_comp]
      exact (measurable_fst.comp (measurable_pi_apply r.1)).comap_le
    have hblk : Measurable (fun ω : SamplePath Unit Unit (Fin 2) (Fin 2) ↦
        fun t : ↥(S_pair k) ↦ ω t.1) := by
      rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun t ↦ ?_
      rw [MeasurableSpace.comap_comp]; exact (measurable_pi_apply t.1).comap_le
    exact (hf_meas k).comp (hX.prodMk hblk)
  have hZ_mem : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      ∀ᵐ ω ∂mainCounterInstance.pathMeasure, Z k ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun k _ ↦ ae_of_all _ fun ω ↦ by
      dsimp only [Z, f_pair, mainIdlePairFn]; split_ifs <;> simp
  have hZ_int : ∀ k ∈ (Finset.univ : Finset (Fin M)),
      Integrable (Z k) mainCounterInstance.pathMeasure := fun k hk ↦
    Integrable.of_mem_Icc 0 1 (hZ_meas k hk).aemeasurable (hZ_mem k hk)
  let μ_minus : ℝ := (23 / 100 : ℝ) * (M : ℝ)
  have hμ_nn : 0 ≤ μ_minus := by dsimp [μ_minus]; positivity
  have hcond_Z : ∀ᵐ ω ∂(mainCounterInstance.pathMeasure.restrict
      (mainCounterInstance.goodPhaseCapEvent κ δ q)),
      μ_minus ≤ mainCounterInstance.pathMeasure[
        fun ω' ↦ ∑ k : Fin M, Z k ω' |
        historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
          (mainCounterInstance.phaseStart q)] ω := by
    have hall : ∀ᵐ ω ∂(mainCounterInstance.pathMeasure.restrict
        (mainCounterInstance.goodPhaseCapEvent κ δ q)),
        ∀ k ∈ (Finset.univ : Finset (Fin M)),
          (23 / 100 : ℝ) ≤ mainCounterInstance.pathMeasure[Z k |
            historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
               (mainCounterInstance.phaseStart q)] ω :=
      (Filter.eventually_all_finset Finset.univ).mpr fun k _ ↦
        condExp_mainIdlePair_ge_on_goodCap κ hepsD k.1
    have hsum_ce : mainCounterInstance.pathMeasure[fun ω' ↦ ∑ k : Fin M, Z k ω' |
        historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
          (mainCounterInstance.phaseStart q)]
        =ᵐ[mainCounterInstance.pathMeasure]
        ∑ k : Fin M, mainCounterInstance.pathMeasure[Z k |
          historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
            (mainCounterInstance.phaseStart q)] := by
      have hfun : (fun ω' ↦ ∑ k : Fin M, Z k ω') = ∑ k : Fin M, Z k := by
        ext ω'; simp [Finset.sum_apply]
      rw [hfun]
      exact condExp_finsetSum hZ_int
        (historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
          (mainCounterInstance.phaseStart q))
    filter_upwards [ae_restrict_of_ae hsum_ce, hall] with ω hce ht
    rw [hce, Finset.sum_apply]
    calc
      μ_minus = ∑ _k : Fin M, (23 / 100 : ℝ) := by
        dsimp [μ_minus]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ ∑ k : Fin M, mainCounterInstance.pathMeasure[Z k |
            historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
              (mainCounterInstance.phaseStart q)] ω := Finset.sum_le_sum ht
  have hAZ := @lem_multi_AZ_lower_inter (SamplePath Unit Unit (Fin 2) (Fin 2)) (Fin M)
    (historySigma (I_r := Unit) (I_c := Unit) (J := Fin 2) (K := Fin 2)
      (mainCounterInstance.phaseStart q))
    MeasurableSpace.pi standardBorelSpace_samplePath mainCounterInstance.pathMeasure _
    (historySigma_le _) Z hci Finset.univ hZ_meas 1 zero_le_one hZ_mem
    (mainCounterInstance.goodPhaseCapEvent κ δ q)
    (mainCounterInstance.measurableSet_goodPhaseCapEvent κ δ q) μ_minus δ hμ_nn hδ0 hδ1 hcond_Z
  have hps_2 : mainCounterInstance.phaseStart q = 2 * M := by
    rw [mainCounter_phaseStart, pow_succ, mul_comm, ← hM]
  have hpe_2 : mainCounterInstance.phaseEnd q = mainCounterInstance.phaseStart q + 2 * M := by
    rw [mainCounter_phaseEnd, hps_2, show q + 2 = (q + 1) + 1 by omega,
      pow_succ (2 : ℕ) (q + 1), pow_succ (2 : ℕ) q, ← hM]; ring
  have hae_det : ∀ᵐ ω ∂mainCounterInstance.pathMeasure,
      (∀ t ∈ Finset.range (mainCounterInstance.phaseEnd q), arrivalRV t ω = 1 ∧
        outcomeRV t 1 1 ω = mainOutcome ∧ outcomeRV t 1 0 ω = (0, 0, 0)) ∧
      (∀ t ∈ Finset.range (mainCounterInstance.phaseEnd q), 0 ≤ policyUsage π t () ω) :=
    ((ae_ball_iff (Finset.range _).countable_toSet).mpr fun t _ ↦ mainCounter_ae_step_det t).and
      ((ae_ball_iff (Finset.range _).countable_toSet).mpr fun t _ ↦
        (mainCounterInstance.ae_policyUsage_mem_Icc π t ()).mono fun _ h ↦ h.1)
  let Ev_gt : Set (SamplePath Unit Unit (Fin 2) (Fin 2)) :=
    {ω | (4 / 5 : ℝ) * (M : ℝ) <
      ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
        policyReward π t () ω}
  let AZ_bad : Set (SamplePath Unit Unit (Fin 2) (Fin 2)) :=
    mainCounterInstance.goodPhaseCapEvent κ δ q ∩
      {ω | ∑ i ∈ (Finset.univ : Finset (Fin M)), Z i ω <
        μ_minus - Real.sqrt (2 * 1 * μ_minus * Real.log (1 / δ))}
  let Det_null : Set (SamplePath Unit Unit (Fin 2) (Fin 2)) :=
    {ω | ¬ ((∀ t ∈ Finset.range (mainCounterInstance.phaseEnd q), arrivalRV t ω = 1 ∧
        outcomeRV t 1 1 ω = mainOutcome ∧ outcomeRV t 1 0 ω = (0, 0, 0)) ∧
      (∀ t ∈ Finset.range (mainCounterInstance.phaseEnd q), 0 ≤ policyUsage π t () ω))}
  have hDet_zero : mainCounterInstance.pathMeasure.real Det_null = 0 := by
    rw [measureReal_def, ae_iff.mp hae_det, ENNReal.toReal_zero]
  have hEv_sub : Ev_gt ⊆ (mainCounterInstance.goodPhaseCapEvent κ δ q)ᶜ ∪ AZ_bad ∪ Det_null := by
    intro ω hω
    by_cases hcap : ω ∈ mainCounterInstance.goodPhaseCapEvent κ δ q
    swap
    · exact Or.inl (Or.inl hcap)
    by_cases haz : ω ∈ AZ_bad
    · exact Or.inl (Or.inr haz)
    by_cases hdet : ω ∈ Det_null
    · exact Or.inr hdet
    exfalso
    obtain ⟨hstep_det, husg_nn⟩ := not_not.mp hdet
    have hZ_ge : (20 / 100 : ℝ) * (M : ℝ) ≤ ∑ k : Fin M, Z k ω := by
      have hnot : ¬ (∑ i : Fin M, Z i ω <
          μ_minus - Real.sqrt (2 * 1 * μ_minus * Real.log (1 / δ))) :=
        fun hlt ↦ haz ⟨hcap, hlt⟩
      have hge := not_lt.mp hnot; dsimp only [μ_minus] at hge; linarith [hdev]
    have hZ_sum : ∑ k : Fin M, Z k ω =
        ∑ k ∈ Finset.range M, mainIdlePairFn κ δ mainCounterInstance.etaPaper q
          (mainCounterInstance.phasePrefixArr q ω, ω (mainCounterInstance.phaseStart q + 2 * k),
            ω (mainCounterInstance.phaseStart q + 2 * k + 1)) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ mainIdlePairFn κ δ mainCounterInstance.etaPaper q
        (mainCounterInstance.phasePrefixArr q ω, ω (mainCounterInstance.phaseStart q + 2 * k),
          ω (mainCounterInstance.phaseStart q + 2 * k + 1))) M
    have hphase_sum : ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q)
          (mainCounterInstance.phaseEnd q), policyReward π t () ω ≤
        (M : ℝ) - ∑ k : Fin M, Z k ω := by
      rw [hpe_2, hZ_sum]
      exact mainCounter_sum_Ico_pair_le κ warmup δ q M ω hpe_2 (hpe_2 ▸ hstep_det) (hpe_2 ▸ husg_nn)
    have hgt : (4 / 5 : ℝ) * (M : ℝ) < ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q)
        (mainCounterInstance.phaseEnd q), policyReward π t () ω := hω
    linarith
  have hcap_compl : mainCounterInstance.pathMeasure.real
      (mainCounterInstance.goodPhaseCapEvent κ δ q)ᶜ ≤ 3 * δ := by
    have hcap_prob := mainCounterInstance.lem_iMWU_cap hκ hδ0 hδ1 q
    have hmeas : MeasurableSet (mainCounterInstance.goodPhaseCapEvent κ δ q) :=
      historySigma_le _ _ (mainCounterInstance.measurableSet_goodPhaseCapEvent κ δ q)
    rw [measureReal_compl hmeas, probReal_univ]; linarith
  have h1 := (measureReal_mono hEv_sub).trans
    (measureReal_union_le (μ := mainCounterInstance.pathMeasure) _ _)
  have h2 := measureReal_union_le (μ := mainCounterInstance.pathMeasure)
    (mainCounterInstance.goodPhaseCapEvent κ δ q)ᶜ AZ_bad
  have hAZ' : mainCounterInstance.pathMeasure.real AZ_bad ≤ δ := hAZ
  linarith

/-- Steady-state LP optimal value `lpSVal = 5000 / 9999` (`> 1 / 2`) on `mainCounterInstance`. -/
theorem mainCounterInstance_lpSVal : mainCounterInstance.lpSVal = 5000 / 9999 := by
  have hinf_eq : ∀ y : Fin 2 → Fin 2 → ℝ, mainCounterInstance.lpSObj y =
      mainCounterInstance.lpRSReward (fun j ↦ (mainCounterInstance.arrivalProb j).toReal) y () :=
    fun y ↦ by
      rw [AllocationInstance.lpSObj_eq_lpRSObj, AllocationInstance.lpRSObj_def]
      exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ ()))
        ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun () _ ↦ le_rfl)
  refine le_antisymm (mainCounterInstance.lpSVal_le_of_forall fun y hy ↦ ?_) ?_
  · rw [hinf_eq y, AllocationInstance.lpRSReward_def]
    have hcap := hy.2.2 (); simp_rw [mainCounter_expectedVolume] at hcap
    simp [Fin.sum_univ_two, mainCounterInstance, mainArrivalPMF_apply] at hcap
    simp_rw [mainCounter_expectedReward]
    simp [Fin.sum_univ_two, mainCounterInstance, mainArrivalPMF_apply]; linarith
  · let y : Fin 2 → Fin 2 → ℝ := fun j k ↦
      if j = 1 then (if k = 1 then 5000 / 9999 else 4999 / 9999) else (if k = 0 then 1 else 0)
    have hy : mainCounterInstance.IsLPSFeasible y := by
      refine ⟨fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [y],
        fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, y], fun () ↦ ?_⟩
      simp_rw [mainCounter_expectedVolume]
      simp [Fin.sum_univ_two, mainCounterInstance, mainArrivalPMF_apply, y]
    have hobj : mainCounterInstance.lpSObj y = 5000 / 9999 := by
      rw [hinf_eq y, AllocationInstance.lpRSReward_def]; simp_rw [mainCounter_expectedReward]
      simp [Fin.sum_univ_two, mainCounterInstance, mainArrivalPMF_apply, y]
    exact hobj ▸ mainCounterInstance.lpSObj_le_lpSVal hy

/-- **Erratum 4 phase-concentration counterexample (`lem:correlated`, `iMWU_v7.tex`,
lines 622–625)**: On the regular `AssCap` instance `mainCounterInstance` (`dMax = 2`,
`tauBase = dMax = 2`, `ξ = 9999 / 10000`), for **every** additive constant `C : ℝ` in
`O(√(τ^(q) - τ^(q-1)))`, at `δ = 1 / 100` there exists a phase `q : ℕ` satisfying the warm-up
threshold `4096 * (gamma / cMin)^2 * log((|I_r| + |I_c|) / δ) ≤ phaseStart q` such that for every
optimization oracle `κ` and warm-up action `warmup`, the full-phase coupled reward sum under
`etaPaper` satisfies Lemma 6's inequality with probability strictly less than `1 - 8 * δ`
(in fact `≤ 4 * δ = 0.04 < 0.92 = 1 - 8 * δ`). -/
theorem lem_correlated_paper_counterexample (C : ℝ) :
    let δ : ℝ := 1 / 100
    ∃ q : ℕ,
      4096 * mainCounterInstance.gamma ^ 2 / mainCounterInstance.cMin ^ 2 *
          Real.log (((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) / δ) ≤
        (mainCounterInstance.phaseStart q : ℝ) ∧
      ∀ (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2), mainCounterInstance.IsOptOracle κ →
      ∀ (warmup : Fin 2),
        let len : ℝ := ((mainCounterInstance.phaseEnd q - mainCounterInstance.phaseStart q : ℕ) : ℝ)
        mainCounterInstance.pathMeasure.real
          {ω : SamplePath Unit Unit (Fin 2) (Fin 2) | ∀ i : Unit,
            (1 - 3 * mainCounterInstance.etaPaper) * mainCounterInstance.lpSVal * len -
              C * Real.sqrt len ≤
              ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
                hatReward mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t i ω *
                  acceptInd mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t ω} <
          1 - 8 * δ := by
  intro δ
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (200 * max C 0)
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = 2 * n₀ + 39 := ⟨2 * n₀ + 39, rfl⟩
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = 2 ^ q := ⟨2 ^ q, rfl⟩
  have hMr_eq : (M : ℝ) = (2 : ℝ) ^ q := by rw [hM_def, Nat.cast_pow, Nat.cast_ofNat]
  have hps_eq : (mainCounterInstance.phaseStart q : ℝ) = 2 * (M : ℝ) := by
    rw [mainCounter_phaseStart, pow_succ, mul_comm, ← hM_def, Nat.cast_mul, Nat.cast_ofNat]
  have hM_ge_pow39 : (2 : ℝ) ^ 39 ≤ (M : ℝ) := by
    rw [hMr_eq]; exact pow_le_pow_right₀ one_le_two (by omega)
  have hlog200 : Real.log (((1 + 1 : ℕ) : ℝ) / δ) ≤ 200 := by
    rw [show (((1 + 1 : ℕ) : ℝ) / δ) = 200 by dsimp [δ]; norm_num]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200)]
  have hq_warm : 4096 * mainCounterInstance.gamma ^ 2 / mainCounterInstance.cMin ^ 2 *
      Real.log (((Fintype.card Unit + Fintype.card Unit : ℕ) : ℝ) / δ) ≤
      (mainCounterInstance.phaseStart q : ℝ) := by
    rw [mainCounter_gamma, mainCounter_cMin, Fintype.card_unit, hps_eq]
    have hc : 4096 * (9999 / 5000 : ℝ) ^ 2 / 1 ^ 2 * 200 ≤ 2 * (2 : ℝ) ^ 39 := by norm_num
    nlinarith
  refine ⟨q, hq_warm, fun κ hκ warmup ↦ ?_⟩
  intro len
  have hlen_nat : mainCounterInstance.phaseEnd q - mainCounterInstance.phaseStart q = 2 * M := by
    rw [mainCounterInstance.phaseEnd_eq_two_mul_phaseStart, mainCounter_phaseStart,
      pow_succ, mul_comm, ← hM_def]; omega
  have hlen_eq : len = 2 * (M : ℝ) := by dsimp [len]; rw [hlen_nat, Nat.cast_mul, Nat.cast_ofNat]
  have hsqrt_len : Real.sqrt len = (2 : ℝ) ^ (n₀ + 20) := by
    rw [hlen_eq, hMr_eq, show (2 : ℝ) * (2 : ℝ) ^ q = (2 : ℝ) ^ (2 * (n₀ + 20)) by
      rw [show 2 * (n₀ + 20) = q + 1 by omega, pow_succ, mul_comm],
      pow_mul', Real.sqrt_sq (by positivity)]
  have hC_le : C * Real.sqrt len ≤ (1 / 100 : ℝ) * (M : ℝ) := by
    rw [hsqrt_len, hMr_eq]
    have h2n0 : (200 * C : ℝ) ≤ (2 : ℝ) ^ n₀ :=
      ((mul_le_mul_of_nonneg_left (le_max_left C 0) (by norm_num)).trans hn₀.le).trans
        (by exact_mod_cast n₀.lt_two_pow_self.le)
    have hpow : (2 : ℝ) ^ n₀ * (2 : ℝ) ^ (n₀ + 20) ≤ (2 : ℝ) ^ q := by
      rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
    have hm := (mul_le_mul_of_nonneg_right h2n0 (by positivity)).trans hpow
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ q by positivity]
  have hrhs_gt : (4 / 5 : ℝ) * (M : ℝ) + 2 <
      (1 - 3 * mainCounterInstance.etaPaper) * mainCounterInstance.lpSVal * len -
        C * Real.sqrt len := by
    rw [hlen_eq] at hC_le
    rw [mainCounterInstance_lpSVal, hlen_eq]
    have h1m : (97 / 100 : ℝ) ≤ 1 - 3 * mainCounterInstance.etaPaper := by
      linarith [mainCounter_etaPaper_le]
    have hprod : (97 / 100 : ℝ) * (M : ℝ) ≤
        (1 - 3 * mainCounterInstance.etaPaper) * (5000 / 9999 : ℝ) * (2 * (M : ℝ)) := by
      have h5 : (1 : ℝ) ≤ (5000 / 9999 : ℝ) * 2 := by norm_num
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
    linarith [hM_ge_pow39, show (200 : ℝ) < (2 : ℝ) ^ 39 by norm_num]
  have hepsD_le : mainCounterInstance.epsD δ q ≤ 1 / 100 := by
    rw [AllocationInstance.epsD_def, mainCounter_gamma, Fintype.card_unit, hps_eq]
    have h1 : Real.log (((1 + 1 : ℕ) : ℝ) / δ) / (2 * (M : ℝ)) ≤ 200 / (2 * (2 : ℝ) ^ 39) :=
      div_le_div₀ (by norm_num) hlog200 (by positivity) (by linarith)
    have hrad : Real.log (((1 + 1 : ℕ) : ℝ) / δ) / (2 * (M : ℝ)) ≤ (1 / 2000 : ℝ) ^ 2 :=
      h1.trans (by norm_num)
    linarith [(Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num))]
  have hdev_le : Real.sqrt (2 * 1 * ((23 / 100 : ℝ) * (M : ℝ)) * Real.log (1 / δ)) ≤
      (3 / 100 : ℝ) * (M : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hlog100 : Real.log (1 / δ) ≤ 100 := by
      rw [show 1 / δ = 100 by dsimp [δ]; norm_num]
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
    have h1 : 2 * 1 * ((23 / 100 : ℝ) * (M : ℝ)) * Real.log (1 / δ) ≤ 46 * (M : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
    nlinarith [hM_ge_pow39, show (46 : ℝ) ≤ (9 / 10000 : ℝ) * (2 : ℝ) ^ 39 by norm_num]
  have hprob_pol := phaseq_policyReward_sum_prob_le hM_def (by norm_num : (0 : ℝ) < δ)
    (by norm_num : δ ≤ 1) hepsD_le hdev_le hκ warmup
  have hae_dom : ∀ᵐ ω ∂mainCounterInstance.pathMeasure,
      ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
          hatReward mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t () ω *
            acceptInd mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t ω ≤
        2 + ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
          policyReward (iMWUPolicy mainCounterInstance κ warmup δ mainCounterInstance.etaPaper)
            t () ω := by
    have h1 := sum_policyReward_ge_sum_hatReward_mul_acceptInd mainCounterInstance κ warmup δ
      mainCounterInstance.etaPaper q ()
    have h2 : ∀ᵐ ω ∂mainCounterInstance.pathMeasure,
        ∀ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.barTauStart q),
          hatReward mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t () ω *
            acceptInd mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t ω ≤ 1 :=
      (Filter.eventually_all_finset _).mpr fun t _ ↦
        (ae_hatReward_mul_acceptInd_mem_Icc mainCounterInstance κ warmup δ
          mainCounterInstance.etaPaper t ()).mono fun _ h ↦ h.2.trans_eq mainCounterInstance_wMax
    filter_upwards [h1, h2] with ω hω1 hω2
    have hbar_le : mainCounterInstance.barTauStart q ≤ mainCounterInstance.phaseEnd q := by
      rw [mainCounterInstance.barTauStart_eq, mainCounterInstance_dMax,
        mainCounterInstance.phaseEnd_eq_two_mul_phaseStart]
      have : 2 ≤ mainCounterInstance.phaseStart q := by
        rw [mainCounter_phaseStart]; exact le_self_pow₀ (by decide) (by omega)
      omega
    rw [← Finset.sum_Ico_consecutive _ (mainCounterInstance.phaseStart_le_barTauStart q) hbar_le]
    have hinit : ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q)
          (mainCounterInstance.barTauStart q),
        hatReward mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t () ω *
          acceptInd mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t ω ≤ 2 :=
      (Finset.sum_le_sum hω2).trans_eq (by
        rw [Finset.sum_const, Nat.card_Ico, mainCounterInstance.barTauStart_eq,
          mainCounterInstance_dMax, add_tsub_cancel_left]; norm_num)
    linarith
  let S_corr : Set (SamplePath Unit Unit (Fin 2) (Fin 2)) := {ω | ∀ i : Unit,
    (1 - 3 * mainCounterInstance.etaPaper) * mainCounterInstance.lpSVal * len -
      C * Real.sqrt len ≤
      ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
        hatReward mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t i ω *
          acceptInd mainCounterInstance κ warmup δ mainCounterInstance.etaPaper t ω}
  let S_pol : Set (SamplePath Unit Unit (Fin 2) (Fin 2)) := {ω |
    (4 / 5 : ℝ) * (M : ℝ) <
      ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
        policyReward (iMWUPolicy mainCounterInstance κ warmup δ mainCounterInstance.etaPaper)
          t () ω}
  have hdiff_null : mainCounterInstance.pathMeasure (S_corr \ S_pol) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae_dom)
    intro ω hω hdom
    apply hω.2
    have h1 := hω.1 ()
    change (4 / 5 : ℝ) * (M : ℝ) <
      ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
        policyReward (iMWUPolicy mainCounterInstance κ warmup δ mainCounterInstance.etaPaper) t () ω
    linarith
  have hsub : S_corr ⊆ (S_corr ∩ S_pol) ∪ (S_corr \ S_pol) := fun ω hω ↦
    if hs : ω ∈ S_pol then Or.inl ⟨hω, hs⟩ else Or.inr ⟨hω, hs⟩
  have hm1 := (measureReal_mono hsub).trans
    (measureReal_union_le (μ := mainCounterInstance.pathMeasure) (S_corr ∩ S_pol) (S_corr \ S_pol))
  have hz : mainCounterInstance.pathMeasure.real (S_corr \ S_pol) = 0 := by
    rw [measureReal_def, hdiff_null, ENNReal.toReal_zero]
  have hm2 : mainCounterInstance.pathMeasure.real (S_corr ∩ S_pol) ≤
      mainCounterInstance.pathMeasure.real S_pol := measureReal_mono Set.inter_subset_right
  have h8δ : 4 * δ < 1 - 8 * δ := by dsimp [δ]; norm_num
  linarith

/-- **Erratum 4 counterexample (`thm:main`, `iMWU_v7.tex`, lines 373–381)**:
On the regular `AssCap` instance `mainCounterInstance` (`|I_r| = |I_c| = 1`, `c_1 = 1`,
`aMax = 9999 / 10000`, `dMax = 2`, `ξ = 9999 / 10000`), for **every** additive constant `C : ℝ`
in `O(log T / √T)`, there exist a horizon `T ≥ 2` and a confidence parameter `δ ∈ (0, 1)` such
that for every optimization oracle `κ` and warm-up action `warmup`, `iMWUPolicy` with the paper's
discount `etaPaper` falls strictly below `(1 - 3 * etaPaper) * ipCVal T - C * log T / √T` with
probability strictly greater than `(8 * log T) * δ` (equivalently, `< 1 - (8 * log T) * δ`). -/
theorem thm_main_paper_counterexample (C : ℝ) :
    ∃ (T : ℕ) (δ : ℝ), 2 ≤ T ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (κ : PMF (Unit ⊕ Unit) → Fin 2 → Fin 2), mainCounterInstance.IsOptOracle κ →
      ∀ (warmup : Fin 2),
        let π := iMWUPolicy mainCounterInstance κ warmup δ mainCounterInstance.etaPaper
        mainCounterInstance.pathMeasure.real
          {ω : SamplePath Unit Unit (Fin 2) (Fin 2) | ∀ i : Unit,
            (1 - 3 * mainCounterInstance.etaPaper) * mainCounterInstance.ipCVal T -
              C * Real.log (T : ℝ) / Real.sqrt (T : ℝ) ≤
              (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)} <
          1 - 8 * Real.log (T : ℝ) * δ := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (200 * max C 0)
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = 4 * n₀ + 40 := ⟨4 * n₀ + 40, rfl⟩
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ, T = mainCounterInstance.phaseEnd q := ⟨_, rfl⟩
  have hT_eq : T = 2 ^ (q + 2) := hT_def.trans (mainCounter_phaseEnd q)
  have hT_ge2 : 2 ≤ T :=
    hT_eq ▸ le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]; linarith [Real.exp_one_gt_d9]
  have hlogT_eq : Real.log (T : ℝ) = ((q + 2 : ℕ) : ℝ) * Real.log 2 := by
    rw [hT_eq, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlogT_gt2 : 2 < Real.log (T : ℝ) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      simpa [show (1 : ℝ) - 2⁻¹ = 1 / 2 by norm_num] using
        Real.one_sub_inv_le_log_of_pos zero_lt_two
    have hq42 : (42 : ℝ) ≤ ((q + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 42 ≤ q + 2)
    rw [hlogT_eq]; nlinarith
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = 1 / (200 * Real.log (T : ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ_def]; positivity
  have hδ1 : δ < 1 := by rw [hδ_def]; exact (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨T, δ, hT_ge2, hδ0, hδ1, fun κ hκ warmup ↦ ?_⟩
  intro π
  have hipC : (1 / 2 : ℝ) ≤ mainCounterInstance.ipCVal T := by
    rw [show T = 2 * 2 ^ (q + 1) by
      rw [hT_eq, show q + 2 = (q + 1) + 1 by omega, pow_succ, mul_comm]]
    exact mainCounterInstance_ipCVal_even (Nat.one_le_pow _ _ (by decide))
  have hq_le_pow : ∀ k : ℕ, 6 ≤ k → ((q + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n₀ + k) := fun k hk ↦ by
    have hn_lt : n₀ < 2 ^ n₀ := n₀.lt_two_pow_self
    have hnat : q + 2 ≤ 2 ^ (n₀ + k) :=
      (by omega : q + 2 ≤ 42 * 2 ^ n₀).trans
        ((Nat.mul_le_mul_right _ (by decide : 42 ≤ 2 ^ 6)).trans
          (by rw [mul_comm, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)))
    exact_mod_cast hnat
  have hC_term : C * Real.log (T : ℝ) / Real.sqrt (T : ℝ) ≤ 1 / 200 := by
    have hsqrtT : Real.sqrt (T : ℝ) = (2 : ℝ) ^ n₀ * (2 : ℝ) ^ (n₀ + 21) := by
      rw [hT_eq, show q + 2 = 2 * (2 * n₀ + 21) by omega]
      push_cast; rw [pow_mul', Real.sqrt_sq (by positivity), ← pow_add,
        show n₀ + (n₀ + 21) = 2 * n₀ + 21 by omega]
    have hlogT_le : Real.log (T : ℝ) ≤ (2 : ℝ) ^ (n₀ + 21) := by
      rw [hlogT_eq]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_lt1.le).trans
        (hq_le_pow 21 (by omega))
    have hC_le : 200 * C ≤ (2 : ℝ) ^ n₀ :=
      ((mul_le_mul_of_nonneg_left (le_max_left C 0) (by norm_num)).trans hn₀.le).trans
        (by exact_mod_cast n₀.lt_two_pow_self.le)
    rw [hsqrtT, div_le_iff₀ (by positivity)]
    rcases le_or_gt C 0 with hC0 | hCpos
    · have hnp : C * Real.log (T : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (by linarith)
      linarith [show (0 : ℝ) ≤ (1 / 200 : ℝ) * ((2 : ℝ) ^ n₀ * (2 : ℝ) ^ (n₀ + 21)) by positivity]
    · linarith [mul_le_mul hC_le hlogT_le (by linarith) (by positivity)]
  have hrhs_ge : (48 / 100 : ℝ) ≤
      (1 - 3 * mainCounterInstance.etaPaper) * mainCounterInstance.ipCVal T -
        C * Real.log (T : ℝ) / Real.sqrt (T : ℝ) := by
    nlinarith [mainCounter_etaPaper_le]
  have h1_div_δ_le : 1 / δ ≤ 200 * ((q + 2 : ℕ) : ℝ) := by
    rw [hδ_def, one_div_one_div, hlogT_eq]
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (q + 2)) hlog2_lt1.le]
  have hq2_sq_le : ((q + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * n₀ + 9) :=
    (hq_le_pow 6 le_rfl).trans (pow_le_pow_right₀ one_le_two (by omega))
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = 2 ^ q := ⟨2 ^ q, rfl⟩
  have hMr_eq : (M : ℝ) = (2 : ℝ) ^ q := by rw [hM_def, Nat.cast_pow, Nat.cast_ofNat]
  have hps_eq : (mainCounterInstance.phaseStart q : ℝ) = 2 * (M : ℝ) := by
    rw [mainCounter_phaseStart, pow_succ, mul_comm, ← hM_def, Nat.cast_mul, Nat.cast_ofNat]
  have hepsD_le : mainCounterInstance.epsD δ q ≤ 1 / 100 := by
    rw [AllocationInstance.epsD_def, mainCounter_gamma, Fintype.card_unit, hps_eq, hMr_eq]
    have hlog_num : Real.log (((1 + 1 : ℕ) : ℝ) / δ) ≤ (2 : ℝ) ^ (2 * n₀ + 18) := by
      have hsub := Real.log_le_sub_one_of_pos (mul_pos zero_lt_two (div_pos zero_lt_one hδ0))
      have harg : (((1 + 1 : ℕ) : ℝ) / δ) = 2 * (1 / δ) := by ring
      have h1 : Real.log (((1 + 1 : ℕ) : ℝ) / δ) ≤ 400 * ((q + 2 : ℕ) : ℝ) := by
        rw [harg]; linarith
      exact h1.trans ((mul_le_mul (by norm_num : (400 : ℝ) ≤ (2 : ℝ) ^ 9) hq2_sq_le
        (Nat.cast_nonneg _) (by positivity)).trans_eq
        (by rw [← pow_add, show 9 + (2 * n₀ + 9) = 2 * n₀ + 18 by omega]))
    have hrad : Real.log (((1 + 1 : ℕ) : ℝ) / δ) / (2 * (2 : ℝ) ^ q) ≤ (1 / 2000 : ℝ) ^ 2 := by
      refine (div_le_div_of_nonneg_right hlog_num (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ q)).trans
        ?_
      rw [div_le_iff₀ (by positivity)]
      have hp : (2 : ℝ) ^ 22 * (2 : ℝ) ^ (2 * n₀ + 18) ≤ (2 : ℝ) ^ q := by
        rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
      have hc : (1 : ℝ) ≤ (1 / 2000 : ℝ) ^ 2 * 2 * (2 : ℝ) ^ 22 := by norm_num
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n₀ + 18) by positivity]
    linarith [(Real.sqrt_le_sqrt hrad).trans_eq (Real.sqrt_sq (by norm_num))]
  have hdev_le : Real.sqrt (2 * 1 * ((23 / 100 : ℝ) * (M : ℝ)) * Real.log (1 / δ)) ≤
      (3 / 100 : ℝ) * (M : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hMr_eq]
    have hlog_pow : Real.log (1 / δ) ≤ (2 : ℝ) ^ (2 * n₀ + 17) := by
      have hsub := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hδ0)
      have h1 : Real.log (1 / δ) ≤ 200 * ((q + 2 : ℕ) : ℝ) := by linarith
      exact h1.trans ((mul_le_mul (by norm_num : (200 : ℝ) ≤ (2 : ℝ) ^ 8) hq2_sq_le
        (Nat.cast_nonneg _) (by positivity)).trans_eq
        (by rw [← pow_add, show 8 + (2 * n₀ + 9) = 2 * n₀ + 17 by omega]))
    have hp : (2 : ℝ) ^ 23 * (2 : ℝ) ^ (2 * n₀ + 17) ≤ (2 : ℝ) ^ q := by
      rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
    have hm1 := mul_le_mul_of_nonneg_left hlog_pow
      (by positivity : (0 : ℝ) ≤ (46 / 100 : ℝ) * (2 : ℝ) ^ q)
    have hm2 := mul_le_mul_of_nonneg_left hp
      (by positivity : (0 : ℝ) ≤ (9 / 10000 : ℝ) * (2 : ℝ) ^ q)
    have hc : (46 / 100 : ℝ) ≤ (9 / 10000 : ℝ) * (2 : ℝ) ^ 23 := by norm_num
    have hm3 := mul_le_mul_of_nonneg_right hc
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ (2 * n₀ + 17))
    linarith
  have hprob_pol := phaseq_policyReward_sum_prob_le hM_def hδ0 hδ1.le hepsD_le hdev_le hκ warmup
  have hps_2 : mainCounterInstance.phaseStart q = 2 * M := by
    rw [mainCounter_phaseStart, pow_succ, mul_comm, ← hM_def]
  have hT_4M : T = 4 * M := by
    rw [hT_eq, show q + 2 = (q + 1) + 1 by omega, pow_succ (2 : ℕ) (q + 1),
      pow_succ (2 : ℕ) q, ← hM_def]; ring
  have hae_pref : ∀ᵐ ω ∂mainCounterInstance.pathMeasure,
      ∑ t ∈ Finset.range (mainCounterInstance.phaseStart q), policyReward π t () ω ≤ (M : ℝ) := by
    have hae_det : ∀ᵐ ω ∂mainCounterInstance.pathMeasure,
        (∀ t ∈ Finset.range (2 * M), arrivalRV t ω = 1 ∧
          outcomeRV t 1 1 ω = mainOutcome ∧ outcomeRV t 1 0 ω = (0, 0, 0)) ∧
        (∀ t ∈ Finset.range (2 * M), 0 ≤ policyUsage π t () ω) :=
      ((ae_ball_iff (Finset.range _).countable_toSet).mpr fun t _ ↦ mainCounter_ae_step_det t).and
        ((ae_ball_iff (Finset.range _).countable_toSet).mpr fun t _ ↦
          (mainCounterInstance.ae_policyUsage_mem_Icc π t ()).mono fun _ h ↦ h.1)
    filter_upwards [hae_det] with ω ⟨hstep_det, husg_nn⟩
    rw [hps_2]
    have hind : ∀ m ≤ M, ∑ t ∈ Finset.range (2 * m), policyReward π t () ω ≤ (m : ℝ) := by
      intro m hm; induction m with
      | zero => simp
      | succ m' ih =>
        rw [show 2 * (m' + 1) = 2 * m' + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ]
        have hpair := mainCounter_pair_reward_le_one κ warmup δ
          mainCounterInstance.etaPaper (2 * m') ω
          (hstep_det (2 * m') (Finset.mem_range.mpr (by omega)))
          (hstep_det (2 * m' + 1) (Finset.mem_range.mpr (by omega)))
          (fun τ hτ ↦ husg_nn τ (Finset.mem_range.mpr (by omega)))
        have hih := ih (by omega); rw [Nat.cast_add, Nat.cast_one]; linarith
    exact hind M le_rfl
  let Ev_target : Set (SamplePath Unit Unit (Fin 2) (Fin 2)) := {ω | ∀ i : Unit,
    (1 - 3 * mainCounterInstance.etaPaper) * mainCounterInstance.ipCVal T -
      C * Real.log (T : ℝ) / Real.sqrt (T : ℝ) ≤
      (∑ t ∈ Finset.range T, policyReward π t i ω) / (T : ℝ)}
  let S_pol : Set (SamplePath Unit Unit (Fin 2) (Fin 2)) := {ω |
    (4 / 5 : ℝ) * (M : ℝ) <
      ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
        policyReward π t () ω}
  have hdiff_null : mainCounterInstance.pathMeasure (Ev_target \ S_pol) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae_pref)
    intro ω hω hpref
    apply hω.2
    change (4 / 5 : ℝ) * (M : ℝ) <
      ∑ t ∈ Finset.Ico (mainCounterInstance.phaseStart q) (mainCounterInstance.phaseEnd q),
        policyReward π t () ω
    rw [← hT_def]
    have hω0 := (le_div_iff₀ hT_pos).mp (hrhs_ge.trans (hω.1 ()))
    have hps_le_T : mainCounterInstance.phaseStart q ≤ T := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hps_le_T] at hω0
    have hT_4Mr : (T : ℝ) = 4 * (M : ℝ) := by rw [hT_4M, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hsub : Ev_target ⊆ (Ev_target ∩ S_pol) ∪ (Ev_target \ S_pol) := fun ω hω ↦
    if hs : ω ∈ S_pol then Or.inl ⟨hω, hs⟩ else Or.inr ⟨hω, hs⟩
  have hm1 := (measureReal_mono hsub).trans (measureReal_union_le
    (μ := mainCounterInstance.pathMeasure) (Ev_target ∩ S_pol) (Ev_target \ S_pol))
  have hz : mainCounterInstance.pathMeasure.real (Ev_target \ S_pol) = 0 := by
    rw [measureReal_def, hdiff_null, ENNReal.toReal_zero]
  have hm2 : mainCounterInstance.pathMeasure.real (Ev_target ∩ S_pol) ≤
      mainCounterInstance.pathMeasure.real S_pol := measureReal_mono Set.inter_subset_right
  have h8log : 8 * Real.log (T : ℝ) * δ = 1 / 25 := by
    rw [hδ_def]; have hne : Real.log (T : ℝ) ≠ 0 := by linarith
    field_simp [hne]; norm_num
  have h4δ_lt : 4 * δ < 1 / 50 := by rw [hδ_def, mul_one_div, div_lt_iff₀ (by linarith)]; linarith
  linarith

end MainCounterexample

end Papers.arxiv_2212_02855
