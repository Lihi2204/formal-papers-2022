module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, Randall Berry, "Master
   Equation for Discrete-Time Stackelberg Mean Field Games with single leader", arXiv:2201.05959
   (v1), https://arxiv.org/abs/2201.05959. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05959.MasterEquation
public import Papers.arxiv_2201_05959.NoLeaderState
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Epidemic Vaccination and Technology Adoption Stackelberg Mean-Field Games

This module formalizes the specialization bridge from `StateFreeStackelbergMFG` to `StackelbergMFG`
on `Unit`, together with the two concrete mean-field dynamic game applications from Deepanshu Vasal
and Randall Berry, *"Master Equation for Discrete-Time Stackelberg Mean Field Games with single
leader"* (`arXiv:2201.05959v1`):

1. **State-Free to `Unit` Master-Equation Specialization**: Connects `StateFreeStackelbergMFG` via
   `toStackelbergMFG` to `backwardFollowerValue`, `backwardLeaderValue`,
   `IsBackwardEquilibriumGeneratingFn`, and `IsHistoryFollowerBestResponse`.
2. **Infection Spread / Vaccination Subsidy Game**: Controlled Markov infection-and-repair kernel
   on `Fin 2`, closed-form mean-field evolution, absorbing healthy equilibrium `PMF.pure 0` and
   geometric convergence of infected population mass to `0`, social-welfare leader reward, and an
   explicit two-stage threshold-subsidy Stackelberg mean-field equilibrium (`infectionExampleGame`,
   `infectionExamplePolicy`) with parameters $k = 1/5$, $\delta = 9/10$, $q = 9/10$.
3. **Technology Adoption Game with Stickiness**: Controlled preference-inertia kernel on `Fin 2`
   encoding $\{-1, 1\}$, stickiness monotonicity for $p_1 < p_2$, closed-form mean-field update
   identities, network-externality follower utility, profit-maximizing leader utility, and an
   explicit two-stage threshold-pricing Stackelberg mean-field equilibrium
   (`techAdoptionExampleGame`, `techAdoptionExamplePolicy`) with parameters $p_1 = 1/10$,
   $p_2 = 2/5$, $\delta = 1/2$.

## Main declarations

- `Papers.arxiv_2201_05959.backwardFollowerValue_toStackelbergMFG_eq`,
  `Papers.arxiv_2201_05959.backwardLeaderValue_toStackelbergMFG_eq`,
  `Papers.arxiv_2201_05959.isBackwardEquilibriumGeneratingFn_toStackelbergMFG_iff`,
  `Papers.arxiv_2201_05959.isHistoryFollowerBestResponse_toStackelbergMFG`: state-free to `Unit`
  specialization bridges.
- `Papers.arxiv_2201_05959.infectionKernel`, `Papers.arxiv_2201_05959.infectionFollowerReward`,
  `Papers.arxiv_2201_05959.infectionLeaderStageReward`,
  `Papers.arxiv_2201_05959.stateFreeMeanFieldUpdate_infectionKernel_pure_zero`,
  `Papers.arxiv_2201_05959.tendsto_healthy_mass_infectionMeanFieldIter_one`,
  `Papers.arxiv_2201_05959.infectionExampleGame`,
  `Papers.arxiv_2201_05959.infectionExamplePolicy`,
  `Papers.arxiv_2201_05959.isStateFreeFeedbackSMFE_infectionExamplePolicy`: epidemic vaccination
  dynamics, healthy convergence, and concrete state-free SMFE witness.
- `Papers.arxiv_2201_05959.techSign`, `Papers.arxiv_2201_05959.techAdoptionKernel`,
  `Papers.arxiv_2201_05959.toReal_stateFreeMeanFieldUpdate_techAdoptionKernel_one`,
  `Papers.arxiv_2201_05959.techFollowerReward`, `Papers.arxiv_2201_05959.techLeaderReward`,
  `Papers.arxiv_2201_05959.techAdoptionExampleGame`,
  `Papers.arxiv_2201_05959.techAdoptionExamplePolicy`,
  `Papers.arxiv_2201_05959.isStateFreeFeedbackSMFE_techAdoptionExamplePolicy`: technology adoption
  kernel, closed-form mean-field update, player utilities, and concrete state-free SMFE witness.

## Source correspondence

- Section V (`Main2.tex` lines 504–560):
  `backwardFollowerValue_toStackelbergMFG_eq`, `backwardLeaderValue_toStackelbergMFG_eq`,
  `isBackwardEquilibriumGeneratingFn_toStackelbergMFG_iff`,
  `isHistoryFollowerBestResponse_toStackelbergMFG`.
- Section VI-A (`Infection spread`, `Main2.tex` lines 877–934):
  `infectionKernel`, `toReal_stateFreeMeanFieldUpdate_infectionKernel_one`,
  `toReal_stateFreeMeanFieldUpdate_infectionKernel_zero`,
  `stateFreeMeanFieldUpdate_infectionKernel_pure_zero`, `infectionMeanFieldIter`,
  `infected_mass_infectionMeanFieldIter_le`, `tendsto_infected_mass_infectionMeanFieldIter_zero`,
  `tendsto_healthy_mass_infectionMeanFieldIter_one`, `infectionFollowerReward`,
  `infectionLeaderStageReward`, `infectionLeaderStageReward_eq_socialWelfare`,
  `infectionExampleGame`, `infectionExamplePolicy`,
  `isStateFreeEquilibriumGeneratingFn_infectionExamplePolicy`,
  `isStateFreeFeedbackSMFE_infectionExamplePolicy`, `exists_nondegenerate_stateFree_infection_smfe`.
- Section VI-B (`Technology adoption`, `Main2.tex` lines 936–1006):
  `techSign`, `techAdoptionKernel`, `toReal_techAdoptionKernel_stickiness`,
  `toReal_stateFreeMeanFieldUpdate_techAdoptionKernel_one_expanded`,
  `toReal_stateFreeMeanFieldUpdate_techAdoptionKernel_one`, `techFollowerReward`,
  `techLeaderReward`, `techFollowerReward_one_sub_zero`, `techFollowerReward_externality_mono`,
  `techLeaderReward_eq_price_mul_adoption`, `techLeaderReward_nonneg`,
  `techAdoptionExamplePrice`, `techAdoptionExampleFollowerBR`, `techAdoptionExampleLeaderReward`,
  `techAdoptionExampleGame`, `techAdoptionExamplePolicy`,
  `isStateFreeStageFollowerBR_techAdoptionExampleBR`,
  `isStateFreeEquilibriumGeneratingFn_techAdoptionExamplePolicy`,
  `isStateFreeFeedbackSMFE_techAdoptionExamplePolicy`,
  `exists_nondegenerate_stateFree_techAdoption_smfe`.

## Formalization notes

1. **Section VI-A and VI-B scope (`Main2.tex` lines 875–1006)**: Section VI-A poses an
   infinite-horizon game with continuous leader action $c_t^l \in [0, C]$, whereas Sections II–V
   develop the finite-horizon finite-action model (`StateFreeStackelbergMFG`, whose `leaderReward`
   takes `(t, z, al)` rather than `γf`). Here, all general transition kernels, mean-field updates,
   general stage payoffs (`infectionLeaderStageReward`, `techLeaderReward`), stickiness/externality
   properties, and infinite-horizon healthy convergence
   (`tendsto_healthy_mass_infectionMeanFieldIter_one`, resolving `Main2.tex` line 900's phrasing
   "stationary mean-field value of 1 i.e. all agents get healthy" as $z_t(0) \to 1$,
   $z_t(1) \to 0$) are proved for arbitrary `Al`, while
   `infectionExampleGame` and `techAdoptionExampleGame` provide explicit two-stage (`T = 2`),
   finite-action (`Al = Fin 2`) equilibrium witnesses within `StateFreeStackelbergMFG`.
2. **Section VI-B index convention (`Main2.tex` line 963)**: The leader's profit utility writes
   $z_t(0)$ for the population mass at preference $-1$, corresponding to `(z 0).toReal` under the
   canonical `Fin 2` encoding `0 ↔ -1`, `1 ↔ +1` (`techSign`).
-/

public section

namespace Papers.arxiv_2201_05959

open ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Specialization Bridge from `StateFreeStackelbergMFG` to `StackelbergMFG` on `Unit` -/

section UnitSpecialization

variable {T : ℕ} {Xf Al Af : Type*} [Fintype Xf] [Fintype Al] [Fintype Af]
variable (G : StateFreeStackelbergMFG T Xf Al Af) (θ : StateFreeCommonAgentPolicy T Xf Al Af)

/-- Embeds a `StateFreeCommonAgentPolicy` into a `MarkovCommonAgentPolicy` on `Xl = Unit`. -/
@[expose, nolint defsWithUnderscore]
def StateFreeCommonAgentPolicy.toUnitPolicy : MarkovCommonAgentPolicy T Unit Xf Al Af :=
  fun t _ z ↦ (fun _ ↦ (θ t z).1, (θ t z).2)

omit [Fintype Xf] [Fintype Al] [Fintype Af] in
@[simp]
theorem toUnitPolicy_apply (t : Fin T) (π : LeaderBelief Unit) (z : MeanFieldState Xf) :
    θ.toUnitPolicy t π z = (fun _ ↦ (θ t z).1, (θ t z).2) := rfl

/-- Specialization bridge equating `backwardFollowerValue` on `G.toStackelbergMFG` (`Xl = Unit`)
with `stateFreeBackwardFollowerValue`. -/
theorem backwardFollowerValue_toStackelbergMFG_eq (t : ℕ) (π : LeaderBelief Unit)
    (z : MeanFieldState Xf) (xf : Xf) :
    backwardFollowerValue G.toStackelbergMFG θ.toUnitPolicy t π z xf =
      stateFreeBackwardFollowerValue G θ t z xf := by
  if ht : t < T then
    have ih : backwardFollowerValue G.toStackelbergMFG θ.toUnitPolicy (t + 1) =
        fun _ ↦ stateFreeBackwardFollowerValue G θ (t + 1) := by
      ext π' z' xf'; exact backwardFollowerValue_toStackelbergMFG_eq (t + 1) π' z' xf'
    rw [backwardFollowerValue_step G.toStackelbergMFG _ ⟨t, ht⟩,
      stateFreeBackwardFollowerValue_step G θ ⟨t, ht⟩, ih]
    simp
  else
    rw [backwardFollowerValue_of_ge G.toStackelbergMFG _ (not_lt.mp ht),
      stateFreeBackwardFollowerValue_of_ge G θ (not_lt.mp ht)]
termination_by T - t

/-- Specialization bridge equating `backwardLeaderValue` on `G.toStackelbergMFG` (`Xl = Unit`)
with `stateFreeBackwardLeaderValue`. -/
theorem backwardLeaderValue_toStackelbergMFG_eq (t : ℕ) (π : LeaderBelief Unit)
    (z : MeanFieldState Xf) (xl : Unit) :
    backwardLeaderValue G.toStackelbergMFG θ.toUnitPolicy t π z xl =
      stateFreeBackwardLeaderValue G θ t z := by
  if ht : t < T then
    have ih : backwardLeaderValue G.toStackelbergMFG θ.toUnitPolicy (t + 1) =
        fun _ z' _ ↦ stateFreeBackwardLeaderValue G θ (t + 1) z' := by
      ext π' z' xl'; exact backwardLeaderValue_toStackelbergMFG_eq (t + 1) π' z' xl'
    rw [backwardLeaderValue_step G.toStackelbergMFG _ ⟨t, ht⟩,
      stateFreeBackwardLeaderValue_step G θ ⟨t, ht⟩, ih]
    simp
  else
    rw [backwardLeaderValue_of_ge G.toStackelbergMFG _ (not_lt.mp ht),
      stateFreeBackwardLeaderValue_of_ge G θ (not_lt.mp ht)]
termination_by T - t

/-- Equivalence between `IsStateFreeEquilibriumGeneratingFn G θ` and
`IsBackwardEquilibriumGeneratingFn` on `G.toStackelbergMFG`. -/
theorem isBackwardEquilibriumGeneratingFn_toStackelbergMFG_iff :
    IsBackwardEquilibriumGeneratingFn G.toStackelbergMFG θ.toUnitPolicy ↔
      IsStateFreeEquilibriumGeneratingFn G θ := by
  have hVF : ∀ t : Fin T, backwardFollowerValue G.toStackelbergMFG θ.toUnitPolicy (t.val + 1) =
      fun _ ↦ stateFreeBackwardFollowerValue G θ (t.val + 1) :=
    fun t ↦ funext fun π' ↦ funext fun z' ↦ funext fun xf' ↦
      backwardFollowerValue_toStackelbergMFG_eq G θ (t.val + 1) π' z' xf'
  have hVL : ∀ t : Fin T, backwardLeaderValue G.toStackelbergMFG θ.toUnitPolicy (t.val + 1) =
      fun _ z' _ ↦ stateFreeBackwardLeaderValue G θ (t.val + 1) z' :=
    fun t ↦ funext fun π' ↦ funext fun z' ↦ funext fun xl' ↦
      backwardLeaderValue_toStackelbergMFG_eq G θ (t.val + 1) π' z' xl'
  rw [isBackwardEquilibriumGeneratingFn_iff]
  refine ⟨fun h t z ↦ ?_, fun h t π z ↦ ?_⟩
  · have ht := (isStageStackelbergFixedPoint_iff _ _ _ _ _ _ _ _).mp (h t (PMF.pure ()) z)
    rw [hVF t, hVL t] at ht
    refine ⟨fun xf df ↦ ?_, fun γl' γf' hBR' ↦ ?_⟩
    · have h1 := (isStageFollowerBR_iff _ _ _ _ _ _ _).mp ht.1 xf df
      simpa using h1
    · have h2 := ht.2 () (fun _ ↦ γl') γf' (by
        rw [isStageFollowerBR_iff]; intro xf df
        simpa using hBR' xf df)
      simpa using h2
  · rw [isStageStackelbergFixedPoint_iff, hVF t, hVL t]
    refine ⟨?_, fun xl γl' γf' hBR' ↦ ?_⟩
    · rw [isStageFollowerBR_iff]; intro xf df
      simpa using (h t z).1 xf df
    · cases xl
      have hge : γl' = fun _ ↦ γl' () := funext fun u ↦ by cases u; rfl
      rw [hge] at hBR' ⊢
      have hBR_sf : IsStateFreeStageFollowerBR G t
          (stateFreeBackwardFollowerValue G θ (t.val + 1)) z (γl' ()) γf' := fun xf df ↦ by
        have h1 := (isStageFollowerBR_iff _ _ _ _ _ _ _).mp hBR' xf df
        simpa using h1
      simpa using (h t z).2 (γl' ()) γf' hBR_sf

/-- Any state-free equilibrium generating function `θ` induces history-level follower best-response
optimality for `stateFreeForwardFollowerStrategy θ` on `G.toStackelbergMFG`, while
`forwardLeaderHistoryStrategy θ.toUnitPolicy` agrees with `stateFreeForwardLeaderStrategy θ`. -/
theorem isHistoryFollowerBestResponse_toStackelbergMFG
    (hθ : IsStateFreeEquilibriumGeneratingFn G θ) :
    IsHistoryFollowerBestResponse G.toStackelbergMFG (forwardLeaderStrategy θ.toUnitPolicy)
      (forwardFollowerStrategy θ.toUnitPolicy) (fun t _ ↦ stateFreeForwardFollowerStrategy θ t) ∧
      ∀ (t : Fin T) (π : LeaderBelief Unit) (h : CommonHistory t.val Xf Al)
        (xlHist : Fin (t.val + 1) → Unit),
        forwardLeaderHistoryStrategy θ.toUnitPolicy t π h xlHist =
          stateFreeForwardLeaderStrategy θ t h := by
  refine ⟨?_, fun t π h xlHist ↦ by simp⟩
  have hEq : (fun t (_ : LeaderBelief Unit) ↦ stateFreeForwardFollowerStrategy θ t) =
      forwardFollowerHistoryStrategy θ.toUnitPolicy := by ext t π h xfHist; simp
  rw [hEq]
  exact isHistoryFollowerBestResponse_of_backwardRecursion G.toStackelbergMFG θ.toUnitPolicy
    ((isBackwardEquilibriumGeneratingFn_toStackelbergMFG_iff G θ).mpr hθ)

end UnitSpecialization

/-! ### 2. Epidemic / Malware Spread Game and Stationary Healthy Convergence -/

private lemma toReal_fin2_sum' (p : PMF (Fin 2)) : (p 0).toReal + (p 1).toReal = 1 := by
  have h := PMF.sum_toReal_eq_one p; rwa [Fin.sum_univ_two] at h

private lemma pmf_fin2_ext_zero' {p q : PMF (Fin 2)} (h : (p 0).toReal = (q 0).toReal) : p = q := by
  apply pmf_ext_toReal; intro i; fin_cases i
  · exact h
  · dsimp; linarith [toReal_fin2_sum' p, toReal_fin2_sum' q]

private lemma mul_le_one_of_bounds {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  calc
    a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb0
    _ = b := one_mul b
    _ ≤ 1 := hb1

/-- Controlled Markov infection-and-repair follower transition kernel on `Fin 2` (`0` = healthy,
`1` = infected; action `0` = do nothing, `1` = repair) with transmission rate $q \in [0, 1]$:
repairing resets the next state to `0`, an infected un-repaired node stays at `1`, and a healthy
un-repaired node becomes infected with probability $q z(1)$. -/
@[nolint defsWithUnderscore]
noncomputable def infectionKernel {Al : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    FollowerKernel (Fin 2) Al (Fin 2) :=
  fun z xf _ af ↦
    if af = 1 then
      PMF.pure 0
    else if xf = 1 then
      PMF.pure 1
    else
      (isProbDist_binaryPrior (p := 1 - q * (z 1).toReal)
        (by nlinarith [toReal_pmf_le_one z 1, ENNReal.toReal_nonneg (a := z 1)])
        (sub_le_self 1 (mul_nonneg hq0 ENNReal.toReal_nonneg))).toPMF

@[simp]
theorem toReal_infectionKernel_repair {Al : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (z : MeanFieldState (Fin 2)) (xf : Fin 2) (al : Al) (x' : Fin 2) :
    ((infectionKernel q hq0 hq1 z xf al 1) x').toReal = if x' = 0 then 1 else 0 := by
  dsimp only [infectionKernel]; simp only [ite_true, toReal_pure_apply]

@[simp]
theorem toReal_infectionKernel_infected_noop {Al : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (z : MeanFieldState (Fin 2)) (al : Al) (x' : Fin 2) :
    ((infectionKernel q hq0 hq1 z 1 al 0) x').toReal = if x' = 1 then 1 else 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  dsimp only [infectionKernel]
  simp only [h01, ite_false, ite_true, toReal_pure_apply]

@[simp]
theorem toReal_infectionKernel_healthy_noop_zero {Al : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (z : MeanFieldState (Fin 2)) (al : Al) :
    ((infectionKernel q hq0 hq1 z 0 al 0) 0).toReal = 1 - q * (z 1).toReal := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  dsimp only [infectionKernel]
  simp only [h01, ite_false, IsProbDist.toReal_toPMF_apply, binaryPrior_zero]

@[simp]
theorem toReal_infectionKernel_healthy_noop_one {Al : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (z : MeanFieldState (Fin 2)) (al : Al) :
    ((infectionKernel q hq0 hq1 z 0 al 0) 1).toReal = q * (z 1).toReal := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  dsimp only [infectionKernel]
  simp only [h01, ite_false, IsProbDist.toReal_toPMF_apply, binaryPrior_one]
  ring

/-- Closed-form infected population mass $z_{t+1}(1)$ under `stateFreeMeanFieldUpdate` for
`infectionKernel`. -/
theorem toReal_stateFreeMeanFieldUpdate_infectionKernel_one {Al : Type*} [Fintype Al]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : MeanFieldState (Fin 2)) (γl : PMF Al)
    (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    ((stateFreeMeanFieldUpdate (infectionKernel q hq0 hq1) z γl γf) 1).toReal =
      (z 0).toReal * (γf 0 0).toReal * (q * (z 1).toReal) + (z 1).toReal * (γf 1 0).toReal := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [toReal_stateFreeMeanFieldUpdate_apply]
  simp only [Fin.sum_univ_two, toReal_infectionKernel_healthy_noop_one,
    toReal_infectionKernel_repair, toReal_infectionKernel_infected_noop, h10, ite_true, ite_false,
    mul_zero, zero_mul, mul_one, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one]
  ring

/-- Closed-form healthy population mass $z_{t+1}(0)$ under `stateFreeMeanFieldUpdate` for
`infectionKernel`. -/
theorem toReal_stateFreeMeanFieldUpdate_infectionKernel_zero {Al : Type*} [Fintype Al]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (z : MeanFieldState (Fin 2)) (γl : PMF Al)
    (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    ((stateFreeMeanFieldUpdate (infectionKernel q hq0 hq1) z γl γf) 0).toReal =
      (z 0).toReal * ((γf 0 1).toReal + (γf 0 0).toReal * (1 - q * (z 1).toReal)) +
        (z 1).toReal * (γf 1 1).toReal := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [toReal_stateFreeMeanFieldUpdate_apply]
  simp only [Fin.sum_univ_two, toReal_infectionKernel_healthy_noop_zero,
    toReal_infectionKernel_repair, toReal_infectionKernel_infected_noop, h01, ite_true, ite_false,
    mul_zero, zero_mul, mul_one, Finset.sum_const_zero, zero_add, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one]
  ring

/-- The all-healthy population distribution `PMF.pure 0` ($z(0) = 1$, $z(1) = 0$) is an absorbing
stationary fixed point of `stateFreeMeanFieldUpdate` under `infectionKernel` for every leader action
distribution and follower prescription. -/
@[simp]
theorem stateFreeMeanFieldUpdate_infectionKernel_pure_zero {Al : Type*} [Fintype Al]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (γl : PMF Al)
    (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    stateFreeMeanFieldUpdate (infectionKernel q hq0 hq1) (PMF.pure 0) γl γf = PMF.pure 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  apply pmf_fin2_ext_zero'
  have h1 := toReal_stateFreeMeanFieldUpdate_infectionKernel_one q hq0 hq1 (PMF.pure 0) γl γf
  have hsum := toReal_fin2_sum' (stateFreeMeanFieldUpdate (infectionKernel q hq0 hq1)
    (PMF.pure 0) γl γf)
  simp only [toReal_pure_apply, h10, ite_true, ite_false] at h1 ⊢
  linarith

/-- Iterated mean-field population trajectory under stationary state-free policies `(σl, σf)` in
the infection spread model. -/
@[nolint defsWithUnderscore]
noncomputable def infectionMeanFieldIter {Al : Type*} [Fintype Al]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σl : MeanFieldState (Fin 2) → PMF Al)
    (σf : MeanFieldState (Fin 2) → FollowerPrescription (Fin 2) (Fin 2))
    (z₀ : MeanFieldState (Fin 2)) : ℕ → MeanFieldState (Fin 2)
  | 0 => z₀
  | t + 1 =>
    let zt := infectionMeanFieldIter q hq0 hq1 σl σf z₀ t
    stateFreeMeanFieldUpdate (infectionKernel q hq0 hq1) zt (σl zt) (σf zt)

/-- Under any policy where infected nodes repair (`σf z 1 = PMF.pure 1`), the infected population
mass decays geometrically at rate `q`: $z_t(1) \le q^t z_0(1)$. -/
theorem infected_mass_infectionMeanFieldIter_le {Al : Type*} [Fintype Al]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (σl : MeanFieldState (Fin 2) → PMF Al)
    (σf : MeanFieldState (Fin 2) → FollowerPrescription (Fin 2) (Fin 2))
    (hRepair : ∀ z, σf z 1 = PMF.pure 1) (z₀ : MeanFieldState (Fin 2)) (t : ℕ) :
    ((infectionMeanFieldIter q hq0 hq1 σl σf z₀ t) 1).toReal ≤ q ^ t * (z₀ 1).toReal := by
  induction t with
  | zero => simp [infectionMeanFieldIter]
  | succ t ih =>
    dsimp only [infectionMeanFieldIter]
    set zt := infectionMeanFieldIter q hq0 hq1 σl σf z₀ t
    rw [toReal_stateFreeMeanFieldUpdate_infectionKernel_one, hRepair zt, toReal_pure_apply]
    norm_num
    have hprod : (zt 0).toReal * (σf zt 0 0).toReal ≤ 1 :=
      mul_le_one_of_bounds (toReal_pmf_le_one zt 0) ENNReal.toReal_nonneg
        (toReal_pmf_le_one (σf zt 0) 0)
    calc
      (zt 0).toReal * (σf zt 0 0).toReal * (q * (zt 1).toReal) ≤ 1 * (q * (zt 1).toReal) :=
        mul_le_mul_of_nonneg_right hprod (mul_nonneg hq0 ENNReal.toReal_nonneg)
      _ = q * (zt 1).toReal := one_mul _
      _ ≤ q * (q ^ t * (z₀ 1).toReal) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (t + 1) * (z₀ 1).toReal := by rw [pow_succ']; ring

/-- For transmission rate $0 \le q < 1$, when infected nodes repair, the infected population mass
$z_t(1)$ converges to `0` as $t \to \infty$. -/
theorem tendsto_infected_mass_infectionMeanFieldIter_zero {Al : Type*} [Fintype Al]
    (q : ℝ) (hq0 : 0 ≤ q) (hq_lt : q < 1)
    (σl : MeanFieldState (Fin 2) → PMF Al)
    (σf : MeanFieldState (Fin 2) → FollowerPrescription (Fin 2) (Fin 2))
    (hRepair : ∀ z, σf z 1 = PMF.pure 1) (z₀ : MeanFieldState (Fin 2)) :
    Filter.Tendsto (fun t ↦ ((infectionMeanFieldIter q hq0 hq_lt.le σl σf z₀ t) 1).toReal)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg)
    (infected_mass_infectionMeanFieldIter_le q hq0 hq_lt.le σl σf hRepair z₀) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq_lt).mul_const (z₀ 1).toReal

/-- For transmission rate $0 \le q < 1$, when infected nodes repair, the healthy population mass
$z_t(0)$ converges to `1` as $t \to \infty$ (all agents become healthy). -/
theorem tendsto_healthy_mass_infectionMeanFieldIter_one {Al : Type*} [Fintype Al]
    (q : ℝ) (hq0 : 0 ≤ q) (hq_lt : q < 1)
    (σl : MeanFieldState (Fin 2) → PMF Al)
    (σf : MeanFieldState (Fin 2) → FollowerPrescription (Fin 2) (Fin 2))
    (hRepair : ∀ z, σf z 1 = PMF.pure 1) (z₀ : MeanFieldState (Fin 2)) :
    Filter.Tendsto (fun t ↦ ((infectionMeanFieldIter q hq0 hq_lt.le σl σf z₀ t) 0).toReal)
      Filter.atTop (nhds 1) := by
  have hEq : (fun t ↦ ((infectionMeanFieldIter q hq0 hq_lt.le σl σf z₀ t) 0).toReal) =
      fun t ↦ 1 - ((infectionMeanFieldIter q hq0 hq_lt.le σl σf z₀ t) 1).toReal := by
    ext t; linarith [toReal_fin2_sum' (infectionMeanFieldIter q hq0 hq_lt.le σl σf z₀ t)]
  rw [hEq]
  simpa using (tendsto_infected_mass_infectionMeanFieldIter_zero q hq0 hq_lt σl σf hRepair
    z₀).const_sub 1

/-- Follower stage reward $R_t^f(z_t, x_t^i, a_t^l, a_t^{f,i}) = -k x_t^i - c_t^l a_t^{f,i}$ in the
infection spread game, with infection cost `k` and leader-set repair cost `cost al`. -/
@[nolint defsWithUnderscore]
def infectionFollowerReward {Al : Type*} (k : ℝ) (cost : Al → ℝ)
    (_z : MeanFieldState (Fin 2)) (xf : Fin 2) (al : Al) (af : Fin 2) : ℝ :=
  -k * (if xf = 1 then 1 else 0) - cost al * (if af = 1 then 1 else 0)

/-- Social-welfare plus vaccine-revenue stage reward of the leader in the infection spread game:
$R^l(z_t, c_t^l, \gamma_t^f) = \sum_{x, a \in \{0, 1\}} z_t(x) R^f(x, a) \gamma_t^f(a \mid x) +
(c_t^l - c)$. -/
@[nolint defsWithUnderscore]
noncomputable def infectionLeaderStageReward {Al : Type*} (k c : ℝ) (cost : Al → ℝ)
    (z : MeanFieldState (Fin 2)) (al : Al) (γf : FollowerPrescription (Fin 2) (Fin 2)) : ℝ :=
  (z 0).toReal * infectionFollowerReward k cost z 0 al 0 * (γf 0 0).toReal +
    (z 0).toReal * infectionFollowerReward k cost z 0 al 1 * (γf 0 1).toReal +
    (z 1).toReal * infectionFollowerReward k cost z 1 al 0 * (γf 1 0).toReal +
    (z 1).toReal * infectionFollowerReward k cost z 1 al 1 * (γf 1 1).toReal + (cost al - c)

/-- `infectionLeaderStageReward` equals `socialWelfareLeaderStageReward` plus the net vaccine price
offset `cost al - c`. -/
theorem infectionLeaderStageReward_eq_socialWelfare {Al : Type*} (k c : ℝ) (cost : Al → ℝ)
    (z : MeanFieldState (Fin 2)) (al : Al) (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    infectionLeaderStageReward k c cost z al γf =
      socialWelfareLeaderStageReward (infectionFollowerReward k cost) z al γf + (cost al - c) := by
  rw [socialWelfareLeaderStageReward_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  unfold infectionLeaderStageReward; ring

/-- Repair price schedule on `Fin 2` (`0` = subsidized price `9 / 50`, `1` = unsubsidized `1 / 2`)
for the concrete two-stage infection spread game. -/
@[nolint defsWithUnderscore]
noncomputable def infectionExampleCost (al : Fin 2) : ℝ := if al = 0 then 9 / 50 else 1 / 2

/-- Concrete two-stage state-free infection spread `StateFreeStackelbergMFG` with parameters
$k = 1/5$, $\delta = 9/10$, and $q = 9/10$. -/
@[nolint defsWithUnderscore]
noncomputable def infectionExampleGame : StateFreeStackelbergMFG 2 (Fin 2) (Fin 2) (Fin 2) :=
  StateFreeStackelbergMFG.stationary
    (isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF
    (infectionKernel (9 / 10) (by norm_num) (by norm_num))
    (fun z al ↦ -(z 1).toReal - if al = 0 then 1 / 20 else 0)
    (infectionFollowerReward (1 / 5) infectionExampleCost)
    (9 / 10) (by norm_num) (by norm_num)

/-- Threshold-subsidy common-agent policy for `infectionExampleGame`: at stage `0`, subsidizes
repair (`al = 0`) inducing infected nodes to repair whenever infection prevalence satisfies
$z(1) \ge 1 / 18$, and withdraws subsidy (`al = 1`) otherwise and at the terminal stage `1`. -/
@[nolint defsWithUnderscore]
noncomputable def infectionExamplePolicy : StateFreeCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2) :=
  fun t z ↦ by
    classical
    exact if t = 0 ∧ (1 / 18 : ℝ) ≤ (z 1).toReal then
      (PMF.pure 0, fun xf ↦ if xf = 1 then PMF.pure 1 else PMF.pure 0)
    else
      (PMF.pure 1, fun _ ↦ PMF.pure 0)

section InfectionEquilibriumProofs

private lemma stage_one_follower_obj_infectionExample (z zNext : MeanFieldState (Fin 2))
    (γl : PMF (Fin 2)) (df : PMF (Fin 2)) (xf : Fin 2) :
    stateFreeFollowerBellmanObj infectionExampleGame 1
        (stateFreeBackwardFollowerValue infectionExampleGame infectionExamplePolicy 2)
        z zNext γl df xf =
      -(1 / 5 : ℝ) * (if xf = 1 then 1 else 0) -
        ((9 / 50 : ℝ) + (8 / 25 : ℝ) * (γl 1).toReal) * (df 1).toReal := by
  have hterm : stateFreeBackwardFollowerValue infectionExampleGame infectionExamplePolicy 2 =
      fun _ _ ↦ 0 := funext fun _ ↦ funext fun _ ↦ stateFreeBackwardFollowerValue_terminal _ _ _ _
  have hγ0 : (γl 0).toReal = 1 - (γl 1).toReal := by linarith [toReal_fin2_sum' γl]
  have hdf0 : (df 0).toReal = 1 - (df 1).toReal := by linarith [toReal_fin2_sum' df]
  have hk : ∀ al af : Fin 2, ∑ xf' : Fin 2,
      (infectionExampleGame.followerKernel 1 z xf al af xf').toReal = 1 :=
    fun al af ↦ PMF.sum_toReal_eq_one _
  rw [hterm, stateFreeFollowerBellmanObj_def]
  simp only [mul_zero, add_zero]
  have hcollapse : ∀ al af : Fin 2, (∑ xf' : Fin 2, (df af).toReal * (γl al).toReal *
      (infectionExampleGame.followerKernel 1 z xf al af xf').toReal *
      infectionExampleGame.followerReward 1 z xf al af) =
      (df af).toReal * (γl al).toReal * infectionExampleGame.followerReward 1 z xf al af := by
    intro al af
    calc _ = (df af).toReal * (γl al).toReal * infectionExampleGame.followerReward 1 z xf al af *
          ∑ xf' : Fin 2, (infectionExampleGame.followerKernel 1 z xf al af xf').toReal := by
          rw [Finset.mul_sum]; congr 1; ext xf'; ring
      _ = _ := by rw [hk al af, mul_one]
  simp_rw [hcollapse, Fin.sum_univ_two]
  simp only [infectionExampleGame, StateFreeStackelbergMFG.stationary_followerReward,
    infectionFollowerReward, infectionExampleCost, hγ0, hdf0]
  fin_cases xf <;> norm_num <;> ring

private lemma infectionExamplePolicy_one (z : MeanFieldState (Fin 2)) :
    infectionExamplePolicy 1 z = (PMF.pure 1, fun _ ↦ PMF.pure 0) := by
  simp [infectionExamplePolicy]

private lemma backwardFollowerValue_infectionExample_one (z : MeanFieldState (Fin 2))
    (xf : Fin 2) :
    stateFreeBackwardFollowerValue infectionExampleGame infectionExamplePolicy 1 z xf =
      -(1 / 5 : ℝ) * (if xf = 1 then 1 else 0) := by
  change stateFreeBackwardFollowerValue infectionExampleGame infectionExamplePolicy
    (1 : Fin 2).val z xf = _
  rw [stateFreeBackwardFollowerValue_step]; dsimp only [Fin.val_one]
  rw [stage_one_follower_obj_infectionExample, infectionExamplePolicy_one]
  simp only [toReal_pure_apply]; norm_num

private lemma backwardLeaderValue_infectionExample_one (z : MeanFieldState (Fin 2)) :
    stateFreeBackwardLeaderValue infectionExampleGame infectionExamplePolicy 1 z =
      -(z 1).toReal := by
  have hVL2 : stateFreeBackwardLeaderValue infectionExampleGame infectionExamplePolicy (1 + 1) =
      fun _ ↦ 0 := funext (stateFreeBackwardLeaderValue_terminal _ _)
  change stateFreeBackwardLeaderValue infectionExampleGame infectionExamplePolicy
    (1 : Fin 2).val z = _
  rw [stateFreeBackwardLeaderValue_step]; dsimp only [Fin.val_one]
  rw [hVL2, infectionExamplePolicy_one, stateFreeLeaderBellmanObj_def, Fin.sum_univ_two]
  simp only [infectionExampleGame, StateFreeStackelbergMFG.stationary_leaderReward,
    StateFreeStackelbergMFG.stationary_discount, toReal_pure_apply]
  norm_num

private lemma stage_zero_follower_obj_infectionExample (z zNext : MeanFieldState (Fin 2))
    (γl : PMF (Fin 2)) (df : PMF (Fin 2)) (xf : Fin 2) :
    stateFreeFollowerBellmanObj infectionExampleGame 0
        (stateFreeBackwardFollowerValue infectionExampleGame infectionExamplePolicy 1)
        z zNext γl df xf =
      if xf = 0 then
        -(81 / 500 : ℝ) * (z 1).toReal -
          ((9 / 50 : ℝ) + (8 / 25 : ℝ) * (γl 1).toReal - (81 / 500 : ℝ) * (z 1).toReal) *
            (df 1).toReal
      else
        -(19 / 50 : ℝ) - (8 / 25 : ℝ) * (γl 1).toReal * (df 1).toReal := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hV1 : stateFreeBackwardFollowerValue infectionExampleGame infectionExamplePolicy 1 =
      fun _ xf' ↦ -(1 / 5 : ℝ) * (if xf' = 1 then 1 else 0) :=
    funext fun _ ↦ funext (backwardFollowerValue_infectionExample_one _)
  have hγ0 : (γl 0).toReal = 1 - (γl 1).toReal := by linarith [toReal_fin2_sum' γl]
  have hdf0 : (df 0).toReal = 1 - (df 1).toReal := by linarith [toReal_fin2_sum' df]
  rw [hV1, stateFreeFollowerBellmanObj_def]
  simp_rw [Fin.sum_univ_two]
  simp only [infectionExampleGame, StateFreeStackelbergMFG.stationary_followerKernel,
    StateFreeStackelbergMFG.stationary_followerReward,
    StateFreeStackelbergMFG.stationary_discount, infectionFollowerReward, infectionExampleCost,
    hγ0, hdf0]
  fin_cases xf <;>
    simp only [Fin.zero_eta, Fin.mk_one, toReal_infectionKernel_healthy_noop_zero,
      toReal_infectionKernel_healthy_noop_one, toReal_infectionKernel_repair,
      toReal_infectionKernel_infected_noop, h01, h10, ite_true, ite_false] <;>
    ring

private lemma stage_zero_leader_obj_infectionExample (z : MeanFieldState (Fin 2))
    (γl : PMF (Fin 2)) (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    stateFreeLeaderBellmanObj infectionExampleGame 0
        (stateFreeBackwardLeaderValue infectionExampleGame infectionExamplePolicy 1) z γl γf =
      -(z 1).toReal - (1 / 20 : ℝ) * (γl 0).toReal -
        (9 / 10 : ℝ) * ((z 0).toReal * (γf 0 0).toReal * ((9 / 10 : ℝ) * (z 1).toReal) +
          (z 1).toReal * (γf 1 0).toReal) := by
  have hVL1 : stateFreeBackwardLeaderValue infectionExampleGame infectionExamplePolicy 1 =
      fun z' ↦ -(z' 1).toReal := funext backwardLeaderValue_infectionExample_one
  have hγ1 : (γl 1).toReal = 1 - (γl 0).toReal := by linarith [toReal_fin2_sum' γl]
  rw [hVL1, stateFreeLeaderBellmanObj_def, Fin.sum_univ_two]
  simp only [infectionExampleGame, StateFreeStackelbergMFG.stationary_followerKernel,
    StateFreeStackelbergMFG.stationary_leaderReward, StateFreeStackelbergMFG.stationary_discount,
    toReal_stateFreeMeanFieldUpdate_infectionKernel_one, hγ1]
  norm_num; ring

end InfectionEquilibriumProofs

/-- `infectionExamplePolicy` solves `IsStateFreeEquilibriumGeneratingFn` on
`infectionExampleGame`. -/
theorem isStateFreeEquilibriumGeneratingFn_infectionExamplePolicy :
    IsStateFreeEquilibriumGeneratingFn infectionExampleGame infectionExamplePolicy := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  intro t z; fin_cases t
  · dsimp only [Fin.zero_eta, Fin.val_zero]
    have hz1_le : (z 1).toReal ≤ 1 := toReal_pmf_le_one z 1
    have hz1_nn : 0 ≤ (z 1).toReal := ENNReal.toReal_nonneg
    have hz0_nn : 0 ≤ (z 0).toReal := ENNReal.toReal_nonneg
    have hBR_zero : ∀ {γl' : PMF (Fin 2)} {γf' : FollowerPrescription (Fin 2) (Fin 2)},
        IsStateFreeStageFollowerBR infectionExampleGame 0
          (stateFreeBackwardFollowerValue infectionExampleGame infectionExamplePolicy 1)
          z γl' γf' → (γf' 0 0).toReal = 1 ∧ ((γl' 1).toReal > 0 → (γf' 1 0).toReal = 1) := by
      intro γl' γf' hBR
      have h0 := hBR 0 (PMF.pure 0); have h1 := hBR 1 (PMF.pure 0)
      rw [stage_zero_follower_obj_infectionExample, stage_zero_follower_obj_infectionExample,
        toReal_pure_apply] at h0 h1
      norm_num at h0 h1
      have hγ1_nn : 0 ≤ (γl' 1).toReal := ENNReal.toReal_nonneg
      have hc_pos : 0 < (9 / 50 : ℝ) + (8 / 25 : ℝ) * (γl' 1).toReal -
          (81 / 500 : ℝ) * (z 1).toReal := by linarith
      have hf01 : (γf' 0 1).toReal = 0 := le_antisymm
        (by nlinarith [ENNReal.toReal_nonneg (a := γf' 0 1)]) ENNReal.toReal_nonneg
      refine ⟨by linarith [toReal_fin2_sum' (γf' 0)], fun hpos ↦ ?_⟩
      have hf11 : (γf' 1 1).toReal = 0 := le_antisymm
        (by nlinarith [ENNReal.toReal_nonneg (a := γf' 1 1)]) ENNReal.toReal_nonneg
      linarith [toReal_fin2_sum' (γf' 1)]
    refine ⟨fun xf df ↦ ?_, fun γl' γf' hBR' ↦ ?_⟩
    · rw [stage_zero_follower_obj_infectionExample, stage_zero_follower_obj_infectionExample]
      dsimp only [infectionExamplePolicy]
      by_cases hth : (1 / 18 : ℝ) ≤ (z 1).toReal <;> simp only [hth, and_self, ite_true,
        and_false, ite_false]
      · fin_cases xf <;>
          simp only [Fin.zero_eta, Fin.mk_one, h01, h10, ite_true, ite_false,
            toReal_pure_apply] <;>
          nlinarith [ENNReal.toReal_nonneg (a := df 1)]
      · fin_cases xf <;>
          simp only [Fin.zero_eta, Fin.mk_one, h10, ite_true, ite_false,
            toReal_pure_apply] <;>
          nlinarith [ENNReal.toReal_nonneg (a := df 1)]
    · obtain ⟨hf0, hf1⟩ := hBR_zero hBR'
      rw [stage_zero_leader_obj_infectionExample, stage_zero_leader_obj_infectionExample, hf0]
      have hγ' := toReal_fin2_sum' γl'
      have hf10_nn : 0 ≤ (γf' 1 0).toReal := ENNReal.toReal_nonneg
      have hγ0_nn : 0 ≤ (γl' 0).toReal := ENNReal.toReal_nonneg
      dsimp only [infectionExamplePolicy]
      by_cases hth : (1 / 18 : ℝ) ≤ (z 1).toReal <;> simp only [hth, and_self, ite_true,
        and_false, ite_false, toReal_pure_apply] <;> norm_num
      · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := γl' 1)) with hγ1_zero | hγ1_pos
        · have hγ0_eq : (γl' 0).toReal = 1 := by linarith
          rw [hγ0_eq]; nlinarith
        · rw [hf1 hγ1_pos]; nlinarith
      · push Not at hth
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := γl' 1)) with hγ1_zero | hγ1_pos
        · have hγ0_eq : (γl' 0).toReal = 1 := by linarith
          rw [hγ0_eq]; nlinarith
        · rw [hf1 hγ1_pos]; nlinarith
  · dsimp only [Fin.mk_one, Fin.val_one]
    refine ⟨fun xf df ↦ ?_, fun γl' γf' _ ↦ ?_⟩
    · rw [stage_one_follower_obj_infectionExample, stage_one_follower_obj_infectionExample,
        infectionExamplePolicy_one]
      simp only [toReal_pure_apply]; norm_num
    · have hVL2 : stateFreeBackwardLeaderValue infectionExampleGame infectionExamplePolicy 2 =
          fun _ ↦ 0 := funext (stateFreeBackwardLeaderValue_terminal _ _)
      have hγ'1 : (γl' 1).toReal = 1 - (γl' 0).toReal := by linarith [toReal_fin2_sum' γl']
      rw [hVL2, infectionExamplePolicy_one, stateFreeLeaderBellmanObj_def,
        stateFreeLeaderBellmanObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [infectionExampleGame, StateFreeStackelbergMFG.stationary_leaderReward,
        StateFreeStackelbergMFG.stationary_discount, toReal_pure_apply, hγ'1]
      norm_num; ring_nf; linarith [ENNReal.toReal_nonneg (a := γl' 0)]

/-- Forward profile of `infectionExamplePolicy` is a stagewise feedback SMFE of
`infectionExampleGame`. -/
theorem isStateFreeFeedbackSMFE_infectionExamplePolicy :
    IsStateFreeFeedbackSMFE infectionExampleGame infectionExamplePolicy.leader
      infectionExamplePolicy.follower
      (stateFreeForwardMeanFieldTraj infectionExampleGame infectionExamplePolicy) :=
  isStateFreeFeedbackSMFE_of_backwardForwardRecursion infectionExampleGame infectionExamplePolicy
    isStateFreeEquilibriumGeneratingFn_infectionExamplePolicy

/-- Non-vacuity witness for `StateFreeStackelbergMFG`: a concrete two-stage epidemic vaccination
game with interior discount $\delta = 9/10$, uniform initial population $(1/2, 1/2)$,
mean-field-dependent infection kernel, and state-dependent threshold subsidy policy inhabiting
`IsStateFreeEquilibriumGeneratingFn` and `IsStateFreeFeedbackSMFE`. -/
theorem exists_nondegenerate_stateFree_infection_smfe :
    ∃ (G : StateFreeStackelbergMFG 2 (Fin 2) (Fin 2) (Fin 2))
      (θ : StateFreeCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2)),
      (0 < G.discount ∧ G.discount < 1) ∧
      (0 < (G.initMeanField 0).toReal ∧ (G.initMeanField 0).toReal < 1) ∧
      (θ 0 G.initMeanField).1 ≠ (θ 0 (PMF.pure 0)).1 ∧
      IsStateFreeEquilibriumGeneratingFn G θ ∧
      IsStateFreeFeedbackSMFE G θ.leader θ.follower (stateFreeForwardMeanFieldTraj G θ) := by
  refine ⟨infectionExampleGame, infectionExamplePolicy, ?_, ?_, ?_,
    isStateFreeEquilibriumGeneratingFn_infectionExamplePolicy,
    isStateFreeFeedbackSMFE_infectionExamplePolicy⟩
  · simp only [infectionExampleGame, StateFreeStackelbergMFG.stationary_discount]; norm_num
  · simp only [infectionExampleGame, StateFreeStackelbergMFG.stationary_initMeanField,
      IsProbDist.toReal_toPMF_apply, binaryPrior_zero]; norm_num
  · intro h
    have h0 := congrArg (fun p : PMF (Fin 2) ↦ (p 0).toReal) h
    simp only [infectionExamplePolicy, infectionExampleGame,
      StateFreeStackelbergMFG.stationary_initMeanField, IsProbDist.toReal_toPMF_apply,
      binaryPrior_one, toReal_pure_apply] at h0
    norm_num at h0

/-! ### 3. Technology Adoption Game with Preference Stickiness -/

/-- Maps `Fin 2` (`0` and `1`) to the signed technology preference/action space $\{-1, +1\} \subset
\mathbb{R}$ (`0 ↦ -1`, `1 ↦ 1`). -/
@[expose, nolint defsWithUnderscore]
def techSign (i : Fin 2) : ℝ := if i = 1 then 1 else -1

@[simp] theorem techSign_zero : techSign 0 = -1 := rfl
@[simp] theorem techSign_one : techSign 1 = 1 := rfl

/-- Controlled Markov preference-transition kernel for the technology adoption game with switching
probabilities $p_1, p_2 \in [0, 1]$: when action matches current preference ($a_t^f = x_t^f$),
preference switches with probability $p_1$; when $a_t^f \neq x_t^f$, preference switches with
probability $p_2$. -/
@[nolint defsWithUnderscore]
noncomputable def techAdoptionKernel {Al : Type*} (p₁ p₂ : ℝ)
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    FollowerKernel (Fin 2) Al (Fin 2) :=
  fun _ xf _ af ↦
    if xf = 1 then
      if af = 1 then
        (isProbDist_binaryPrior hp₁0 hp₁1).toPMF
      else
        (isProbDist_binaryPrior hp₂0 hp₂1).toPMF
    else
      if af = 0 then
        (isProbDist_binaryPrior (sub_nonneg.mpr hp₁1) (sub_le_self 1 hp₁0)).toPMF
      else
        (isProbDist_binaryPrior (sub_nonneg.mpr hp₂1) (sub_le_self 1 hp₂0)).toPMF

@[simp]
theorem toReal_techAdoptionKernel_zero_apply {Al : Type*} (p₁ p₂ : ℝ)
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (z : MeanFieldState (Fin 2)) (xf : Fin 2) (al : Al) (af : Fin 2) :
    ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z xf al af) 0).toReal =
      if xf = 1 then (if af = 1 then p₁ else p₂)
      else (if af = 0 then 1 - p₁ else 1 - p₂) := by
  rw [techAdoptionKernel]; split_ifs <;> simp only [IsProbDist.toReal_toPMF_apply, binaryPrior_zero]

@[simp]
theorem toReal_techAdoptionKernel_one_apply {Al : Type*} (p₁ p₂ : ℝ)
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (z : MeanFieldState (Fin 2)) (xf : Fin 2) (al : Al) (af : Fin 2) :
    ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z xf al af) 1).toReal =
      if xf = 1 then (if af = 1 then 1 - p₁ else 1 - p₂)
      else (if af = 0 then p₁ else p₂) := by
  rw [techAdoptionKernel]; split_ifs <;>
    simp only [IsProbDist.toReal_toPMF_apply, binaryPrior_one] <;> ring

/-- Preference stickiness inequality: when $p_1 < p_2$, choosing an action aligned with current
preference `xf` yields a strictly higher probability of retaining preference `xf` at the next stage
than choosing the opposite technology `1 - xf`. -/
theorem toReal_techAdoptionKernel_stickiness {Al : Type*} {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hstick : p₁ < p₂)
    (z : MeanFieldState (Fin 2)) (xf : Fin 2) (al : Al) :
    ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z xf al (1 - xf)) xf).toReal <
      ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z xf al xf) xf).toReal := by
  fin_cases xf <;> simp <;> linarith

/-- Unreduced four-term complementary expansion of $z_{t+1}(1)$ under `stateFreeMeanFieldUpdate`
for `techAdoptionKernel` (fixing an arbitrary representative action `al₀ : Al` since
`techAdoptionKernel` is independent of the leader's action). -/
theorem toReal_stateFreeMeanFieldUpdate_techAdoptionKernel_one_expanded {Al : Type*} [Fintype Al]
    (p₁ p₂ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (z : MeanFieldState (Fin 2)) (γl : PMF Al) (γf : FollowerPrescription (Fin 2) (Fin 2))
    (al₀ : Al) :
    ((stateFreeMeanFieldUpdate (techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1) z γl γf) 1).toReal =
      1 - ((z 1).toReal * (γf 1 0).toReal *
            ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z 1 al₀ 0) 0).toReal +
          (z 1).toReal * (γf 1 1).toReal *
            ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z 1 al₀ 1) 0).toReal +
          (z 0).toReal * (γf 0 0).toReal *
            ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z 0 al₀ 0) 0).toReal +
          (z 0).toReal * (γf 0 1).toReal *
            ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z 0 al₀ 1) 0).toReal) := by
  have hz0 := toReal_stateFreeMeanFieldUpdate_apply
    (techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1) z γl γf 0
  have hsum := toReal_fin2_sum'
    (stateFreeMeanFieldUpdate (techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1) z γl γf)
  have hindep : ∀ xf af : Fin 2, (∑ al : Al, (z xf).toReal *
      ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z xf al af) 0).toReal *
      (γf xf af).toReal * (γl al).toReal) =
      (z xf).toReal * (γf xf af).toReal *
        ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z xf al₀ af) 0).toReal := by
    intro xf af
    have hconst : ∀ al : Al, ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z xf al af) 0).toReal =
        ((techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1 z xf al₀ af) 0).toReal := by
      intro al; simp
    simp_rw [hconst, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]; ring
  simp_rw [hindep] at hz0
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hz0
  linarith

/-- Closed-form next-stage adoption share $z_{t+1}(1) = 1 - (z_t(1)\gamma_t(-1\mid 1)p_2 +
z_t(1)\gamma_t(1\mid 1)p_1 + z_t(-1)\gamma_t(-1\mid -1)(1 - p_1) +
z_t(-1)\gamma_t(1\mid -1)(1 - p_2))$ in terms of switching probabilities $(p_1, p_2)$. -/
theorem toReal_stateFreeMeanFieldUpdate_techAdoptionKernel_one {Al : Type*} [Fintype Al]
    (p₁ p₂ : ℝ) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1)
    (z : MeanFieldState (Fin 2)) (γl : PMF Al) (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    ((stateFreeMeanFieldUpdate (techAdoptionKernel p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1) z γl γf) 1).toReal =
      1 - ((z 1).toReal * (γf 1 0).toReal * p₂ + (z 1).toReal * (γf 1 1).toReal * p₁ +
        (z 0).toReal * (γf 0 0).toReal * (1 - p₁) + (z 0).toReal * (γf 0 1).toReal * (1 - p₂)) := by
  obtain ⟨al₀⟩ := nonempty_of_pmf γl
  rw [toReal_stateFreeMeanFieldUpdate_techAdoptionKernel_one_expanded p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1
    z γl γf al₀]
  simp

/-- Follower stage utility $r_t^{f,i}(z_t, x_t^{f,i}, a_t^{f,i}) = x_t^{f,i} a_t^{f,i} +
(2 z_t(1) - 1) a_t^{f,i} - c_{a_t^{f,i}}$ in the technology adoption game, parameterized by leader
price `price1 al` for technology `+1` and exogenous competitor price `cNeg1` for technology `-1`. -/
@[nolint defsWithUnderscore]
noncomputable def techFollowerReward {Al : Type*} (price1 : Al → ℝ) (cNeg1 : ℝ)
    (z : MeanFieldState (Fin 2)) (xf : Fin 2) (al : Al) (af : Fin 2) : ℝ :=
  techSign xf * techSign af + (2 * (z 1).toReal - 1) * techSign af -
    if af = 1 then price1 al else cNeg1

/-- Profit-maximizing leader stage utility $r_t^l(z_t, a_t^l, \gamma_t^f) =
c_1 \gamma_t^f(1 \mid 1) z_t(1) + c_1 \gamma_t^f(1 \mid -1) z_t(-1)$ proportional to total adoption
of technology `+1`. -/
@[nolint defsWithUnderscore]
noncomputable def techLeaderReward {Al : Type*} (price1 : Al → ℝ)
    (z : MeanFieldState (Fin 2)) (al : Al) (γf : FollowerPrescription (Fin 2) (Fin 2)) : ℝ :=
  price1 al * (γf 1 1).toReal * (z 1).toReal + price1 al * (γf 0 1).toReal * (z 0).toReal

/-- Marginal stage utility of choosing technology `+1` over `-1` for a follower with preference
`xf` when the exogenous competitor price is $c_{-1} = -1$. -/
theorem techFollowerReward_one_sub_zero {Al : Type*} (price1 : Al → ℝ)
    (z : MeanFieldState (Fin 2)) (xf : Fin 2) (al : Al) :
    techFollowerReward price1 (-1) z xf al 1 - techFollowerReward price1 (-1) z xf al 0 =
      2 * techSign xf + 4 * (z 1).toReal - 3 - price1 al := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [techFollowerReward, techSign_one, techSign_zero, ite_true, h01, ite_false]
  ring

/-- Positive network-externality monotonicity: increasing the adoption share $(z 1).\mathrm{toReal}$
weakly increases the follower's marginal utility gain from choosing technology `+1` over `-1`. -/
theorem techFollowerReward_externality_mono {Al : Type*} (price1 : Al → ℝ) (cNeg1 : ℝ)
    {z₁ z₂ : MeanFieldState (Fin 2)} (hz : (z₁ 1).toReal ≤ (z₂ 1).toReal)
    (xf : Fin 2) (al : Al) :
    techFollowerReward price1 cNeg1 z₁ xf al 1 - techFollowerReward price1 cNeg1 z₁ xf al 0 ≤
      techFollowerReward price1 cNeg1 z₂ xf al 1 - techFollowerReward price1 cNeg1 z₂ xf al 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [techFollowerReward, techSign_one, techSign_zero, ite_true, h01, ite_false]
  linarith

/-- Factorization of `techLeaderReward` as leader price `price1 al` times total population adoption
$z(1)\gamma^f(1 \mid 1) + z(-1)\gamma^f(1 \mid -1)$ of technology `+1`. -/
theorem techLeaderReward_eq_price_mul_adoption {Al : Type*} (price1 : Al → ℝ)
    (z : MeanFieldState (Fin 2)) (al : Al) (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    techLeaderReward price1 z al γf =
      price1 al * ((z 1).toReal * (γf 1 1).toReal + (z 0).toReal * (γf 0 1).toReal) := by
  dsimp only [techLeaderReward]; ring

/-- Nonnegativity of `techLeaderReward` whenever the leader's posted price `price1 al` is
nonnegative. -/
theorem techLeaderReward_nonneg {Al : Type*} {price1 : Al → ℝ}
    (z : MeanFieldState (Fin 2)) {al : Al} (hp : 0 ≤ price1 al)
    (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    0 ≤ techLeaderReward price1 z al γf := by
  rw [techLeaderReward_eq_price_mul_adoption]
  exact mul_nonneg hp (add_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

/-- Leader price schedule on `Fin 2` (`0` = low introductory price `1 / 2`, `1` = high regular
price `5 / 2`) for the concrete two-stage technology adoption game. -/
@[nolint defsWithUnderscore]
noncomputable def techAdoptionExamplePrice (al : Fin 2) : ℝ := if al = 0 then 1 / 2 else 5 / 2

/-- Stagewise follower best-response prescription against pure leader price `al` in the concrete
two-stage technology adoption game: low-preference agents (`xf = 0`) choose technology `-1`
(`af = 0`), while high-preference agents (`xf = 1`) adopt technology `+1` (`af = 1`) above the
stage-dependent adoption threshold. -/
@[nolint defsWithUnderscore]
noncomputable def techAdoptionExampleFollowerBR (t : Fin 2) (z : MeanFieldState (Fin 2))
    (al : Fin 2) : FollowerPrescription (Fin 2) (Fin 2) :=
  fun xf ↦ by
    classical
    exact if xf = 1 ∧
        (if t = 0 then
          (if al = 0 then (393 / 896 : ℝ) ≤ (z 1).toReal else (793 / 896 : ℝ) ≤ (z 1).toReal)
        else
          (if al = 0 then (3 / 8 : ℝ) ≤ (z 1).toReal else (7 / 8 : ℝ) ≤ (z 1).toReal)) then
      PMF.pure 1
    else
      PMF.pure 0

/-- Reduced-form profit-maximizing leader stage utility in the concrete two-stage technology
adoption game, defined as `techLeaderReward` evaluated at `techAdoptionExampleFollowerBR`. -/
@[nolint defsWithUnderscore]
noncomputable def techAdoptionExampleLeaderReward (t : Fin 2) (z : MeanFieldState (Fin 2))
    (al : Fin 2) : ℝ :=
  techLeaderReward techAdoptionExamplePrice z al (techAdoptionExampleFollowerBR t z al)

@[simp]
theorem techAdoptionExampleLeaderReward_apply (t : Fin 2) (z : MeanFieldState (Fin 2))
    (al : Fin 2) :
    techAdoptionExampleLeaderReward t z al =
      techAdoptionExamplePrice al * (z 1).toReal *
        if t = 0 then
          (if al = 0 then (if (393 / 896 : ℝ) ≤ (z 1).toReal then 1 else 0)
           else (if (793 / 896 : ℝ) ≤ (z 1).toReal then 1 else 0))
        else
          (if al = 0 then (if (3 / 8 : ℝ) ≤ (z 1).toReal then 1 else 0)
           else (if (7 / 8 : ℝ) ≤ (z 1).toReal then 1 else 0)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [techAdoptionExampleLeaderReward, techLeaderReward_eq_price_mul_adoption]
  dsimp only [techAdoptionExampleFollowerBR]
  by_cases ht : t = 0 <;> by_cases hal : al = 0 <;>
    simp only [ht, hal, ite_true, ite_false, true_and, false_and, h01, h10, toReal_pure_apply,
      mul_zero, add_zero] <;>
    split_ifs <;> simp

/-- Concrete two-stage state-free technology adoption `StateFreeStackelbergMFG` with stickiness
parameters $p_1 = 1 / 10$, $p_2 = 2 / 5$, discount $\delta = 1 / 2$, uniform initial population
$(1 / 2, 1 / 2)$, and induced adoption profit for the leader. -/
@[nolint defsWithUnderscore]
noncomputable def techAdoptionExampleGame :
    StateFreeStackelbergMFG 2 (Fin 2) (Fin 2) (Fin 2) where
  initMeanField := (isProbDist_binaryPrior (p := 1 / 2) (by norm_num) (by norm_num)).toPMF
  followerKernel _ :=
    techAdoptionKernel (1 / 10) (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  leaderReward := techAdoptionExampleLeaderReward
  followerReward _ := techFollowerReward techAdoptionExamplePrice (-1)
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_le_one := by norm_num

/-- Threshold-pricing common-agent policy for `techAdoptionExampleGame`: charges the high price
`al = 1` (`5 / 2`) when adoption share exceeds the high-price threshold and the low introductory
price `al = 0` (`1 / 2`) otherwise, paired with `techAdoptionExampleFollowerBR`. -/
@[nolint defsWithUnderscore]
noncomputable def techAdoptionExamplePolicy :
    StateFreeCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2) :=
  fun t z ↦ by
    classical
    exact if t = 0 then
      if (793 / 896 : ℝ) ≤ (z 1).toReal then
        (PMF.pure 1, techAdoptionExampleFollowerBR 0 z 1)
      else
        (PMF.pure 0, techAdoptionExampleFollowerBR 0 z 0)
    else
      if (7 / 8 : ℝ) ≤ (z 1).toReal then
        (PMF.pure 1, techAdoptionExampleFollowerBR 1 z 1)
      else
        (PMF.pure 0, techAdoptionExampleFollowerBR 1 z 0)

section TechAdoptionEquilibriumProofs

private noncomputable def techV1F : MeanFieldState (Fin 2) → Fin 2 → ℝ :=
  stateFreeBackwardFollowerValue techAdoptionExampleGame techAdoptionExamplePolicy 1

private noncomputable def techV1L : MeanFieldState (Fin 2) → ℝ :=
  stateFreeBackwardLeaderValue techAdoptionExampleGame techAdoptionExamplePolicy 1

private lemma convex_fin2_le_left {r0 r1 : ℝ} (h : r1 ≤ r0) (γl : PMF (Fin 2)) :
    (γl 0).toReal * r0 + (γl 1).toReal * r1 ≤ r0 := by
  have h01 : (γl 0).toReal = 1 - (γl 1).toReal := by linarith [toReal_fin2_sum' γl]
  rw [h01]; nlinarith [ENNReal.toReal_nonneg (a := γl 1)]

private lemma convex_fin2_le_right {r0 r1 : ℝ} (h : r0 ≤ r1) (γl : PMF (Fin 2)) :
    (γl 0).toReal * r0 + (γl 1).toReal * r1 ≤ r1 := by
  have h10 : (γl 1).toReal = 1 - (γl 0).toReal := by linarith [toReal_fin2_sum' γl]
  rw [h10]; nlinarith [ENNReal.toReal_nonneg (a := γl 0)]

private lemma stage_follower_obj_techAdoption (t : Fin 2)
    (Vnext : MeanFieldState (Fin 2) → Fin 2 → ℝ)
    (z zNext : MeanFieldState (Fin 2)) (γl : PMF (Fin 2)) (df : PMF (Fin 2)) (xf : Fin 2) :
    stateFreeFollowerBellmanObj techAdoptionExampleGame t Vnext z zNext γl df xf =
      stateFreeFollowerBellmanObj techAdoptionExampleGame t Vnext z zNext γl (PMF.pure 0) xf +
        (2 * techSign xf + 4 * (z 1).toReal - 7 / 2 - 2 * (γl 1).toReal +
          (3 / 20 : ℝ) * (Vnext zNext 1 - Vnext zNext 0)) * (df 1).toReal := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hγ0 : (γl 0).toReal = 1 - (γl 1).toReal := by linarith [toReal_fin2_sum' γl]
  have hdf0 : (df 0).toReal = 1 - (df 1).toReal := by linarith [toReal_fin2_sum' df]
  rw [stateFreeFollowerBellmanObj_def, stateFreeFollowerBellmanObj_def]
  simp_rw [Fin.sum_univ_two]
  fin_cases xf <;>
    simp only [techAdoptionExampleGame, techAdoptionExamplePrice, techFollowerReward,
      techSign_zero, techSign_one, toReal_techAdoptionKernel_zero_apply,
      toReal_techAdoptionKernel_one_apply, toReal_pure_apply,
      Fin.zero_eta, Fin.mk_one, h01, h10, ite_true, ite_false, hγ0, hdf0] <;>
    ring

private lemma stage_follower_obj_le_pure_zero {t : Fin 2}
    {Vnext : MeanFieldState (Fin 2) → Fin 2 → ℝ} {z zNext : MeanFieldState (Fin 2)}
    {γl : PMF (Fin 2)} {xf : Fin 2}
    (h : 2 * techSign xf + 4 * (z 1).toReal - 7 / 2 - 2 * (γl 1).toReal +
      (3 / 20 : ℝ) * (Vnext zNext 1 - Vnext zNext 0) ≤ 0) (df : PMF (Fin 2)) :
    stateFreeFollowerBellmanObj techAdoptionExampleGame t Vnext z zNext γl df xf ≤
      stateFreeFollowerBellmanObj techAdoptionExampleGame t Vnext z zNext γl (PMF.pure 0) xf := by
  rw [stage_follower_obj_techAdoption]; nlinarith [ENNReal.toReal_nonneg (a := df 1)]

private lemma stage_follower_obj_le_pure_one {t : Fin 2}
    {Vnext : MeanFieldState (Fin 2) → Fin 2 → ℝ} {z zNext : MeanFieldState (Fin 2)}
    {γl : PMF (Fin 2)} {xf : Fin 2}
    (h : 0 ≤ 2 * techSign xf + 4 * (z 1).toReal - 7 / 2 - 2 * (γl 1).toReal +
      (3 / 20 : ℝ) * (Vnext zNext 1 - Vnext zNext 0)) (df : PMF (Fin 2)) :
    stateFreeFollowerBellmanObj techAdoptionExampleGame t Vnext z zNext γl df xf ≤
      stateFreeFollowerBellmanObj techAdoptionExampleGame t Vnext z zNext γl (PMF.pure 1) xf := by
  rw [stage_follower_obj_techAdoption, stage_follower_obj_techAdoption (df := PMF.pure 1)]
  simp only [toReal_pure_apply, ite_true]; nlinarith [toReal_pmf_le_one df 1]

private lemma stage_one_follower_obj_pure_zero (z zNext : MeanFieldState (Fin 2))
    (γl : PMF (Fin 2)) (xf : Fin 2) :
    stateFreeFollowerBellmanObj techAdoptionExampleGame 1 (fun _ _ ↦ 0) z zNext γl
        (PMF.pure 0) xf =
      -techSign xf - 2 * (z 1).toReal + 2 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hγ0 : (γl 0).toReal = 1 - (γl 1).toReal := by linarith [toReal_fin2_sum' γl]
  rw [stateFreeFollowerBellmanObj_def]; simp_rw [Fin.sum_univ_two]
  fin_cases xf <;>
    simp only [techAdoptionExampleGame, techAdoptionExamplePrice, techFollowerReward,
      techSign_zero, techSign_one, toReal_techAdoptionKernel_zero_apply,
      toReal_techAdoptionKernel_one_apply, toReal_pure_apply,
      Fin.zero_eta, Fin.mk_one, h01, h10, ite_true, ite_false, hγ0] <;>
    ring

private lemma techV1F_eq (z : MeanFieldState (Fin 2)) (xf : Fin 2) :
    techV1F z xf =
      if xf = 0 then 3 - 2 * (z 1).toReal
      else if (7 / 8 : ℝ) ≤ (z 1).toReal then 2 * (z 1).toReal - 5 / 2
      else if (3 / 8 : ℝ) ≤ (z 1).toReal then 2 * (z 1).toReal - 1 / 2
      else 1 - 2 * (z 1).toReal := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hVF2 : stateFreeBackwardFollowerValue techAdoptionExampleGame techAdoptionExamplePolicy
      (1 + 1) = fun _ _ ↦ 0 :=
    funext fun z' ↦ funext fun xf' ↦ stateFreeBackwardFollowerValue_terminal _ _ z' xf'
  change stateFreeBackwardFollowerValue techAdoptionExampleGame techAdoptionExamplePolicy
    (1 : Fin 2).val z xf = _
  rw [stateFreeBackwardFollowerValue_step]; dsimp only [Fin.val_one]
  rw [hVF2, stage_follower_obj_techAdoption, stage_one_follower_obj_pure_zero]
  dsimp only [techAdoptionExamplePolicy]
  by_cases h78 : (7 / 8 : ℝ) ≤ (z 1).toReal
  · simp only [h78, h10, ite_true, ite_false]
    fin_cases xf <;> simp [techAdoptionExampleFollowerBR, h78, h01, h10] <;> ring
  · simp only [h78, h10, ite_false]
    by_cases h38 : (3 / 8 : ℝ) ≤ (z 1).toReal
    · fin_cases xf <;> simp [techAdoptionExampleFollowerBR, h38, h01, h10] <;> ring
    · fin_cases xf <;> simp [techAdoptionExampleFollowerBR, h38, h01, h10] <;> ring

private lemma techV1F_diff (z : MeanFieldState (Fin 2)) :
    techV1F z 1 - techV1F z 0 =
      if (7 / 8 : ℝ) ≤ (z 1).toReal then 4 * (z 1).toReal - 11 / 2
      else if (3 / 8 : ℝ) ≤ (z 1).toReal then 4 * (z 1).toReal - 7 / 2
      else -2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [techV1F_eq, techV1F_eq]; simp only [h10, ite_true, ite_false]; split_ifs <;> ring

private lemma techV1F_diff_bounds (z : MeanFieldState (Fin 2)) :
    -2 ≤ techV1F z 1 - techV1F z 0 ∧ techV1F z 1 - techV1F z 0 ≤ 0 := by
  rw [techV1F_diff]; split_ifs <;> constructor <;> linarith [toReal_pmf_le_one z 1]

private lemma techV1L_eq (z : MeanFieldState (Fin 2)) :
    techV1L z =
      if (7 / 8 : ℝ) ≤ (z 1).toReal then (5 / 2 : ℝ) * (z 1).toReal
      else if (3 / 8 : ℝ) ≤ (z 1).toReal then (1 / 2 : ℝ) * (z 1).toReal
      else 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hVL2 : stateFreeBackwardLeaderValue techAdoptionExampleGame techAdoptionExamplePolicy
      (1 + 1) = fun _ ↦ 0 := funext (stateFreeBackwardLeaderValue_terminal _ _)
  change stateFreeBackwardLeaderValue techAdoptionExampleGame techAdoptionExamplePolicy
    (1 : Fin 2).val z = _
  rw [stateFreeBackwardLeaderValue_step]; dsimp only [Fin.val_one]
  rw [hVL2, stateFreeLeaderBellmanObj_def, Fin.sum_univ_two]
  dsimp only [techAdoptionExamplePolicy, techAdoptionExampleGame]
  simp only [h10, ite_false, mul_zero, add_zero, techAdoptionExampleLeaderReward_apply,
    techAdoptionExamplePrice]
  split_ifs <;>
    simp only [h01, h10, ite_true, ite_false, toReal_pure_apply] <;>
    ring

private lemma techV1L_mono {z₁ z₂ : MeanFieldState (Fin 2)}
    (hz : (z₁ 1).toReal ≤ (z₂ 1).toReal) : techV1L z₁ ≤ techV1L z₂ := by
  rw [techV1L_eq, techV1L_eq]; split_ifs <;> linarith [ENNReal.toReal_nonneg (a := z₁ 1)]

private lemma techAdoptionExample_update_one (z : MeanFieldState (Fin 2))
    (γl : PMF (Fin 2)) (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    ((stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z γl γf) 1).toReal =
      1 / 10 + (1 / 2 : ℝ) * (z 1).toReal +
        (3 / 10 : ℝ) * ((z 1).toReal * (γf 1 1).toReal +
          (1 - (z 1).toReal) * (γf 0 1).toReal) := by
  have hz0 : (z 0).toReal = 1 - (z 1).toReal := by linarith [toReal_fin2_sum' z]
  have hf10 : (γf 1 0).toReal = 1 - (γf 1 1).toReal := by linarith [toReal_fin2_sum' (γf 1)]
  have hf00 : (γf 0 0).toReal = 1 - (γf 0 1).toReal := by linarith [toReal_fin2_sum' (γf 0)]
  dsimp only [techAdoptionExampleGame]
  rw [toReal_stateFreeMeanFieldUpdate_techAdoptionKernel_one, hz0, hf10, hf00]; ring

private lemma techAdoptionExample_update_one_of_zero (z : MeanFieldState (Fin 2))
    (γl : PMF (Fin 2)) {γf : FollowerPrescription (Fin 2) (Fin 2)}
    (hf0 : (γf 0 1).toReal = 0) :
    ((stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z γl γf) 1).toReal =
      1 / 10 + (1 / 2 : ℝ) * (z 1).toReal + (3 / 10 : ℝ) * (z 1).toReal * (γf 1 1).toReal := by
  rw [techAdoptionExample_update_one, hf0]; ring

private lemma leader_obj_zero_eq (z : MeanFieldState (Fin 2)) (γl : PMF (Fin 2))
    (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    stateFreeLeaderBellmanObj techAdoptionExampleGame 0 techV1L z γl γf =
      ((γl 0).toReal * techAdoptionExampleLeaderReward 0 z 0 +
        (γl 1).toReal * techAdoptionExampleLeaderReward 0 z 1) +
        (1 / 2 : ℝ) * techV1L
          (stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z γl γf) := by
  have hsum := toReal_fin2_sum' γl
  rw [stateFreeLeaderBellmanObj_def, Fin.sum_univ_two]
  change (γl 0).toReal * (techAdoptionExampleLeaderReward 0 z 0 + (1 / 2 : ℝ) * techV1L
      (stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z γl γf)) +
    (γl 1).toReal * (techAdoptionExampleLeaderReward 0 z 1 + (1 / 2 : ℝ) * techV1L
      (stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z γl γf)) = _
  calc
    _ = (γl 0).toReal * techAdoptionExampleLeaderReward 0 z 0 +
          (γl 1).toReal * techAdoptionExampleLeaderReward 0 z 1 +
          ((γl 0).toReal + (γl 1).toReal) * ((1 / 2 : ℝ) * techV1L
            (stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z γl γf)) := by
              ring
    _ = _ := by rw [hsum, one_mul]

private lemma leader_obj_one_eq (z : MeanFieldState (Fin 2)) (γl : PMF (Fin 2))
    (γf : FollowerPrescription (Fin 2) (Fin 2)) :
    stateFreeLeaderBellmanObj techAdoptionExampleGame 1
        (stateFreeBackwardLeaderValue techAdoptionExampleGame techAdoptionExamplePolicy 2)
        z γl γf =
      (γl 0).toReal * techAdoptionExampleLeaderReward 1 z 0 +
        (γl 1).toReal * techAdoptionExampleLeaderReward 1 z 1 := by
  have hVL2 : stateFreeBackwardLeaderValue techAdoptionExampleGame
      techAdoptionExamplePolicy 2 = fun _ ↦ 0 :=
    funext (stateFreeBackwardLeaderValue_terminal _ _)
  rw [hVL2, stateFreeLeaderBellmanObj_def, Fin.sum_univ_two]
  dsimp only [techAdoptionExampleGame]; ring

end TechAdoptionEquilibriumProofs

/-- `techAdoptionExampleFollowerBR t z al` is a stagewise follower best response to `PMF.pure al`
under the backward follower value function of `techAdoptionExamplePolicy`. -/
theorem isStateFreeStageFollowerBR_techAdoptionExampleBR (t : Fin 2)
    (z : MeanFieldState (Fin 2)) (al : Fin 2) :
    IsStateFreeStageFollowerBR techAdoptionExampleGame t
      (stateFreeBackwardFollowerValue techAdoptionExampleGame techAdoptionExamplePolicy
        (t.val + 1)) z (PMF.pure al) (techAdoptionExampleFollowerBR t z al) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hz1_nn : 0 ≤ (z 1).toReal := ENNReal.toReal_nonneg
  have hz1_le : (z 1).toReal ≤ 1 := toReal_pmf_le_one z 1
  fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one]
  · change IsStateFreeStageFollowerBR techAdoptionExampleGame 0 techV1F z (PMF.pure al)
      (techAdoptionExampleFollowerBR 0 z al)
    intro xf df
    fin_cases xf <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · set zNext := stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z
        (PMF.pure al) (techAdoptionExampleFollowerBR 0 z al)
      have hbr0 : techAdoptionExampleFollowerBR 0 z al 0 = PMF.pure 0 := by
        simp [techAdoptionExampleFollowerBR, h01]
      rw [hbr0]
      exact stage_follower_obj_le_pure_zero (by
        simp only [techSign_zero]
        linarith [ENNReal.toReal_nonneg (a := (PMF.pure al) 1), (techV1F_diff_bounds zNext).2]) df
    · fin_cases al <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · set zNext := stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z
          (PMF.pure 0) (techAdoptionExampleFollowerBR 0 z 0)
        have hf0 : (techAdoptionExampleFollowerBR 0 z 0 0 1).toReal = 0 := by
          simp [techAdoptionExampleFollowerBR, h01]
        have hupd := techAdoptionExample_update_one_of_zero z (PMF.pure 0) hf0
        by_cases hth : (393 / 896 : ℝ) ≤ (z 1).toReal
        · have hbr1 : techAdoptionExampleFollowerBR 0 z 0 1 = PMF.pure 1 := by
            simp [techAdoptionExampleFollowerBR, hth]
          rw [hbr1] at hupd ⊢; simp only [toReal_pure_apply, ite_true] at hupd
          exact stage_follower_obj_le_pure_one (by
            rw [techV1F_diff]; simp only [techSign_one, toReal_pure_apply, h10, ite_false]
            split_ifs <;> linarith) df
        · have hbr1 : techAdoptionExampleFollowerBR 0 z 0 1 = PMF.pure 0 := by
            simp [techAdoptionExampleFollowerBR, hth]
          rw [hbr1] at hupd ⊢; simp only [toReal_pure_apply, h10, ite_false] at hupd
          exact stage_follower_obj_le_pure_zero (by
            rw [techV1F_diff]; simp only [techSign_one, toReal_pure_apply, h10, ite_false]
            split_ifs <;> linarith) df
      · set zNext := stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z
          (PMF.pure 1) (techAdoptionExampleFollowerBR 0 z 1)
        have hf0 : (techAdoptionExampleFollowerBR 0 z 1 0 1).toReal = 0 := by
          simp [techAdoptionExampleFollowerBR, h01]
        have hupd := techAdoptionExample_update_one_of_zero z (PMF.pure 1) hf0
        by_cases hth : (793 / 896 : ℝ) ≤ (z 1).toReal
        · have hbr1 : techAdoptionExampleFollowerBR 0 z 1 1 = PMF.pure 1 := by
            simp [techAdoptionExampleFollowerBR, hth]
          rw [hbr1] at hupd ⊢; simp only [toReal_pure_apply, ite_true] at hupd
          exact stage_follower_obj_le_pure_one (by
            rw [techV1F_diff]; simp only [techSign_one, toReal_pure_apply, ite_true]
            split_ifs <;> linarith) df
        · have hbr1 : techAdoptionExampleFollowerBR 0 z 1 1 = PMF.pure 0 := by
            simp [techAdoptionExampleFollowerBR, hth]
          rw [hbr1] at hupd ⊢; simp only [toReal_pure_apply, h10, ite_false] at hupd
          exact stage_follower_obj_le_pure_zero (by
            rw [techV1F_diff]; simp only [techSign_one, toReal_pure_apply, ite_true]
            split_ifs <;> linarith) df
  · have hVF2 : stateFreeBackwardFollowerValue techAdoptionExampleGame techAdoptionExamplePolicy
        2 = fun _ _ ↦ 0 :=
      funext fun z' ↦ funext fun xf' ↦ stateFreeBackwardFollowerValue_terminal _ _ z' xf'
    rw [hVF2]
    intro xf df
    fin_cases xf <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · have hbr0 : techAdoptionExampleFollowerBR 1 z al 0 = PMF.pure 0 := by
        simp [techAdoptionExampleFollowerBR, h01]
      rw [hbr0]
      exact stage_follower_obj_le_pure_zero (by
        simp only [techSign_zero, sub_self, mul_zero, add_zero]
        linarith [ENNReal.toReal_nonneg (a := (PMF.pure al) 1)]) df
    · fin_cases al <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · by_cases hth : (3 / 8 : ℝ) ≤ (z 1).toReal
        · have hbr1 : techAdoptionExampleFollowerBR 1 z 0 1 = PMF.pure 1 := by
            simp [techAdoptionExampleFollowerBR, hth]
          rw [hbr1]; exact stage_follower_obj_le_pure_one (by
            simp only [techSign_one, toReal_pure_apply, h10, ite_false]; linarith) df
        · have hbr1 : techAdoptionExampleFollowerBR 1 z 0 1 = PMF.pure 0 := by
            simp [techAdoptionExampleFollowerBR, hth]
          rw [hbr1]; exact stage_follower_obj_le_pure_zero (by
            simp only [techSign_one, toReal_pure_apply, h10, ite_false]; linarith) df
      · by_cases hth : (7 / 8 : ℝ) ≤ (z 1).toReal
        · have hbr1 : techAdoptionExampleFollowerBR 1 z 1 1 = PMF.pure 1 := by
            simp [techAdoptionExampleFollowerBR, hth]
          rw [hbr1]; exact stage_follower_obj_le_pure_one (by
            simp only [techSign_one, toReal_pure_apply, ite_true]; linarith) df
        · have hbr1 : techAdoptionExampleFollowerBR 1 z 1 1 = PMF.pure 0 := by
            simp [techAdoptionExampleFollowerBR, hth]
          rw [hbr1]; exact stage_follower_obj_le_pure_zero (by
            simp only [techSign_one, toReal_pure_apply, ite_true]; linarith) df

/-- `techAdoptionExamplePolicy` solves `IsStateFreeEquilibriumGeneratingFn` on
`techAdoptionExampleGame`. -/
theorem isStateFreeEquilibriumGeneratingFn_techAdoptionExamplePolicy :
    IsStateFreeEquilibriumGeneratingFn techAdoptionExampleGame techAdoptionExamplePolicy := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  intro t z
  have hz1_nn : 0 ≤ (z 1).toReal := ENNReal.toReal_nonneg
  have hz1_le : (z 1).toReal ≤ 1 := toReal_pmf_le_one z 1
  fin_cases t <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one]
  · refine ⟨?_, fun γl' γf' hBR' ↦ ?_⟩
    · dsimp only [techAdoptionExamplePolicy]
      by_cases h793 : (793 / 896 : ℝ) ≤ (z 1).toReal
      · simp only [h793, ite_true]; exact isStateFreeStageFollowerBR_techAdoptionExampleBR 0 z 1
      · simp only [h793, ite_false]; exact isStateFreeStageFollowerBR_techAdoptionExampleBR 0 z 0
    · change stateFreeLeaderBellmanObj techAdoptionExampleGame 0 techV1L z γl' γf' ≤
        stateFreeLeaderBellmanObj techAdoptionExampleGame 0 techV1L z
          (techAdoptionExamplePolicy 0 z).1 (techAdoptionExamplePolicy 0 z).2
      set zNext' := stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z γl' γf'
      have h0_dev : stateFreeFollowerBellmanObj techAdoptionExampleGame 0 techV1F z zNext' γl'
          (PMF.pure 0) 0 ≤ stateFreeFollowerBellmanObj techAdoptionExampleGame 0 techV1F z zNext'
          γl' (γf' 0) 0 := hBR' 0 (PMF.pure 0)
      rw [stage_follower_obj_techAdoption (df := γf' 0)] at h0_dev
      have hslope0 : 2 * techSign 0 + 4 * (z 1).toReal - 7 / 2 - 2 * (γl' 1).toReal +
          (3 / 20 : ℝ) * (techV1F zNext' 1 - techV1F zNext' 0) < 0 := by
        simp only [techSign_zero]
        linarith [ENNReal.toReal_nonneg (a := γl' 1), (techV1F_diff_bounds zNext').2]
      have hf'0 : (γf' 0 1).toReal = 0 := le_antisymm
        (by nlinarith [ENNReal.toReal_nonneg (a := γf' 0 1)]) ENNReal.toReal_nonneg
      have hupd' := techAdoptionExample_update_one_of_zero z γl' hf'0
      have hf'11_nn : 0 ≤ (γf' 1 1).toReal := ENNReal.toReal_nonneg
      have hf'11_le : (γf' 1 1).toReal ≤ 1 := toReal_pmf_le_one (γf' 1) 1
      rw [leader_obj_zero_eq, leader_obj_zero_eq]
      dsimp only [techAdoptionExamplePolicy]
      by_cases h793 : (793 / 896 : ℝ) ≤ (z 1).toReal
      · have h393 : (393 / 896 : ℝ) ≤ (z 1).toReal := by linarith
        simp only [h793, ite_true, toReal_pure_apply, h01, ite_false, zero_mul, one_mul, zero_add]
        set zNext := stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z
          (PMF.pure 1) (techAdoptionExampleFollowerBR 0 z 1)
        have hf0 : (techAdoptionExampleFollowerBR 0 z 1 0 1).toReal = 0 := by
          simp [techAdoptionExampleFollowerBR, h01]
        have hupd : (zNext 1).toReal = 1 / 10 + (4 / 5 : ℝ) * (z 1).toReal := by
          rw [techAdoptionExample_update_one_of_zero z (PMF.pure 1) hf0]
          simp [techAdoptionExampleFollowerBR, h793]; ring
        have hVL : techV1L zNext' ≤ techV1L zNext :=
          techV1L_mono (by rw [hupd', hupd]; nlinarith)
        have hR : techAdoptionExampleLeaderReward 0 z 0 ≤
            techAdoptionExampleLeaderReward 0 z 1 := by
          simp only [techAdoptionExampleLeaderReward_apply, techAdoptionExamplePrice,
            h10, ite_true, ite_false, h393, h793]; nlinarith
        linarith [convex_fin2_le_right hR γl']
      · simp only [h793, ite_false, toReal_pure_apply, h10, ite_true, zero_mul, one_mul, add_zero]
        set zNext := stateFreeMeanFieldUpdate (techAdoptionExampleGame.followerKernel 0) z
          (PMF.pure 0) (techAdoptionExampleFollowerBR 0 z 0)
        have hf0 : (techAdoptionExampleFollowerBR 0 z 0 0 1).toReal = 0 := by
          simp [techAdoptionExampleFollowerBR, h01]
        by_cases h393 : (393 / 896 : ℝ) ≤ (z 1).toReal
        · have hupd : (zNext 1).toReal = 1 / 10 + (4 / 5 : ℝ) * (z 1).toReal := by
            rw [techAdoptionExample_update_one_of_zero z (PMF.pure 0) hf0]
            simp [techAdoptionExampleFollowerBR, h393]; ring
          have hVL : techV1L zNext' ≤ techV1L zNext :=
            techV1L_mono (by rw [hupd', hupd]; nlinarith)
          have hR : techAdoptionExampleLeaderReward 0 z 1 ≤
              techAdoptionExampleLeaderReward 0 z 0 := by
            simp only [techAdoptionExampleLeaderReward_apply, techAdoptionExamplePrice,
              h10, ite_true, ite_false, h393, h793]; nlinarith
          linarith [convex_fin2_le_left hR γl']
        · have h1_dev : stateFreeFollowerBellmanObj techAdoptionExampleGame 0 techV1F z zNext' γl'
              (PMF.pure 0) 1 ≤ stateFreeFollowerBellmanObj techAdoptionExampleGame 0 techV1F z
              zNext' γl' (γf' 1) 1 := hBR' 1 (PMF.pure 0)
          rw [stage_follower_obj_techAdoption (df := γf' 1)] at h1_dev
          have hslope1 : 2 * techSign 1 + 4 * (z 1).toReal - 7 / 2 - 2 * (γl' 1).toReal +
              (3 / 20 : ℝ) * (techV1F zNext' 1 - techV1F zNext' 0) < 0 := by
            have hbound : (zNext' 1).toReal ≤ 1 / 10 + (4 / 5 : ℝ) * (z 1).toReal := by
              rw [hupd']; nlinarith
            rw [techV1F_diff]; simp only [techSign_one]
            split_ifs <;> linarith [ENNReal.toReal_nonneg (a := γl' 1)]
          have hf'1 : (γf' 1 1).toReal = 0 := le_antisymm
            (by nlinarith [ENNReal.toReal_nonneg (a := γf' 1 1)]) ENNReal.toReal_nonneg
          have hVL : techV1L zNext' = techV1L zNext := by
            rw [techV1L_eq, techV1L_eq, hupd', hf'1,
              techAdoptionExample_update_one_of_zero z (PMF.pure 0) hf0]
            simp [techAdoptionExampleFollowerBR, h393]
          have hR : techAdoptionExampleLeaderReward 0 z 1 ≤
              techAdoptionExampleLeaderReward 0 z 0 := by
            simp only [techAdoptionExampleLeaderReward_apply, h10, ite_true, ite_false,
              h393, h793, mul_zero, le_rfl]
          linarith [convex_fin2_le_left hR γl']
  · refine ⟨?_, fun γl' _ _ ↦ ?_⟩
    · dsimp only [techAdoptionExamplePolicy]
      by_cases h78 : (7 / 8 : ℝ) ≤ (z 1).toReal
      · simp only [h78, ite_true]; exact isStateFreeStageFollowerBR_techAdoptionExampleBR 1 z 1
      · simp only [h78, ite_false]; exact isStateFreeStageFollowerBR_techAdoptionExampleBR 1 z 0
    · rw [leader_obj_one_eq, leader_obj_one_eq]
      dsimp only [techAdoptionExamplePolicy]
      by_cases h78 : (7 / 8 : ℝ) ≤ (z 1).toReal
      · have h38 : (3 / 8 : ℝ) ≤ (z 1).toReal := by linarith
        simp only [h78, h10, ite_true, ite_false, toReal_pure_apply, h01, zero_mul, one_mul,
          zero_add]
        exact convex_fin2_le_right (by
          simp only [techAdoptionExampleLeaderReward_apply, techAdoptionExamplePrice,
            h10, ite_true, ite_false, h38, h78]; nlinarith) γl'
      · simp only [h78, h10, ite_false, toReal_pure_apply, ite_true, zero_mul, one_mul, add_zero]
        by_cases h38 : (3 / 8 : ℝ) ≤ (z 1).toReal
        · exact convex_fin2_le_left (by
            simp only [techAdoptionExampleLeaderReward_apply, techAdoptionExamplePrice,
              h10, ite_true, ite_false, h38, h78]; nlinarith) γl'
        · exact convex_fin2_le_left (by
            simp only [techAdoptionExampleLeaderReward_apply, h10, ite_true, ite_false,
              h38, h78, mul_zero, le_rfl]) γl'

/-- Forward profile of `techAdoptionExamplePolicy` is a stagewise feedback SMFE of
`techAdoptionExampleGame`. -/
theorem isStateFreeFeedbackSMFE_techAdoptionExamplePolicy :
    IsStateFreeFeedbackSMFE techAdoptionExampleGame techAdoptionExamplePolicy.leader
      techAdoptionExamplePolicy.follower
      (stateFreeForwardMeanFieldTraj techAdoptionExampleGame techAdoptionExamplePolicy) :=
  isStateFreeFeedbackSMFE_of_backwardForwardRecursion techAdoptionExampleGame
    techAdoptionExamplePolicy isStateFreeEquilibriumGeneratingFn_techAdoptionExamplePolicy

/-- Non-vacuity witness for the technology adoption Stackelberg mean-field game: a concrete
two-stage game with interior discount $\delta = 1 / 2$, uniform initial population $(1 / 2, 1 / 2)$,
preference-stickiness switching probabilities $p_1 = 1 / 10 < p_2 = 2 / 5 < 1 / 2$, and
state-dependent threshold pricing policy inhabiting `IsStateFreeEquilibriumGeneratingFn` and
`IsStateFreeFeedbackSMFE`. -/
theorem exists_nondegenerate_stateFree_techAdoption_smfe :
    ∃ (G : StateFreeStackelbergMFG 2 (Fin 2) (Fin 2) (Fin 2))
      (θ : StateFreeCommonAgentPolicy 2 (Fin 2) (Fin 2) (Fin 2)),
      (0 < G.discount ∧ G.discount < 1) ∧
      (0 < (G.initMeanField 0).toReal ∧ (G.initMeanField 0).toReal < 1) ∧
      (θ 0 (PMF.pure 1)).1 ≠ (θ 0 (PMF.pure 0)).1 ∧
      IsStateFreeEquilibriumGeneratingFn G θ ∧
      IsStateFreeFeedbackSMFE G θ.leader θ.follower (stateFreeForwardMeanFieldTraj G θ) := by
  refine ⟨techAdoptionExampleGame, techAdoptionExamplePolicy, ?_, ?_, ?_,
    isStateFreeEquilibriumGeneratingFn_techAdoptionExamplePolicy,
    isStateFreeFeedbackSMFE_techAdoptionExamplePolicy⟩
  · simp only [techAdoptionExampleGame]; norm_num
  · simp only [techAdoptionExampleGame]; norm_num
  · intro h
    have h0 := congrArg (fun p : PMF (Fin 2) ↦ (p 0).toReal) h
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [techAdoptionExamplePolicy, toReal_pure_apply, h10, ite_true, ite_false] at h0
    norm_num at h0

end Papers.arxiv_2201_05959

end
