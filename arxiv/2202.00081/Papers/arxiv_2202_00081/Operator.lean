module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v3),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Cdf

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.ConditionalProbability

/-!
# Markov Decision Processes and Distributional Bellman Operators

This module formalizes the foundational definitions and operator equivalences for Markov
decision processes (MDPs) and distributional Bellman operators from Sections 1 and 1.2 of
Julian Gerstenberg, Ralph Neininger, and Denis Spiegel,
*On solutions of the distributional Bellman equation* (`arXiv:2202.00081v3`).

## Main declarations

- Positive logarithm helper: `logPlus` with `logPlus_def`, `logPlus_zero`, `logPlus_nonneg`,
  `logPlus_eq_zero_of_le_one`, `logPlus_eq_of_one_le`, `logPlus_add_le`, `measurable_logPlus`.
- MDPs, policies, and affine pushforwards: `MDP`, `Policy`, `affinePushforward`,
  `continuous_affinePushforward`, `cdf_affinePushforward`.
- State and state-action distributional Bellman operators: `stateBellmanOp`,
  `stateActionBellmanOp`, `stateMixture`, `stateActionBackup`,
  `coupled_state_stateAction_fixedPoint_iff`.
- Simplified $d$-dimensional distributional Bellman operator: `transProb`, `condRewardLaw`,
  `pairLaw_eq_sum_transProb_smul_condRewardLaw_prod_dirac`, `bellmanOp`,
  `bellmanOp_apply_eq_sum_bind`, `bellmanOp_apply_eq_law_of_indep`, `continuous_bellmanOp`,
  `continuous_bellmanOp_apply`, `fixedPoint_iff_distributional_system`,
  `fixedPoint_iff_cdf_system`.

## Source correspondence

- Section 1 (`arXiv:2202.00081v3`): `MDP` (`eq:mdp`), `Policy` (`eq:policy`),
  `affinePushforward`, `stateMixture` and `stateActionBackup` (`eq:state_vs_stateaction`),
  `stateBellmanOp` and `stateActionBellmanOp` (`eq:dbe`, `eq:dbop`), and `logPlus`.
- Section 1.2 (`arXiv:2202.00081v3`): `bellmanOp` (`eq:operator`),
  `fixedPoint_iff_distributional_system` (`eq:fixed_point_operator`,
  `eq:fixed_point_system`), `transProb`, `condRewardLaw`, and `fixedPoint_iff_cdf_system`
  (`eq:fixed_point_system_cdfs`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2202_00081

/-! ### 1. Positive Logarithm Helper -/

section LogPlus

/-- The positive part of the natural logarithm on `ℝ`, equal to `Real.log x` for `1 ≤ x` and
`0` for `x ≤ 1`. Guarding `x ≤ 1` ensures `logPlus x = 0` for all `x ≤ 0` despite Mathlib's
conventions `Real.log 0 = 0` and `Real.log (-x) = Real.log x`. -/
noncomputable def logPlus (x : ℝ) : ℝ := if x ≤ 1 then 0 else Real.log x

/-- Definitional unfolding of `logPlus`. -/
lemma logPlus_def (x : ℝ) : logPlus x = if x ≤ 1 then 0 else Real.log x := rfl

/-- On `[1, ∞)`, `logPlus` agrees with `Real.log`. -/
lemma logPlus_eq_of_one_le {x : ℝ} (hx : 1 ≤ x) : logPlus x = Real.log x := by
  rcases eq_or_lt_of_le hx with rfl | hlt <;> simp [logPlus_def, not_le.mpr, *]

/-- For `x ≤ 1`, `logPlus x` vanishes. -/
lemma logPlus_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : logPlus x = 0 := by simp [logPlus_def, hx]

/-- At `0`, `logPlus` vanishes. -/
@[simp] lemma logPlus_zero : logPlus 0 = 0 := logPlus_eq_zero_of_le_one zero_le_one

/-- At `1`, `logPlus` vanishes. -/
@[simp] lemma logPlus_one : logPlus 1 = 0 := logPlus_eq_zero_of_le_one le_rfl

/-- `logPlus` is everywhere nonnegative. -/
lemma logPlus_nonneg (x : ℝ) : 0 ≤ logPlus x := by
  by_cases hx : x ≤ 1 <;> simp [logPlus_def, hx, Real.log_nonneg, le_of_not_ge]

/-- `logPlus` equals `Real.log (max x 1)` everywhere on `ℝ`. -/
lemma logPlus_eq_log_max (x : ℝ) : logPlus x = Real.log (max x 1) := by
  by_cases hx : x ≤ 1
  · simp [logPlus_def, hx]
  · simp [logPlus_def, hx, max_eq_left (le_of_not_ge hx)]

/-- For nonnegative `x`, `logPlus x = max (Real.log x) 0`. -/
lemma logPlus_eq_max_of_nonneg {x : ℝ} (hx : 0 ≤ x) : logPlus x = max (Real.log x) 0 := by
  by_cases hx1 : x ≤ 1
  · rw [logPlus_eq_zero_of_le_one hx1, max_eq_right (Real.log_nonpos hx hx1)]
  · rw [logPlus_eq_of_one_le (le_of_not_ge hx1), max_eq_left (Real.log_nonneg (le_of_not_ge hx1))]

/-- `logPlus` is continuous on `ℝ`. -/
lemma continuous_logPlus : Continuous logPlus := by
  rw [show logPlus = fun x : ℝ ↦ Real.log (max x 1) from funext logPlus_eq_log_max]
  exact Continuous.log (continuous_id.max continuous_const) fun x ↦
    (lt_of_lt_of_le zero_lt_one (le_max_right x 1)).ne'

/-- `logPlus` is Borel measurable. -/
@[fun_prop] lemma measurable_logPlus : Measurable logPlus := continuous_logPlus.measurable

/-- Subadditivity bound `logPlus (x + y) ≤ logPlus x + logPlus y + Real.log 2` for all
`x, y : ℝ`. -/
lemma logPlus_add_le (x y : ℝ) : logPlus (x + y) ≤ logPlus x + logPlus y + Real.log 2 := by
  rw [logPlus_eq_log_max, logPlus_eq_log_max, logPlus_eq_log_max]
  set a := max x 1; set b := max y 1
  have ha : 1 ≤ a := le_max_right x 1; have hb : 1 ≤ b := le_max_right y 1
  have hsum : max (x + y) 1 ≤ a + b :=
    max_le (add_le_add (le_max_left x 1) (le_max_left y 1)) (by linarith)
  have hprod : a + b ≤ 2 * (a * b) := by nlinarith
  have hpos : 0 < max (x + y) 1 := lt_of_lt_of_le zero_lt_one (le_max_right (x + y) 1)
  have ha0 : 0 < a := zero_lt_one.trans_le ha; have hb0 : 0 < b := zero_lt_one.trans_le hb
  calc Real.log (max (x + y) 1) ≤ Real.log (2 * (a * b)) := Real.log_le_log hpos (hsum.trans hprod)
    _ = Real.log a + Real.log b + Real.log 2 := by
        rw [Real.log_mul two_ne_zero (mul_pos ha0 hb0).ne', Real.log_mul ha0.ne' hb0.ne']; ring

end LogPlus

/-! ### 2. MDPs, Policies, Affine Pushforwards, and Distributional Bellman Operators -/

section MDPAndOperators

/-- A Markov decision process (MDP) on state space `S` and action space `A` assigns to each
state-action pair `(s, a)` a joint probability distribution over next state and immediate reward. -/
abbrev MDP (S A : Type*) [MeasurableSpace S] : Type _ :=
  S → A → ProbabilityMeasure (S × ℝ)

/-- A stationary policy on state space `S` and action space `A` assigns to each state `s` a
probability distribution over actions. -/
abbrev Policy (S A : Type*) [MeasurableSpace A] : Type _ := S → ProbabilityMeasure A

/-- The affine pushforward map `f_{r, γ}(ν) = ν.map (fun x ↦ r + γ * x)` on real probability
measures. -/
noncomputable def affinePushforward (r γ : ℝ) (ν : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ := ν.map (fun x ↦ r + γ * x)

/-- Definitional unfolding of `affinePushforward`. -/
lemma affinePushforward_def (r γ : ℝ) (ν : ProbabilityMeasure ℝ) :
    affinePushforward r γ ν = ν.map (fun x ↦ r + γ * x) := rfl

/-- Underlying measure of `affinePushforward r γ ν`. -/
@[simp] lemma toMeasure_affinePushforward (r γ : ℝ) (ν : ProbabilityMeasure ℝ) :
    (affinePushforward r γ ν : Measure ℝ) = (ν : Measure ℝ).map (fun x ↦ r + γ * x) := rfl

/-- Evaluation of `affinePushforward r γ ν` on a measurable set in `ℝ≥0`. -/
@[simp] lemma affinePushforward_apply (r γ : ℝ) (ν : ProbabilityMeasure ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) : affinePushforward r γ ν s = ν ((fun x ↦ r + γ * x) ⁻¹' s) :=
  ν.map_apply (by fun_prop) hs

/-- Evaluation of `(affinePushforward r γ ν : Measure ℝ)` on a measurable set in `ℝ≥0∞`. -/
lemma affinePushforward_toMeasure_apply (r γ : ℝ) (ν : ProbabilityMeasure ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (affinePushforward r γ ν : Measure ℝ) s = (ν : Measure ℝ) ((fun x ↦ r + γ * x) ⁻¹' s) :=
  Measure.map_apply (by fun_prop) hs

/-- For fixed reward `r` and discount factor `γ`, `affinePushforward r γ` is continuous in the
topology of weak convergence on `ProbabilityMeasure ℝ`. -/
lemma continuous_affinePushforward (r γ : ℝ) : Continuous (affinePushforward r γ) :=
  ProbabilityMeasure.continuous_map (by fun_prop)

/-- Cumulative distribution function of `affinePushforward r γ ν` when `0 < γ`. -/
lemma cdf_affinePushforward (r : ℝ) {γ : ℝ} (hγ : 0 < γ) (ν : ProbabilityMeasure ℝ) (x : ℝ) :
    cdf (affinePushforward r γ ν : Measure ℝ) x = cdf (ν : Measure ℝ) ((x - r) / γ) := by
  rw [toMeasure_affinePushforward, Measure.cdf_map (ν : Measure ℝ) _ (by fun_prop)]
  have hpre : (fun y : ℝ ↦ r + γ * y) ⁻¹' Set.Iic x = Set.Iic ((x - r) / γ) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀' hγ, le_sub_iff_add_le']
  rw [hpre, cdf_eq_real]

lemma measurable_toMeasure_affinePushforward (γ : ℝ) (ν : ProbabilityMeasure ℝ) :
    Measurable (fun r : ℝ ↦ (affinePushforward r γ ν : Measure ℝ)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h_eq : (fun r : ℝ ↦ (affinePushforward r γ ν : Measure ℝ) s) =
      fun r : ℝ ↦ ∫⁻ x : ℝ, s.indicator 1 (r + γ * x) ∂(ν : Measure ℝ) := by
    ext r; rw [affinePushforward_toMeasure_apply _ _ _ hs,
      ← lintegral_indicator_one ((by fun_prop : Measurable fun x ↦ r + γ * x) hs)]; rfl
  rw [h_eq]
  exact Measurable.lintegral_prod_right'
    ((measurable_one.indicator hs).comp (measurable_fst.add (measurable_const.mul measurable_snd)))

lemma measurable_prod_toMeasure_affinePushforward {S : Type*} [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (γ : ℝ) (η : S → ProbabilityMeasure ℝ) :
    Measurable (fun p : S × ℝ ↦ (affinePushforward p.2 γ (η p.1) : Measure ℝ)) := by
  intro U hU
  have hpre : (fun p : S × ℝ ↦ (affinePushforward p.2 γ (η p.1) : Measure ℝ)) ⁻¹' U =
      ⋃ s' : S, {s'} ×ˢ ((fun r : ℝ ↦ (affinePushforward r γ (η s') : Measure ℝ)) ⁻¹' U) := by
    ext ⟨s', r⟩; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun s' ↦
    (measurableSet_singleton s').prod (measurable_toMeasure_affinePushforward γ (η s') hU)

lemma measure_fintype_eq_sum_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) : μ = ∑ a : α, μ {a} • Measure.dirac a := by
  classical
  ext s hs; rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hunion : (⋃ a ∈ Finset.univ.filter (· ∈ s), ({a} : Set α)) = s := by ext x; simp
  conv_lhs => rw [← hunion, measure_biUnion_finset
    (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun a _ ↦ measurableSet_singleton a)]
  rw [Finset.sum_filter]; congr 1; ext a; simp [Set.indicator_apply]

lemma bind_fintype_eq_sum {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (μ : Measure α) (κ : α → Measure β) :
    μ.bind κ = ∑ a : α, μ {a} • κ a := by
  conv_lhs => rw [measure_fintype_eq_sum_dirac μ]
  rw [← Measure.sum_fintype, Measure.bind_sum _ _ Measurable.of_discrete.aemeasurable,
    Measure.sum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.bind_smul _ _ Measurable.of_discrete.aemeasurable,
    Measure.dirac_bind Measurable.of_discrete]

/-- State return law induced by a state-action return law family `η` under stationary policy `π`:
`s ↦ ∑ a, π s {a} • η (s, a)`. -/
noncomputable def stateMixture {S A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (π : Policy S A) (η : S × A → ProbabilityMeasure ℝ) :
    S → ProbabilityMeasure ℝ :=
  fun s ↦ ⟨(π s : Measure A).bind fun a ↦ (η (s, a) : Measure ℝ),
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun a ↦ (η (s, a)).prop)⟩

/-- Definitional unfolding of `stateMixture`. -/
lemma stateMixture_def {S A : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (π : Policy S A) (η : S × A → ProbabilityMeasure ℝ) (s : S) :
    (stateMixture π η s : Measure ℝ) = (π s : Measure A).bind fun a ↦ (η (s, a) : Measure ℝ) :=
  rfl

section StateAndActionBellman

variable {S A : Type*} [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

omit [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- State-action one-step backup induced by a state return law family `η` under MDP `ρ`:
`(s, a) ↦ ∫ (s', r), f_{r, γ}(η s') dρ(s, a)`. -/
noncomputable def stateActionBackup (ρ : MDP S A) (γ : ℝ)
    (η : S → ProbabilityMeasure ℝ) : S × A → ProbabilityMeasure ℝ :=
  fun p ↦ ⟨(ρ p.1 p.2 : Measure (S × ℝ)).bind fun q ↦
      (affinePushforward q.2 γ (η q.1) : Measure ℝ),
    isProbabilityMeasure_bind (measurable_prod_toMeasure_affinePushforward γ η).aemeasurable
      (ae_of_all _ fun q ↦ (affinePushforward q.2 γ (η q.1)).prop)⟩

omit [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Definitional unfolding of `stateActionBackup`. -/
lemma stateActionBackup_def (ρ : MDP S A) (γ : ℝ) (η : S → ProbabilityMeasure ℝ) (s : S) (a : A) :
    (stateActionBackup ρ γ η (s, a) : Measure ℝ) =
      (ρ s a : Measure (S × ℝ)).bind fun q ↦ (affinePushforward q.2 γ (η q.1) : Measure ℝ) := rfl

/-- The state distributional Bellman operator `T^π` on `S → ProbabilityMeasure ℝ`. -/
noncomputable def stateBellmanOp (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S → ProbabilityMeasure ℝ) : S → ProbabilityMeasure ℝ :=
  stateMixture π (stateActionBackup ρ γ η)

/-- Definitional unfolding of `stateBellmanOp`. -/
lemma stateBellmanOp_def (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S → ProbabilityMeasure ℝ) (s : S) :
    (stateBellmanOp ρ π γ η s : Measure ℝ) = (π s : Measure A).bind fun a ↦
      (ρ s a : Measure (S × ℝ)).bind fun q ↦ (affinePushforward q.2 γ (η q.1) : Measure ℝ) := rfl

/-- The state-action distributional Bellman operator on `S × A → ProbabilityMeasure ℝ`. -/
noncomputable def stateActionBellmanOp (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S × A → ProbabilityMeasure ℝ) : S × A → ProbabilityMeasure ℝ :=
  stateActionBackup ρ γ (stateMixture π η)

/-- Expansion of `stateActionBellmanOp` as a double integral over `(ρ s a)` and `(π s')`. -/
lemma stateActionBellmanOp_def (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S × A → ProbabilityMeasure ℝ) (s : S) (a : A) :
    (stateActionBellmanOp ρ π γ η (s, a) : Measure ℝ) =
      (ρ s a : Measure (S × ℝ)).bind fun q ↦ (π q.1 : Measure A).bind fun a' ↦
        (affinePushforward q.2 γ (η (q.1, a')) : Measure ℝ) := by
  simp only [stateActionBellmanOp, stateActionBackup_def, toMeasure_affinePushforward,
    stateMixture_def]
  exact Measure.bind_congr_right (ae_of_all _ fun q ↦
    Measure.map_bind Measurable.of_discrete.aemeasurable (by fun_prop))

/-- Evaluation of `stateBellmanOp` on any measurable set `B : Set ℝ`. -/
lemma stateBellmanOp_apply_measurableSet (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S → ProbabilityMeasure ℝ) (s : S) {B : Set ℝ} (hB : MeasurableSet B) :
    (stateBellmanOp ρ π γ η s : Measure ℝ) B =
      ∑' a : A, (π s {a} : ℝ≥0∞) * ∫⁻ q : S × ℝ,
        (affinePushforward q.2 γ (η q.1) : Measure ℝ) B ∂(ρ s a : Measure (S × ℝ)) := by
  obtain ⟨_⟩ := nonempty_fintype A
  rw [stateBellmanOp_def, bind_fintype_eq_sum, ← Measure.sum_fintype, Measure.sum_apply _ hB]
  refine tsum_congr fun a ↦ ?_
  rw [smul_apply, smul_eq_mul,
    Measure.bind_apply hB (measurable_prod_toMeasure_affinePushforward γ η).aemeasurable]; simp

/-- Evaluation of `stateActionBellmanOp` on any measurable set `B : Set ℝ`. -/
lemma stateActionBellmanOp_apply_measurableSet (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S × A → ProbabilityMeasure ℝ) (s : S) (a : A) {B : Set ℝ} (hB : MeasurableSet B) :
    (stateActionBellmanOp ρ π γ η (s, a) : Measure ℝ) B =
      ∫⁻ q : S × ℝ, ∑' a' : A, (π q.1 {a'} : ℝ≥0∞) *
        (affinePushforward q.2 γ (η (q.1, a')) : Measure ℝ) B ∂(ρ s a : Measure (S × ℝ)) := by
  obtain ⟨_⟩ := nonempty_fintype A
  have h_inner : (fun q : S × ℝ ↦ (π q.1 : Measure A).bind fun a' ↦
      (affinePushforward q.2 γ (η (q.1, a')) : Measure ℝ)) =
      fun q : S × ℝ ↦ ∑ a' : A, (π q.1 {a'} : ℝ≥0∞) •
        (affinePushforward q.2 γ (η (q.1, a')) : Measure ℝ) := by
    ext q; rw [bind_fintype_eq_sum]; simp
  have hmeas : Measurable (fun q : S × ℝ ↦ ∑ a' : A, (π q.1 {a'} : ℝ≥0∞) •
      (affinePushforward q.2 γ (η (q.1, a')) : Measure ℝ)) := by
    refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
    have h_ev : (fun q : S × ℝ ↦ (∑ a' : A, (π q.1 {a'} : ℝ≥0∞) •
        (affinePushforward q.2 γ (η (q.1, a')) : Measure ℝ)) U) =
        fun q : S × ℝ ↦ ∑ a' : A, (π q.1 {a'} : ℝ≥0∞) *
          (affinePushforward q.2 γ (η (q.1, a')) : Measure ℝ) U := by
      ext q; rw [← Measure.sum_fintype, Measure.sum_apply _ hU, tsum_fintype]; simp
    rw [h_ev]
    refine Finset.measurable_fun_sum Finset.univ fun a' _ ↦ Measurable.mul ?_ ?_
    · exact (ENNReal.continuous_coe.measurable.comp
        (Measurable.of_discrete : Measurable fun s' : S ↦ π s' {a'})).comp measurable_fst
    · exact (Measure.measurable_coe hU).comp
        (measurable_prod_toMeasure_affinePushforward γ (fun s' ↦ η (s', a')))
  rw [stateActionBellmanOp_def, h_inner, Measure.bind_apply hB hmeas.aemeasurable]
  refine lintegral_congr fun q ↦ ?_; rw [← Measure.sum_fintype, Measure.sum_apply _ hB]; simp

/-- Coupled state and state-action equations hold if and only if both `ηS` and `ηSA` are fixed
points of `stateBellmanOp` and `stateActionBellmanOp` linked by `stateMixture`. -/
theorem coupled_state_stateAction_fixedPoint_iff (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (ηS : S → ProbabilityMeasure ℝ) (ηSA : S × A → ProbabilityMeasure ℝ) :
    ((∀ s, ηS s = stateMixture π ηSA s) ∧
        (∀ s a, ηSA (s, a) = stateActionBackup ρ γ ηS (s, a))) ↔
      (stateBellmanOp ρ π γ ηS = ηS ∧ stateActionBellmanOp ρ π γ ηSA = ηSA ∧
        ∀ s, ηS s = stateMixture π ηSA s) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : stateMixture π ηSA = ηS := funext fun s ↦ (h1 s).symm
    have h2' : stateActionBackup ρ γ ηS = ηSA := funext fun ⟨s, a⟩ ↦ (h2 s a).symm
    exact ⟨by rw [stateBellmanOp, h2', h1'], by rw [stateActionBellmanOp, h1', h2'], h1⟩
  · rintro ⟨_, hSA, h1⟩
    refine ⟨h1, fun s a ↦ ?_⟩
    have h := congrFun hSA (s, a)
    have h1' : stateMixture π ηSA = ηS := funext fun s ↦ (h1 s).symm
    rw [stateActionBellmanOp, h1'] at h; exact h.symm

/-- Every fixed point of `stateBellmanOp` induces a fixed point of `stateActionBellmanOp` via
one-step backup. -/
theorem stateActionBellmanOp_fixedPoint_of_stateBellmanOp_fixedPoint (ρ : MDP S A)
    (π : Policy S A) (γ : ℝ) {ηS : S → ProbabilityMeasure ℝ}
    (hfix : stateBellmanOp ρ π γ ηS = ηS) :
    stateActionBellmanOp ρ π γ (stateActionBackup ρ γ ηS) = stateActionBackup ρ γ ηS := by
  rw [stateActionBellmanOp, ← stateBellmanOp, hfix]

/-- Every fixed point of `stateActionBellmanOp` induces a fixed point of `stateBellmanOp` via
action mixture. -/
theorem stateBellmanOp_fixedPoint_of_stateActionBellmanOp_fixedPoint (ρ : MDP S A)
    (π : Policy S A) (γ : ℝ) {ηSA : S × A → ProbabilityMeasure ℝ}
    (hfix : stateActionBellmanOp ρ π γ ηSA = ηSA) :
    stateBellmanOp ρ π γ (stateMixture π ηSA) = stateMixture π ηSA := by
  rw [stateBellmanOp, ← stateActionBellmanOp, hfix]

end StateAndActionBellman

end MDPAndOperators

/-! ### 3. General Simplified Distributional Bellman Operator -/

section GeneralBellmanOp

section GeneralDim

variable {d : ℕ}

/-- Transition probability `p_{ij} = P[J_i = j]` extracted from the `i`-th marginal pair law. -/
noncomputable def transProb (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (i j : Fin d) : ℝ≥0 := (pairLaw i) (Set.univ ×ˢ {j})

/-- Definitional unfolding of `transProb`. -/
lemma transProb_def (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    transProb pairLaw i j = (pairLaw i) (Set.univ ×ˢ {j}) := rfl

/-- Transition probabilities are nonnegative as real numbers. -/
lemma transProb_nonneg (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i j : Fin d) :
    (0 : ℝ) ≤ transProb pairLaw i j := (transProb pairLaw i j).coe_nonneg

/-- Transition probabilities out of state `i` sum to `1` in `ℝ≥0`. -/
lemma sum_transProb_eq_one (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    ∑ j : Fin d, transProb pairLaw i j = 1 := by
  rw [← NNReal.coe_inj, NNReal.coe_one, NNReal.coe_sum]
  have henn : ∑ j : Fin d, (transProb pairLaw i j : ℝ≥0∞) = 1 := by
    simp only [transProb_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    have hdisj : Pairwise (Disjoint on fun j : Fin d ↦
        (Set.univ : Set ℝ) ×ˢ ({j} : Set (Fin d))) :=
      fun j k hjk ↦ Set.disjoint_prod.mpr (Or.inr (Set.disjoint_singleton.mpr hjk))
    have hunion : (⋃ j ∈ (Finset.univ : Finset (Fin d)),
        (Set.univ : Set ℝ) ×ˢ ({j} : Set (Fin d))) = Set.univ := by ext ⟨r, j⟩; simp
    rw [← measure_biUnion_finset (fun j _ k _ hjk ↦ hdisj hjk)
      (fun j _ ↦ MeasurableSet.univ.prod (measurableSet_singleton j)), hunion, measure_univ]
  have hreal := congrArg ENNReal.toReal henn
  rw [ENNReal.toReal_sum (f := fun j ↦ (transProb pairLaw i j : ℝ≥0∞))
    (fun _ _ ↦ ENNReal.coe_ne_top), ENNReal.toReal_one] at hreal
  simpa using hreal

/-- Transition probabilities out of state `i` sum to `1` in `ℝ`. -/
lemma sum_transProb_coe_eq_one (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    ∑ j : Fin d, (transProb pairLaw i j : ℝ) = 1 := by
  exact_mod_cast sum_transProb_eq_one pairLaw i

/-- Conditional reward distribution `μ_{ij} = L(R_i | J_i = j)`, set to `Dirac 0` when
`transProb pairLaw i j = 0`. -/
noncomputable def condRewardLaw (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (i j : Fin d) : ProbabilityMeasure ℝ :=
  if h : transProb pairLaw i j = 0 then ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  else ProbabilityMeasure.map
    ⟨ProbabilityTheory.cond (pairLaw i : Measure (ℝ × Fin d)) (Set.univ ×ˢ {j}),
      ProbabilityTheory.cond_isProbabilityMeasure (fun h0 ↦ h
        ((ProbabilityMeasure.null_iff_toMeasure_null
          (ν := pairLaw i) (s := Set.univ ×ˢ {j})).mpr h0))⟩ Prod.fst

/-- When `transProb pairLaw i j = 0`, `condRewardLaw pairLaw i j` is `Measure.dirac 0`. -/
lemma condRewardLaw_of_transProb_eq_zero
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i j : Fin d}
    (h : transProb pairLaw i j = 0) :
    condRewardLaw pairLaw i j = ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩ :=
  dite_eq_left h

/-- When `transProb pairLaw i j ≠ 0`, `condRewardLaw pairLaw i j` is the first-coordinate
pushforward of `pairLaw i` conditioned on `Set.univ ×ˢ {j}`. -/
lemma toMeasure_condRewardLaw_of_transProb_ne_zero
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) {i j : Fin d}
    (h : transProb pairLaw i j ≠ 0) :
    (condRewardLaw pairLaw i j : Measure ℝ) =
      (ProbabilityTheory.cond (pairLaw i : Measure (ℝ × Fin d))
        (Set.univ ×ˢ {j})).map Prod.fst := by simp only [condRewardLaw, h, ↓reduceDIte]; rfl

/-- Disintegration of `pairLaw i` into transition probabilities `transProb pairLaw i j` and
conditional reward laws `condRewardLaw pairLaw i j`. -/
theorem pairLaw_eq_sum_transProb_smul_condRewardLaw_prod_dirac
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    (pairLaw i : Measure (ℝ × Fin d)) =
      Measure.sum fun j : Fin d ↦ (transProb pairLaw i j : ℝ≥0∞) •
        ((condRewardLaw pairLaw i j : Measure ℝ).prod (Measure.dirac j)) := by
  ext E hE; rw [Measure.sum_apply _ hE]
  have h_part : (pairLaw i : Measure (ℝ × Fin d)) E =
      ∑' j : Fin d, (pairLaw i : Measure (ℝ × Fin d)) (E ∩ (Set.univ ×ˢ {j})) := by
    have hdisj : Pairwise (Disjoint on fun j : Fin d ↦
        E ∩ ((Set.univ : Set ℝ) ×ˢ ({j} : Set (Fin d)))) :=
      fun j k hjk ↦ Disjoint.mono inf_le_right inf_le_right
        (Set.disjoint_prod.mpr (Or.inr (Set.disjoint_singleton.mpr hjk)))
    have hunion : (⋃ j : Fin d, E ∩ ((Set.univ : Set ℝ) ×ˢ ({j} : Set (Fin d)))) = E := by
      ext ⟨r, j⟩; simp
    conv_lhs => rw [← hunion, measure_iUnion hdisj
      fun j ↦ hE.inter (MeasurableSet.univ.prod (measurableSet_singleton j))]
  rw [h_part]; refine tsum_congr fun j ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.prod_apply_symm hE,
    lintegral_dirac' _ (measurable_measure_prodMk_right hE)]
  by_cases hj : transProb pairLaw i j = 0
  · have hnull : (pairLaw i : Measure (ℝ × Fin d)) (Set.univ ×ˢ {j}) = 0 := by
      rwa [← ProbabilityMeasure.null_iff_toMeasure_null]
    simp [hj, measure_mono_null Set.inter_subset_right hnull]
  · rw [toMeasure_condRewardLaw_of_transProb_ne_zero pairLaw hj]
    have hmeas_fiber : MeasurableSet {x : ℝ | (x, j) ∈ E} := hE.preimage measurable_prodMk_right
    have hinter : ((Set.univ : Set ℝ) ×ˢ ({j} : Set (Fin d))) ∩
        (Prod.fst ⁻¹' {x : ℝ | (x, j) ∈ E}) =
        ((Set.univ : Set ℝ) ×ˢ ({j} : Set (Fin d))) ∩ E := by
      ext ⟨r, k⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ,
        Set.mem_singleton_iff, true_and, Set.mem_preimage, Set.mem_ofPred_eq]
      exact and_congr_right fun hk ↦ hk ▸ Iff.rfl
    change (pairLaw i : Measure (ℝ × Fin d)) (E ∩ (Set.univ ×ˢ {j})) =
      (transProb pairLaw i j : ℝ≥0∞) *
        ((ProbabilityTheory.cond (pairLaw i : Measure (ℝ × Fin d)) (Set.univ ×ˢ {j})).map Prod.fst)
          {x : ℝ | (x, j) ∈ E}
    rw [Measure.map_apply measurable_fst hmeas_fiber,
      ProbabilityTheory.cond_apply (MeasurableSet.univ.prod (measurableSet_singleton j))
        (pairLaw i : Measure (ℝ × Fin d)) (Prod.fst ⁻¹' {x : ℝ | (x, j) ∈ E}),
      hinter, transProb_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ← mul_assoc, ENNReal.mul_inv_cancel, one_mul, Set.inter_comm]
    · rwa [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← transProb_def,
        ENNReal.coe_ne_zero]
    · exact measure_ne_top _ _

/-- Lebesgue integral disintegration formula for `pairLaw i`. -/
lemma lintegral_pairLaw (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d)
    {f : ℝ × Fin d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : ℝ × Fin d, f p ∂(pairLaw i : Measure (ℝ × Fin d)) =
      ∑ j : Fin d, (transProb pairLaw i j : ℝ≥0∞) *
        ∫⁻ r : ℝ, f (r, j) ∂(condRewardLaw pairLaw i j : Measure ℝ) := by
  conv_lhs => rw [pairLaw_eq_sum_transProb_smul_condRewardLaw_prod_dirac pairLaw i]
  rw [lintegral_sum_measure, tsum_fintype]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod _ hf.aemeasurable]
  congr 1; refine lintegral_congr fun r ↦ ?_
  change ∫⁻ y : Fin d, (f ∘ Prod.mk r) y ∂Measure.dirac j = (f ∘ Prod.mk r) j
  rw [lintegral_dirac' _ (hf.comp measurable_prodMk_left)]

/-- Bochner integral disintegration formula for `pairLaw i`. -/
lemma integral_pairLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) {f : ℝ × Fin d → E}
    (hf : Integrable f (pairLaw i : Measure (ℝ × Fin d))) :
    ∫ p : ℝ × Fin d, f p ∂(pairLaw i : Measure (ℝ × Fin d)) =
      ∑ j : Fin d, (transProb pairLaw i j : ℝ) •
        ∫ r : ℝ, f (r, j) ∂(condRewardLaw pairLaw i j : Measure ℝ) := by
  conv_lhs => rw [pairLaw_eq_sum_transProb_smul_condRewardLaw_prod_dirac pairLaw i]
  let ν : Fin d → Measure (ℝ × Fin d) := fun j ↦ (transProb pairLaw i j : ℝ≥0∞) •
    ((condRewardLaw pairLaw i j : Measure ℝ).prod (Measure.dirac j))
  have hf_sum : Integrable f (Measure.sum ν) := by
    rwa [← pairLaw_eq_sum_transProb_smul_condRewardLaw_prod_dirac pairLaw i]
  rw [integral_sum_measure hf_sum, tsum_fintype]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.coe_toReal]; by_cases hj0 : transProb pairLaw i j = 0
  · simp [hj0]
  · congr 1; have h_prod_int : Integrable f
        ((condRewardLaw pairLaw i j : Measure ℝ).prod (Measure.dirac j)) :=
      (integrable_smul_measure (ENNReal.coe_ne_zero.mpr hj0) ENNReal.coe_ne_top).mp
        (hf_sum.mono_measure (Measure.le_sum ν j))
    rw [integral_prod _ h_prod_int]
    exact integral_congr_ae (ae_of_all _ fun r ↦ integral_dirac (fun y : Fin d ↦ f (r, y)) j)

/-- Simplified $d$-dimensional distributional Bellman operator `T : P(ℝ)^d → P(ℝ)^d`, mapping
`η` at coordinate `i` to the law of `R_i + γ * G_{J_i}` where `(R_i, J_i) ~ pairLaw i` is
independent of `(G_0, ..., G_{d-1})` with marginals `η_0, ..., η_{d-1}`. -/
noncomputable def bellmanOp (γ : ℝ) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (η : Fin d → ProbabilityMeasure ℝ) : Fin d → ProbabilityMeasure ℝ :=
  fun i ↦ ((pairLaw i).prod (ProbabilityMeasure.pi η)).map
    (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ z.1.1 + γ * z.2 z.1.2)

/-- Definitional unfolding of `bellmanOp`. -/
lemma bellmanOp_def (γ : ℝ) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (η : Fin d → ProbabilityMeasure ℝ) (i : Fin d) :
    bellmanOp γ pairLaw η i = ((pairLaw i).prod (ProbabilityMeasure.pi η)).map
      (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ z.1.1 + γ * z.2 z.1.2) := rfl

lemma continuous_bellman_eval (γ : ℝ) :
    Continuous (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ z.1.1 + γ * z.2 z.1.2) := by
  refine Continuous.add (continuous_fst.comp continuous_fst)
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun z ↦ ?_))
  have hclopen : {w : (ℝ × Fin d) × (Fin d → ℝ) | w.1.2 = z.1.2} =
      (Prod.snd ∘ Prod.fst) ⁻¹' {z.1.2} := rfl
  have hnhds : {w : (ℝ × Fin d) × (Fin d → ℝ) | w.1.2 = z.1.2} ∈ 𝓝 z := by
    rw [hclopen]
    exact IsOpen.mem_nhds ((isOpen_discrete _).preimage (continuous_snd.comp continuous_fst)) rfl
  refine ContinuousAt.congr ((continuous_apply z.1.2).comp continuous_snd).continuousAt ?_
  filter_upwards [hnhds] with w hw; simp [hw]

/-- Componentwise continuity of `bellmanOp` in the product topology of weak convergence. -/
theorem continuous_bellmanOp_apply (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (i : Fin d) :
    Continuous (fun η : Fin d → ProbabilityMeasure ℝ ↦ bellmanOp γ pairLaw η i) :=
  (ProbabilityMeasure.continuous_map (continuous_bellman_eval γ)).comp
    (ProbabilityMeasure.continuous_prod.comp
      (continuous_const.prodMk ProbabilityMeasure.continuous_pi))

/-- Continuity of `bellmanOp γ pairLaw` on `Fin d → ProbabilityMeasure ℝ` with respect to weak
convergence. -/
theorem continuous_bellmanOp (γ : ℝ) (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) :
    Continuous (bellmanOp γ pairLaw) :=
  continuous_pi fun i ↦ continuous_bellmanOp_apply γ pairLaw i

/-- Evaluation of `bellmanOp γ pairLaw η i` on a measurable set `B : Set ℝ` as an integral against
`pairLaw i`. -/
lemma bellmanOp_apply_eq_lintegral_pairLaw (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (η : Fin d → ProbabilityMeasure ℝ) (i : Fin d) {B : Set ℝ} (hB : MeasurableSet B) :
    (bellmanOp γ pairLaw η i : Measure ℝ) B =
      ∫⁻ p : ℝ × Fin d, (affinePushforward p.1 γ (η p.2) : Measure ℝ) B
        ∂(pairLaw i : Measure (ℝ × Fin d)) := by
  rw [bellmanOp_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_pi, Measure.map_apply (continuous_bellman_eval γ).measurable hB,
    Measure.prod_apply ((continuous_bellman_eval γ).measurable hB)]
  refine lintegral_congr fun p ↦ ?_
  have hpre : Prod.mk p ⁻¹'
      ((fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ z.1.1 + γ * z.2 z.1.2) ⁻¹' B) =
      (Function.eval p.2) ⁻¹' ((fun x : ℝ ↦ p.1 + γ * x) ⁻¹' B) := rfl
  rw [hpre, affinePushforward_toMeasure_apply _ _ _ hB,
    ← Measure.map_apply (measurable_pi_apply p.2)
      ((by fun_prop : Measurable fun x ↦ p.1 + γ * x) hB),
    (measurePreserving_eval (fun j ↦ (η j : Measure ℝ)) p.2).map_eq]

/-- Evaluation of `bellmanOp γ pairLaw η i` on a measurable set `B : Set ℝ` in `ℝ≥0∞`. -/
lemma bellmanOp_apply_measurableSet (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (η : Fin d → ProbabilityMeasure ℝ) (i : Fin d) {B : Set ℝ} (hB : MeasurableSet B) :
    (bellmanOp γ pairLaw η i : Measure ℝ) B =
      ∑ j : Fin d, (transProb pairLaw i j : ℝ≥0∞) *
        ∫⁻ r : ℝ, (affinePushforward r γ (η j) : Measure ℝ) B
          ∂(condRewardLaw pairLaw i j : Measure ℝ) := by
  rw [bellmanOp_apply_eq_lintegral_pairLaw γ pairLaw η i hB]
  have hmeas_int : Measurable (fun p : ℝ × Fin d ↦
      (affinePushforward p.1 γ (η p.2) : Measure ℝ) B) := by
    have hcomp : (fun p : ℝ × Fin d ↦ (affinePushforward p.1 γ (η p.2) : Measure ℝ) B) =
        (fun q : Fin d × ℝ ↦ (affinePushforward q.2 γ (η q.1) : Measure ℝ) B) ∘ Prod.swap := rfl
    rw [hcomp]
    exact ((Measure.measurable_coe hB).comp
      (measurable_prod_toMeasure_affinePushforward γ η)).comp measurable_swap
  exact lintegral_pairLaw pairLaw i hmeas_int

/-- Characterization of `bellmanOp γ pairLaw η i` as the action-weighted sum of conditional
reward-law mixtures `∑ j, p_{ij} • ∫ f_{r, γ}(η_j) dμ_{ij}(r)`. -/
theorem bellmanOp_apply_eq_sum_bind (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (η : Fin d → ProbabilityMeasure ℝ) (i : Fin d) :
    (bellmanOp γ pairLaw η i : Measure ℝ) =
      ∑ j : Fin d, (transProb pairLaw i j : ℝ≥0∞) •
        ((condRewardLaw pairLaw i j : Measure ℝ).bind fun r ↦
          (affinePushforward r γ (η j) : Measure ℝ)) := by
  ext B hB
  rw [bellmanOp_apply_measurableSet γ pairLaw η i hB, ← Measure.sum_fintype,
    Measure.sum_apply _ hB, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, smul_eq_mul,
    Measure.bind_apply hB (measurable_toMeasure_affinePushforward γ (η j)).aemeasurable]

private lemma aemeasurable_bellman_eval (γ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Fin d → Ω → ℝ) (RJ : Ω → ℝ × Fin d)
    (hG : ∀ j, AEMeasurable (G j) P) (hRJ : AEMeasurable RJ P) :
    AEMeasurable (fun ω ↦ (RJ ω).1 + γ * G (RJ ω).2 ω) P := by
  refine ⟨fun ω ↦ (hRJ.mk RJ ω).1 + γ * ∑ j : Fin d,
    Set.indicator ((Prod.snd ∘ hRJ.mk RJ) ⁻¹' {j}) ((hG j).mk (G j)) ω, ?_, ?_⟩
  · refine (measurable_fst.comp hRJ.measurable_mk).add (measurable_const.mul ?_)
    exact Finset.measurable_fun_sum Finset.univ fun j _ ↦
      (hG j).measurable_mk.indicator
        ((measurable_snd.comp hRJ.measurable_mk) (measurableSet_singleton j))
  · filter_upwards [hRJ.ae_eq_mk, ae_all_iff.mpr fun j ↦ (hG j).ae_eq_mk] with ω hωRJ hωG
    rw [hωRJ]; congr 1; rw [Finset.sum_eq_single (hRJ.mk RJ ω).2]
    · simp [hωG]
    · intro j _ hj; simp [hj.symm]
    · simp

/-- Independence invariance of `bellmanOp` under pairwise independence of `(R_i, J_i)` with each
`G_j` individually (`G_0, ..., G_{d-1}` need not be mutually independent). -/
theorem bellmanOp_apply_eq_law_of_forall_indepFun (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (η : Fin d → ProbabilityMeasure ℝ)
    (i : Fin d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Fin d → Ω → ℝ) (RJ : Ω → ℝ × Fin d) (hG : ∀ j, HasLaw (G j) (η j : Measure ℝ) P)
    (hRJ : HasLaw RJ (pairLaw i : Measure (ℝ × Fin d)) P) (hind : ∀ j, IndepFun RJ (G j) P) :
    P.map (fun ω ↦ (RJ ω).1 + γ * G (RJ ω).2 ω) = (bellmanOp γ pairLaw η i : Measure ℝ) := by
  classical
  let Φ : Ω → ℝ := fun ω ↦ (RJ ω).1 + γ * G (RJ ω).2 ω
  have hΦmeas : AEMeasurable Φ P :=
    aemeasurable_bellman_eval γ P G RJ (fun j ↦ (hG j).aemeasurable) hRJ.aemeasurable
  ext B hB; rw [Measure.map_apply_of_aemeasurable hΦmeas hB,
    bellmanOp_apply_eq_lintegral_pairLaw γ pairLaw η i hB]
  let E : Fin d → Set Ω := fun j ↦ {ω : Ω | (RJ ω).2 = j ∧ (RJ ω).1 + γ * G j ω ∈ B}
  have hpre : Φ ⁻¹' B = ⋃ j : Fin d, E j := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, E, Set.mem_ofPred_eq, Φ]
    exact ⟨fun h ↦ ⟨(RJ ω).2, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  have hdisj : Pairwise (AEDisjoint P on E) := Pairwise.aedisjoint fun j k hjk ↦
    Set.disjoint_left.mpr fun ω hj hk ↦ hjk (hj.1.symm.trans hk.1)
  let S : Fin d → Set ((ℝ × Fin d) × ℝ) := fun j ↦ {z | z.1.2 = j ∧ z.1.1 + γ * z.2 ∈ B}
  have hS : ∀ j, MeasurableSet (S j) := fun j ↦
    ((measurable_snd.comp measurable_fst) (measurableSet_singleton j)).inter
      ((measurable_fst.comp measurable_fst |>.add (measurable_const.mul measurable_snd)) hB)
  have hnull : ∀ j : Fin d, NullMeasurableSet (E j) P := fun j ↦
    (hRJ.aemeasurable.prodMk (hG j).aemeasurable).nullMeasurableSet_preimage (hS j)
  rw [hpre, measure_iUnion₀ hdisj hnull, tsum_fintype]
  have hterm : ∀ j : Fin d, P (E j) = ∫⁻ p : ℝ × Fin d,
      (if p.2 = j then (affinePushforward p.1 γ (η j) : Measure ℝ) B else 0)
        ∂(pairLaw i : Measure (ℝ × Fin d)) := by
    intro j
    rw [show E j = (fun ω ↦ (RJ ω, G j ω)) ⁻¹' S j from rfl,
      ← Measure.map_apply_of_aemeasurable (hRJ.aemeasurable.prodMk (hG j).aemeasurable) (hS j),
      (hind j).map_prod_eq_prod_map_map hRJ.aemeasurable (hG j).aemeasurable,
      hRJ.map_eq, (hG j).map_eq, Measure.prod_apply (hS j)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.2 = j
    · simp only [hp, ↓reduceIte, affinePushforward_toMeasure_apply _ _ _ hB]
      congr 1; ext x; dsimp only [S]; simp [hp]
    · simp only [hp, ↓reduceIte]
      have hemp : Prod.mk p ⁻¹' S j = ∅ := by
        ext x; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, hp, false_and,
          Set.mem_empty_iff_false]
      rw [hemp, measure_empty]
  simp_rw [hterm]
  have hmeas_term : ∀ j : Fin d, Measurable (fun p : ℝ × Fin d ↦
      if p.2 = j then (affinePushforward p.1 γ (η j) : Measure ℝ) B else 0) := fun j ↦
    Measurable.ite (measurable_snd (measurableSet_singleton j))
      ((Measure.measurable_coe hB).comp
        ((measurable_toMeasure_affinePushforward γ (η j)).comp measurable_fst)) measurable_const
  rw [← lintegral_finsetSum Finset.univ fun j _ ↦ hmeas_term j]
  refine lintegral_congr fun p ↦ ?_; simp

/-- Independence invariance of `bellmanOp`: for any random variables `G : Fin d → Ω → ℝ` and
`RJ : Ω → ℝ × Fin d` on `(Ω, P)` with `HasLaw (G j) (η j) P`, `HasLaw RJ (pairLaw i) P`, and
`IndepFun RJ (fun ω j ↦ G j ω) P` (where `G_0, ..., G_{d-1}` need not be mutually independent),
`P.map (fun ω ↦ (RJ ω).1 + γ * G (RJ ω).2 ω) = bellmanOp γ pairLaw η i`. -/
theorem bellmanOp_apply_eq_law_of_indep (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (η : Fin d → ProbabilityMeasure ℝ)
    (i : Fin d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Fin d → Ω → ℝ) (RJ : Ω → ℝ × Fin d) (hG : ∀ j, HasLaw (G j) (η j : Measure ℝ) P)
    (hRJ : HasLaw RJ (pairLaw i : Measure (ℝ × Fin d)) P) (hind : IndepFun RJ (fun ω j ↦ G j ω) P) :
    P.map (fun ω ↦ (RJ ω).1 + γ * G (RJ ω).2 ω) = (bellmanOp γ pairLaw η i : Measure ℝ) :=
  bellmanOp_apply_eq_law_of_forall_indepFun γ pairLaw η i P G RJ hG hRJ fun j ↦
    hind.comp measurable_id (measurable_pi_apply j)

/-- `HasLaw` form of independence invariance for `bellmanOp`. -/
lemma hasLaw_bellmanOp_of_indep (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (η : Fin d → ProbabilityMeasure ℝ)
    (i : Fin d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Fin d → Ω → ℝ) (RJ : Ω → ℝ × Fin d) (hG : ∀ j, HasLaw (G j) (η j : Measure ℝ) P)
    (hRJ : HasLaw RJ (pairLaw i : Measure (ℝ × Fin d)) P) (hind : IndepFun RJ (fun ω j ↦ G j ω) P) :
    HasLaw (fun ω ↦ (RJ ω).1 + γ * G (RJ ω).2 ω) (bellmanOp γ pairLaw η i : Measure ℝ) P :=
  ⟨aemeasurable_bellman_eval γ P G RJ (fun j ↦ (hG j).aemeasurable) hRJ.aemeasurable,
    bellmanOp_apply_eq_law_of_indep γ pairLaw η i P G RJ hG hRJ hind⟩

/-- Cumulative distribution function formula for `bellmanOp γ pairLaw η i` when `0 < γ`. -/
theorem cdf_bellmanOp {γ : ℝ} (hγ : 0 < γ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (η : Fin d → ProbabilityMeasure ℝ)
    (i : Fin d) (x : ℝ) : cdf (bellmanOp γ pairLaw η i : Measure ℝ) x =
      ∑ j : Fin d, (transProb pairLaw i j : ℝ) *
        ∫ r : ℝ, cdf (η j : Measure ℝ) ((x - r) / γ) ∂(condRewardLaw pairLaw i j : Measure ℝ) := by
  rw [cdf_eq_real, Measure.real, bellmanOp_apply_measurableSet γ pairLaw η i measurableSet_Iic,
    ENNReal.toReal_sum (fun j _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top
      (lt_of_le_of_lt (lintegral_mono fun _ ↦ measure_mono (Set.subset_univ _)) (by simp)).ne)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; congr 1
  have h_eq : (fun r : ℝ ↦ (affinePushforward r γ (η j) : Measure ℝ) (Set.Iic x)) =
      fun r : ℝ ↦ ENNReal.ofReal (cdf (η j : Measure ℝ) ((x - r) / γ)) := by
    ext r; rw [← cdf_affinePushforward r hγ (η j) x, ofReal_cdf]
  rw [h_eq, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun r ↦ cdf_nonneg _ _)
    ((monotone_cdf _).measurable.comp
      (by fun_prop : Measurable fun r : ℝ ↦ (x - r) / γ)).aestronglyMeasurable]

/-- On a given probability space `(Ω, P)` carrying `G` and `RJ` with `HasLaw` and `IndepFun`,
`η` is a fixed point of `bellmanOp γ pairLaw` if and only if `G_i =_d R_i + γ * G_{J_i}` for
every `i`. -/
theorem fixedPoint_iff_identDistrib_of_indep (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (η : Fin d → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Fin d → Ω → ℝ) (RJ : Fin d → Ω → ℝ × Fin d) (hG : ∀ j, HasLaw (G j) (η j : Measure ℝ) P)
    (hRJ : ∀ i, HasLaw (RJ i) (pairLaw i : Measure (ℝ × Fin d)) P)
    (hind : ∀ i, IndepFun (RJ i) (fun ω j ↦ G j ω) P) :
    bellmanOp γ pairLaw η = η ↔
      ∀ i, IdentDistrib (G i) (fun ω ↦ (RJ i ω).1 + γ * G (RJ i ω).2 ω) P P := by
  constructor
  · intro hfix i
    have hlaw := hasLaw_bellmanOp_of_indep γ pairLaw η i P G (RJ i) hG (hRJ i) (hind i)
    rw [hfix] at hlaw; exact (hG i).identDistrib hlaw
  · intro hid; ext1 i; apply ProbabilityMeasure.toMeasure_injective
    rw [← (hG i).map_eq, (hid i).map_eq,
      bellmanOp_apply_eq_law_of_indep γ pairLaw η i P G (RJ i) hG (hRJ i) (hind i)]

/-- Coordinate type family `Option (Fin d) → Type` for joint independence of `(R_i, J_i)` and
`(G_0, ..., G_{d-1})`. -/
def BellmanRVType (d : ℕ) : Option (Fin d) → Type
  | none => ℝ × Fin d
  | some _ => ℝ

/-- Measurable space instance on `BellmanRVType d k`. -/
instance instMeasurableSpaceBellmanRVType (d : ℕ) (k : Option (Fin d)) :
    MeasurableSpace (BellmanRVType d k) :=
  match k with
  | none => Prod.instMeasurableSpace
  | some _ => Real.measurableSpace

/-- Joint random-variable family `(R_i, J_i)` at `none` and `G_j` at `some j`. -/
def bellmanRVFamily {Ω : Type*} (rj : Ω → ℝ × Fin d) (G : Fin d → Ω → ℝ) :
    ∀ k : Option (Fin d), Ω → BellmanRVType d k
  | none => rj
  | some j => G j

/-- Equivalence between the operator fixed-point equation `bellmanOp γ pairLaw η = η` and the
distributional Bellman system `G_i =_d R_i + γ * G_{J_i}` (`i : Fin d`) with independent
`G_0, ..., G_{d-1}, (R_i, J_i)`. -/
theorem fixedPoint_iff_distributional_system (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (η : Fin d → ProbabilityMeasure ℝ) :
    bellmanOp γ pairLaw η = η ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (G : Fin d → Ω → ℝ) (RJ : Fin d → Ω → ℝ × Fin d),
        (∀ j, HasLaw (G j) (η j : Measure ℝ) P) ∧
        (∀ i, HasLaw (RJ i) (pairLaw i : Measure (ℝ × Fin d)) P) ∧
        (∀ i, iIndepFun (bellmanRVFamily (RJ i) G) P) ∧
        (∀ i, IdentDistrib (G i) (fun ω ↦ (RJ i ω).1 + γ * G (RJ i ω).2 ω) P P) := by
  constructor
  · intro hfix
    let Ω : Type := (Fin d → ℝ × Fin d) × (Fin d → ℝ)
    let P₁ : Measure (Fin d → ℝ × Fin d) := Measure.pi fun i ↦ (pairLaw i : Measure (ℝ × Fin d))
    let P₂ : Measure (Fin d → ℝ) := Measure.pi fun j ↦ (η j : Measure ℝ)
    let P : Measure Ω := P₁.prod P₂
    let RJ : Fin d → Ω → ℝ × Fin d := fun i ω ↦ ω.1 i
    let G : Fin d → Ω → ℝ := fun j ω ↦ ω.2 j
    have hG' : ∀ j, HasLaw (G j) (η j : Measure ℝ) P := fun j ↦
      ⟨((measurable_pi_apply j).comp measurable_snd).aemeasurable, by
        change (P₁.prod P₂).map (Function.eval j ∘ Prod.snd) = _
        rw [← Measure.map_map (measurable_pi_apply j) measurable_snd, Measure.map_snd_prod,
          measure_univ, one_smul, (measurePreserving_eval (fun k ↦ (η k : Measure ℝ)) j).map_eq]⟩
    have hRJ' : ∀ i, HasLaw (RJ i) (pairLaw i : Measure (ℝ × Fin d)) P := fun i ↦
      ⟨((measurable_pi_apply i).comp measurable_fst).aemeasurable, by
        change (P₁.prod P₂).map (Function.eval i ∘ Prod.fst) = _
        rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
          measure_univ, one_smul,
          (measurePreserving_eval (fun k ↦ (pairLaw k : Measure (ℝ × Fin d))) i).map_eq]⟩
    refine ⟨Ω, inferInstance, P, inferInstance, G, RJ, hG', hRJ', ?_, ?_⟩
    · intro i
      let μ : ∀ k : Option (Fin d), Measure (BellmanRVType d k)
        | none => (pairLaw i : Measure (ℝ × Fin d))
        | some j => (η j : Measure ℝ)
      have hprob : ∀ k : Option (Fin d), IsProbabilityMeasure (μ k)
        | none => (pairLaw i).prop
        | some j => (η j).prop
      have hmeas : ∀ k : Option (Fin d), AEMeasurable (bellmanRVFamily (RJ i) G k) P := by
        rintro (_ | j); exacts [(hRJ' i).aemeasurable, (hG' j).aemeasurable]
      rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
      let pair : Ω → ((j : Fin d) → BellmanRVType d (some j)) × BellmanRVType d none :=
        fun ω ↦ (ω.2, ω.1 i)
      have h_factor : (fun ω (k : Option (Fin d)) ↦ bellmanRVFamily (RJ i) G k ω) =
          (MeasurableEquiv.piOptionEquivProd (BellmanRVType d)).symm ∘ pair := by
        ext ω (_ | j) <;> rfl
      have hmeas_pair : Measurable pair :=
        measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)
      have h_pair_map : P.map pair = (Measure.pi fun j : Fin d ↦ μ (some j)).prod (μ none) := by
        change (P₁.prod P₂).map (Prod.map id (Function.eval i) ∘ Prod.swap) =
          P₂.prod (pairLaw i : Measure (ℝ × Fin d))
        rw [← Measure.map_map (measurable_id.prodMap (measurable_pi_apply i)) measurable_swap,
          Measure.prod_swap, ← Measure.map_prod_map P₂ P₁ measurable_id (measurable_pi_apply i),
          Measure.map_id,
          (measurePreserving_eval (fun k ↦ (pairLaw k : Measure (ℝ × Fin d))) i).map_eq]
      rw [h_factor, ← Measure.map_map
          (MeasurableEquiv.piOptionEquivProd (BellmanRVType d)).symm.measurable hmeas_pair,
        h_pair_map, Measure.pi_map_piOptionEquivProd μ]
      congr 1; funext k; cases k with
      | none => exact (hRJ' i).map_eq.symm
      | some j => exact (hG' j).map_eq.symm
    · intro i
      have hind' : IndepFun (RJ i) (fun ω j ↦ G j ω) P :=
        (indepFun_prod measurable_id measurable_id).comp (measurable_pi_apply i) measurable_id
      have hlaw := hasLaw_bellmanOp_of_indep γ pairLaw η i P G (RJ i) hG' (hRJ' i) hind'
      rw [hfix] at hlaw; exact (hG' i).identDistrib hlaw
  · rintro ⟨Ω, _, P, _, G, RJ, hG, hRJ, hind, hid⟩
    refine (fixedPoint_iff_identDistrib_of_indep γ pairLaw η P G RJ hG hRJ fun i ↦ ?_).mpr hid
    have hmeas : ∀ k : Option (Fin d), AEMeasurable (bellmanRVFamily (RJ i) G k) P := by
      rintro (_ | j); exacts [(hRJ i).aemeasurable, (hG j).aemeasurable]
    let S₀ : Finset (Option (Fin d)) := {none}
    let S₁ : Finset (Option (Fin d)) := Finset.univ.image some
    exact ((hind i).indepFun_finset₀ S₀ S₁ (by simp [S₀, S₁]) hmeas).comp
      (measurable_pi_apply (⟨none, by simp [S₀]⟩ : S₀))
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨some j, by simp [S₁]⟩ : S₁))

/-- Equivalence between the operator fixed-point equation `bellmanOp γ pairLaw η = η` and the
cumulative distribution function system when `0 < γ`. -/
theorem fixedPoint_iff_cdf_system {γ : ℝ} (hγ : 0 < γ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (η : Fin d → ProbabilityMeasure ℝ) :
    bellmanOp γ pairLaw η = η ↔ ∀ (i : Fin d) (x : ℝ), cdf (η i : Measure ℝ) x =
      ∑ j : Fin d, (transProb pairLaw i j : ℝ) *
        ∫ r : ℝ, cdf (η j : Measure ℝ) ((x - r) / γ) ∂(condRewardLaw pairLaw i j : Measure ℝ) := by
  constructor
  · intro hfix i x; rw [← cdf_bellmanOp hγ pairLaw η i x, hfix]
  · intro hcdf; ext1 i; apply ProbabilityMeasure.toMeasure_injective; apply Measure.eq_of_cdf
    ext x; rw [cdf_bellmanOp hγ pairLaw η i x, hcdf i x]

/-- Random-variable version of the cumulative distribution function fixed-point equivalence when
`0 < γ`. -/
theorem fixedPoint_iff_cdf_system_of_hasLaw {γ : ℝ} (hγ : 0 < γ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d)) (η : Fin d → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Fin d → Ω → ℝ) (hG : ∀ i, HasLaw (G i) (η i : Measure ℝ) P) :
    bellmanOp γ pairLaw η = η ↔ ∀ (i : Fin d) (x : ℝ), P.real (G i ⁻¹' Set.Iic x) =
      ∑ j : Fin d, (transProb pairLaw i j : ℝ) *
        ∫ r : ℝ, P.real (G j ⁻¹' Set.Iic ((x - r) / γ))
          ∂(condRewardLaw pairLaw i j : Measure ℝ) := by
  have hcdf : ∀ k y, cdf (η k : Measure ℝ) y = P.real (G k ⁻¹' Set.Iic y) := fun k y ↦ by
    rw [← (hG k).map_eq, Measure.cdf_map P (G k) (hG k).aemeasurable y]
  simp_rw [← hcdf]; exact fixedPoint_iff_cdf_system hγ pairLaw η

end GeneralDim


end GeneralBellmanOp

end Papers.arxiv_2202_00081
