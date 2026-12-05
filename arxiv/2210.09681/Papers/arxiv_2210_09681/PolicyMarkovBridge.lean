module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09681.ModelAndBelief
public import Papers.arxiv_2210_09681.ThresholdSteadyState

import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Stationary Markov Causal Policies and DTMC Distribution Bridge

Formalizes stationary age-index causal scheduling policies, instantaneous stage cost, and the
one-step and multi-step Markov distribution pushforward bridge on `jointMeasure` for Kriouile and
Assaad, *"Minimizing the Age of Incorrect Information for Unknown Markovian Source"*
(`arXiv:2210.09681v1`).

## Main declarations

- **Stationary Markov causal policies & stage cost**:
  `ageIndex`, `sup_obsHistory_eq_lastReceptionTime`, `policyOfActive`, `thresholdCausalPolicy`,
  `evenThresholdCausalPolicy`, `neverTransmitPolicy`, `policyStageCost`,
  `integral_policyStageCost_eq`, `integrable_act_ite`, `integrable_comp_ageIndex`.
- **DTMC distribution pushforward & trajectory law**:
  `dtmcNextDist`, `dtmcNextDist_nonneg`, `hasSum_dtmcNextDist`, `dtmcNextDist_iterate_nonneg`,
  `hasSum_dtmcNextDist_iterate`, `measureReal_obsHistory_inter_channelGood`,
  `hasSum_ageIndex_prob`, `integral_comp_ageIndex`, `ageIndex_prob_succ_of_act_eq`,
  `ageIndex_prob_add_of_act_eq`, `integral_maoiiSeq_and_act_add_of_act_eq`.

## Source correspondence

- `age_belief.tex`:
  - Section 3, Problem (8): `policyStageCost`,
    `policyOfActive`, `thresholdCausalPolicy`, `evenThresholdCausalPolicy`, `neverTransmitPolicy`,
    `integral_policyStageCost_eq`.
  - Section 3.3 & Section 5: `dtmcNextDist`, `ageIndex_prob_succ_of_act_eq`,
    `ageIndex_prob_add_of_act_eq`, `integral_maoiiSeq_and_act_add_of_act_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal ProbabilityTheory

namespace Papers.arxiv_2210_09681

/-! ### Section 1: Stationary Markov Causal Policies and Stage Cost -/

section StationaryCausalPolicies

/-- Elapsed slots `t - g(t)` since the most recent successful reception up to slot `t`. -/
def ageIndex {N : ℕ} (φ : CausalPolicy N) (t : ℕ) (ω : SourceChannelSpace N) : ℕ :=
  t - lastReceptionTime φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t

theorem ageIndex_def {N : ℕ} (φ : CausalPolicy N) : ageIndex φ = fun t ω ↦
    t - lastReceptionTime φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t := rfl

@[simp] theorem ageIndex_apply {N : ℕ} (φ : CausalPolicy N) (t : ℕ)
    (ω : SourceChannelSpace N) : ageIndex φ t ω =
      t - lastReceptionTime φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t := rfl

theorem ageIndex_zero {N : ℕ} (φ : CausalPolicy N) (ω : SourceChannelSpace N) :
    ageIndex φ 0 ω = 0 := by simp

/-- The age index at slot `t` never exceeds `t`. -/
theorem ageIndex_le {N : ℕ} (φ : CausalPolicy N) (t : ℕ) (ω : SourceChannelSpace N) :
    ageIndex φ t ω ≤ t := Nat.sub_le t _

/-- One-step evolution of `ageIndex`. -/
theorem ageIndex_succ {N : ℕ} (φ : CausalPolicy N) (t : ℕ) (ω : SourceChannelSpace N) :
    ageIndex φ (t + 1) ω = if φ.act (t + 1) (obsHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) (t + 1)) && channelGood N (t + 1) ω
      then 0 else ageIndex φ t ω + 1 := by
  have hle := lastReceptionTime_le φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t
  rw [ageIndex_apply, ageIndex_apply, lastReceptionTime_succ]; split_ifs <;> omega

@[fun_prop] theorem measurable_ageIndex {N : ℕ} (φ : CausalPolicy N) (t : ℕ) :
    Measurable (ageIndex φ t) := measurable_const.sub (measurable_lastReceptionTime φ t)

/-- Reconstructs `lastReceptionTime` at slot `t` from observation history prior to `t + 1`. -/
theorem sup_obsHistory_eq_lastReceptionTime {N : ℕ} (φ : CausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) : (Finset.univ : Finset (Fin (t + 1))).sup
      (fun i ↦ if (obsHistory φ X c (t + 1) i).isSome then i.1 else 0) =
      lastReceptionTime φ X c t := by
  induction t with
  | zero =>
    rw [(Finset.univ_unique : (Finset.univ : Finset (Fin 1)) = {0}), Finset.sup_singleton]; simp
  | succ t ih =>
    rw [Fin.univ_succAbove _ (Fin.last (t + 1)), Finset.sup_cons]
    simp only [Finset.sup_map, Function.comp_def, obsHistory_apply, Fin.val_last,
      Fin.succAboveEmb_apply, Fin.succAbove_last, Fin.val_castSucc]
    change max (if (obsOutcome φ X c (t + 1)).isSome then t + 1 else 0)
      ((Finset.univ : Finset (Fin (t + 1))).sup
        (fun i ↦ if (obsHistory φ X c (t + 1) i).isSome then i.1 else 0)) = _
    rw [ih, lastReceptionTime_succ, obsOutcome_succ]
    cases φ.act (t + 1) (obsHistory φ X c (t + 1)) && c (t + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact max_eq_right (Nat.zero_le _)
    · simp only [↓reduceIte]; exact max_eq_left ((lastReceptionTime_le φ X c t).trans t.le_succ)

/-- Stationary Markov causal scheduling policy induced by an age-index activation map `active`. -/
def policyOfActive (N : ℕ) (active : ℕ → Bool) : CausalPolicy N where
  act
    | 0, _ => active 0
    | t + 1, h => active (t - (Finset.univ : Finset (Fin (t + 1))).sup
        (fun i ↦ if (h i).isSome then i.1 else 0))

theorem policyOfActive_def (N : ℕ) (active : ℕ → Bool) : policyOfActive N active =
    { act := fun t h ↦ match t, h with
        | 0, _ => active 0
        | t + 1, h => active (t - (Finset.univ : Finset (Fin (t + 1))).sup
            (fun i ↦ if (h i).isSome then i.1 else 0)) } := rfl

@[simp] theorem policyOfActive_act_zero (N : ℕ) (active : ℕ → Bool)
    (h : Fin 0 → Option (Fin N)) : (policyOfActive N active).act 0 h = active 0 := rfl

@[simp] theorem policyOfActive_act_succ (N : ℕ) (active : ℕ → Bool) (t : ℕ)
    (h : Fin (t + 1) → Option (Fin N)) : (policyOfActive N active).act (t + 1) h =
      active (t - (Finset.univ : Finset (Fin (t + 1))).sup
        (fun i ↦ if (h i).isSome then i.1 else 0)) := rfl

/-- On any realization `ω`, `policyOfActive N active` at slot `t + 1` evaluates `active` at
`ageIndex (policyOfActive N active) t ω`. -/
theorem policyOfActive_act_obsHistory {N : ℕ} (active : ℕ → Bool) (t : ℕ)
    (ω : SourceChannelSpace N) : (policyOfActive N active).act (t + 1) (obsHistory
      (policyOfActive N active) (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω)
      (t + 1)) = active (ageIndex (policyOfActive N active) t ω) := by
  rw [policyOfActive_act_succ, sup_obsHistory_eq_lastReceptionTime, ageIndex_apply]

/-- Causal scheduling policy that transmits whenever the age index is at least `n`. -/
def thresholdCausalPolicy (N n : ℕ) : CausalPolicy N :=
  policyOfActive N (fun k ↦ decide (n ≤ k))

theorem thresholdCausalPolicy_def (N n : ℕ) :
    thresholdCausalPolicy N n = policyOfActive N (fun k ↦ decide (n ≤ k)) := rfl

@[simp] theorem thresholdCausalPolicy_act_zero (N n : ℕ) (h : Fin 0 → Option (Fin N)) :
    (thresholdCausalPolicy N n).act 0 h = decide (n ≤ 0) := rfl

/-- Causal scheduling policy for even threshold `2 * k` in the oscillating volatile regime. -/
def evenThresholdCausalPolicy (N k : ℕ) : CausalPolicy N :=
  policyOfActive N (fun m ↦ decide (2 * k ≤ m ∨ m % 2 = 1))

theorem evenThresholdCausalPolicy_def (N k : ℕ) : evenThresholdCausalPolicy N k =
    policyOfActive N (fun m ↦ decide (2 * k ≤ m ∨ m % 2 = 1)) := rfl

@[simp] theorem evenThresholdCausalPolicy_act_zero (N k : ℕ) (h : Fin 0 → Option (Fin N)) :
    (evenThresholdCausalPolicy N k).act 0 h = decide (k = 0) := by
  simp [evenThresholdCausalPolicy]

/-- Causal scheduling policy that never transmits (`infinite` threshold). -/
def neverTransmitPolicy (N : ℕ) : CausalPolicy N := policyOfActive N (fun _ ↦ false)

theorem neverTransmitPolicy_def (N : ℕ) :
    neverTransmitPolicy N = policyOfActive N (fun _ ↦ false) := rfl

@[simp] theorem neverTransmitPolicy_act (N t : ℕ) (h : Fin t → Option (Fin N)) :
    (neverTransmitPolicy N).act t h = false := by cases t <;> rfl

@[simp] theorem lastReceptionTime_neverTransmitPolicy {N : ℕ} (X : ℕ → Fin N) (c : ℕ → Bool)
    (t : ℕ) : lastReceptionTime (neverTransmitPolicy N) X c t = 0 := by
  induction t with | zero => rfl | succ _ ih => simp [ih]

theorem ageIndex_neverTransmitPolicy {N : ℕ} (t : ℕ) (ω : SourceChannelSpace N) :
    ageIndex (neverTransmitPolicy N) t ω = t := by simp

/-- Instantaneous scheduling penalty `A(t) + λ d(t)` at slot `t` under causal policy `φ`. -/
def policyStageCost {N : ℕ} (φ : CausalPolicy N) (lam : ℝ) (t : ℕ)
    (ω : SourceChannelSpace N) : ℝ :=
  (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
    if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
    then lam else 0

theorem policyStageCost_def {N : ℕ} (φ : CausalPolicy N) (lam : ℝ) : policyStageCost φ lam =
    fun t ω ↦ (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
      if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
      then lam else 0 := rfl

@[simp] theorem policyStageCost_apply {N : ℕ} (φ : CausalPolicy N) (lam : ℝ) (t : ℕ)
    (ω : SourceChannelSpace N) : policyStageCost φ lam t ω =
      (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
        if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
        then lam else 0 := rfl

private lemma measurable_policyAct {N : ℕ} (φ : CausalPolicy N) (t : ℕ) :
    Measurable (fun ω : SourceChannelSpace N ↦
      φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)) := by
  cases t with
  | zero =>
    rw [show (fun ω : SourceChannelSpace N ↦ φ.act 0
        (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) 0)) =
        fun _ ↦ φ.act 0 (fun i : Fin 0 ↦ Fin.elim0 i) from
      funext fun _ ↦ congrArg (φ.act 0) (funext fun i ↦ Fin.elim0 i)]
    exact measurable_const
  | succ s =>
    refine measurable_to_countable' fun b ↦ ?_
    rw [show (fun ω : SourceChannelSpace N ↦ φ.act (s + 1)
        (obsHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s + 1))) ⁻¹' {b} =
        ⋃ h ∈ (Finset.univ : Finset (Fin (s + 1) → Option (Fin N))).filter
          (fun h ↦ φ.act (s + 1) h = b), {ω | obsHistory φ (fun u ↦ sourceState N u ω)
            (fun u ↦ channelGood N u ω) (s + 1) = h} from Set.ext fun ω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hh, rfl⟩ ↦ hh⟩]
    exact Finset.measurableSet_biUnion _ fun h _ ↦ measurableSet_obsHistory_eq φ s h

/-- The binary transmission-cost indicator `(if φ.act t ... then lam else 0)` is integrable under
any finite measure `μ`. -/
theorem integrable_act_ite {N : ℕ} {μ : Measure (SourceChannelSpace N)}
    [IsFiniteMeasure μ] (φ : CausalPolicy N) (lam : ℝ) (t : ℕ) :
    Integrable (fun ω ↦ if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t) then lam else 0) μ :=
  Integrable.of_bound ((measurable_of_countable (fun b : Bool ↦ if b then lam else 0)).comp
    (measurable_policyAct φ t)).aestronglyMeasurable |lam| (ae_of_all μ fun ω ↦ by
      cases φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t) <;>
        simp)

/-- Any function of `ageIndex φ t` is integrable under any finite measure `μ` because
`ageIndex φ t ω ≤ t`. -/
theorem integrable_comp_ageIndex {N : ℕ} {μ : Measure (SourceChannelSpace N)}
    [IsFiniteMeasure μ] (φ : CausalPolicy N) (f : ℕ → ℝ) (t : ℕ) :
    Integrable (fun ω ↦ f (ageIndex φ t ω)) μ :=
  Integrable.of_bound
    ((measurable_of_countable f).comp (measurable_ageIndex φ t)).aestronglyMeasurable
    (∑ i ∈ Finset.range (t + 1), |f i|) (ae_of_all μ fun ω ↦ Finset.single_le_sum
      (fun i _ ↦ abs_nonneg (f i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le (ageIndex_le φ t ω))))

/-- Expected stage cost at slot `t` decomposes into expected MAoII plus transmission penalty. -/
theorem integral_policyStageCost_eq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : CausalPolicy N) (lam : ℝ) (t : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    ∫ ω, policyStageCost φ lam t ω ∂μ = ∫ ω, maoiiSeq N p r (ageIndex φ t ω) ∂μ +
      ∫ ω, (if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) t) then lam else 0) ∂μ := by
  intro μ
  have haoii_int : Integrable (fun ω ↦
      (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ)) μ :=
    Integrable.of_bound ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_aoiiRV φ t)).aestronglyMeasurable (t : ℝ) (ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (aoiiRV_le_self _ _ _ t))
  exact (integral_add haoii_int (integrable_act_ite φ lam t)).trans
    (congrArg (· + _) (integral_aoiiRV_eq_maoiiSeq N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t))

end StationaryCausalPolicies

/-! ### Section 2: DTMC Distribution Pushforward and One-Step Trajectory Law -/

section DTMCPushforward

/-- One-step distribution pushforward `u ↦ u P` under activation map `active` and success `ρ`. -/
def dtmcNextDist (active : ℕ → Bool) (ρ : ℝ) (u : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑' i, u i * dtmcStepProb active ρ i j

theorem dtmcNextDist_def (active : ℕ → Bool) (ρ : ℝ) :
    dtmcNextDist active ρ = fun u j ↦ ∑' i, u i * dtmcStepProb active ρ i j := rfl

@[simp] theorem dtmcNextDist_apply (active : ℕ → Bool) (ρ : ℝ) (u : ℕ → ℝ) (j : ℕ) :
    dtmcNextDist active ρ u j = ∑' i, u i * dtmcStepProb active ρ i j := rfl

theorem dtmcNextDist_zero (active : ℕ → Bool) (ρ : ℝ) (u : ℕ → ℝ) :
    dtmcNextDist active ρ u 0 = ∑' i, u i * (if active i then ρ else 0) := by
  rw [dtmcNextDist_apply]
  exact tsum_congr fun i ↦ by rw [dtmcStepProb_apply]; cases active i <;> simp

theorem dtmcNextDist_succ (active : ℕ → Bool) (ρ : ℝ) (u : ℕ → ℝ) (m : ℕ) :
    dtmcNextDist active ρ u (m + 1) = u m * (if active m then 1 - ρ else 1) :=
  tsum_mul_dtmcStepProb_succ u active ρ m

/-- Pushforward preserves nonnegativity when `0 ≤ ρ ≤ 1`. -/
theorem dtmcNextDist_nonneg {active : ℕ → Bool} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (j : ℕ) : 0 ≤ dtmcNextDist active ρ u j :=
  tsum_nonneg fun i ↦ mul_nonneg (hu i) (dtmcStepProb_nonneg hρ₀ hρ₁ i j)

/-- Pushforward preserves unit total probability mass when `0 ≤ ρ ≤ 1`. -/
theorem hasSum_dtmcNextDist {active : ℕ → Bool} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {u : ℕ → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : HasSum u 1) :
    HasSum (dtmcNextDist active ρ u) 1 := by
  let g₀ : ℕ → ℝ := fun i ↦ u i * (if active i then ρ else 0)
  have hg₀_sum : Summable g₀ := Summable.of_nonneg_of_le
    (fun i ↦ by dsimp [g₀]; cases active i <;> simp [mul_nonneg (hu_nn i) hρ₀])
    (fun i ↦ by
      dsimp [g₀]; split_ifs
      · exact mul_le_of_le_one_right (hu_nn i) hρ₁
      · simp [hu_nn i]) hu_sum.summable
  have htail : HasSum (fun m ↦ dtmcNextDist active ρ u (m + 1))
      (1 - dtmcNextDist active ρ u 0) := by
    rw [dtmcNextDist_zero]; convert hu_sum.sub hg₀_sum.hasSum using 1
    ext m; rw [dtmcNextDist_succ]; dsimp only [g₀]
    cases active m <;> [simp; (simp only [↓reduceIte]; ring)]
  rw [← hasSum_nat_add_iff' 1]; simpa [Finset.sum_range_one] using htail

/-- Iterated DTMC pushforward preserves nonnegativity when `0 ≤ ρ ≤ 1`. -/
theorem dtmcNextDist_iterate_nonneg {active : ℕ → Bool} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {u : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (s i : ℕ) : 0 ≤ ((dtmcNextDist active ρ)^[s] u) i := by
  induction s generalizing i with
  | zero => exact hu i
  | succ s ih => rw [Function.iterate_succ_apply']; exact dtmcNextDist_nonneg hρ₀ hρ₁ ih i

/-- Iterated DTMC pushforward preserves unit total probability mass when `0 ≤ ρ ≤ 1`. -/
theorem hasSum_dtmcNextDist_iterate {active : ℕ → Bool} {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {u : ℕ → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : HasSum u 1) (s : ℕ) :
    HasSum ((dtmcNextDist active ρ)^[s] u) 1 := by
  induction s with
  | zero => exact hu_sum
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact hasSum_dtmcNextDist hρ₀ hρ₁ (dtmcNextDist_iterate_nonneg hρ₀ hρ₁ hu_nn s) ih

private def jointPrefix (N t : ℕ) (ω : SourceChannelSpace N) :
    (Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool) :=
  (fun i ↦ sourceState N i.1 ω, fun i ↦ channelGood N i.1 ω)

private def extendFinSeq {α : Type*} (t : ℕ) (f : Fin (t + 1) → α) (s : ℕ) : α :=
  if hs : s < t + 1 then f ⟨s, hs⟩ else f ⟨t, Nat.lt_succ_self t⟩

private lemma extendFinSeq_eq {α : Type*} (t : ℕ) (f : Fin (t + 1) → α) {s : ℕ} (hs : s ≤ t) :
    extendFinSeq t f s = f ⟨s, Nat.lt_succ_of_le hs⟩ := by simp [extendFinSeq, Nat.lt_succ_of_le hs]

private lemma obsOutcome_congr_prefix {N : ℕ} (φ : CausalPolicy N) {X₁ X₂ : ℕ → Fin N}
    {c₁ c₂ : ℕ → Bool} {t : ℕ} (hX : ∀ s ≤ t, X₁ s = X₂ s) (hc : ∀ s ≤ t, c₁ s = c₂ s) :
    obsOutcome φ X₁ c₁ t = obsOutcome φ X₂ c₂ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp [hX 0 le_rfl]
    | succ t =>
      simp only [obsOutcome_succ]
      rw [show obsHistory φ X₁ c₁ (t + 1) = obsHistory φ X₂ c₂ (t + 1) from funext fun i ↦
        ih i.1 i.2 (fun s hs ↦ hX s (by omega)) (fun s hs ↦ hc s (by omega)),
        hc (t + 1) le_rfl, hX (t + 1) le_rfl]

private lemma obsHistory_eq_on_jointPrefix {N : ℕ} (φ : CausalPolicy N) (t : ℕ)
    (ω : SourceChannelSpace N) :
    obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) =
      obsHistory φ (extendFinSeq t (jointPrefix N t ω).1)
        (extendFinSeq t (jointPrefix N t ω).2) (t + 1) :=
  funext fun i ↦ obsOutcome_congr_prefix φ
    (fun s hs ↦ by
      simpa [jointPrefix] using
        (extendFinSeq_eq t (jointPrefix N t ω).1 (hs.trans (Nat.lt_succ_iff.mp i.2))).symm)
    (fun s hs ↦ by
      simpa [jointPrefix] using
        (extendFinSeq_eq t (jointPrefix N t ω).2 (hs.trans (Nat.lt_succ_iff.mp i.2))).symm)

private lemma ageIndex_eq_on_jointPrefix {N : ℕ} (φ : CausalPolicy N) (t : ℕ)
    (ω : SourceChannelSpace N) : ageIndex φ t ω = t - lastReceptionTime φ
      (extendFinSeq t (jointPrefix N t ω).1) (extendFinSeq t (jointPrefix N t ω).2) t := by
  rw [ageIndex_apply, ← sup_obsHistory_eq_lastReceptionTime, obsHistory_eq_on_jointPrefix,
    sup_obsHistory_eq_lastReceptionTime]

private lemma measure_jointPrefix_inter_channelGood {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (t : ℕ)
    (S : Set ((Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool))) (b : Bool) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    μ (jointPrefix N t ⁻¹' S ∩ {ω | channelGood N (t + 1) ω = b}) =
      μ (jointPrefix N t ⁻¹' S) * ENNReal.ofReal (if b then ρ else 1 - ρ) := by
  classical
  intro μ
  have hsingle : ∀ q : (Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool),
      μ (jointPrefix N t ⁻¹' {q} ∩ {ω | channelGood N (t + 1) ω = b}) =
        μ (jointPrefix N t ⁻¹' {q}) * ENNReal.ofReal (if b then ρ else 1 - ρ) := by
    rintro ⟨x, y⟩
    let Ex : Set (ℕ → Fin N) := ⋂ i : Fin (t + 1), (fun X : ℕ → Fin N ↦ X i.1) ⁻¹' {x i}
    let Ey : Set (ℕ → Bool) := ⋂ i : Fin (t + 1), (fun c : ℕ → Bool ↦ c i.1) ⁻¹' {y i}
    let Eb : Set (ℕ → Bool) := (fun c : ℕ → Bool ↦ c (t + 1)) ⁻¹' {b}
    have hEx : MeasurableSet Ex := .iInter fun i ↦ (measurable_pi_apply i.1) (.singleton _)
    have hEy : MeasurableSet Ey := .iInter fun i ↦ (measurable_pi_apply i.1) (.singleton _)
    have hEb : MeasurableSet Eb := (measurable_pi_apply (t + 1)) (.singleton b)
    have hpre_eq : jointPrefix N t ⁻¹' {(x, y)} = Prod.fst ⁻¹' Ex ∩ Prod.snd ⁻¹' Ey := by
      ext ω; simp [jointPrefix, Ex, Ey, Prod.ext_iff, funext_iff]
    have hchan_eq :
        {ω : SourceChannelSpace N | channelGood N (t + 1) ω = b} = Prod.snd ⁻¹' Eb := by
      ext ω; simp [Eb]
    have hind_fs := indepFun_iff_measure_inter_preimage_eq_mul.mp
      (indepFun_fst_snd_jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)
    let sets : ℕ → Set Bool := fun k ↦ if hk : k < t + 1 then {y ⟨k, hk⟩} else {b}
    have hEy_iInter : Prod.snd ⁻¹' Ey =
        ⋂ k ∈ Finset.range (t + 1), channelGood N k ⁻¹' sets k := by
      ext ω; simp only [Ey, Set.mem_preimage, Set.mem_iInter, Finset.mem_range,
        Set.mem_singleton_iff, channelGood_apply, sets]
      exact ⟨fun h k hk ↦ by simpa [hk] using h ⟨k, hk⟩, fun h ⟨k, hk⟩ ↦ by simpa [hk] using h k hk⟩
    have hEyEb_iInter : Prod.snd ⁻¹' (Ey ∩ Eb) =
        ⋂ k ∈ insert (t + 1) (Finset.range (t + 1)), channelGood N k ⁻¹' sets k := by
      ext ω; simp only [Set.preimage_inter, hEy_iInter, Finset.set_biInter_insert,
        Set.mem_inter_iff, Eb, Set.mem_preimage, Set.mem_singleton_iff, channelGood_apply, sets,
        lt_self_iff_false, ↓reduceDIte, and_comm]
    have hind_c := iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (iIndepFun_channelGood N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)
    have h3 : μ (Prod.snd ⁻¹' (Ey ∩ Eb)) =
        μ (Prod.snd ⁻¹' Ey) * μ (channelGood N (t + 1) ⁻¹' {b}) := by
      rw [hEyEb_iInter, hind_c _ fun _ _ ↦ .of_discrete,
        Finset.prod_insert Finset.notMem_range_self, hEy_iInter,
        hind_c _ fun _ _ ↦ .of_discrete, mul_comm]; congr 2; simp [sets]
    have hb_val : μ (channelGood N (t + 1) ⁻¹' {b}) = ENNReal.ofReal (if b then ρ else 1 - ρ) := by
      change μ (Prod.snd ⁻¹' Eb) = _
      rw [← Measure.map_apply measurable_snd hEb, jointMeasure_map_snd]
      cases b <;> [exact channelMeasure_singleton_false ρ hρ₀ hρ₁ (t + 1);
        exact channelMeasure_singleton_true ρ hρ₀ hρ₁ (t + 1)]
    rw [hpre_eq, hchan_eq, Set.inter_assoc, ← Set.preimage_inter,
      hind_fs Ex (Ey ∩ Eb) hEx (hEy.inter hEb), h3, hb_val, ← mul_assoc, hind_fs Ex Ey hEx hEy]
  have hmeas_pre : Measurable (jointPrefix N t) :=
    (measurable_pi_iff.mpr fun (i : Fin (t + 1)) ↦ measurable_sourceState N i.1).prodMk
      (measurable_pi_iff.mpr fun (i : Fin (t + 1)) ↦ measurable_channelGood N i.1)
  let F := Finset.univ.filter (· ∈ S)
  have hS_union : jointPrefix N t ⁻¹' S = ⋃ q ∈ F, jointPrefix N t ⁻¹' {q} := by ext ω; simp [F]
  have hdisj : Set.PairwiseDisjoint (↑F : Set _) (fun q ↦ jointPrefix N t ⁻¹' {q}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hdisj_int : Set.PairwiseDisjoint (↑F : Set _)
      (fun q ↦ jointPrefix N t ⁻¹' {q} ∩ {ω | channelGood N (t + 1) ω = b}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (h1.symm.trans h2)
  have hmeas_b : MeasurableSet {ω : SourceChannelSpace N | channelGood N (t + 1) ω = b} :=
    (measurable_channelGood N (t + 1)) (.singleton b)
  rw [hS_union, Set.iUnion₂_inter, measure_biUnion_finset hdisj_int
      fun q _ ↦ (hmeas_pre (.singleton q)).inter hmeas_b,
    measure_biUnion_finset hdisj fun q _ ↦ hmeas_pre (.singleton q), Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ hsingle q

/-- Joint probability factorization of the `(t + 1)`-slot observation history and the channel
state `channelGood N (t + 1) ω = b` under `jointMeasure`. -/
theorem measureReal_obsHistory_inter_channelGood {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : CausalPolicy N) (t : ℕ) (h : Fin (t + 1) → Option (Fin N)) (b : Bool) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    μ.real ({ω | obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h}
      ∩ {ω | channelGood N (t + 1) ω = b}) = μ.real {ω |
        obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h} *
        (if b then ρ else 1 - ρ) := by
  intro μ
  let S : Set ((Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool)) :=
    {q | obsHistory φ (extendFinSeq t q.1) (extendFinSeq t q.2) (t + 1) = h}
  have hset : {ω : SourceChannelSpace N | obsHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) (t + 1) = h} = jointPrefix N t ⁻¹' S := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, obsHistory_eq_on_jointPrefix]
  rw [hset, measureReal_def, measureReal_def,
    measure_jointPrefix_inter_channelGood μ₀ p r hp hr hpr ρ hρ₀ hρ₁ t S b,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by cases b <;> simp [hρ₀, hρ₁])]

private lemma measureReal_ageIndex_inter_channelGood {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : CausalPolicy N) (t i : ℕ) (b : Bool) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    μ.real ({ω | ageIndex φ t ω = i} ∩ {ω | channelGood N (t + 1) ω = b}) =
      μ.real {ω | ageIndex φ t ω = i} * (if b then ρ else 1 - ρ) := by
  intro μ
  let S : Set ((Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool)) :=
    {q | t - lastReceptionTime φ (extendFinSeq t q.1) (extendFinSeq t q.2) t = i}
  have hset : {ω : SourceChannelSpace N | ageIndex φ t ω = i} = jointPrefix N t ⁻¹' S := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq, ageIndex_eq_on_jointPrefix]
  rw [hset, measureReal_def, measureReal_def,
    measure_jointPrefix_inter_channelGood μ₀ p r hp hr hpr ρ hρ₀ hρ₁ t S b,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by cases b <;> simp [hρ₀, hρ₁])]

private lemma ageIndex_eq_empty_of_not_mem_range {N : ℕ} (ψ : CausalPolicy N) {t i : ℕ}
    (hi : i ∉ Finset.range (t + 1)) : {ω : SourceChannelSpace N | ageIndex ψ t ω = i} = ∅ := by
  have hgt : t < i := Nat.lt_of_not_ge fun hle ↦ hi (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have := ageIndex_le ψ t ω; omega

/-- The age-index distribution at any slot `t` sums to `1`. -/
theorem hasSum_ageIndex_prob {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (ψ : CausalPolicy N) (t : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    HasSum (fun i ↦ μ.real {ω | ageIndex ψ t ω = i}) 1 := by
  intro μ
  have hzero : ∀ i ∉ Finset.range (t + 1), μ.real {ω | ageIndex ψ t ω = i} = 0 := fun i hi ↦ by
    rw [ageIndex_eq_empty_of_not_mem_range ψ hi, measureReal_empty]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (t + 1)) : Set ℕ)
      (fun i ↦ {ω : SourceChannelSpace N | ageIndex ψ t ω = i}) :=
    fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)
  have huniv : (⋃ i ∈ Finset.range (t + 1), {ω : SourceChannelSpace N | ageIndex ψ t ω = i}) =
      Set.univ := by
    ext ω; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨ageIndex ψ t ω, Nat.lt_succ_of_le (ageIndex_le ψ t ω), rfl⟩
  have hsum : (∑ i ∈ Finset.range (t + 1), μ.real {ω | ageIndex ψ t ω = i}) = 1 := by
    rw [← measureReal_biUnion_finset hdisj
      (fun i _ ↦ (measurable_ageIndex ψ t) (.singleton i)), huniv, probReal_univ]
  exact hsum ▸ hasSum_sum_of_ne_finset_zero hzero

/-- Expectation of a function of `ageIndex ψ s` expressed against the `ageIndex` distribution. -/
theorem integral_comp_ageIndex {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (ψ : CausalPolicy N) (f : ℕ → ℝ) (s : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    ∫ ω, f (ageIndex ψ s ω) ∂μ = ∑' i, μ.real {ω | ageIndex ψ s ω = i} * f i := by
  intro μ
  have hind : ∀ ω : SourceChannelSpace N, f (ageIndex ψ s ω) =
      ∑ i ∈ Finset.range (s + 1), (ageIndex ψ s ⁻¹' {i}).indicator (fun _ ↦ f i) ω := fun ω ↦ by
    rw [Finset.sum_eq_single (ageIndex ψ s ω)]
    · simp
    · exact fun i _ hi ↦ Set.indicator_of_notMem (fun h : ageIndex ψ s ω = i ↦ hi h.symm) _
    · exact fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (ageIndex_le ψ s ω))) hm
  simp_rw [hind]
  rw [integral_finsetSum (Finset.range (s + 1))
    (f := fun i ω ↦ (ageIndex ψ s ⁻¹' {i}).indicator (fun _ ↦ f i) ω) fun i _ ↦
      (integrable_const (f i)).indicator ((measurable_ageIndex ψ s) (.singleton i))]
  have hfin : (∑ i ∈ Finset.range (s + 1),
      ∫ ω, (ageIndex ψ s ⁻¹' {i}).indicator (fun _ ↦ f i) ω ∂μ) =
      ∑ i ∈ Finset.range (s + 1), μ.real {ω | ageIndex ψ s ω = i} * f i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_indicator_const _ ((measurable_ageIndex ψ s) (.singleton i)), smul_eq_mul]; rfl
  rw [hfin, tsum_eq_sum]
  exact fun i hi ↦ by rw [ageIndex_eq_empty_of_not_mem_range ψ hi, measureReal_empty, zero_mul]

/-- Exact one-step Markov transition law of `ageIndex`. -/
theorem ageIndex_prob_succ_of_act_eq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (active : ℕ → Bool) (ψ : CausalPolicy N) (t : ℕ)
    (hact : ∀ ω, ψ.act (t + 1)
      (obsHistory ψ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1)) =
      active (ageIndex ψ t ω)) (j : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    μ.real {ω | ageIndex ψ (t + 1) ω = j} =
      dtmcNextDist active ρ (fun i ↦ μ.real {ω | ageIndex ψ t ω = i}) j := by
  classical
  intro μ
  let Cell : ℕ × Bool → Set (SourceChannelSpace N) :=
    fun p ↦ {ω | ageIndex ψ t ω = p.1} ∩ {ω | channelGood N (t + 1) ω = p.2}
  let Idx : Finset (ℕ × Bool) := (Finset.range (t + 1) ×ˢ (Finset.univ : Finset Bool)).filter
    fun p ↦ (if active p.1 && p.2 then 0 else p.1 + 1) = j
  have hdisj : Set.PairwiseDisjoint (↑Idx : Set (ℕ × Bool)) Cell :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨ha1, hc1⟩ ⟨ha2, hc2⟩ ↦
      hne (Prod.ext (ha1.symm.trans ha2) (hc1.symm.trans hc2))
  have htarget_eq :
      {ω : SourceChannelSpace N | ageIndex ψ (t + 1) ω = j} = ⋃ p ∈ Idx, Cell p := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Idx, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true, Cell]
    refine ⟨fun hj ↦ ⟨(ageIndex ψ t ω, channelGood N (t + 1) ω), ⟨Nat.lt_succ_of_le
      (ageIndex_le ψ t ω), by rwa [ageIndex_succ, hact ω] at hj⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨i, b⟩, ⟨_, hjb⟩, rfl, rfl⟩; rw [ageIndex_succ, hact ω]; exact hjb
  rw [htarget_eq, measureReal_biUnion_finset hdisj fun p _ ↦
    ((measurable_ageIndex ψ t) (.singleton p.1)).inter
      ((measurable_channelGood N (t + 1)) (.singleton p.2))]
  have hsum_prod : (∑ p ∈ Idx, μ.real (Cell p)) = ∑ i ∈ Finset.range (t + 1),
      μ.real {ω | ageIndex ψ t ω = i} * dtmcStepProb active ρ i j := by
    rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    have htrue := measureReal_ageIndex_inter_channelGood μ₀ p r hp hr hpr ρ hρ₀ hρ₁ ψ t i true
    have hfalse := measureReal_ageIndex_inter_channelGood μ₀ p r hp hr hpr ρ hρ₀ hρ₁ ψ t i false
    dsimp only [Cell]
    change (if (if active i && true then 0 else i + 1) = j then
          μ.real ({ω | ageIndex ψ t ω = i} ∩ {ω | channelGood N (t + 1) ω = true}) else 0) +
        (if (if active i && false then 0 else i + 1) = j then
          μ.real ({ω | ageIndex ψ t ω = i} ∩ {ω | channelGood N (t + 1) ω = false}) else 0) = _
    rw [htrue, hfalse, dtmcStepProb_apply]; dsimp only [μ]
    rcases eq_or_ne j 0 with rfl | hj0
    · cases active i <;> simp
    · rcases eq_or_ne j (i + 1) with rfl | hji
      · cases active i <;> [ (simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; ring);
          simp ]
      · cases active i <;> simp [hj0, Ne.symm hj0, hji, Ne.symm hji]
  rw [hsum_prod, dtmcNextDist_apply, tsum_eq_sum]
  exact fun i hi ↦ by rw [ageIndex_eq_empty_of_not_mem_range ψ hi, measureReal_empty, zero_mul]

/-- Multi-step age-index distribution evolution on `[t₀, t₀ + m]`. -/
theorem ageIndex_prob_add_of_act_eq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (active : ℕ → Bool) (ψ : CausalPolicy N) (t₀ m : ℕ)
    (hact : ∀ s, t₀ ≤ s → s < t₀ + m → ∀ ω, ψ.act (s + 1) (obsHistory ψ
      (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s + 1)) =
      active (ageIndex ψ s ω)) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    (fun j ↦ μ.real {ω | ageIndex ψ (t₀ + m) ω = j}) =
      (dtmcNextDist active ρ)^[m] (fun i ↦ μ.real {ω | ageIndex ψ t₀ ω = i}) := by
  intro μ; induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih fun s hs1 hs2 ↦ hact s hs1 (Nat.lt_succ_of_lt hs2)
    ext j; rw [Function.iterate_succ_apply', ← ih', ← Nat.add_assoc]
    exact ageIndex_prob_succ_of_act_eq μ₀ p r hp hr hpr ρ hρ₀ hρ₁ active ψ (t₀ + m)
      (hact (t₀ + m) (Nat.le_add_right t₀ m) (Nat.lt_succ_self (t₀ + m))) j

/-- Expected MAoII and next-slot transmission cost against the iterated DTMC distribution. -/
theorem integral_maoiiSeq_and_act_add_of_act_eq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (active : ℕ → Bool) (lam : ℝ) (ψ : CausalPolicy N) (t₀ m : ℕ)
    (hact : ∀ s, t₀ ≤ s → s ≤ t₀ + m → ∀ ω, ψ.act (s + 1) (obsHistory ψ
      (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s + 1)) =
      active (ageIndex ψ s ω)) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    let u := (dtmcNextDist active ρ)^[m] (fun i ↦ μ.real {ω | ageIndex ψ t₀ ω = i})
    (∫ ω, maoiiSeq N p r (ageIndex ψ (t₀ + m) ω) ∂μ = ∑' i, u i * maoiiSeq N p r i) ∧
    (∫ ω, (if ψ.act (t₀ + m + 1) (obsHistory ψ (fun u ↦ sourceState N u ω)
        (fun u ↦ channelGood N u ω) (t₀ + m + 1)) then lam else 0) ∂μ =
      ∑' i, u i * (if active i then lam else 0)) := by
  intro μ u
  have hu_eq : (fun j ↦ μ.real {ω | ageIndex ψ (t₀ + m) ω = j}) = u :=
    ageIndex_prob_add_of_act_eq μ₀ p r hp hr hpr ρ hρ₀ hρ₁ active ψ t₀ m
      fun s hs1 hs2 ↦ hact s hs1 hs2.le
  refine ⟨?_, ?_⟩
  · rw [integral_comp_ageIndex μ₀ p r hp hr hpr ρ hρ₀ hρ₁ ψ (maoiiSeq N p r) (t₀ + m)]
    exact tsum_congr fun i ↦ congrArg (· * _) (congrFun hu_eq i)
  · have hcongr : (fun ω : SourceChannelSpace N ↦ if ψ.act (t₀ + m + 1) (obsHistory ψ
        (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (t₀ + m + 1)) then lam else 0) =
        fun ω ↦ (fun i ↦ if active i then lam else 0) (ageIndex ψ (t₀ + m) ω) :=
      funext fun ω ↦ by rw [hact (t₀ + m) (Nat.le_add_right t₀ m) le_rfl ω]
    rw [hcongr, integral_comp_ageIndex μ₀ p r hp hr hpr ρ hρ₀ hρ₁ ψ
      (fun i ↦ if active i then lam else 0) (t₀ + m)]
    exact tsum_congr fun i ↦ congrArg (· * _) (congrFun hu_eq i)

end DTMCPushforward

end Papers.arxiv_2210_09681

end
