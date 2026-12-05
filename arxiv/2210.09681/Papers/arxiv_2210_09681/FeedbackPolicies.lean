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

import Mathlib.Probability.Independence.InfinitePi

/-!
# Piggybacked Feedback Causal Policies and Joint Source-Channel Filtration

Formalizes piggybacked 1-bit transition feedback causal policies (`FeedbackCausalPolicy N`),
trajectory processes (`obsFeedbackOutcome`, `obsFeedbackHistory`, `feedbackLastReceptionTime`,
`feedbackAoiiRV`, `feedbackStageCost`, `feedbackReceptionCount`), embedding of `CausalPolicy N`,
and the natural joint filtration `sourceChannelFiltration N` with channel independence and Markov
property on `SourceChannelSpace N` for Kriouile and Assaad, *"Minimizing the Age of Incorrect
Information for Unknown Markovian Source"* (`arXiv:2210.09681v1`).

## Main declarations

- **Feedback causal policies & trajectory processes**:
  `FeedbackCausalPolicy`, `histLastReception`, `obsFeedbackOutcome`, `obsFeedbackHistory`,
  `feedbackLastReceptionTime`, `feedbackMonitorEstimate`, `feedbackLastCorrectTime`,
  `feedbackAoiiRV`, `feedbackStageCost`, `feedbackReceptionCount`,
  `CausalPolicy.toFeedbackCausalPolicy`.
- **Joint filtration, prefix congruence, and channel independence**:
  `sourceChannelFiltration`, `prefixJoint`, `extendPrefix`, `extendPrefix_eq`,
  `obsFeedbackOutcome_congr`, `feedbackLastReceptionTime_congr`,
  `measurable_sourceState_filtration`, `measurable_channelGood_filtration`,
  `measurable_comp_obsFeedbackHistory_filtration`, `measurableSet_obsFeedbackHistory_eq`,
  `measurable_obsFeedbackOutcome_isSome`, `measurable_feedbackLastReceptionTime`,
  `measurable_feedbackAoiiRV`, `measure_inter_channelGood_succ_of_filtration`,
  `indep_channelGood_succ_sourceChannelFiltration`, `hasLaw_channelGood_jointMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

/-! ### Section 1: Piggybacked Feedback Causal Policies and Trajectories -/

section FeedbackPolicies

/-- Causal scheduling policy with piggybacked 1-bit transition feedback from the previous
reception epoch (`Algorithm 2`). -/
@[ext]
structure FeedbackCausalPolicy (N : ℕ) where
  /-- Scheduling decision at slot `t` given feedback outcomes `Fin t → Option (Fin N × Bool)`. -/
  act : (t : ℕ) → (Fin t → Option (Fin N × Bool)) → Bool

/-- Most recent reception index in `Fin (t + 1) → Option (Fin N × Bool)`. -/
def histLastReception {N : ℕ} (t : ℕ) (hist : Fin (t + 1) → Option (Fin N × Bool)) : ℕ :=
  (Finset.univ : Finset (Fin (t + 1))).sup fun i ↦ if (hist i).isSome then i.1 else 0

theorem histLastReception_def {N : ℕ} (t : ℕ) (hist : Fin (t + 1) → Option (Fin N × Bool)) :
    histLastReception t hist =
      (Finset.univ : Finset (Fin (t + 1))).sup fun i ↦ if (hist i).isSome then i.1 else 0 := by
  rfl

theorem histLastReception_le {N : ℕ} (t : ℕ) (hist : Fin (t + 1) → Option (Fin N × Bool)) :
    histLastReception t hist ≤ t := by
  rw [histLastReception_def]
  exact Finset.sup_le fun i _ ↦ by split_ifs; exacts [Nat.lt_succ_iff.mp i.2, Nat.zero_le t]

/-- Reception outcome at slot `t` under `φ : FeedbackCausalPolicy N`, carrying `(X(t), p(t_{i-1}))`
upon successful reception. -/
def obsFeedbackOutcome {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N) (c : ℕ → Bool) :
    ℕ → Option (Fin N × Bool)
  | 0 => some (X 0, false)
  | t + 1 =>
    let hist : Fin (t + 1) → Option (Fin N × Bool) := fun i ↦ obsFeedbackOutcome φ X c i.1
    let prevRec := histLastReception t hist
    if φ.act (t + 1) hist && c (t + 1) then
      some (X (t + 1), if prevRec = 0 then false else decide (X (prevRec + 1) ≠ X prevRec))
    else none
termination_by t => t
decreasing_by exact i.2

/-- Feedback observation history `Fin t → Option (Fin N × Bool)` prior to slot `t`. -/
def obsFeedbackHistory {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N) (c : ℕ → Bool)
    (t : ℕ) : Fin t → Option (Fin N × Bool) := fun i ↦ obsFeedbackOutcome φ X c i.1

@[simp] theorem obsFeedbackOutcome_zero {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) : obsFeedbackOutcome φ X c 0 = some (X 0, false) := by rw [obsFeedbackOutcome]

@[simp] theorem obsFeedbackOutcome_succ {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) :
    obsFeedbackOutcome φ X c (t + 1) =
      let hist := obsFeedbackHistory φ X c (t + 1)
      let prevRec := histLastReception t hist
      if φ.act (t + 1) hist && c (t + 1) then
        some (X (t + 1), if prevRec = 0 then false else decide (X (prevRec + 1) ≠ X prevRec))
      else none := by rw [obsFeedbackOutcome]; rfl

@[simp] theorem obsFeedbackHistory_apply {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) (i : Fin t) :
    obsFeedbackHistory φ X c t i = obsFeedbackOutcome φ X c i.1 := by rfl

/-- Last reception timestamp `g(t)` up to slot `t` under `φ : FeedbackCausalPolicy N`. -/
def feedbackLastReceptionTime {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if φ.act (t + 1) (obsFeedbackHistory φ X c (t + 1)) && c (t + 1) then t + 1
    else feedbackLastReceptionTime φ X c t

@[simp] theorem feedbackLastReceptionTime_zero {N : ℕ} (φ : FeedbackCausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) : feedbackLastReceptionTime φ X c 0 = 0 := by rfl

@[simp] theorem feedbackLastReceptionTime_succ {N : ℕ} (φ : FeedbackCausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    feedbackLastReceptionTime φ X c (t + 1) =
      if φ.act (t + 1) (obsFeedbackHistory φ X c (t + 1)) && c (t + 1) then t + 1
      else feedbackLastReceptionTime φ X c t := by rfl

theorem feedbackLastReceptionTime_le {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) : feedbackLastReceptionTime φ X c t ≤ t := by
  induction t with
  | zero => simp
  | succ _ ih => rw [feedbackLastReceptionTime_succ]; split_ifs <;> omega

theorem histLastReception_obsFeedbackHistory {N : ℕ} (φ : FeedbackCausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    histLastReception t (obsFeedbackHistory φ X c (t + 1)) =
      feedbackLastReceptionTime φ X c t := by
  induction t with
  | zero =>
    rw [histLastReception_def, feedbackLastReceptionTime_zero,
      (Finset.univ_unique : (Finset.univ : Finset (Fin 1)) = {0}), Finset.sup_singleton]; simp
  | succ t ih =>
    rw [histLastReception_def, Fin.univ_succAbove _ (Fin.last (t + 1)), Finset.sup_cons]
    simp only [Finset.sup_map, Function.comp_def, obsFeedbackHistory_apply, Fin.val_last,
      Fin.succAboveEmb_apply, Fin.succAbove_last, Fin.val_castSucc]
    change max (if (obsFeedbackOutcome φ X c (t + 1)).isSome then t + 1 else 0)
      (histLastReception t (obsFeedbackHistory φ X c (t + 1))) = _
    rw [ih, feedbackLastReceptionTime_succ, obsFeedbackOutcome_succ]
    cases hcond : φ.act (t + 1) (obsFeedbackHistory φ X c (t + 1)) && c (t + 1)
    · simp [hcond]
    · simp [hcond, (feedbackLastReceptionTime_le φ X c t).trans (Nat.le_succ t)]

/-- Monitor state estimate `X̂(t) = X(g(t))` under `φ : FeedbackCausalPolicy N`. -/
def feedbackMonitorEstimate {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) : Fin N := X (feedbackLastReceptionTime φ X c t)

@[simp] theorem feedbackMonitorEstimate_apply {N : ℕ} (φ : FeedbackCausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    feedbackMonitorEstimate φ X c t = X (feedbackLastReceptionTime φ X c t) := by rfl

/-- Last slot `V(t) ≤ t` at which `X(s) = X̂(t)` under `φ : FeedbackCausalPolicy N`. -/
def feedbackLastCorrectTime {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) : ℕ :=
  (Finset.range (t + 1)).sup fun s ↦ if X s = feedbackMonitorEstimate φ X c t then s else 0

theorem feedbackLastCorrectTime_def {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) :
    feedbackLastCorrectTime φ X c t =
      (Finset.range (t + 1)).sup fun s ↦ if X s = feedbackMonitorEstimate φ X c t then s else 0 :=
  by rfl

theorem feedbackLastCorrectTime_le {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) : feedbackLastCorrectTime φ X c t ≤ t := by
  rw [feedbackLastCorrectTime_def]
  exact Finset.sup_le fun s hs ↦ by
    split_ifs; exacts [Nat.lt_succ_iff.mp (Finset.mem_range.mp hs), Nat.zero_le t]

/-- Age of Incorrect Information `A(t) = t - V(t)` under `φ : FeedbackCausalPolicy N`. -/
def feedbackAoiiRV {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N) (c : ℕ → Bool)
    (t : ℕ) : ℕ := t - feedbackLastCorrectTime φ X c t

@[simp] theorem feedbackAoiiRV_apply {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) :
    feedbackAoiiRV φ X c t = t - feedbackLastCorrectTime φ X c t := by rfl

theorem feedbackAoiiRV_le_self {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) : feedbackAoiiRV φ X c t ≤ t := Nat.sub_le t _

/-- Per-slot stage cost `A^φ(t) + λ d^φ(t)` under `φ : FeedbackCausalPolicy N`. -/
def feedbackStageCost {N : ℕ} (φ : FeedbackCausalPolicy N) (lam : ℝ) (t : ℕ)
    (ω : SourceChannelSpace N) : ℝ :=
  (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
    if φ.act t (obsFeedbackHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
    then lam else 0

theorem feedbackStageCost_def {N : ℕ} (φ : FeedbackCausalPolicy N) (lam : ℝ) :
    feedbackStageCost φ lam = fun t ω ↦
      (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
        if φ.act t (obsFeedbackHistory φ (fun s ↦ sourceState N s ω)
          (fun s ↦ channelGood N s ω) t) then lam else 0 := by rfl

@[simp] theorem feedbackStageCost_apply {N : ℕ} (φ : FeedbackCausalPolicy N) (lam : ℝ) (t : ℕ)
    (ω : SourceChannelSpace N) :
    feedbackStageCost φ lam t ω =
      (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
        if φ.act t (obsFeedbackHistory φ (fun s ↦ sourceState N s ω)
          (fun s ↦ channelGood N s ω) t) then lam else 0 := by rfl

/-- Cumulative number `N(t)` of successful packet receptions during slots `1..t`
(`Definition 4`, satisfying `N(0) = 0` and `N(t_i) = i`). -/
def feedbackReceptionCount {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.Icc 1 t, if (obsFeedbackOutcome φ X c s).isSome then 1 else 0

theorem feedbackReceptionCount_def {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) : feedbackReceptionCount φ X c t =
      ∑ s ∈ Finset.Icc 1 t, if (obsFeedbackOutcome φ X c s).isSome then 1 else 0 := by rfl

@[simp] theorem feedbackReceptionCount_zero {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) : feedbackReceptionCount φ X c 0 = 0 := by simp [feedbackReceptionCount_def]

@[simp] theorem feedbackReceptionCount_succ {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) :
    feedbackReceptionCount φ X c (t + 1) =
      feedbackReceptionCount φ X c t +
        if (obsFeedbackOutcome φ X c (t + 1)).isSome then 1 else 0 := by
  rw [feedbackReceptionCount_def, feedbackReceptionCount_def,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]

/-- Canonical embedding of a plain `CausalPolicy N` into `FeedbackCausalPolicy N`. -/
def CausalPolicy.toFeedbackCausalPolicy {N : ℕ} (φ : CausalPolicy N) :
    FeedbackCausalPolicy N where
  act t hist := φ.act t fun i ↦ (hist i).map Prod.fst

@[simp] theorem CausalPolicy.toFeedbackCausalPolicy_act {N : ℕ} (φ : CausalPolicy N) (t : ℕ)
    (hist : Fin t → Option (Fin N × Bool)) :
    φ.toFeedbackCausalPolicy.act t hist = φ.act t fun i ↦ (hist i).map Prod.fst := by rfl

@[simp] theorem obsFeedbackOutcome_toFeedbackCausalPolicy_fst {N : ℕ} (φ : CausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    (obsFeedbackOutcome φ.toFeedbackCausalPolicy X c t).map Prod.fst = obsOutcome φ X c t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [obsFeedbackOutcome_succ, obsOutcome_succ]
      have hhist : (fun i : Fin (t + 1) ↦
          (obsFeedbackHistory φ.toFeedbackCausalPolicy X c (t + 1) i).map Prod.fst) =
          obsHistory φ X c (t + 1) := funext fun i ↦ ih i.1 i.2
      simp only [CausalPolicy.toFeedbackCausalPolicy_act, hhist]
      split_ifs <;> simp

@[simp] theorem feedbackLastReceptionTime_toFeedbackCausalPolicy {N : ℕ} (φ : CausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    feedbackLastReceptionTime φ.toFeedbackCausalPolicy X c t = lastReceptionTime φ X c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [feedbackLastReceptionTime_succ, lastReceptionTime_succ, ih]
    have hhist : (fun i : Fin (t + 1) ↦
        (obsFeedbackHistory φ.toFeedbackCausalPolicy X c (t + 1) i).map Prod.fst) =
        obsHistory φ X c (t + 1) :=
      funext fun i ↦ obsFeedbackOutcome_toFeedbackCausalPolicy_fst φ X c i.1
    simp only [CausalPolicy.toFeedbackCausalPolicy_act, hhist]

theorem feedbackAoiiRV_toFeedbackCausalPolicy {N : ℕ} (φ : CausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    feedbackAoiiRV φ.toFeedbackCausalPolicy X c t = aoiiRV φ X c t := by
  simp only [feedbackAoiiRV_apply, feedbackLastCorrectTime_def, feedbackMonitorEstimate_apply,
    aoiiRV_apply, lastCorrectTime_def, monitorEstimate_apply,
    feedbackLastReceptionTime_toFeedbackCausalPolicy]; rfl

end FeedbackPolicies

/-! ### Section 2: Natural Joint Filtration and Channel Independence -/

section JointFiltration

/-- Prefix projection `(X_0..X_t, c_0..c_t)` from `SourceChannelSpace N`. -/
def prefixJoint (N t : ℕ) (ω : SourceChannelSpace N) :
    (Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool) :=
  (fun i ↦ ω.1 i.1, fun i ↦ ω.2 i.1)

theorem prefixJoint_def (N t : ℕ) : prefixJoint N t =
    fun ω : SourceChannelSpace N ↦ (fun i ↦ ω.1 i.1, fun i ↦ ω.2 i.1) := by rfl

@[simp] theorem prefixJoint_apply (N t : ℕ) (ω : SourceChannelSpace N) :
    prefixJoint N t ω = (fun i ↦ ω.1 i.1, fun i ↦ ω.2 i.1) := by rfl

/-- Measurability of `prefixJoint N t`. -/
theorem measurable_prefixJoint (N t : ℕ) : Measurable (prefixJoint N t) :=
  (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd)

/-- Natural joint filtration `𝒢_t = σ(X_0, …, X_t, c_0, …, c_t)` on `SourceChannelSpace N`. -/
def sourceChannelFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (SourceChannelSpace N)) where
  seq t := MeasurableSpace.comap (prefixJoint N t) inferInstance
  mono' s t hst := by
    let res : (Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool) →
        (Fin (s + 1) → Fin N) × (Fin (s + 1) → Bool) :=
      fun p ↦ (fun i ↦ p.1 ⟨i.1, by omega⟩, fun i ↦ p.2 ⟨i.1, by omega⟩)
    dsimp only
    rw [show prefixJoint N s = res ∘ prefixJoint N t from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable res).comap_le
  le' t := (measurable_prefixJoint N t).comap_le

theorem sourceChannelFiltration_apply (N t : ℕ) :
    (sourceChannelFiltration N t : MeasurableSpace (SourceChannelSpace N)) =
      MeasurableSpace.comap (prefixJoint N t) inferInstance := by rfl

private lemma measurable_filtration_of_prefix {N t : ℕ} {α : Type*} [MeasurableSpace α]
    (f : SourceChannelSpace N → α)
    (g : (Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool) → α)
    (hfg : ∀ ω, f ω = g (prefixJoint N t ω)) : Measurable[sourceChannelFiltration N t] f :=
  (show f = g ∘ prefixJoint N t from funext hfg) ▸
    (measurable_of_countable g).comp (comap_measurable (prefixJoint N t))

/-- Extension of a finite prefix `Fin (t + 1) → α` to `ℕ → α` by clamping at `Fin.last t`. -/
def extendPrefix {α : Type*} (t : ℕ) (f : Fin (t + 1) → α) (s : ℕ) : α :=
  if hs : s < t + 1 then f ⟨s, hs⟩ else f (Fin.last t)

/-- On indices `s ≤ t`, `extendPrefix t f s` evaluates `f ⟨s, _⟩`. -/
theorem extendPrefix_eq {α : Type*} (t : ℕ) (f : Fin (t + 1) → α) {s : ℕ} (hs : s ≤ t) :
    extendPrefix t f s = f ⟨s, Nat.lt_succ_of_le hs⟩ := by
  dsimp only [extendPrefix]; exact dite_eq_left (Nat.lt_succ_of_le hs)

/-- Congruence of `obsFeedbackOutcome` when `X` and `c` agree up to `t`. -/
theorem obsFeedbackOutcome_congr {N : ℕ} (φ : FeedbackCausalPolicy N)
    {X₁ X₂ : ℕ → Fin N} {c₁ c₂ : ℕ → Bool} {t : ℕ}
    (hX : ∀ s ≤ t, X₁ s = X₂ s) (hc : ∀ s ≤ t, c₁ s = c₂ s) :
    obsFeedbackOutcome φ X₁ c₁ t = obsFeedbackOutcome φ X₂ c₂ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp [hX 0 le_rfl]
    | succ t =>
      have hhist : obsFeedbackHistory φ X₁ c₁ (t + 1) = obsFeedbackHistory φ X₂ c₂ (t + 1) :=
        funext fun i ↦ ih i.1 i.2 (fun s hs ↦ hX s (by omega)) (fun s hs ↦ hc s (by omega))
      have hprev := histLastReception_le t (obsFeedbackHistory φ X₂ c₂ (t + 1))
      simp only [obsFeedbackOutcome_succ, hhist, hc (t + 1) le_rfl, hX (t + 1) le_rfl]
      split_ifs <;> [rfl; rw [hX _ (by omega), hX _ (by omega)]; rfl]

/-- Congruence of `feedbackLastReceptionTime` when `X` and `c` agree up to `t`. -/
theorem feedbackLastReceptionTime_congr {N : ℕ} (φ : FeedbackCausalPolicy N)
    {X₁ X₂ : ℕ → Fin N} {c₁ c₂ : ℕ → Bool} {t : ℕ}
    (hX : ∀ s ≤ t, X₁ s = X₂ s) (hc : ∀ s ≤ t, c₁ s = c₂ s) :
    feedbackLastReceptionTime φ X₁ c₁ t = feedbackLastReceptionTime φ X₂ c₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [feedbackLastReceptionTime_succ, feedbackLastReceptionTime_succ,
      show obsFeedbackHistory φ X₁ c₁ (t + 1) = obsFeedbackHistory φ X₂ c₂ (t + 1) from
        funext fun i ↦ obsFeedbackOutcome_congr φ (fun s hs ↦ hX s (by omega))
          (fun s hs ↦ hc s (by omega)),
      hc (t + 1) le_rfl, ih (fun s hs ↦ hX s (by omega)) (fun s hs ↦ hc s (by omega))]

theorem measurable_sourceState_filtration {N s t : ℕ} (hst : s ≤ t) :
    Measurable[sourceChannelFiltration N t] (sourceState N s) :=
  measurable_filtration_of_prefix _ (fun p ↦ p.1 ⟨s, Nat.lt_succ_of_le hst⟩) fun _ ↦ rfl

theorem measurable_channelGood_filtration {N s t : ℕ} (hst : s ≤ t) :
    Measurable[sourceChannelFiltration N t] (channelGood N s) :=
  measurable_filtration_of_prefix _ (fun p ↦ p.2 ⟨s, Nat.lt_succ_of_le hst⟩) fun _ ↦ rfl

theorem measurable_comp_obsFeedbackHistory_filtration {N : ℕ} {α : Type*} [MeasurableSpace α]
    (φ : FeedbackCausalPolicy N) (t : ℕ) (f : (Fin (t + 1) → Option (Fin N × Bool)) → α) :
    Measurable[sourceChannelFiltration N t] (fun ω ↦
      f (obsFeedbackHistory φ (fun u ↦ sourceState N u ω)
        (fun u ↦ channelGood N u ω) (t + 1))) :=
  measurable_filtration_of_prefix _
    (fun p ↦ f (obsFeedbackHistory φ (extendPrefix t p.1) (extendPrefix t p.2) (t + 1)))
    fun ω ↦ congrArg f (funext fun i ↦ obsFeedbackOutcome_congr φ
      (fun _ hu ↦ (extendPrefix_eq t (prefixJoint N t ω).1
        (hu.trans (Nat.lt_succ_iff.mp i.2))).symm)
      (fun _ hu ↦ (extendPrefix_eq t (prefixJoint N t ω).2
        (hu.trans (Nat.lt_succ_iff.mp i.2))).symm))

theorem measurableSet_obsFeedbackHistory_eq {N : ℕ} (φ : FeedbackCausalPolicy N) (t : ℕ)
    (h : Fin (t + 1) → Option (Fin N × Bool)) :
    MeasurableSet[sourceChannelFiltration N t] {ω : SourceChannelSpace N |
      obsFeedbackHistory φ (fun u ↦ sourceState N u ω)
        (fun u ↦ channelGood N u ω) (t + 1) = h} := by
  rw [show {ω : SourceChannelSpace N | obsFeedbackHistory φ (fun u ↦ sourceState N u ω)
      (fun u ↦ channelGood N u ω) (t + 1) = h} =
      (fun ω ↦ decide (obsFeedbackHistory φ (fun u ↦ sourceState N u ω)
        (fun u ↦ channelGood N u ω) (t + 1) = h)) ⁻¹' {true} from
      Set.ext fun _ ↦ by simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
        decide_eq_true_eq]]
  exact (measurable_comp_obsFeedbackHistory_filtration φ t (fun hist ↦ decide (hist = h)))
    (measurableSet_singleton true)

theorem measurable_obsFeedbackOutcome_isSome {N : ℕ} (φ : FeedbackCausalPolicy N)
    {s t : ℕ} (hst : s ≤ t) :
    Measurable[sourceChannelFiltration N t] (fun ω ↦
      (obsFeedbackOutcome φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s).isSome) :=
  measurable_filtration_of_prefix _
    (fun p ↦ (obsFeedbackOutcome φ (extendPrefix t p.1) (extendPrefix t p.2) s).isSome)
    fun ω ↦ congrArg Option.isSome (obsFeedbackOutcome_congr φ
      (fun _ hu ↦ (extendPrefix_eq t (prefixJoint N t ω).1 (hu.trans hst)).symm)
      (fun _ hu ↦ (extendPrefix_eq t (prefixJoint N t ω).2 (hu.trans hst)).symm))

theorem measurable_feedbackLastReceptionTime {N : ℕ} (φ : FeedbackCausalPolicy N) (t : ℕ) :
    Measurable (fun ω ↦ feedbackLastReceptionTime φ
      (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) t) :=
  (measurable_filtration_of_prefix (t := t) _
    (fun p ↦ feedbackLastReceptionTime φ (extendPrefix t p.1) (extendPrefix t p.2) t) fun ω ↦
      feedbackLastReceptionTime_congr φ
        (fun _ hu ↦ (extendPrefix_eq t (prefixJoint N t ω).1 hu).symm)
        (fun _ hu ↦ (extendPrefix_eq t (prefixJoint N t ω).2 hu).symm)).mono
    ((sourceChannelFiltration N).le t) le_rfl

theorem measurable_feedbackAoiiRV {N : ℕ} (φ : FeedbackCausalPolicy N) (t : ℕ) :
    Measurable (fun ω ↦
      feedbackAoiiRV φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) t) :=
  (measurable_filtration_of_prefix (t := t) _
    (fun p ↦ feedbackAoiiRV φ (extendPrefix t p.1) (extendPrefix t p.2) t) fun ω ↦ by
      simp only [feedbackAoiiRV_apply, feedbackLastCorrectTime_def, feedbackMonitorEstimate_apply,
        sourceState_apply, channelGood_apply]
      have hg := feedbackLastReceptionTime_congr φ
        (X₁ := fun u ↦ ω.1 u) (X₂ := extendPrefix t (prefixJoint N t ω).1)
        (c₁ := fun u ↦ ω.2 u) (c₂ := extendPrefix t (prefixJoint N t ω).2)
        (fun _ hu ↦ (extendPrefix_eq t (prefixJoint N t ω).1 hu).symm)
        (fun _ hu ↦ (extendPrefix_eq t (prefixJoint N t ω).2 hu).symm)
      congr 1; refine Finset.sup_congr rfl fun s hs ↦ ?_
      have hst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hgt := feedbackLastReceptionTime_le φ (extendPrefix t (prefixJoint N t ω).1)
        (extendPrefix t (prefixJoint N t ω).2) t
      rw [hg, show ω.1 s = extendPrefix t (prefixJoint N t ω).1 s from
          (extendPrefix_eq t (prefixJoint N t ω).1 hst).symm,
        show ω.1 (feedbackLastReceptionTime φ (extendPrefix t (prefixJoint N t ω).1)
            (extendPrefix t (prefixJoint N t ω).2) t) =
          extendPrefix t (prefixJoint N t ω).1
            (feedbackLastReceptionTime φ (extendPrefix t (prefixJoint N t ω).1)
              (extendPrefix t (prefixJoint N t ω).2) t) from
          (extendPrefix_eq t (prefixJoint N t ω).1 hgt).symm]).mono
    ((sourceChannelFiltration N).le t) le_rfl

private lemma channelMeasure_prefix_inter_succ {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (t : ℕ) (u : Fin (t + 1) → Bool) (b : Bool) :
    channelMeasure ρ hρ₀ hρ₁ ({c | (fun i : Fin (t + 1) ↦ c i.1) = u} ∩ {c | c (t + 1) = b}) =
      channelMeasure ρ hρ₀ hρ₁ {c | (fun i : Fin (t + 1) ↦ c i.1) = u} *
        channelMeasure ρ hρ₀ hρ₁ {c | c (t + 1) = b} := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨ρ, hρ₀, hρ₁⟩
  have hindep := iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure true false p)
    (fun _ ↦ measurable_id)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hindep
  let sets : ℕ → Set Bool := fun k ↦ if hk : k < t + 1 then {u ⟨k, hk⟩} else {b}
  have hpre : {c : ℕ → Bool | (fun i : Fin (t + 1) ↦ c i.1) = u} =
      ⋂ k ∈ Finset.range (t + 1), (fun c : ℕ → Bool ↦ id (c k)) ⁻¹' sets k := by
    ext c; simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_iInter, Finset.mem_range,
      Set.mem_preimage, id_eq]
    refine ⟨fun h k hk ↦ ?_, fun h ⟨k, hk⟩ ↦ ?_⟩
    · dsimp only [sets]; rw [dite_eq_left hk]; exact h ⟨k, hk⟩
    · have hmem := h k hk; dsimp only [sets] at hmem; rw [dite_eq_left hk] at hmem; exact hmem
  have hpre' : ({c : ℕ → Bool | (fun i : Fin (t + 1) ↦ c i.1) = u} ∩ {c | c (t + 1) = b}) =
      ⋂ k ∈ insert (t + 1) (Finset.range (t + 1)),
        (fun c : ℕ → Bool ↦ id (c k)) ⁻¹' sets k := by
    rw [Finset.set_biInter_insert, ← hpre, Set.inter_comm]; congr 1; ext c; simp [sets]
  change (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p))
    ({c | (fun i : Fin (t + 1) ↦ c i.1) = u} ∩ {c | c (t + 1) = b}) =
    (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p))
      {c | (fun i : Fin (t + 1) ↦ c i.1) = u} *
      (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false p)) {c | c (t + 1) = b}
  rw [hpre', hindep _ (fun _ _ ↦ .of_discrete),
    Finset.prod_insert (by simp : t + 1 ∉ Finset.range (t + 1)), hpre,
    hindep _ (fun _ _ ↦ .of_discrete), mul_comm]
  congr 2; ext c; simp [sets]

/-- Exact factorization of `μ (A ∩ {channelGood N (t + 1) = b})` for any `𝒢_t`-measurable `A`. -/
theorem measure_inter_channelGood_succ_of_filtration {N : ℕ} [NeZero N]
    (μ₀ : Measure (Fin N)) {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {t : ℕ} {A : Set (SourceChannelSpace N)}
    (hA : MeasurableSet[sourceChannelFiltration N t] A) (b : Bool) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    μ (A ∩ {ω | channelGood N (t + 1) ω = b}) =
      μ A * ENNReal.ofReal (if b then ρ else 1 - ρ) := by
  classical
  intro μ; obtain ⟨S, -, rfl⟩ := hA
  let F := (Finset.univ : Finset ((Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool))).filter (· ∈ S)
  let atom : (Fin (t + 1) → Fin N) × (Fin (t + 1) → Bool) → Set (SourceChannelSpace N) :=
    fun p ↦ {X | (fun i : Fin (t + 1) ↦ X i.1) = p.1} ×ˢ
      {c | (fun i : Fin (t + 1) ↦ c i.1) = p.2}
  have hatom_meas : ∀ q, MeasurableSet (atom q) := fun q ↦
    ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton q.1)).prod
      ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton q.2))
  have hdisj : Set.PairwiseDisjoint (F : Set _) atom := fun q₁ _ q₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hdecomp : prefixJoint N t ⁻¹' S = ⋃ q ∈ F, atom q := by
    ext ⟨X, c⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, F,
      atom, Set.mem_prod, Set.mem_ofPred_eq, prefixJoint]
    exact ⟨fun h ↦ ⟨_, h, rfl, rfl⟩, fun ⟨_, hS, h1, h2⟩ ↦ h1 ▸ h2 ▸ hS⟩
  have hb_eq : channelMeasure ρ hρ₀ hρ₁ {c | c (t + 1) = b} =
      ENNReal.ofReal (if b then ρ else 1 - ρ) := by
    cases b; exacts [channelMeasure_singleton_false ρ hρ₀ hρ₁ (t + 1),
      channelMeasure_singleton_true ρ hρ₀ hρ₁ (t + 1)]
  rw [hdecomp, Set.iUnion₂_inter, measure_biUnion_finset hdisj (fun q _ ↦ hatom_meas q)]
  have hsplit : μ (⋃ q ∈ F, (atom q ∩ {ω | channelGood N (t + 1) ω = b})) =
      ∑ q ∈ F, μ (atom q ∩ {ω | channelGood N (t + 1) ω = b}) :=
    measure_biUnion_finset
      (fun q₁ h₁ q₂ h₂ hne ↦ (hdisj h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun q _ ↦
        (hatom_meas q).inter ((measurable_channelGood N (t + 1)) (measurableSet_singleton b)))
  rw [hsplit, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hinter : atom q ∩ {ω | channelGood N (t + 1) ω = b} =
      {X | (fun i : Fin (t + 1) ↦ X i.1) = q.1} ×ˢ
        ({c | (fun i : Fin (t + 1) ↦ c i.1) = q.2} ∩ {c | c (t + 1) = b}) := by
    ext ⟨X, c⟩; simp [atom, channelGood_apply, and_assoc]
  rw [hinter]; dsimp only [μ, atom]; rw [jointMeasure_def]
  rw [Measure.prod_prod, Measure.prod_prod, channelMeasure_prefix_inter_succ hρ₀ hρ₁ t q.2 b,
    hb_eq, mul_assoc]

/-- `channelGood N (t + 1)` is independent of `sourceChannelFiltration N t` under `jointMeasure`. -/
theorem indep_channelGood_succ_sourceChannelFiltration {N : ℕ} [NeZero N]
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (t : ℕ) :
    Indep (MeasurableSpace.comap (channelGood N (t + 1)) inferInstance)
      (sourceChannelFiltration N t) (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) := by
  let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  rw [Indep_iff]; rintro _ A ⟨U, _, rfl⟩ hA
  have hsingle : ∀ b : Bool, μ (channelGood N (t + 1) ⁻¹' {b} ∩ A) =
      μ (channelGood N (t + 1) ⁻¹' {b}) * μ A := fun b ↦ by
    have h1 := measure_inter_channelGood_succ_of_filtration μ₀ hp hr hpr hρ₀ hρ₁ hA b
    have h2 := measure_inter_channelGood_succ_of_filtration μ₀ hp hr hpr hρ₀ hρ₁
      (MeasurableSet.univ : MeasurableSet[sourceChannelFiltration N t] Set.univ) b
    dsimp only at h1 h2; rw [Set.univ_inter, measure_univ, one_mul] at h2
    change μ (A ∩ channelGood N (t + 1) ⁻¹' {b}) = _ at h1
    change μ (channelGood N (t + 1) ⁻¹' {b}) = _ at h2
    rw [Set.inter_comm, h1, ← h2, mul_comm]
  by_cases ht : true ∈ U <;> by_cases hf : false ∈ U
  · have hU : U = Set.univ := by ext x; cases x <;> simp [ht, hf]
    rw [hU, Set.preimage_univ, Set.univ_inter, measure_univ, one_mul]
  · rw [show U = {true} by ext x; cases x <;> simp [ht, hf]]; exact hsingle true
  · rw [show U = {false} by ext x; cases x <;> simp [ht, hf]]; exact hsingle false
  · rw [show U = ∅ by ext x; cases x <;> simp [ht, hf]]; simp

/-- `channelGood N t` has law `bernoulliMeasure true false ⟨ρ, hρ₀, hρ₁⟩` under `jointMeasure`. -/
theorem hasLaw_channelGood_jointMeasure {N : ℕ} [NeZero N]
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (t : ℕ) :
    HasLaw (channelGood N t) (bernoulliMeasure true false ⟨ρ, hρ₀, hρ₁⟩)
      (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) where
  aemeasurable := (measurable_channelGood N t).aemeasurable
  map_eq := jointMeasure_map_channelGood N μ₀ p r hp hr hpr ρ hρ₀ hρ₁ t

end JointFiltration

end Papers.arxiv_2210_09681

end
