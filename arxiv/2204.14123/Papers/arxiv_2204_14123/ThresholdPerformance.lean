module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v1), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.BernoulliArrivals
public import Papers.arxiv_2204_14123.ThresholdDefs

import PaperLib.Probability.Independence.KolmogorovStrongLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Long-Term Average Expected Cost of Threshold-Based Policies

This module formalizes Theorem 2 (`theorem:thresholdperformance`, Eq. (13)) and its renewal-reward
analysis from Section VI (`sec:threshold_optimality`) and Appendix D (`appendix:theorem_2`) of
`arXiv:2204.14123v1`. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.slotThresholdAoi` and
  `Papers.arxiv_2204_14123.slotThresholdUpdate`: slot-level Age-of-Information and update
  decision trajectories induced by a Boolean arrival-indicator sequence `slots : ℕ → Bool`.
* `Papers.arxiv_2204_14123.slotPrefixReqCount`,
  `Papers.arxiv_2204_14123.slotStepCost`,
  `Papers.arxiv_2204_14123.slotPrefixCost`, and
  `Papers.arxiv_2204_14123.slotCostAtReq`: prefix arrival count, per-slot cost, prefix total
  cost, and `N`-request total cost on slot streams, together with measurability
  (`measurable_slotCostAtReq`) and equivalence with `totalCost` on `interarrivalsToSlots`.
* `Papers.arxiv_2204_14123.cycleEndPos`,
  `Papers.arxiv_2204_14123.cycleReqCount`, and
  `Papers.arxiv_2204_14123.cycleCost`: renewal-cycle end positions, per-cycle request counts,
  and per-cycle costs under `bernoulliCycleMeasure`, together with their exact expectations
  (Eqs. (27)–(34)) and uniform bounds.
* `Papers.arxiv_2204_14123.tendsto_bernoulliExpectedAvgCostN_thresholdPolicy` and
  `Papers.arxiv_2204_14123.hasBernoulliLongTermAvgCost_thresholdPolicy`: Theorem 2
  (`theorem:thresholdperformance`, Eq. (13)), establishing that for `λ ∈ (0, 1]`, `f 0 = 0`, and
  `τ ≥ 1`, the long-term average expected cost of `thresholdPolicy τ` equals
  `thresholdAvgCostFormula f p lam tau`.

## Source correspondence

* Section VI (`sec:threshold_optimality`), Theorem 2 (`theorem:thresholdperformance`), Eq. (13):
  `tendsto_bernoulliExpectedAvgCostN_thresholdPolicy`,
  `hasBernoulliLongTermAvgCost_thresholdPolicy`.
* Appendix D (`appendix:theorem_2`), Eqs. (25)–(34): `slotThresholdAoi`, `slotThresholdUpdate`,
  `slotPrefixReqCount`, `slotStepCost`, `slotPrefixCost`, `slotCostAtReq`, `cycleEndPos`,
  `cycleReqCount`, `cycleCost`, `integral_cycleReqCount`, `integral_cycleCost`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

/-! ### Cycle Block Entry Evaluation -/

private theorem cycleBlock_getElem_eq {m : ℕ} (b : Fin m → Bool) (g t : ℕ)
    (ht : t < m + g + 1) :
    (cycleBlock b g)[t]'(by simp [cycleBlock_length, ht]) =
      if h : t < m then b ⟨t, h⟩ else if t = m + g then true else false := by
  let v : Fin (m + g + 1) → Bool :=
    fun i ↦ if h : i.1 < m then b ⟨i.1, h⟩ else if i.1 = m + g then true else false
  have hmj₀ : m ≤ (⟨m + g, by omega⟩ : Fin (m + g + 1)).1 := by simp
  have hvj₀ : v ⟨m + g, by omega⟩ = true := by
    have hnot : ¬ (m + g < m) := by omega
    simp [v, hnot]
  have hmin : ∀ s : Fin (m + g + 1), m ≤ s.1 → s.1 < m + g → v s = false := by
    intro s hms hsg
    have hnot : ¬ (s.1 < m) := by omega
    have hne : s.1 ≠ m + g := by omega
    simp [v, hnot, hne]
  have hall :=
    (flattenSlots_eq_prefix_of_hit (fun _ : ℕ ↦ (b, g)) v hmj₀ hvj₀ hmin).2
      ⟨fun i ↦ by simp [v], by simp, fun k ↦ Fin.elim0 (Fin.cast (by simp) k)⟩
  have ht_len : t < (cycleBlock b g).length := by simp [cycleBlock_length, ht]
  have hhead := flattenSlots_head_lt (fun _ : ℕ ↦ (b, g)) ht_len
  have hval := hall ⟨t, ht⟩
  rw [hhead] at hval
  exact hval

/-! ### Slot-Level Threshold AoI and Update Evolution -/

/-- Post-decision Age-of-Information at the end of time-slot `t` (`0` at `t = 0`) driven by a
slot-arrival Boolean stream `slots : ℕ → Bool` (where `slots t` indicates arrival at slot `t + 1`)
under threshold `tau`. -/
def slotThresholdAoi (tau : ℕ) (slots : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    if slots t && decide (tau ≤ slotThresholdAoi tau slots t + 1) then
      0
    else
      slotThresholdAoi tau slots t + 1

/-- Update indicator at time-slot `t + 1` driven by `slots : ℕ → Bool` under threshold `tau`. -/
def slotThresholdUpdate (tau : ℕ) (slots : ℕ → Bool) (t : ℕ) : Bool :=
  slots t && decide (tau ≤ slotThresholdAoi tau slots t + 1)

@[simp]
theorem slotThresholdAoi_zero (tau : ℕ) (slots : ℕ → Bool) :
    slotThresholdAoi tau slots 0 = 0 := by rfl

theorem slotThresholdAoi_succ (tau : ℕ) (slots : ℕ → Bool) (t : ℕ) :
    slotThresholdAoi tau slots (t + 1) =
      if slotThresholdUpdate tau slots t then 0 else slotThresholdAoi tau slots t + 1 := by rfl

theorem slotThresholdUpdate_def (tau : ℕ) (slots : ℕ → Bool) (t : ℕ) :
    slotThresholdUpdate tau slots t =
      (slots t && decide (tau ≤ slotThresholdAoi tau slots t + 1)) := by rfl

private theorem slotThresholdAoi_congr (tau : ℕ) {slots₁ slots₂ : ℕ → Bool} {t : ℕ}
    (h : ∀ s < t, slots₁ s = slots₂ s) :
    slotThresholdAoi tau slots₁ t = slotThresholdAoi tau slots₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs))
    simp only [slotThresholdAoi_succ, slotThresholdUpdate_def, ih', h t (Nat.lt_succ_self t)]

private theorem slotThresholdUpdate_congr (tau : ℕ) {slots₁ slots₂ : ℕ → Bool} {t : ℕ}
    (h : ∀ s ≤ t, slots₁ s = slots₂ s) :
    slotThresholdUpdate tau slots₁ t = slotThresholdUpdate tau slots₂ t := by
  have haoi := slotThresholdAoi_congr tau (fun s hs ↦ h s (Nat.le_of_lt hs))
  simp only [slotThresholdUpdate_def, haoi, h t le_rfl]

private theorem slotThresholdAoi_shift (tau : ℕ) {slots : ℕ → Bool} {T₀ : ℕ}
    (hT₀ : slotThresholdAoi tau slots T₀ = 0) (s : ℕ) :
    slotThresholdAoi tau slots (T₀ + s) = slotThresholdAoi tau (fun t ↦ slots (T₀ + t)) s := by
  induction s with
  | zero => simpa using hT₀
  | succ s ih =>
    rw [← Nat.add_assoc, slotThresholdAoi_succ, slotThresholdAoi_succ,
      slotThresholdUpdate_def, slotThresholdUpdate_def, ih]

private theorem slotThresholdUpdate_shift (tau : ℕ) {slots : ℕ → Bool} {T₀ : ℕ}
    (hT₀ : slotThresholdAoi tau slots T₀ = 0) (s : ℕ) :
    slotThresholdUpdate tau slots (T₀ + s) =
      slotThresholdUpdate tau (fun t ↦ slots (T₀ + t)) s := by
  simp only [slotThresholdUpdate_def, slotThresholdAoi_shift tau hT₀ s]

theorem slotThresholdAoi_eq_aoi (tau : ℕ) (req : RequestStream) {slots : ℕ → Bool} {t : ℕ}
    (h : ∀ s < t, slots s = req.isArrivalTime (s + 1)) :
    slotThresholdAoi tau slots t = aoi (thresholdSchedule tau req) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs))
    rw [slotThresholdAoi_succ, slotThresholdUpdate_def, ih', h t (Nat.lt_succ_self t),
      aoi_succ, thresholdSchedule_succ, preAoi_succ]

theorem slotThresholdUpdate_eq_thresholdSchedule (tau : ℕ) (req : RequestStream)
    {slots : ℕ → Bool} {t : ℕ} (h : ∀ s ≤ t, slots s = req.isArrivalTime (s + 1)) :
    slotThresholdUpdate tau slots t = thresholdSchedule tau req (t + 1) := by
  have haoi := slotThresholdAoi_eq_aoi tau req (fun s hs ↦ h s (Nat.le_of_lt hs))
  rw [slotThresholdUpdate_def, haoi, h t le_rfl, thresholdSchedule_succ, preAoi_succ]

/-! ### Slot-Level Prefix Counts, Prefix Costs, and `N`-Request Cost -/

/-- Number of request arrivals occurring in the first `T` time-slots `1, ..., T` (indices `0, ...,
`T - 1` of `slots`). -/
def slotPrefixReqCount (slots : ℕ → Bool) (T : ℕ) : ℕ :=
  ((Finset.range T).filter (fun t ↦ slots t = true)).card

theorem slotPrefixReqCount_def (slots : ℕ → Bool) (T : ℕ) :
    slotPrefixReqCount slots T = ((Finset.range T).filter (fun t ↦ slots t = true)).card := by
  rfl

@[simp]
theorem slotPrefixReqCount_zero (slots : ℕ → Bool) :
    slotPrefixReqCount slots 0 = 0 := by
  simp [slotPrefixReqCount]

theorem slotPrefixReqCount_succ (slots : ℕ → Bool) (T : ℕ) :
    slotPrefixReqCount slots (T + 1) =
      slotPrefixReqCount slots T + if slots T then 1 else 0 := by
  unfold slotPrefixReqCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), Nat.add_comm]
  · simp

theorem slotPrefixReqCount_mono (slots : ℕ → Bool) {T₁ T₂ : ℕ} (h : T₁ ≤ T₂) :
    slotPrefixReqCount slots T₁ ≤ slotPrefixReqCount slots T₂ :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem slotPrefixReqCount_congr {slots₁ slots₂ : ℕ → Bool} {T : ℕ}
    (h : ∀ t < T, slots₁ t = slots₂ t) :
    slotPrefixReqCount slots₁ T = slotPrefixReqCount slots₂ T := by
  unfold slotPrefixReqCount
  congr 1
  apply Finset.filter_congr
  intro t ht
  rw [h t (Finset.mem_range.1 ht)]

/-- Single-slot cost contribution at index `t` (time-slot `t + 1`) under threshold `tau`. -/
def slotStepCost (tau : ℕ) (f : ℕ → ℝ) (p : ℝ) (slots : ℕ → Bool) (t : ℕ) : ℝ :=
  if slots t then
    if slotThresholdUpdate tau slots t then p else f (slotThresholdAoi tau slots (t + 1))
  else
    0

private theorem slotStepCost_congr (tau : ℕ) (f : ℕ → ℝ) (p : ℝ)
    {slots₁ slots₂ : ℕ → Bool} {t : ℕ} (h : ∀ s ≤ t, slots₁ s = slots₂ s) :
    slotStepCost tau f p slots₁ t = slotStepCost tau f p slots₂ t := by
  have hu := slotThresholdUpdate_congr tau h
  have ha := slotThresholdAoi_congr tau (fun s hs ↦ h s (Nat.le_of_lt_succ hs))
  simp only [slotStepCost, h t le_rfl, hu, ha]

private theorem slotStepCost_shift (tau : ℕ) (f : ℕ → ℝ) (p : ℝ)
    {slots : ℕ → Bool} {T₀ : ℕ} (hT₀ : slotThresholdAoi tau slots T₀ = 0) (s : ℕ) :
    slotStepCost tau f p slots (T₀ + s) =
      slotStepCost tau f p (fun t ↦ slots (T₀ + t)) s := by
  have hu := slotThresholdUpdate_shift tau hT₀ s
  have ha : slotThresholdAoi tau slots (T₀ + s + 1) =
      slotThresholdAoi tau (fun t ↦ slots (T₀ + t)) (s + 1) := by
    rw [Nat.add_assoc]
    exact slotThresholdAoi_shift tau hT₀ (s + 1)
  simp only [slotStepCost, hu, ha]

/-- Cumulative cost incurred during the first `T` time-slots `1, ..., T` under threshold `tau`. -/
def slotPrefixCost (tau : ℕ) (f : ℕ → ℝ) (p : ℝ) (slots : ℕ → Bool) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, slotStepCost tau f p slots t

@[simp]
theorem slotPrefixCost_zero (tau : ℕ) (f : ℕ → ℝ) (p : ℝ) (slots : ℕ → Bool) :
    slotPrefixCost tau f p slots 0 = 0 := by
  simp [slotPrefixCost]

theorem slotPrefixCost_succ (tau : ℕ) (f : ℕ → ℝ) (p : ℝ) (slots : ℕ → Bool) (T : ℕ) :
    slotPrefixCost tau f p slots (T + 1) =
      slotPrefixCost tau f p slots T + slotStepCost tau f p slots T := by
  simp [slotPrefixCost, Finset.sum_range_succ]

private theorem slotPrefixCost_congr (tau : ℕ) (f : ℕ → ℝ) (p : ℝ)
    {slots₁ slots₂ : ℕ → Bool} {T : ℕ} (h : ∀ t < T, slots₁ t = slots₂ t) :
    slotPrefixCost tau f p slots₁ T = slotPrefixCost tau f p slots₂ T := by
  unfold slotPrefixCost
  apply Finset.sum_congr rfl
  intro t ht
  exact slotStepCost_congr tau f p (fun s hs ↦ h s (hs.trans_lt (Finset.mem_range.1 ht)))

/-- Predicate characterizing `T` as the exact time-slot (`T ≥ 1`) of the `N`-th arrival in
`slots`. -/
private def isNthArrivalTime (slots : ℕ → Bool) (N T : ℕ) : Prop :=
  1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧ slots (T - 1) = true

private theorem isNthArrivalTime_unique {slots : ℕ → Bool} {N T₁ T₂ : ℕ} (hN : 1 ≤ N)
    (h1 : isNthArrivalTime slots N T₁) (h2 : isNthArrivalTime slots N T₂) :
    T₁ = T₂ := by
  rcases h1 with ⟨hT₁, hcnt₁, hs₁⟩
  rcases h2 with ⟨hT₂, hcnt₂, hs₂⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : T₁ ≤ T₂ - 1 := by omega
    have hcnt1 : slotPrefixReqCount slots T₁ = N := by
      have hsucc : (T₁ - 1) + 1 = T₁ := by omega
      have hc := slotPrefixReqCount_succ slots (T₁ - 1)
      rw [hsucc, hcnt₁, hs₁] at hc
      simp only [ite_true] at hc
      omega
    have hmono := slotPrefixReqCount_mono slots hle
    rw [hcnt1, hcnt₂] at hmono
    omega
  · have hle : T₂ ≤ T₁ - 1 := by omega
    have hcnt2 : slotPrefixReqCount slots T₂ = N := by
      have hsucc : (T₂ - 1) + 1 = T₂ := by omega
      have hc := slotPrefixReqCount_succ slots (T₂ - 1)
      rw [hsucc, hcnt₂, hs₂] at hc
      simp only [ite_true] at hc
      omega
    have hmono := slotPrefixReqCount_mono slots hle
    rw [hcnt2, hcnt₁] at hmono
    omega

private theorem measurableSet_isNthArrivalTime (N T : ℕ) :
    MeasurableSet {slots : ℕ → Bool | isNthArrivalTime slots N T} := by
  let restrictT : (ℕ → Bool) → (Fin T → Bool) := fun slots i ↦ slots i.1
  let P : Set (Fin T → Bool) :=
    {u | isNthArrivalTime (fun t ↦ if h : t < T then u ⟨t, h⟩ else false) N T}
  have hmeas_r : Measurable restrictT :=
    measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1)
  have hpre : {slots : ℕ → Bool | isNthArrivalTime slots N T} = restrictT ⁻¹' P := by
    ext slots
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, P, restrictT, isNthArrivalTime]
    by_cases hT1 : 1 ≤ T
    · have hlt : T - 1 < T := by omega
      have hcnt :
          slotPrefixReqCount slots (T - 1) =
            slotPrefixReqCount (fun t ↦ if h : t < T then slots t else false) (T - 1) :=
        slotPrefixReqCount_congr (fun t ht ↦ by simp [ht.trans hlt])
      simp [hT1, hlt, hcnt]
    · simp [hT1]
  rw [hpre]
  exact hmeas_r MeasurableSet.of_discrete

private theorem measurable_slotPrefixCost (tau : ℕ) (f : ℕ → ℝ) (p : ℝ) (T : ℕ) :
    Measurable (fun slots : ℕ → Bool ↦ slotPrefixCost tau f p slots T) := by
  let restrictT : (ℕ → Bool) → (Fin T → Bool) := fun slots i ↦ slots i.1
  let evalT : (Fin T → Bool) → ℝ := fun u ↦
    slotPrefixCost tau f p (fun t ↦ if h : t < T then u ⟨t, h⟩ else false) T
  have hmeas_r : Measurable restrictT :=
    measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1)
  have heq : (fun slots : ℕ → Bool ↦ slotPrefixCost tau f p slots T) = evalT ∘ restrictT := by
    funext slots
    dsimp only [Function.comp_apply, evalT, restrictT]
    exact slotPrefixCost_congr tau f p (fun t ht ↦ by simp [ht])
  rw [heq]
  exact Measurable.of_discrete.comp hmeas_r

/-- Total cost incurred up to the `N`-th request arrival in `slots` under threshold `tau`
(`0` when `N = 0` or if fewer than `N` arrivals occur). -/
noncomputable def slotCostAtReq (tau : ℕ) (f : ℕ → ℝ) (p : ℝ) (slots : ℕ → Bool) (N : ℕ) : ℝ :=
  if N = 0 then
    0
  else
    by
      classical
      exact if h : ∃ T, isNthArrivalTime slots N T then
        slotPrefixCost tau f p slots (Nat.find h)
      else
        0

@[simp]
theorem slotCostAtReq_zero (tau : ℕ) (f : ℕ → ℝ) (p : ℝ) (slots : ℕ → Bool) :
    slotCostAtReq tau f p slots 0 = 0 := by
  simp [slotCostAtReq]

private theorem slotCostAtReq_eq_of_isNthArrivalTime (tau : ℕ) (f : ℕ → ℝ) (p : ℝ)
    {slots : ℕ → Bool} {N T : ℕ} (hN : 1 ≤ N) (hT : isNthArrivalTime slots N T) :
    slotCostAtReq tau f p slots N = slotPrefixCost tau f p slots T := by
  classical
  have hN0 : N ≠ 0 := by omega
  have hex : ∃ T', isNthArrivalTime slots N T' := ⟨T, hT⟩
  have hfind : Nat.find hex = T := isNthArrivalTime_unique hN (Nat.find_spec hex) hT
  simp [slotCostAtReq, hN0, hex, hfind]

/-- `slotCostAtReq` is measurable on `(ℕ → Bool)` for every `N`. -/
theorem measurable_slotCostAtReq (tau : ℕ) (f : ℕ → ℝ) (p : ℝ) (N : ℕ) :
    Measurable (fun slots : ℕ → Bool ↦ slotCostAtReq tau f p slots N) := by
  by_cases hN0 : N = 0
  · subst hN0
    simp only [slotCostAtReq_zero]
    exact measurable_const
  · classical
    let term : ℕ → (ℕ → Bool) → ℝ := fun T slots ↦
      if isNthArrivalTime slots N T then slotPrefixCost tau f p slots T else 0
    have hmeas_term : ∀ T, Measurable (term T) := fun T ↦
      Measurable.ite (measurableSet_isNthArrivalTime N T)
        (measurable_slotPrefixCost tau f p T) measurable_const
    let F : ℕ → (ℕ → Bool) → ℝ := fun M slots ↦ ∑ T ∈ Finset.range M, term T slots
    have hmeas_F : ∀ M, Measurable (F M) := fun M ↦
      Finset.measurable_sum (Finset.range M) (fun T _ ↦ hmeas_term T)
    refine measurable_of_tendsto_metrizable hmeas_F (tendsto_pi_nhds.2 fun slots ↦ ?_)
    by_cases hex : ∃ T, isNthArrivalTime slots N T
    · obtain ⟨T₀, hT₀⟩ := hex
      have hval : slotCostAtReq tau f p slots N = slotPrefixCost tau f p slots T₀ :=
        slotCostAtReq_eq_of_isNthArrivalTime tau f p (by omega) hT₀
      rw [hval]
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_gt_atTop T₀] with M hM
      dsimp only [F, term]
      rw [Finset.sum_eq_single T₀]
      · simp [hT₀]
      · intro T _ hne
        have hnot : ¬ isNthArrivalTime slots N T :=
          fun hT ↦ hne (isNthArrivalTime_unique (by omega) hT hT₀)
        simp [hnot]
      · intro hnotMem
        exact False.elim (hnotMem (Finset.mem_range.2 hM))
    · have hval : slotCostAtReq tau f p slots N = 0 := by
        simp [slotCostAtReq, hN0, hex]
      rw [hval]
      have hzero : ∀ M, F M slots = 0 := by
        intro M
        dsimp only [F, term]
        apply Finset.sum_eq_zero
        intro T _
        have hnot : ¬ isNthArrivalTime slots N T := fun hT ↦ hex ⟨T, hT⟩
        simp [hnot]
      simp [hzero]

private theorem slotPrefixReqCount_reqStream (req : RequestStream) (N : ℕ) :
    slotPrefixReqCount (fun t ↦ req.isArrivalTime (t + 1)) (req.r N) = N := by
  unfold slotPrefixReqCount
  have himg :
      (Finset.range (req.r N)).filter (fun t ↦ req.isArrivalTime (t + 1) = true) =
        (Finset.Icc 1 N).image (fun j ↦ req.r j - 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, req.isArrivalTime_eq_true_iff,
      Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨htr, j, hj1, hjeq⟩
      have hjN : j ≤ N := req.r_le_iff.1 (hjeq ▸ Nat.succ_le_of_lt htr)
      exact ⟨j, ⟨hj1, hjN⟩, by omega⟩
    · rintro ⟨j, ⟨hj1, hjN⟩, rfl⟩
      have hr1 : 1 ≤ req.r j := req.one_le_r hj1
      have hrN : req.r j ≤ req.r N := req.r_le_iff.2 hjN
      exact ⟨by omega, j, hj1, by omega⟩
  rw [himg, Finset.card_image_of_injOn]
  · simp
  · intro i hi j hj hij
    dsimp only at hij
    have hi1 : 1 ≤ req.r i := req.one_le_r (Finset.mem_Icc.1 hi).1
    have hj1 : 1 ≤ req.r j := req.one_le_r (Finset.mem_Icc.1 hj).1
    have hreq : req.r i = req.r j := by omega
    exact req.injective hreq

private theorem slotPrefixCost_reqStream {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : ℝ)
    (tau : ℕ) (req : RequestStream) (N : ℕ) :
    slotPrefixCost tau f p (fun t ↦ req.isArrivalTime (t + 1)) (req.r N) =
      totalCost f p (thresholdSchedule tau req) req N := by
  let slots : ℕ → Bool := fun t ↦ req.isArrivalTime (t + 1)
  have hsum :
      slotPrefixCost tau f p slots (req.r N) =
        ∑ t ∈ (Finset.range (req.r N)).filter (fun t ↦ slots t = true),
          slotStepCost tau f p slots t := by
    unfold slotPrefixCost
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hs : slots t = true
    · simp [hs]
    · have hs' : slots t = false := Bool.eq_false_iff.2 hs
      simp [slotStepCost, hs']
  have himg :
      (Finset.range (req.r N)).filter (fun t ↦ slots t = true) =
        (Finset.Icc 1 N).image (fun j ↦ req.r j - 1) := by
    ext t
    simp only [slots, Finset.mem_filter, Finset.mem_range, req.isArrivalTime_eq_true_iff,
      Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨htr, j, hj1, hjeq⟩
      exact ⟨j, ⟨hj1, req.r_le_iff.1 (hjeq ▸ Nat.succ_le_of_lt htr)⟩, by omega⟩
    · rintro ⟨j, ⟨hj1, hjN⟩, rfl⟩
      have hr1 : 1 ≤ req.r j := req.one_le_r hj1
      have hrN : req.r j ≤ req.r N := req.r_le_iff.2 hjN
      exact ⟨by omega, j, hj1, by omega⟩
  rw [hsum, himg, Finset.sum_image]
  · rw [totalCost_eq_sum_requests_of_isReactiveSchedule hf0 p
      (isReactiveSchedule_thresholdSchedule tau req) N]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hr1 : 1 ≤ req.r j := req.one_le_r hj1
    have hsucc : (req.r j - 1) + 1 = req.r j := by omega
    have hs : slots (req.r j - 1) = true := by
      dsimp only [slots]
      rw [hsucc]
      exact req.isArrivalTime_r hj1
    have hu :
        slotThresholdUpdate tau slots (req.r j - 1) = thresholdSchedule tau req (req.r j) := by
      have hu' := slotThresholdUpdate_eq_thresholdSchedule tau req (slots := slots)
        (t := req.r j - 1) (fun _ _ ↦ rfl)
      rwa [hsucc] at hu'
    have ha : slotThresholdAoi tau slots ((req.r j - 1) + 1) =
        aoi (thresholdSchedule tau req) (req.r j) := by
      rw [hsucc]
      exact slotThresholdAoi_eq_aoi tau req (fun _ _ ↦ rfl)
    dsimp only [slotStepCost]
    simp only [hs, ite_true, hu, ha]
    by_cases hsched : thresholdSchedule tau req (req.r j) = true
    · simp [hsched]
    · have hsched' : thresholdSchedule tau req (req.r j) = false := Bool.eq_false_iff.2 hsched
      have haoi_pre : aoi (thresholdSchedule tau req) (req.r j) =
          preAoi (thresholdSchedule tau req) (req.r j) :=
        aoi_pos_eq_preAoi_of_not_update hsched'
      simp [hsched', haoi_pre]
  · intro i hi j hj hij
    dsimp only at hij
    have hi1 : 1 ≤ req.r i := req.one_le_r (Finset.mem_Icc.1 hi).1
    have hj1 : 1 ≤ req.r j := req.one_le_r (Finset.mem_Icc.1 hj).1
    have hreq : req.r i = req.r j := by omega
    exact req.injective hreq

/-- Evaluating `slotCostAtReq` on `interarrivalsToSlots ξ` recovers the exact `N`-request
`totalCost` of `thresholdSchedule tau` on `geometricInterarrivalStream ξ`. -/
theorem slotCostAtReq_interarrivalsToSlots {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : ℝ)
    (tau : ℕ) (ξ : ℕ → ℕ) (N : ℕ) :
    slotCostAtReq tau f p (interarrivalsToSlots ξ) N =
      totalCost f p (thresholdSchedule tau (geometricInterarrivalStream ξ))
        (geometricInterarrivalStream ξ) N := by
  let req := geometricInterarrivalStream ξ
  have hslots : interarrivalsToSlots ξ = fun t ↦ req.isArrivalTime (t + 1) :=
    funext (interarrivalsToSlots_eq_isArrivalTime ξ)
  rw [hslots]
  by_cases hN0 : N = 0
  · subst hN0
    simp
  · have hN1 : 1 ≤ N := by omega
    have hr1 : 1 ≤ req.r N := req.one_le_r hN1
    have hsucc : (req.r N - 1) + 1 = req.r N := by omega
    have harr : req.isArrivalTime (req.r N) = true := req.isArrivalTime_r hN1
    have hcnt_all := slotPrefixReqCount_reqStream req N
    have hcnt_step := slotPrefixReqCount_succ (fun t ↦ req.isArrivalTime (t + 1)) (req.r N - 1)
    rw [hsucc, hcnt_all, harr] at hcnt_step
    simp only [ite_true] at hcnt_step
    have hnth : isNthArrivalTime (fun t ↦ req.isArrivalTime (t + 1)) N (req.r N) := by
      refine ⟨hr1, by omega, ?_⟩
      dsimp only
      rwa [hsucc]
    rw [slotCostAtReq_eq_of_isNthArrivalTime tau f p hN1 hnth]
    dsimp only [req]
    exact slotPrefixCost_reqStream hf0 p tau (geometricInterarrivalStream ξ) N

/-! ### Pushforward Equivalence Between Inter-Arrival and Renewal-Cycle Measures -/

private theorem measurable_interarrivalsToSlots :
    Measurable interarrivalsToSlots := by
  refine measurable_pi_iff.2 (fun t ↦ ?_)
  let restrictT : (ℕ → ℕ) → (Fin (t + 1) → ℕ) := fun ξ i ↦ ξ i.1
  let evalT : (Fin (t + 1) → ℕ) → Bool := fun u ↦
    interarrivalsToSlots (fun i ↦ if h : i < t + 1 then u ⟨i, h⟩ else 0) t
  have hmeas_r : Measurable restrictT :=
    measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1)
  have heq : (fun ξ : ℕ → ℕ ↦ interarrivalsToSlots ξ t) = evalT ∘ restrictT := by
    funext ξ
    dsimp only [Function.comp_apply, evalT, restrictT]
    rw [interarrivalsToSlots_eq_isArrivalTime, interarrivalsToSlots_eq_isArrivalTime]
    apply isArrivalTime_geometricInterarrivalStream_congr (n := t + 1)
    · intro i hi
      simp [hi]
    · simpa using (geometricInterarrivalStream ξ).le_r (t + 1)
  rw [heq]
  exact Measurable.of_discrete.comp hmeas_r

theorem bernoulliExpectedTotalCost_thresholdPolicy_eq_cycle
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {f : ℕ → ℝ} (hf0 : f 0 = 0) (p : ℝ)
    (tau : ℕ) (N : ℕ) :
    bernoulliExpectedTotalCost lam h0.le h1 f p (thresholdPolicy tau) N =
      ∫ ω, slotCostAtReq tau f p (flattenSlots (tau - 1) ω) N
        ∂(bernoulliCycleMeasure lam h0.le h1 (tau - 1)) := by
  rw [bernoulliExpectedTotalCost_def]
  have hpath :
      (fun ξ : ℕ → ℕ ↦
        totalCost f p (thresholdPolicy tau (geometricInterarrivalStream ξ))
          (geometricInterarrivalStream ξ) N) =
        fun ξ ↦ slotCostAtReq tau f p (interarrivalsToSlots ξ) N := by
    funext ξ
    rw [thresholdPolicy_apply, slotCostAtReq_interarrivalsToSlots hf0 p tau ξ N]
  rw [hpath]
  have hmeas_cost := measurable_slotCostAtReq tau f p N
  rw [← integral_map measurable_interarrivalsToSlots.aemeasurable hmeas_cost.aestronglyMeasurable,
    map_interarrivalsToSlots_bernoulliArrivalMeasure h0 h1,
    ← map_flattenSlots_bernoulliCycleMeasure h0 h1 (tau - 1),
    integral_map (measurable_flattenSlots (tau - 1)).aemeasurable hmeas_cost.aestronglyMeasurable]

/-! ### Renewal Cycle Evaluation Across Complete Cycles -/

/-- Length `m + g + 1` of a single renewal cycle block `(b, g)`. -/
def cycleLen {m : ℕ} (c : (Fin m → Bool) × ℕ) : ℕ :=
  m + c.2 + 1

/-- Slot index at the end of the first `K` renewal cycles in `ω`. -/
def cycleEndPos (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, cycleLen (ω k)

@[simp]
theorem cycleEndPos_zero (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ) :
    cycleEndPos m ω 0 = 0 := by
  simp [cycleEndPos]

theorem cycleEndPos_succ (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ) (K : ℕ) :
    cycleEndPos m ω (K + 1) = cycleEndPos m ω K + cycleLen (ω K) := by
  simp [cycleEndPos, Finset.sum_range_succ]

private theorem cycleEndPos_succ_head (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ) (K : ℕ) :
    cycleEndPos m ω (K + 1) = cycleLen (ω 0) + cycleEndPos m (fun n ↦ ω (n + 1)) K := by
  simp [cycleEndPos, Finset.sum_range_succ', Nat.add_comm]

private theorem flattenSlots_cycleEndPos_add (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ) (K t : ℕ) :
    flattenSlots m ω (cycleEndPos m ω K + t) = flattenSlots m (fun n ↦ ω (n + K)) t := by
  induction K generalizing ω with
  | zero => simp
  | succ K ih =>
    rw [cycleEndPos_succ_head, Nat.add_assoc]
    have hlen : cycleLen (ω 0) = (cycleBlock (ω 0).1 (ω 0).2).length := by
      simp [cycleLen, cycleBlock_length]
    rw [hlen, flattenSlots_tail_add]
    simpa [Nat.add_assoc, Nat.add_comm 1 K] using ih (fun n ↦ ω (n + 1))

private theorem flattenSlots_cycleEndPos_block (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ)
    (k s : ℕ) (hs : s < cycleLen (ω k)) :
    flattenSlots m ω (cycleEndPos m ω k + s) =
      if h : s < m then (ω k).1 ⟨s, h⟩ else if s = m + (ω k).2 then true else false := by
  rw [flattenSlots_cycleEndPos_add]
  have hs_lt : s < m + (ω k).2 + 1 := hs
  have hs' :
      s < (cycleBlock ((fun n ↦ ω (n + k)) 0).1 ((fun n ↦ ω (n + k)) 0).2).length := by
    simpa [cycleBlock_length] using hs_lt
  rw [flattenSlots_head_lt (fun n ↦ ω (n +
    k)) hs', cycleBlock_getElem_eq _ _ _ (by simpa using hs_lt)]
  simp only [Nat.zero_add]

/-- Number of request arrivals occurring in a single renewal cycle `c = (b, g)`. -/
def cycleReqCount {m : ℕ} (c : (Fin m → Bool) × ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun i ↦ c.1 i = true)).card + 1

/-- Total cost incurred during a single renewal cycle `c = (b, g)` under threshold `m + 1`. -/
def cycleCost (m : ℕ) (f : ℕ → ℝ) (p : ℝ) (c : (Fin m → Bool) × ℕ) : ℝ :=
  (∑ i : Fin m, if c.1 i then f (i.1 + 1) else 0) + p

private def singleCycleSlots {m : ℕ} (c : (Fin m → Bool) × ℕ) (s : ℕ) : Bool :=
  if h : s < m then c.1 ⟨s, h⟩ else if s = m + c.2 then true else false

private theorem singleCycleSlots_aoi_le {m : ℕ} (c : (Fin m → Bool) × ℕ) {s : ℕ}
    (hs : s ≤ m + c.2) :
    slotThresholdAoi (m + 1) (singleCycleSlots c) s = s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have ih' := ih (Nat.le_of_succ_le hs)
    rw [slotThresholdAoi_succ, slotThresholdUpdate_def, ih']
    by_cases hsm : s < m
    · have hnot : ¬ (m + 1 ≤ s + 1) := by omega
      simp [hnot]
    · have hslt : s < m + c.2 := by omega
      have hne : s ≠ m + c.2 := by omega
      have hsl : singleCycleSlots c s = false := by
        simp [singleCycleSlots, hsm, hne]
      simp [hsl]

private theorem singleCycleSlots_update_end {m : ℕ} (c : (Fin m → Bool) × ℕ) :
    slotThresholdUpdate (m + 1) (singleCycleSlots c) (m + c.2) = true := by
  rw [slotThresholdUpdate_def, singleCycleSlots_aoi_le c le_rfl]
  have hnot : ¬ (m + c.2 < m) := by omega
  have hsl : singleCycleSlots c (m + c.2) = true := by
    simp [singleCycleSlots, hnot]
  have hle : m + 1 ≤ m + c.2 + 1 := by omega
  simp [hsl, hle]

private theorem singleCycleSlots_aoi_end {m : ℕ} (c : (Fin m → Bool) × ℕ) :
    slotThresholdAoi (m + 1) (singleCycleSlots c) (cycleLen c) = 0 := by
  unfold cycleLen
  rw [slotThresholdAoi_succ, singleCycleSlots_update_end]
  simp

private theorem singleCycleSlots_reqCount {m : ℕ} (c : (Fin m → Bool) × ℕ) :
    slotPrefixReqCount (singleCycleSlots c) (cycleLen c) = cycleReqCount c := by
  unfold slotPrefixReqCount cycleLen cycleReqCount
  have hsplit :
      Finset.range (m + c.2 + 1) =
        Finset.range m ∪ (Finset.Ico m (m + c.2) ∪ {m + c.2}) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
    omega
  have hd1 : Disjoint (Finset.range m) (Finset.Ico m (m + c.2) ∪ {m + c.2}) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hs1 hs2
    omega
  have hd2 : Disjoint (Finset.Ico m (m + c.2)) {m + c.2} := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Ico, Finset.mem_singleton] at hs1 hs2
    omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1),
    Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
  have hmid :
      ((Finset.Ico m (m + c.2)).filter (fun s ↦ singleCycleSlots c s = true)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs
    rw [Finset.mem_Ico] at hs
    have hnot : ¬ (s < m) := by omega
    have hne : s ≠ m + c.2 := by omega
    simp [singleCycleSlots, hnot, hne]
  have hend :
      (({m + c.2} : Finset ℕ).filter (fun s ↦ singleCycleSlots c s = true)).card = 1 := by
    have hnot : ¬ (m + c.2 < m) := by omega
    rw [Finset.filter_singleton]
    simp [singleCycleSlots, hnot]
  have hhead :
      ((Finset.range m).filter (fun s ↦ singleCycleSlots c s = true)).card =
        ((Finset.univ : Finset (Fin m)).filter (fun i ↦ c.1 i = true)).card := by
    refine Finset.card_bij (fun s hs ↦ ⟨s, Finset.mem_range.1 (Finset.mem_filter.1 hs).1⟩)
      ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsr, hst⟩ := Finset.mem_filter.1 hs
      have hsm : s < m := Finset.mem_range.1 hsr
      simp only [singleCycleSlots, hsm, dite_true] at hst
      simp [hst]
    · intro s₁ _ s₂ _ h
      simpa using congrArg Fin.val h
    · intro i hi
      refine ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 i.2, ?_⟩, rfl⟩
      simp [singleCycleSlots, i.2, (Finset.mem_filter.1 hi).2]
  rw [hhead, hmid, hend]

private theorem singleCycleSlots_stepCost_lt_m {m : ℕ} (f : ℕ → ℝ) (p : ℝ)
    (c : (Fin m → Bool) × ℕ) {s : ℕ} (hs : s < m) :
    slotStepCost (m + 1) f p (singleCycleSlots c) s =
      if c.1 ⟨s, hs⟩ then f (s + 1) else 0 := by
  have hsl : singleCycleSlots c s = c.1 ⟨s, hs⟩ := by
    simp [singleCycleSlots, hs]
  have ha_s : slotThresholdAoi (m + 1) (singleCycleSlots c) s = s :=
    singleCycleSlots_aoi_le c (by omega)
  have hu : slotThresholdUpdate (m + 1) (singleCycleSlots c) s = false := by
    rw [slotThresholdUpdate_def, ha_s]
    have hnot : ¬ (m + 1 ≤ s + 1) := by omega
    simp [hnot]
  have ha_s1 : slotThresholdAoi (m + 1) (singleCycleSlots c) (s + 1) = s + 1 :=
    singleCycleSlots_aoi_le c (by omega)
  simp [slotStepCost, hsl, hu, ha_s1]

private theorem singleCycleSlots_stepCost_mid {m : ℕ} (f : ℕ → ℝ) (p : ℝ)
    (c : (Fin m → Bool) × ℕ) {s : ℕ} (hsm : m ≤ s) (hsg : s < m + c.2) :
    slotStepCost (m + 1) f p (singleCycleSlots c) s = 0 := by
  have hnot : ¬ (s < m) := by omega
  have hne : s ≠ m + c.2 := by omega
  have hsl : singleCycleSlots c s = false := by
    simp [singleCycleSlots, hnot, hne]
  simp [slotStepCost, hsl]

private theorem singleCycleSlots_stepCost_end {m : ℕ} (f : ℕ → ℝ) (p : ℝ)
    (c : (Fin m → Bool) × ℕ) :
    slotStepCost (m + 1) f p (singleCycleSlots c) (m + c.2) = p := by
  have hnot : ¬ (m + c.2 < m) := by omega
  have hsl : singleCycleSlots c (m + c.2) = true := by
    simp [singleCycleSlots, hnot]
  simp [slotStepCost, hsl, singleCycleSlots_update_end c]

private theorem singleCycleSlots_cost {m : ℕ} (f : ℕ → ℝ) (p : ℝ) (c : (Fin m → Bool) × ℕ) :
    slotPrefixCost (m + 1) f p (singleCycleSlots c) (cycleLen c) = cycleCost m f p c := by
  unfold slotPrefixCost cycleLen cycleCost
  have hsplit :
      Finset.range (m + c.2 + 1) =
        Finset.range m ∪ (Finset.Ico m (m + c.2) ∪ {m + c.2}) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
    omega
  have hd1 : Disjoint (Finset.range m) (Finset.Ico m (m + c.2) ∪ {m + c.2}) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hs1 hs2
    omega
  have hd2 : Disjoint (Finset.Ico m (m + c.2)) {m + c.2} := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_Ico, Finset.mem_singleton] at hs1 hs2
    omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have hmid :
      ∑ s ∈ Finset.Ico m (m + c.2), slotStepCost (m + 1) f p (singleCycleSlots c) s = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_Ico] at hs
    exact singleCycleSlots_stepCost_mid f p c hs.1 hs.2
  have hhead :
      ∑ s ∈ Finset.range m, slotStepCost (m + 1) f p (singleCycleSlots c) s =
        ∑ i : Fin m, if c.1 i then f (i.1 + 1) else 0 := by
    symm
    refine Finset.sum_bij (fun (i : Fin m) (_ : i ∈ Finset.univ) ↦ i.1)
      (fun i _ ↦ Finset.mem_range.2 i.2) (fun _ _ _ _ h ↦ Fin.ext h) ?_ ?_
    · intro s hs
      exact ⟨⟨s, Finset.mem_range.1 hs⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      exact (singleCycleSlots_stepCost_lt_m f p c i.2).symm
  rw [hhead, hmid, singleCycleSlots_stepCost_end f p c, zero_add]

private theorem finset_range_add_eq_union (a b : ℕ) :
    Finset.range (a + b) = Finset.range a ∪ Finset.Ico a (a + b) := by
  ext t
  simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
  omega

/-- At the end of any number `K` of renewal cycles (`T = cycleEndPos m ω K`), the threshold AoI
resets to `0`, the cumulative arrival count equals `∑ k < K, cycleReqCount (ω k)`, and the
cumulative cost equals `∑ k < K, cycleCost m f p (ω k)`. -/
theorem flattenSlots_cycleEndPos_eval (m : ℕ) (f : ℕ → ℝ) (p : ℝ)
    (ω : ℕ → (Fin m → Bool) × ℕ) (K : ℕ) :
    slotThresholdAoi (m + 1) (flattenSlots m ω) (cycleEndPos m ω K) = 0 ∧
    slotPrefixReqCount (flattenSlots m ω) (cycleEndPos m ω K) =
      ∑ k ∈ Finset.range K, cycleReqCount (ω k) ∧
    slotPrefixCost (m + 1) f p (flattenSlots m ω) (cycleEndPos m ω K) =
      ∑ k ∈ Finset.range K, cycleCost m f p (ω k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    obtain ⟨haoiK, hreqK, hcostK⟩ := ih
    let T_K := cycleEndPos m ω K
    let L := cycleLen (ω K)
    have hcongr : ∀ s < L, flattenSlots m ω (T_K + s) = singleCycleSlots (ω K) s :=
      fun s hs ↦ flattenSlots_cycleEndPos_block m ω K s hs
    have haoi_step : slotThresholdAoi (m + 1) (flattenSlots m ω) (T_K + L) = 0 := by
      rw [slotThresholdAoi_shift (m + 1) haoiK L,
        slotThresholdAoi_congr (m + 1) hcongr]
      exact singleCycleSlots_aoi_end (ω K)
    have hreq_step :
        slotPrefixReqCount (flattenSlots m ω) (T_K + L) =
          slotPrefixReqCount (flattenSlots m ω) T_K + cycleReqCount (ω K) := by
      unfold slotPrefixReqCount
      rw [finset_range_add_eq_union, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
          (Finset.disjoint_left.2 (fun _ h1 h2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)))]
      congr 1
      have hbij :
          ((Finset.Ico T_K (T_K + L)).filter (fun t ↦ flattenSlots m ω t = true)).card =
            slotPrefixReqCount (singleCycleSlots (ω K)) L := by
        unfold slotPrefixReqCount
        refine Finset.card_bij (fun t ht ↦ t - T_K) ?_ ?_ ?_
        · intro t ht
          obtain ⟨htIco, htf⟩ := Finset.mem_filter.1 ht
          rw [Finset.mem_Ico] at htIco
          have hsub : t - T_K < L := by omega
          have hadd : T_K + (t - T_K) = t := by omega
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hsub, ?_⟩
          rw [← hcongr (t - T_K) hsub, hadd, htf]
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 ht₁).1).1
          have h2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 ht₂).1).1
          omega
        · intro s hs
          obtain ⟨hsr, hss⟩ := Finset.mem_filter.1 hs
          have hslt : s < L := Finset.mem_range.1 hsr
          refine ⟨T_K + s, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩,
            by omega⟩
          rw [hcongr s hslt, hss]
      rw [hbij]
      exact singleCycleSlots_reqCount (ω K)
    have hcost_step :
        slotPrefixCost (m + 1) f p (flattenSlots m ω) (T_K + L) =
          slotPrefixCost (m + 1) f p (flattenSlots m ω) T_K + cycleCost m f p (ω K) := by
      unfold slotPrefixCost
      rw [finset_range_add_eq_union, Finset.sum_union
        (Finset.disjoint_left.2 (fun _ h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega))]
      congr 1
      have hbij :
          ∑ t ∈ Finset.Ico T_K (T_K + L), slotStepCost (m + 1) f p (flattenSlots m ω) t =
            slotPrefixCost (m + 1) f p (singleCycleSlots (ω K)) L := by
        unfold slotPrefixCost
        symm
        refine Finset.sum_bij (fun (s : ℕ) (_ : s ∈ Finset.range L) ↦ T_K + s)
          (fun s hs ↦ Finset.mem_Ico.2 ⟨by omega, by have := Finset.mem_range.1 hs; omega⟩)
          (fun _ _ _ _ h ↦ by omega) ?_ ?_
        · intro t ht
          rw [Finset.mem_Ico] at ht
          exact ⟨t - T_K, Finset.mem_range.2 (by omega), by omega⟩
        · intro s hs
          have hslt : s < L := Finset.mem_range.1 hs
          rw [slotStepCost_shift (m + 1) f p haoiK s,
            slotStepCost_congr (m + 1) f p (fun u hu ↦ hcongr u (hu.trans_lt hslt))]
      rw [hbij]
      exact singleCycleSlots_cost f p (ω K)
    rw [cycleEndPos_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    exact ⟨haoi_step, hreq_step.trans (by rw [hreqK]), hcost_step.trans (by rw [hcostK])⟩

/-! ### Renewal-Cycle Expectations and Uniform Bounds -/

theorem one_le_cycleReqCount {m : ℕ} (c : (Fin m → Bool) × ℕ) :
    1 ≤ cycleReqCount c := by
  unfold cycleReqCount
  omega

theorem cycleReqCount_le {m : ℕ} (c : (Fin m → Bool) × ℕ) :
    cycleReqCount c ≤ m + 1 := by
  unfold cycleReqCount
  have hle : ((Finset.univ : Finset (Fin m)).filter (fun i ↦ c.1 i = true)).card ≤ m :=
    (Finset.card_filter_le _ _).trans_eq (by simp)
  omega

private theorem sum_fin_shift_eq_sum_Icc (m : ℕ) (g : ℕ → ℝ) :
    (∑ i : Fin m, g (i.1 + 1)) = ∑ t ∈ Finset.Icc 1 m, g t := by
  refine Finset.sum_bij (fun (i : Fin m) (_ : i ∈ Finset.univ) ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_ (fun _ _ ↦ rfl)
  intro t ht
  rw [Finset.mem_Icc] at ht
  refine ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, ?_⟩
  dsimp only
  omega

theorem abs_cycleCost_le (m : ℕ) (f : ℕ → ℝ) (p : ℝ) (c : (Fin m → Bool) × ℕ) :
    |cycleCost m f p c| ≤ |p| + ∑ t ∈ Finset.Icc 1 m, |f t| := by
  unfold cycleCost
  have h1 := abs_add_le (∑ i : Fin m, if c.1 i then f (i.1 + 1) else 0) p
  have h2 : |∑ i : Fin m, if c.1 i then f (i.1 + 1) else 0| ≤
      ∑ i : Fin m, |if c.1 i then f (i.1 + 1) else 0| :=
    Finset.abs_sum_le_sum_abs _ _
  have h3 : ∑ i : Fin m, |if c.1 i then f (i.1 + 1) else 0| ≤ ∑ i : Fin m, |f (i.1 + 1)| := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases c.1 i <;> simp
  have h4 : ∑ i : Fin m, |f (i.1 + 1)| = ∑ t ∈ Finset.Icc 1 m, |f t| :=
    sum_fin_shift_eq_sum_Icc m (fun t ↦ |f t|)
  linarith

private theorem integral_bernoulliCycle_coord {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (m k : ℕ) (i : Fin m) (a : ℝ) :
    ∫ ω, (if (ω k).1 i then a else (0 : ℝ)) ∂(bernoulliCycleMeasure lam h0 h1 m) = lam * a := by
  let P := bernoulliCycleMeasure lam h0 h1 m
  let μ := singleCycleMeasure lam h0 h1 m
  let μm := Measure.pi (fun _ : Fin m ↦ bernoulliBoolMeasure lam h0 h1)
  let μb := bernoulliBoolMeasure lam h0 h1
  let g : Bool → ℝ := fun x ↦ if x then a else 0
  have h1' : P.map (fun ω ↦ ω k) = μ := by
    dsimp only [P, μ]
    rw [bernoulliCycleMeasure_def]
    exact Measure.infinitePi_map_eval _ k
  have h2' : μ.map Prod.fst = μm := by
    dsimp only [μ, μm]
    rw [singleCycleMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have h3' : μm.map (fun b : Fin m → Bool ↦ b i) = μb := by
    dsimp only [μm, μb]
    have heval := Measure.pi_map_eval (fun _ : Fin m ↦ bernoulliBoolMeasure lam h0 h1) i
    simp only [measure_univ, Finset.prod_const_one, one_smul] at heval
    exact heval
  have hmap : P.map (fun ω ↦ (ω k).1 i) = μb := by
    have hcomp1 : (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ (ω k).1 i) =
        (fun b : Fin m → Bool ↦ b i) ∘ (Prod.fst ∘ fun ω ↦ ω k) := rfl
    rw [hcomp1, ← Measure.map_map (measurable_pi_apply i)
      (measurable_fst.comp (measurable_pi_apply k)),
      ← Measure.map_map measurable_fst (measurable_pi_apply k), h1', h2', h3']
  have hmeas_coord : Measurable (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ (ω k).1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply k))
  have hint_eq : ∫ ω, g ((ω k).1 i) ∂P = ∫ x, g x ∂μb := by
    rw [← hmap, integral_map hmeas_coord.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [hint_eq]
  dsimp only [μb]
  rw [bernoulliBoolMeasure_def,
    ProbabilityTheory.integral_bernoulliMeasure true false (rateUnitInterval lam h0 h1) g]
  simp [g]

private theorem integrable_finset_sum_ite_coord {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (m k : ℕ) (w : Fin m → ℝ) (s : Finset (Fin m)) :
    Integrable
      (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ ∑ i ∈ s, if (ω k).1 i then w i else (0 : ℝ))
      (bernoulliCycleMeasure lam h0 h1 m) := by
  have hcoord : ∀ i : Fin m, Measurable (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ (ω k).1 i) :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp
      (measurable_pi_apply (X := fun _ : ℕ ↦ (Fin m → Bool) × ℕ) k))
  have hm : Measurable (fun ω : ℕ → (Fin m → Bool) × ℕ ↦
      ∑ i ∈ s, if (ω k).1 i then w i else (0 : ℝ)) :=
    Finset.measurable_sum s fun i _ ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then w i else (0 : ℝ))).comp (hcoord i)
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ i ∈ s, |w i|)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  cases (ω k).1 i <;> simp

private theorem integral_finset_sum_ite_coord {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (m k : ℕ) (w : Fin m → ℝ) (s : Finset (Fin m)) :
    ∫ ω, (∑ i ∈ s, if (ω k).1 i then w i else (0 : ℝ))
      ∂(bernoulliCycleMeasure lam h0 h1 m) =
      ∑ i ∈ s, lam * w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hint_a : Integrable
        (fun ω : ℕ → (Fin m → Bool) × ℕ ↦ if (ω k).1 a then w a else (0 : ℝ))
        (bernoulliCycleMeasure lam h0 h1 m) := by
      simpa using integrable_finset_sum_ite_coord h0 h1 m k w {a}
    rw [integral_add hint_a (integrable_finset_sum_ite_coord h0 h1 m k w s),
      integral_bernoulliCycle_coord h0 h1 m k a (w a), ih]

theorem integral_cycleReqCount {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {tau : ℕ} (htau : 1 ≤ tau) (k : ℕ) :
    ∫ ω, (cycleReqCount (ω k) : ℝ) ∂(bernoulliCycleMeasure lam h0 h1 (tau - 1)) =
      lam * ((tau : ℝ) - 1) + 1 := by
  let m := tau - 1
  have hcast : ∀ ω : ℕ → (Fin m → Bool) × ℕ, (cycleReqCount (ω k) : ℝ) =
      (∑ i : Fin m, if (ω k).1 i then (1 : ℝ) else 0) + 1 := by
    intro ω
    unfold cycleReqCount
    rw [Finset.card_filter]
    push_cast
    rfl
  change ∫ ω, (cycleReqCount (ω k) : ℝ) ∂(bernoulliCycleMeasure lam h0 h1 m) =
    lam * ((tau : ℝ) - 1) + 1
  simp_rw [hcast]
  rw [integral_add
      (integrable_finset_sum_ite_coord h0 h1 m k (fun _ ↦ 1) Finset.univ)
      (integrable_const 1),
    integral_finset_sum_ite_coord h0 h1 m k (fun _ ↦ 1) Finset.univ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul]
  have hm : (m : ℝ) = (tau : ℝ) - 1 := by simp [m, Nat.cast_sub htau]
  rw [hm, mul_comm]

theorem integral_cycleCost {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f : ℕ → ℝ) (p : ℝ) (tau : ℕ) (k : ℕ) :
    ∫ ω, cycleCost (tau - 1) f p (ω k) ∂(bernoulliCycleMeasure lam h0 h1 (tau - 1)) =
      lam * (∑ t ∈ Finset.Icc 1 (tau - 1), f t) + p := by
  let m := tau - 1
  have hdef : ∀ ω : ℕ → (Fin m → Bool) × ℕ, cycleCost m f p (ω k) =
      (∑ i : Fin m, if (ω k).1 i then f (i.1 + 1) else 0) + p := fun _ ↦ rfl
  change ∫ ω, cycleCost m f p (ω k) ∂(bernoulliCycleMeasure lam h0 h1 m) =
    lam * (∑ t ∈ Finset.Icc 1 m, f t) + p
  simp_rw [hdef]
  rw [integral_add
      (integrable_finset_sum_ite_coord h0 h1 m k (fun i ↦ f (i.1 + 1)) Finset.univ)
      (integrable_const p),
    integral_finset_sum_ite_coord h0 h1 m k (fun i ↦ f (i.1 + 1)) Finset.univ]
  rw [integral_const, probReal_univ, one_smul, ← Finset.mul_sum]
  congr 2
  exact sum_fin_shift_eq_sum_Icc m f

/-! ### Partial-Cycle Remainder Bounds and Strong Law Convergence (Theorem 2) -/

private noncomputable def cycleIndexOfReq (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ) (N : ℕ) : ℕ :=
  by
    classical
    exact Nat.find (⟨N, by
      have h1 : ∀ k ∈ Finset.range N, 1 ≤ cycleReqCount (ω k) :=
        fun k _ ↦ one_le_cycleReqCount (ω k)
      calc N = ∑ _k ∈ Finset.range N, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range N, cycleReqCount (ω k) := Finset.sum_le_sum h1⟩ :
      ∃ K, N ≤ ∑ k ∈ Finset.range K, cycleReqCount (ω k)) - 1

private theorem cycleIndexOfReq_spec (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range (cycleIndexOfReq m ω N), cycleReqCount (ω k)) < N ∧
      N ≤ ∑ k ∈ Finset.range (cycleIndexOfReq m ω N + 1), cycleReqCount (ω k) := by
  classical
  have hex : ∃ K, N ≤ ∑ k ∈ Finset.range K, cycleReqCount (ω k) :=
    ⟨N, by
      calc N = ∑ _k ∈ Finset.range N, 1 := by simp
        _ ≤ ∑ k ∈ Finset.range N, cycleReqCount (ω k) :=
          Finset.sum_le_sum (fun k _ ↦ one_le_cycleReqCount (ω k))⟩
  let K₁ := Nat.find hex
  have hK₁_spec : N ≤ ∑ k ∈ Finset.range K₁, cycleReqCount (ω k) := Nat.find_spec hex
  have hK₁_ne : K₁ ≠ 0 := by
    intro h0
    rw [h0, Finset.range_zero, Finset.sum_empty] at hK₁_spec
    omega
  have hK_lt : cycleIndexOfReq m ω N < K₁ := by
    dsimp only [cycleIndexOfReq]
    omega
  have hK_succ : cycleIndexOfReq m ω N + 1 = K₁ := by
    dsimp only [cycleIndexOfReq]
    omega
  refine ⟨Nat.lt_of_not_ge (Nat.find_min hex hK_lt), ?_⟩
  rw [hK_succ]
  exact hK₁_spec

private theorem cycleIndexOfReq_lt_N (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ)
    {N : ℕ} (hN : 1 ≤ N) :
    cycleIndexOfReq m ω N < N := by
  have hlt := (cycleIndexOfReq_spec m ω hN).1
  have hge : cycleIndexOfReq m ω N ≤ ∑ k ∈ Finset.range (cycleIndexOfReq m ω N),
      cycleReqCount (ω k) := by
    calc cycleIndexOfReq m ω N
        = ∑ _k ∈ Finset.range (cycleIndexOfReq m ω N), 1 := by simp
      _ ≤ ∑ k ∈ Finset.range (cycleIndexOfReq m ω N), cycleReqCount (ω k) :=
        Finset.sum_le_sum (fun k _ ↦ one_le_cycleReqCount (ω k))
  omega

private theorem le_cycleIndexOfReq (m : ℕ) (ω : ℕ → (Fin m → Bool) × ℕ)
    {N : ℕ} (hN : 1 ≤ N) :
    N ≤ (cycleIndexOfReq m ω N + 1) * (m + 1) := by
  have hle := (cycleIndexOfReq_spec m ω hN).2
  calc N ≤ ∑ k ∈ Finset.range (cycleIndexOfReq m ω N + 1), cycleReqCount (ω k) := hle
    _ ≤ ∑ _k ∈ Finset.range (cycleIndexOfReq m ω N + 1), (m + 1) :=
      Finset.sum_le_sum (fun k _ ↦ cycleReqCount_le (ω k))
    _ = (cycleIndexOfReq m ω N + 1) * (m + 1) := by simp

private theorem slotCostAtReq_flattenSlots_partial_bound
    (m : ℕ) (f : ℕ → ℝ) (p : ℝ) (ω : ℕ → (Fin m → Bool) × ℕ)
    {N : ℕ} (hN : 1 ≤ N) :
    |slotCostAtReq (m + 1) f p (flattenSlots m ω) N -
        ∑ k ∈ Finset.range (cycleIndexOfReq m ω N), cycleCost m f p (ω k)| ≤
      |p| + ∑ t ∈ Finset.Icc 1 m, |f t| := by
  classical
  let K := cycleIndexOfReq m ω N
  let T_K := cycleEndPos m ω K
  let L := cycleLen (ω K)
  obtain ⟨hR_lt, hR_ge⟩ := cycleIndexOfReq_spec m ω hN
  change (∑ k ∈ Finset.range K, cycleReqCount (ω k)) < N at hR_lt
  change N ≤ ∑ k ∈ Finset.range (K + 1), cycleReqCount (ω k) at hR_ge
  obtain ⟨haoiK, hreqK, hcostK⟩ := flattenSlots_cycleEndPos_eval m f p ω K
  obtain ⟨_, hreqK1, _⟩ := flattenSlots_cycleEndPos_eval m f p ω (K + 1)
  rw [Finset.sum_range_succ, cycleEndPos_succ] at hreqK1
  have hN_le_end : N ≤ slotPrefixReqCount (flattenSlots m ω) (T_K + L) := by
    have hsum_eq :
        slotPrefixReqCount (flattenSlots m ω) (cycleEndPos m ω K + cycleLen (ω K)) =
          ∑ k ∈ Finset.range (K + 1), cycleReqCount (ω k) := by
      rw [hreqK1, Finset.sum_range_succ]
    dsimp only [T_K, L]
    rw [hsum_eq]
    exact hR_ge
  have hex_s : ∃ s, N ≤ slotPrefixReqCount (flattenSlots m ω) (T_K + s) := ⟨L, hN_le_end⟩
  let s₀ := Nat.find hex_s
  have hs₀_le : s₀ ≤ L := Nat.find_le hN_le_end
  have hs₀_ne : s₀ ≠ 0 := by
    intro h0
    have hspec := Nat.find_spec hex_s
    change N ≤ slotPrefixReqCount (flattenSlots m ω) (T_K + s₀) at hspec
    rw [h0, add_zero] at hspec
    dsimp only [T_K] at hspec
    rw [hreqK] at hspec
    omega
  have hs₀_prev_lt : slotPrefixReqCount (flattenSlots m ω) (T_K + (s₀ - 1)) < N :=
    Nat.lt_of_not_ge (Nat.find_min hex_s (by omega))
  have hs₀_ge : N ≤ slotPrefixReqCount (flattenSlots m ω) (T_K + s₀) :=
    Nat.find_spec hex_s
  have hstep := slotPrefixReqCount_succ (flattenSlots m ω) (T_K + (s₀ - 1))
  have hadd_s : T_K + (s₀ - 1) + 1 = T_K + s₀ := by omega
  rw [hadd_s] at hstep
  have hhit : flattenSlots m ω (T_K + (s₀ - 1)) = true := by
    by_contra hfalse
    have hfalse' : flattenSlots m ω (T_K + (s₀ - 1)) = false := Bool.eq_false_iff.2 hfalse
    rw [hfalse'] at hstep
    simp only [Bool.false_eq_true, ite_false, add_zero] at hstep
    omega
  have hsub : T_K + s₀ - 1 = T_K + (s₀ - 1) := by omega
  have hnth : isNthArrivalTime (flattenSlots m ω) N (T_K + s₀) := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [hsub]
      rw [hhit] at hstep
      simp only [ite_true] at hstep
      omega
    · rw [hsub]
      exact hhit
  rw [slotCostAtReq_eq_of_isNthArrivalTime (m + 1) f p hN hnth, ← hcostK]
  unfold slotPrefixCost
  have hsplit : Finset.range (T_K + s₀) = Finset.range T_K ∪ Finset.Ico T_K (T_K + s₀) := by
    ext t
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range T_K) (Finset.Ico T_K (T_K + s₀)) :=
    Finset.disjoint_left.2 (fun _ h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  have hcongr : ∀ u < L, flattenSlots m ω (T_K + u) = singleCycleSlots (ω K) u :=
    fun u hu ↦ flattenSlots_cycleEndPos_block m ω K u hu
  have hsum_rem :
      ∑ t ∈ Finset.Ico T_K (T_K + s₀), slotStepCost (m + 1) f p (flattenSlots m ω) t =
        ∑ u ∈ Finset.range s₀, slotStepCost (m + 1) f p (singleCycleSlots (ω K)) u := by
    symm
    refine Finset.sum_bij (fun (u : ℕ) (_ : u ∈ Finset.range s₀) ↦ T_K + u)
      (fun u hu ↦ Finset.mem_Ico.2 ⟨by omega, by have := Finset.mem_range.1 hu; omega⟩)
      (fun _ _ _ _ h ↦ by omega) ?_ ?_
    · intro t ht
      rw [Finset.mem_Ico] at ht
      exact ⟨t - T_K, Finset.mem_range.2 (by omega), by omega⟩
    · intro u hu
      have hult : u < L := (Finset.mem_range.1 hu).trans_le hs₀_le
      rw [slotStepCost_shift (m + 1) f p haoiK u,
        slotStepCost_congr (m + 1) f p (fun v hv ↦ hcongr v (hv.trans_lt hult))]
  rw [hsum_rem]
  have hnonneg : ∀ u, 0 ≤ |slotStepCost (m + 1) f p (singleCycleSlots (ω K)) u| :=
    fun _ ↦ abs_nonneg _
  calc |∑ u ∈ Finset.range s₀, slotStepCost (m + 1) f p (singleCycleSlots (ω K)) u|
      ≤ ∑ u ∈ Finset.range s₀, |slotStepCost (m + 1) f p (singleCycleSlots (ω K)) u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ Finset.range L, |slotStepCost (m + 1) f p (singleCycleSlots (ω K)) u| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs₀_le) (fun _ _ _ ↦ hnonneg _)
    _ = |p| + ∑ i : Fin m, if (ω K).1 i then |f (i.1 + 1)| else 0 := by
      have habs_eq :
          ∀ u < L, |slotStepCost (m + 1) f p (singleCycleSlots (ω K)) u| =
            slotStepCost (m + 1) (fun d ↦ |f d|) |p| (singleCycleSlots (ω K)) u := by
        intro u hu
        have hu' : u < m + (ω K).2 + 1 := hu
        by_cases hum : u < m
        · rw [singleCycleSlots_stepCost_lt_m f p (ω K) hum,
            singleCycleSlots_stepCost_lt_m (fun d ↦ |f d|) |p| (ω K) hum]
          cases (ω K).1 ⟨u, hum⟩ <;> simp
        · by_cases hug : u < m + (ω K).2
          · rw [singleCycleSlots_stepCost_mid f p (ω K) (by omega) hug,
              singleCycleSlots_stepCost_mid (fun d ↦ |f d|) |p| (ω K) (by omega) hug, abs_zero]
          · have hueq : u = m + (ω K).2 := by omega
            subst hueq
            rw [singleCycleSlots_stepCost_end f p (ω K),
              singleCycleSlots_stepCost_end (fun d ↦ |f d|) |p| (ω K)]
      have hcongr_abs :
          ∑ u ∈ Finset.range L, |slotStepCost (m + 1) f p (singleCycleSlots (ω K)) u| =
            slotPrefixCost (m + 1) (fun d ↦ |f d|) |p| (singleCycleSlots (ω K)) L := by
        unfold slotPrefixCost
        exact Finset.sum_congr rfl (fun u hu ↦ habs_eq u (Finset.mem_range.1 hu))
      rw [hcongr_abs, singleCycleSlots_cost (fun d ↦ |f d|) |p| (ω K)]
      unfold cycleCost
      rw [add_comm]
    _ ≤ |p| + ∑ t ∈ Finset.Icc 1 m, |f t| := by
      refine add_le_add_right ?_ _
      have hle_sum :
          (∑ i : Fin m, if (ω K).1 i then |f (i.1 + 1)| else 0) ≤
            ∑ i : Fin m, |f (i.1 + 1)| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        cases (ω K).1 i <;> simp
      exact hle_sum.trans_eq (sum_fin_shift_eq_sum_Icc m (fun t ↦ |f t|))

private theorem abs_slotCostAtReq_flattenSlots_div_le
    {tau : ℕ} (htau : 1 ≤ tau) (f : ℕ → ℝ) (p : ℝ)
    (ω : ℕ → (Fin (tau - 1) → Bool) × ℕ) (N : ℕ) :
    |slotCostAtReq tau f p (flattenSlots (tau - 1) ω) N / (N : ℝ)| ≤
      |p| + ∑ t ∈ Finset.Icc 1 (tau - 1), |f t| := by
  let m := tau - 1
  let B := |p| + ∑ t ∈ Finset.Icc 1 m, |f t|
  have hB_nn : 0 ≤ B := add_nonneg (abs_nonneg p) (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
  by_cases hN0 : N = 0
  · subst hN0
    simpa using hB_nn
  · have hN1 : 1 ≤ N := by omega
    have hm1 : m + 1 = tau := Nat.sub_add_cancel htau
    let K := cycleIndexOfReq m ω N
    have hrem := slotCostAtReq_flattenSlots_partial_bound m f p ω hN1
    rw [hm1] at hrem
    have hsum_le : |∑ k ∈ Finset.range K, cycleCost m f p (ω k)| ≤ (K : ℝ) * B := by
      calc |∑ k ∈ Finset.range K, cycleCost m f p (ω k)|
          ≤ ∑ k ∈ Finset.range K, |cycleCost m f p (ω k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range K, B :=
          Finset.sum_le_sum (fun k _ ↦ abs_cycleCost_le m f p (ω k))
        _ = (K : ℝ) * B := by simp
    have htri :
        |slotCostAtReq tau f p (flattenSlots m ω) N| ≤
          |slotCostAtReq tau f p (flattenSlots m ω) N -
            ∑ k ∈ Finset.range K, cycleCost m f p (ω k)| +
          |∑ k ∈ Finset.range K, cycleCost m f p (ω k)| := by
      simpa using abs_add_le
        (slotCostAtReq tau f p (flattenSlots m ω) N -
          ∑ k ∈ Finset.range K, cycleCost m f p (ω k))
        (∑ k ∈ Finset.range K, cycleCost m f p (ω k))
    have hKN : (K : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast cycleIndexOfReq_lt_N m ω hN1
    have htot_le : |slotCostAtReq tau f p (flattenSlots m ω) N| ≤ (N : ℝ) * B := by
      calc |slotCostAtReq tau f p (flattenSlots m ω) N|
          ≤ |slotCostAtReq tau f p (flattenSlots m ω) N -
              ∑ k ∈ Finset.range K, cycleCost m f p (ω k)| +
            |∑ k ∈ Finset.range K, cycleCost m f p (ω k)| := htri
        _ ≤ B + (K : ℝ) * B := add_le_add hrem hsum_le
        _ = ((K : ℝ) + 1) * B := by ring
        _ ≤ (N : ℝ) * B := mul_le_mul_of_nonneg_right hKN hB_nn
    rw [abs_div, Nat.abs_cast]
    exact (div_le_iff₀ (Nat.cast_pos.2 hN1)).2 (by simpa [mul_comm] using htot_le)

private theorem inv_mul_sum_sub_const (a : ℕ → ℝ) (c : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (a k - c) + c =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, a k := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul, sub_add_cancel]

private theorem strong_law_bernoulliCycle_coord
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (m : ℕ)
    (φ : (Fin m → Bool) × ℕ → ℝ) {B : ℝ} (hB : ∀ c, |φ c| ≤ B) :
    ∀ᵐ ω ∂(bernoulliCycleMeasure lam h0 h1 m),
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          (φ (ω k) - ∫ ω', φ (ω' k) ∂(bernoulliCycleMeasure lam h0 h1 m)))
        atTop (nhds 0) := by
  have hindep :
      iIndepFun (fun k (ω : ℕ → (Fin m → Bool) × ℕ) ↦ φ (ω k))
        (bernoulliCycleMeasure lam h0 h1 m) := by
    rw [bernoulliCycleMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ (c : (Fin m → Bool) × ℕ) ↦ φ c)
      (fun _ ↦ Measurable.of_discrete)
  exact ProbabilityTheory.strong_law_ae_real_of_uniform_bdd hindep
    (fun k ↦ (Measurable.of_discrete.comp
      (measurable_pi_apply (X := fun _ : ℕ ↦ (Fin m → Bool) × ℕ) k)).aemeasurable)
    ⟨B, fun k ω ↦ hB (ω k)⟩

private theorem tendsto_cycleReqCount_avg_ae
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {tau : ℕ} (htau : 1 ≤ tau) :
    ∀ᵐ ω ∂(bernoulliCycleMeasure lam h0 h1 (tau - 1)),
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (cycleReqCount (ω k) : ℝ))
        atTop (nhds (lam * ((tau : ℝ) - 1) + 1)) := by
  have hm1 : tau - 1 + 1 = tau := Nat.sub_add_cancel htau
  have hslln := strong_law_bernoulliCycle_coord h0 h1 (tau - 1)
    (fun c ↦ (cycleReqCount c : ℝ)) (B := (tau : ℝ)) (fun c ↦ by
      rw [Nat.abs_cast]
      exact_mod_cast (cycleReqCount_le c).trans_eq hm1)
  filter_upwards [hslln] with ω hN_lim
  refine Tendsto.congr' ?_ (by simpa using hN_lim.add_const (lam * ((tau : ℝ) - 1) + 1))
  filter_upwards [eventually_ge_atTop 1] with K hK1
  have hsum :
      (∑ k ∈ Finset.range K,
        ∫ ω', (cycleReqCount (ω' k) : ℝ) ∂(bernoulliCycleMeasure lam h0 h1 (tau - 1))) =
        ∑ _k ∈ Finset.range K, (lam * ((tau : ℝ) - 1) + 1) :=
    Finset.sum_congr rfl (fun k _ ↦ integral_cycleReqCount h0 h1 htau k)
  rw [hsum, ← Finset.sum_sub_distrib]
  exact inv_mul_sum_sub_const (fun k ↦ (cycleReqCount (ω k) : ℝ)) _ hK1

private theorem tendsto_cycleCost_avg_ae
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (f : ℕ → ℝ) (p : ℝ)
    (tau : ℕ) :
    ∀ᵐ ω ∂(bernoulliCycleMeasure lam h0 h1 (tau - 1)),
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, cycleCost (tau - 1) f p (ω k))
        atTop (nhds (lam * (∑ t ∈ Finset.Icc 1 (tau - 1), f t) + p)) := by
  have hslln := strong_law_bernoulliCycle_coord h0 h1 (tau - 1)
    (cycleCost (tau - 1) f p) (abs_cycleCost_le (tau - 1) f p)
  filter_upwards [hslln] with ω hC_lim
  refine Tendsto.congr' ?_
    (by simpa using hC_lim.add_const (lam * (∑ t ∈ Finset.Icc 1 (tau - 1), f t) + p))
  filter_upwards [eventually_ge_atTop 1] with K hK1
  have hsum :
      (∑ k ∈ Finset.range K,
        ∫ ω', cycleCost (tau - 1) f p (ω' k) ∂(bernoulliCycleMeasure lam h0 h1 (tau - 1))) =
        ∑ _k ∈ Finset.range K, (lam * (∑ t ∈ Finset.Icc 1 (tau - 1), f t) + p) :=
    Finset.sum_congr rfl (fun k _ ↦ integral_cycleCost h0 h1 f p tau k)
  rw [hsum, ← Finset.sum_sub_distrib]
  exact inv_mul_sum_sub_const (fun k ↦ cycleCost (tau - 1) f p (ω k)) _ hK1

private theorem tendsto_slotCostAtReq_div_of_avg_tendsto
    {lam : ℝ} (h0 : 0 < lam) (f : ℕ → ℝ) (p : ℝ) {tau : ℕ} (htau : 1 ≤ tau)
    (ω : ℕ → (Fin (tau - 1) → Bool) × ℕ)
    (hN_avg :
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (cycleReqCount (ω k) : ℝ))
        atTop (nhds (lam * ((tau : ℝ) - 1) + 1)))
    (hC_avg :
      Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, cycleCost (tau - 1) f p (ω k))
        atTop (nhds (lam * (∑ t ∈ Finset.Icc 1 (tau - 1), f t) + p))) :
    Tendsto (fun N ↦ slotCostAtReq tau f p (flattenSlots (tau - 1) ω) N / (N : ℝ))
      atTop (nhds (thresholdAvgCostFormula f p lam tau)) := by
  let m := tau - 1
  let μ_N := lam * ((tau : ℝ) - 1) + 1
  let B := |p| + ∑ t ∈ Finset.Icc 1 m, |f t|
  have hm1 : m + 1 = tau := Nat.sub_add_cancel htau
  have hμN_pos : 0 < μ_N := by
    have htau1 : (0 : ℝ) ≤ (tau : ℝ) - 1 := sub_nonneg.2 (Nat.one_le_cast.2 htau)
    linarith [mul_nonneg h0.le htau1]
  have hK_atTop : Tendsto (fun N ↦ cycleIndexOfReq m ω N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨(b + 1) * tau + 1, fun N hN ↦ ?_⟩
    have hle := le_cycleIndexOfReq m ω (by omega : 1 ≤ N)
    rw [hm1] at hle
    nlinarith
  have hinvK_zero : Tendsto (fun N ↦ ((cycleIndexOfReq m ω N : ℝ))⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hK_atTop
  have hnum_rem :
      Tendsto (fun N ↦ ((cycleIndexOfReq m ω N : ℝ))⁻¹ *
          (slotCostAtReq tau f p (flattenSlots m ω) N -
            ∑ k ∈ Finset.range (cycleIndexOfReq m ω N), cycleCost m f p (ω k)))
        atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hinvK_zero.mul_const B)
    filter_upwards [eventually_ge_atTop 1] with N hN1
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
    have hrem := slotCostAtReq_flattenSlots_partial_bound m f p ω hN1
    rw [hm1] at hrem
    exact mul_le_mul_of_nonneg_left hrem (inv_nonneg.2 (Nat.cast_nonneg _))
  have hden_rem :
      Tendsto (fun N ↦ ((cycleIndexOfReq m ω N : ℝ))⁻¹ *
          ((N : ℝ) - ∑ k ∈ Finset.range (cycleIndexOfReq m ω N), (cycleReqCount (ω k) : ℝ)))
        atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hinvK_zero.mul_const (tau : ℝ))
    filter_upwards [eventually_ge_atTop 1] with N hN1
    obtain ⟨hR_lt, hR_ge⟩ := cycleIndexOfReq_spec m ω hN1
    rw [Finset.sum_range_succ] at hR_ge
    have hcnt : cycleReqCount (ω (cycleIndexOfReq m ω N)) ≤ tau :=
      (cycleReqCount_le _).trans_eq hm1
    have h1' : (∑ k ∈ Finset.range (cycleIndexOfReq m ω N), (cycleReqCount (ω k) : ℝ)) ≤
      (N : ℝ) := by
      exact_mod_cast hR_lt.le
    have h2' : (N : ℝ) ≤
        (∑ k ∈ Finset.range (cycleIndexOfReq m ω N), (cycleReqCount (ω k) : ℝ)) + (tau : ℝ) := by
      have h2'' : N ≤ (∑ k ∈ Finset.range (cycleIndexOfReq m ω N), cycleReqCount (ω k)) + tau :=
        hR_ge.trans (Nat.add_le_add_left hcnt _)
      exact_mod_cast h2''
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hnum_lim := (hC_avg.comp hK_atTop).add hnum_rem
  have hden_lim := (hN_avg.comp hK_atTop).add hden_rem
  rw [add_zero] at hnum_lim hden_lim
  have hratio := hnum_lim.div hden_lim hμN_pos.ne'
  rw [thresholdAvgCostFormula_def]
  refine Tendsto.congr' ?_ hratio
  filter_upwards [eventually_ge_atTop (tau + 1)] with N hN_big
  have hN1 : 1 ≤ N := by omega
  have hle_K := le_cycleIndexOfReq m ω hN1
  rw [hm1] at hle_K
  have hK_pos : 1 ≤ cycleIndexOfReq m ω N := by nlinarith
  have hK_ne : (cycleIndexOfReq m ω N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only [Function.comp_apply, Pi.div_apply]
  field_simp [hK_ne, hN_ne]
  ring

private theorem ae_tendsto_slotCostAtReq_flattenSlots_div
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (f : ℕ → ℝ) (p : ℝ)
    {tau : ℕ} (htau : 1 ≤ tau) :
    ∀ᵐ ω ∂(bernoulliCycleMeasure lam h0.le h1 (tau - 1)),
      Tendsto (fun N ↦ slotCostAtReq tau f p (flattenSlots (tau - 1) ω) N / (N : ℝ))
        atTop (nhds (thresholdAvgCostFormula f p lam tau)) := by
  filter_upwards [tendsto_cycleReqCount_avg_ae h0.le h1 htau,
    tendsto_cycleCost_avg_ae h0.le h1 f p tau] with ω hN_avg hC_avg
  exact tendsto_slotCostAtReq_div_of_avg_tendsto h0 f p htau ω hN_avg hC_avg

/-- Convergence of the `N`-request expected average cost under `thresholdPolicy tau` to the
closed-form expression `thresholdAvgCostFormula f p lam tau` (Theorem 2, Eq. (13)). -/
theorem tendsto_bernoulliExpectedAvgCostN_thresholdPolicy
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0)
    {tau : ℕ} (htau : 1 ≤ tau) :
    Tendsto (fun N ↦ bernoulliExpectedAvgCostN lam h0.le h1 f p (thresholdPolicy tau) N)
      atTop (nhds (thresholdAvgCostFormula f p lam tau)) := by
  let m := tau - 1
  let P := bernoulliCycleMeasure lam h0.le h1 m
  let B := |p| + ∑ t ∈ Finset.Icc 1 m, |f t|
  let F : ℕ → (ℕ → (Fin m → Bool) × ℕ) → ℝ :=
    fun N ω ↦ slotCostAtReq tau f p (flattenSlots m ω) N / (N : ℝ)
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) P := fun N ↦
    ((measurable_slotCostAtReq tau f p N).comp (measurable_flattenSlots m) |>.div_const
      (N : ℝ)).aestronglyMeasurable
  have h_dom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    hF_meas (integrable_const B)
    (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact abs_slotCostAtReq_flattenSlots_div_le htau f p ω N)
    (ae_tendsto_slotCostAtReq_flattenSlots_div h0 h1 f p htau)
  have h_int_const : ∫ _ω, thresholdAvgCostFormula f p lam tau ∂P =
      thresholdAvgCostFormula f p lam tau := by
    simp [integral_const]
  rw [h_int_const] at h_dom
  refine Tendsto.congr (fun N ↦ ?_) h_dom
  dsimp only [F]
  rw [integral_div, bernoulliExpectedAvgCostN_def,
    bernoulliExpectedTotalCost_thresholdPolicy_eq_cycle h0 h1 hf0 p tau N]

/-- **Theorem 2 (`theorem:thresholdperformance`, Eq. (13))**: Under `Bernoulli(lam)` arrivals with
`lam ∈ (0, 1]`, staleness cost `f` satisfying `f 0 = 0`, and update cost `p`, the threshold-based
policy `thresholdPolicy tau` (`tau ≥ 1`) has finite integrable finite-horizon costs and long-term
average expected cost equal to `thresholdAvgCostFormula f p lam tau`. -/
theorem hasBernoulliLongTermAvgCost_thresholdPolicy
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0)
    {tau : ℕ} (htau : 1 ≤ tau) :
    HasBernoulliLongTermAvgCost lam h0.le h1 f p (thresholdPolicy tau)
      (thresholdAvgCostFormula f p lam tau) := by
  rw [hasBernoulliLongTermAvgCost_iff]
  refine ⟨fun N ↦ ?_, tendsto_bernoulliExpectedAvgCostN_thresholdPolicy h0 h1 hf0 htau⟩
  let m := tau - 1
  let B := |p| + ∑ t ∈ Finset.Icc 1 m, |f t|
  have h_int_cyc :
      Integrable (fun ω ↦ slotCostAtReq tau f p (flattenSlots m ω) N)
        (bernoulliCycleMeasure lam h0.le h1 m) := by
    refine Integrable.of_bound
      ((measurable_slotCostAtReq tau f p N).comp (measurable_flattenSlots m)).aestronglyMeasurable
      ((N : ℝ) * B) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hN1 : 1 ≤ N := by omega
      have hdiv := abs_slotCostAtReq_flattenSlots_div_le htau f p ω N
      rw [abs_div, Nat.abs_cast] at hdiv
      simpa [mul_comm] using (div_le_iff₀ (Nat.cast_pos.2 hN1)).1 hdiv
  have h_int_slot :
      Integrable (fun slots ↦ slotCostAtReq tau f p slots N)
        (bernoulliSlotMeasure lam h0.le h1) := by
    rw [← map_flattenSlots_bernoulliCycleMeasure h0 h1 m,
      integrable_map_measure (measurable_slotCostAtReq tau f p N).aestronglyMeasurable
        (measurable_flattenSlots m).aemeasurable]
    exact h_int_cyc
  have h_int_arr :
      Integrable (fun ξ ↦ slotCostAtReq tau f p (interarrivalsToSlots ξ) N)
        (bernoulliArrivalMeasure lam h0.le h1) := by
    rw [← map_interarrivalsToSlots_bernoulliArrivalMeasure h0 h1,
      integrable_map_measure (measurable_slotCostAtReq tau f p N).aestronglyMeasurable
        measurable_interarrivalsToSlots.aemeasurable] at h_int_slot
    exact h_int_slot
  have hpath :
      (fun ξ : ℕ → ℕ ↦
        totalCost f p (thresholdPolicy tau (geometricInterarrivalStream ξ))
          (geometricInterarrivalStream ξ) N) =
        fun ξ ↦ slotCostAtReq tau f p (interarrivalsToSlots ξ) N := by
    funext ξ; rw [thresholdPolicy_apply, slotCostAtReq_interarrivalsToSlots hf0 p tau ξ N]
  rw [hpath]
  exact h_int_arr

end Papers.arxiv_2204_14123
