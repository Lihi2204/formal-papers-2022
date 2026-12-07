module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v2), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.ThresholdPerformance
public import Papers.arxiv_2204_14123.ThresholdOptimality

import PaperLib.Probability.Independence.KolmogorovStrongLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Periodic Update Policy and Long-Term Average Expected Cost

This module formalizes the periodic baseline update policy $\pi_{\mathrm{per}}(d)$ from
Section VII (`sec:simulation`, `main.tex:929-930`) of `arXiv:2204.14123v2`, including its online
property, non-reactivity, deterministic sample-path Age-of-Information and update-count formulas,
and exact long-term average expected cost under $\mathrm{Bernoulli}(\lambda)$ arrivals. All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.periodicSchedule` and
  `Papers.arxiv_2204_14123.periodicPolicy`: deterministic periodic update schedule and policy
  updating every `d` time-slots (`t > 0` divisible by `d`).
* `Papers.arxiv_2204_14123.isOnlinePolicy_periodicPolicy` and
  `Papers.arxiv_2204_14123.not_isReactivePolicy_periodicPolicy`: `periodicPolicy d` is an online
  policy (`IsOnlinePolicy`), and is not a reactive policy (`¬ IsReactivePolicy`) whenever `d ≥ 1`.
* `Papers.arxiv_2204_14123.aoi_periodicSchedule` and
  `Papers.arxiv_2204_14123.updateCount_periodicSchedule`: sample-path post-decision AoI `t % d`
  and `N`-request update count `req.r N / d` for `d ≥ 1`.
* `Papers.arxiv_2204_14123.periodicAvgCostFormula` and
  `Papers.arxiv_2204_14123.hasBernoulliLongTermAvgCost_periodicPolicy`: closed-form average
  expected cost $(p + \lambda \sum_{t=1}^{d-1} f(t)) / (\lambda d)$ and convergence under
  `Bernoulli(lam)` arrivals for `lam ∈ (0, 1]`, `f 0 = 0`, and `d ≥ 1`.

## Source correspondence

* Section VII (`sec:simulation`, `main.tex:929-930`): `periodicSchedule`, `periodicPolicy`,
  `isOnlinePolicy_periodicPolicy`, `not_isReactivePolicy_periodicPolicy`, `aoi_periodicSchedule`,
  `updateCount_periodicSchedule`, `periodicAvgCostFormula`,
  `hasBernoulliLongTermAvgCost_periodicPolicy`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

/-! ### Section VII (`sec:simulation`): Periodic Update Policy and Performance -/

/-- Periodic update schedule with period `d`: updates at time-slots `t > 0` divisible by `d`. -/
def periodicSchedule (d : ℕ) (t : ℕ) : Bool :=
  0 < t && decide (d ∣ t)

/-- Periodic update policy `π_per(d)` updating every `d` time-slots independently of arrivals. -/
def periodicPolicy (d : ℕ) : Policy :=
  fun _ ↦ periodicSchedule d

@[simp]
theorem periodicPolicy_apply (d : ℕ) (req : RequestStream) :
    periodicPolicy d req = periodicSchedule d := by rfl

@[simp]
theorem periodicSchedule_zero (d : ℕ) : periodicSchedule d 0 = false := by
  simp [periodicSchedule]

theorem periodicSchedule_succ (d t : ℕ) :
    periodicSchedule d (t + 1) = decide (d ∣ t + 1) := by
  simp [periodicSchedule]

theorem isOnlinePolicy_periodicPolicy (d : ℕ) : IsOnlinePolicy (periodicPolicy d) := by
  rw [isOnlinePolicy_iff]
  exact ⟨fun _ ↦ periodicSchedule_zero d, fun _ _ _ _ ↦ rfl⟩

theorem not_isReactivePolicy_periodicPolicy {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsReactivePolicy (periodicPolicy d) := by
  intro hreact
  let req : RequestStream := {
    r := fun j ↦ j * (d + 1)
    r_zero := by simp
    strictMono := fun a b hab ↦ Nat.mul_lt_mul_of_pos_right hab (by omega)
  }
  rw [isReactivePolicy_iff] at hreact
  have hsched := (hreact req).arrival hd (by simp [periodicPolicy, periodicSchedule]; omega)
  rcases hsched with ⟨j, hj1, hjeq⟩
  dsimp only [req] at hjeq
  have h1 : d + 1 ≤ j * (d + 1) := Nat.le_mul_of_pos_left (d + 1) hj1
  omega

theorem aoi_periodicSchedule {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    aoi (periodicSchedule d) t = t % d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [aoi_succ, ih, periodicSchedule_succ]
    by_cases hdvd : d ∣ t + 1
    · simp [hdvd, Nat.dvd_iff_mod_eq_zero.mp hdvd]
    · simp only [decide_eq_true_eq, hdvd, ↓reduceIte]
      have hmod_ne : (t + 1) % d ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
      have hlt : t % d < d := Nat.mod_lt t hd
      rcases eq_or_lt_of_le (by omega : t % d + 1 ≤ d) with heq | hlt1
      · exfalso; apply hmod_ne; rw [Nat.add_mod]
        rcases eq_or_lt_of_le hd with rfl | hd1
        · omega
        · rw [Nat.mod_eq_of_lt hd1, heq, Nat.mod_self]
      · have hd1 : 1 < d := by omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hlt1]

theorem updateCount_periodicSchedule {d : ℕ} (hd : 1 ≤ d) (req : RequestStream) (N : ℕ) :
    updateCount (periodicSchedule d) req N = req.r N / d := by
  rw [updateCount_def]
  have hcard : ∀ M : ℕ, ((Finset.Icc 1 M).filter (fun t ↦ periodicSchedule d t = true)).card =
      M / d := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.filter_insert]
      by_cases hdvd : d ∣ M + 1
      · have hsched : periodicSchedule d (M + 1) = true := by simp [periodicSchedule, hdvd]
        rw [ite_eq_left hsched, Finset.card_insert_of_notMem (by simp), ih]
        obtain ⟨k, hk⟩ := hdvd
        have hkpos : 1 ≤ k := by rcases k with _ | k' <;> simp_all
        have hdk : d * k = (k - 1) * d + d := by
          cases k with
          | zero => omega
          | succ k' => simp [Nat.mul_succ, Nat.add_comm, Nat.mul_comm]
        have hM : M = (k - 1) * d + (d - 1) := by omega
        have hdiv1 : (M + 1) / d = k := by rw [hk, Nat.mul_div_cancel_left _ hd]
        have hdiv2 : M / d = k - 1 := by
          rw [hM, Nat.mul_comm (k - 1) d, Nat.mul_add_div hd,
            Nat.div_eq_of_lt (by omega : d - 1 < d), add_zero]
        omega
      · have hsched : periodicSchedule d (M + 1) = false := by simp [periodicSchedule, hdvd]
        rw [ite_eq_right (by simp [hsched]), ih]
        set q := M / d; set r := M % d
        have hM' : M = d * q + r := (Nat.div_add_mod M d).symm
        have hr_lt : r < d := Nat.mod_lt M hd
        have hM1 : M + 1 = d * q + (r + 1) := by omega
        have hr1_lt : r + 1 < d := by
          by_contra hge
          have hreq : r + 1 = d := by omega
          rw [hreq, ← Nat.mul_succ] at hM1
          exact hdvd ⟨q + 1, hM1⟩
        exact (by rw [hM1, Nat.mul_add_div hd, Nat.div_eq_of_lt hr1_lt, add_zero] :
          (M + 1) / d = q).symm
  exact hcard (req.r N)

/-- Closed-form long-term average expected cost of the periodic policy with period `d ≥ 1`:
`(p + λ ∑_{t=1}^{d-1} f(t)) / (λ d)`. -/
noncomputable def periodicAvgCostFormula (f : ℕ → ℝ) (p lam : ℝ) (d : ℕ) : ℝ :=
  (p + lam * ∑ t ∈ Finset.Icc 1 (d - 1), f t) / (lam * (d : ℝ))

theorem periodicAvgCostFormula_def (f : ℕ → ℝ) (p lam : ℝ) (d : ℕ) :
    periodicAvgCostFormula f p lam d =
      (p + lam * ∑ t ∈ Finset.Icc 1 (d - 1), f t) / (lam * (d : ℝ)) := by rfl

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

private theorem integrable_interarrivalTime {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (N : ℕ) :
    Integrable (fun ξ : ℕ → ℕ ↦ (interarrivalTime ξ N : ℝ))
      (bernoulliArrivalMeasure lam h0.le h1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsucc : (fun ξ : ℕ → ℕ ↦ (interarrivalTime ξ (N + 1) : ℝ)) =
        (fun ξ ↦ (interarrivalTime ξ N : ℝ) + ((ξ N : ℝ) + 1)) := by
      ext ξ
      simp [interarrivalTime_succ]
      ring
    rw [hsucc]
    refine ih.add ?_
    have hmap : (bernoulliArrivalMeasure lam h0.le h1).map (fun ξ : ℕ → ℕ ↦ ξ N) =
        ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0.le h1) := by
      rw [bernoulliArrivalMeasure_def]
      exact Measure.infinitePi_map_eval _ N
    have hint_id : Integrable (Nat.cast : ℕ → ℝ)
        ((bernoulliArrivalMeasure lam h0.le h1).map (fun ξ : ℕ → ℕ ↦ ξ N)) := by
      rw [hmap]
      exact TauCeti.Probability.integrable_cast_geometricMeasure
    have hint_coord : Integrable (fun ξ : ℕ → ℕ ↦ (ξ N : ℝ))
        (bernoulliArrivalMeasure lam h0.le h1) :=
      (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (measurable_pi_apply N).aemeasurable).mp hint_id
    exact hint_coord.add (integrable_const 1)

private theorem integral_interarrivalTime {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (N : ℕ) :
    ∫ ξ, (interarrivalTime ξ N : ℝ) ∂(bernoulliArrivalMeasure lam h0.le h1) = (N : ℝ) / lam := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsucc : (fun ξ : ℕ → ℕ ↦ (interarrivalTime ξ (N + 1) : ℝ)) =
        (fun ξ ↦ (interarrivalTime ξ N : ℝ) + ((ξ N : ℝ) + 1)) := by
      ext ξ
      simp [interarrivalTime_succ]
      ring
    have hmap : (bernoulliArrivalMeasure lam h0.le h1).map (fun ξ : ℕ → ℕ ↦ ξ N) =
        ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0.le h1) := by
      rw [bernoulliArrivalMeasure_def]
      exact Measure.infinitePi_map_eval _ N
    have hint_id : Integrable (Nat.cast : ℕ → ℝ)
        ((bernoulliArrivalMeasure lam h0.le h1).map (fun ξ : ℕ → ℕ ↦ ξ N)) := by
      rw [hmap]
      exact TauCeti.Probability.integrable_cast_geometricMeasure
    have hint_coord : Integrable (fun ξ : ℕ → ℕ ↦ (ξ N : ℝ))
        (bernoulliArrivalMeasure lam h0.le h1) :=
      (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (measurable_pi_apply N).aemeasurable).mp hint_id
    have hint_coord_val :
        ∫ ξ, (ξ N : ℝ) ∂(bernoulliArrivalMeasure lam h0.le h1) = (1 - lam) / lam := by
      have h1' : ∫ ξ, (Nat.cast : ℕ → ℝ) (ξ N) ∂(bernoulliArrivalMeasure lam h0.le h1) =
          ∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0.le h1))
            := by
        rw [← hmap, integral_map (measurable_pi_apply N).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      have h2' :
          ∫ k : ℕ, (k : ℝ) ∂(ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0.le h1)) =
            ∫ x : ℝ, x ∂((ProbabilityTheory.geometricMeasure
              (rateUnitInterval lam h0.le h1)).map (Nat.cast : ℕ → ℝ)) := by
        symm
        exact integral_map Measurable.of_discrete.aemeasurable measurable_id.aestronglyMeasurable
      rw [h1', h2', TauCeti.Probability.integral_id_map_cast_geometricMeasure,
        coe_rateUnitInterval]
    have hadd1 :
        ∫ ξ, ((interarrivalTime ξ N : ℝ) + ((ξ N : ℝ) + 1))
          ∂(bernoulliArrivalMeasure lam h0.le h1) =
        (∫ ξ, (interarrivalTime ξ N : ℝ) ∂(bernoulliArrivalMeasure lam h0.le h1)) +
          ∫ ξ, ((ξ N : ℝ) + 1) ∂(bernoulliArrivalMeasure lam h0.le h1) :=
      integral_add (integrable_interarrivalTime h0 h1 N) (hint_coord.add (integrable_const 1))
    have hadd2 :
        ∫ ξ, ((ξ N : ℝ) + 1) ∂(bernoulliArrivalMeasure lam h0.le h1) =
        (∫ ξ, (ξ N : ℝ) ∂(bernoulliArrivalMeasure lam h0.le h1)) +
          ∫ _ξ, (1 : ℝ) ∂(bernoulliArrivalMeasure lam h0.le h1) :=
      integral_add hint_coord (integrable_const 1)
    rw [hsucc, hadd1, hadd2, ih, hint_coord_val, integral_const, probReal_univ, one_smul]
    push_cast
    field_simp [h0.ne']
    ring

private noncomputable def slotPeriodicStaleness (f : ℕ → ℝ) (d : ℕ) (slots : ℕ → Bool)
    (N : ℕ) : ℝ :=
  if N = 0 then
    0
  else
    by
      classical
      exact if h : ∃ T, 1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧
          slots (T - 1) = true then
        ∑ t ∈ Finset.Icc 1 (Nat.find h), if slots (t - 1) then f (t % d) else 0
      else
        0

private theorem measurableSet_isNthSlotArrival (N T : ℕ) :
    MeasurableSet {slots : ℕ → Bool |
      1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧ slots (T - 1) = true} := by
  let restrictT : (ℕ → Bool) → (Fin T → Bool) := fun slots i ↦ slots i.1
  let P : Set (Fin T → Bool) :=
    {u | 1 ≤ T ∧ slotPrefixReqCount (fun t ↦ if h : t < T then u ⟨t, h⟩ else false) (T - 1) =
      N - 1 ∧ (fun t ↦ if h : t < T then u ⟨t, h⟩ else false) (T - 1) = true}
  have hmeas_r : Measurable restrictT :=
    measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1)
  have hpre :
      {slots : ℕ → Bool |
        1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧ slots (T - 1) = true} =
        restrictT ⁻¹' P := by
    ext slots
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, P, restrictT]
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

private theorem isNthSlotArrival_unique {slots : ℕ → Bool} {N T₁ T₂ : ℕ} (hN : 1 ≤ N)
    (h1 : 1 ≤ T₁ ∧ slotPrefixReqCount slots (T₁ - 1) = N - 1 ∧ slots (T₁ - 1) = true)
    (h2 : 1 ≤ T₂ ∧ slotPrefixReqCount slots (T₂ - 1) = N - 1 ∧ slots (T₂ - 1) = true) :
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

private theorem measurable_slotPeriodicStaleness (f : ℕ → ℝ) (d N : ℕ) :
    Measurable (fun slots : ℕ → Bool ↦ slotPeriodicStaleness f d slots N) := by
  by_cases hN0 : N = 0
  · subst hN0
    simp only [slotPeriodicStaleness, ↓reduceIte]
    exact measurable_const
  · classical
    let pref : ℕ → (ℕ → Bool) → ℝ := fun T slots ↦
      ∑ t ∈ Finset.Icc 1 T, if slots (t - 1) then f (t % d) else 0
    have hmeas_pref : ∀ T, Measurable (pref T) := by
      intro T
      let restrictT : (ℕ → Bool) → (Fin T → Bool) := fun slots i ↦ slots i.1
      let evalT : (Fin T → Bool) → ℝ := fun u ↦
        ∑ t ∈ Finset.Icc 1 T, if (if h : t - 1 < T then u ⟨t - 1, h⟩ else false) then
          f (t % d) else 0
      have hmeas_r : Measurable restrictT :=
        measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1)
      have heq : pref T = evalT ∘ restrictT := by
        ext slots
        dsimp only [Function.comp_apply, pref, evalT, restrictT]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_Icc] at ht
        have hlt : t - 1 < T := by omega
        simp [hlt]
      rw [heq]
      exact Measurable.of_discrete.comp hmeas_r
    let term : ℕ → (ℕ → Bool) → ℝ := fun T slots ↦
      if 1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧ slots (T - 1) = true then
        pref T slots
      else
        0
    have hmeas_term : ∀ T, Measurable (term T) := fun T ↦
      Measurable.ite (measurableSet_isNthSlotArrival N T) (hmeas_pref T) measurable_const
    let F : ℕ → (ℕ → Bool) → ℝ := fun M slots ↦ ∑ T ∈ Finset.range M, term T slots
    have hmeas_F : ∀ M, Measurable (F M) := fun M ↦
      Finset.measurable_sum (Finset.range M) (fun T _ ↦ hmeas_term T)
    refine measurable_of_tendsto_metrizable hmeas_F (tendsto_pi_nhds.2 fun slots ↦ ?_)
    by_cases hex : ∃ T, 1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧
        slots (T - 1) = true
    · obtain ⟨T₀, hT₀⟩ := id hex
      have hfind : Nat.find hex = T₀ :=
        isNthSlotArrival_unique (by omega) (Nat.find_spec hex) hT₀
      have hval : slotPeriodicStaleness f d slots N = pref T₀ slots := by
        simp only [slotPeriodicStaleness, hN0, ↓reduceIte, hex, ↓reduceDIte, hfind, pref]
      rw [hval]
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_gt_atTop T₀] with M hM
      dsimp only [F, term]
      rw [Finset.sum_eq_single T₀]
      · simp [hT₀]
      · intro T _ hne
        have hnot : ¬ (1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧
            slots (T - 1) = true) :=
          fun hT ↦ hne (isNthSlotArrival_unique (by omega) hT hT₀)
        simp [hnot]
      · intro hnotMem
        exact False.elim (hnotMem (Finset.mem_range.2 hM))
    · have hval : slotPeriodicStaleness f d slots N = 0 := by
        simp only [slotPeriodicStaleness, hN0, ↓reduceIte, hex, ↓reduceDIte]
      rw [hval]
      have hzero : ∀ M, F M slots = 0 := by
        intro M
        dsimp only [F, term]
        apply Finset.sum_eq_zero
        intro T _
        have hnot : ¬ (1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧
            slots (T - 1) = true) := fun hT ↦ hex ⟨T, hT⟩
        simp [hnot]
      simp [hzero]

private theorem slotPeriodicStaleness_interarrivalsToSlots (f : ℕ → ℝ)
    {d : ℕ} (hd : 1 ≤ d) (ξ : ℕ → ℕ) (N : ℕ) :
    slotPeriodicStaleness f d (interarrivalsToSlots ξ) N =
      stalenessCostTotal f (periodicSchedule d) (geometricInterarrivalStream ξ) N := by
  let req := geometricInterarrivalStream ξ
  let slots := interarrivalsToSlots ξ
  by_cases hN0 : N = 0
  · subst hN0
    simp [slotPeriodicStaleness]
  · have hN1 : 1 ≤ N := by omega
    have hslots : ∀ t, slots t = req.isArrivalTime (t + 1) :=
      interarrivalsToSlots_eq_isArrivalTime ξ
    have hr1 : 1 ≤ req.r N := req.one_le_r hN1
    have hsucc : (req.r N - 1) + 1 = req.r N := by omega
    have harr : slots (req.r N - 1) = true := by
      rw [hslots, hsucc]
      exact req.isArrivalTime_r hN1
    have hcnt_all : slotPrefixReqCount slots (req.r N) = N := by
      rw [slotPrefixReqCount_def]
      have himg :
          (Finset.range (req.r N)).filter (fun t ↦ slots t = true) =
            (Finset.Icc 1 N).image (fun j ↦ req.r j - 1) := by
        ext t
        simp only [hslots, Finset.mem_filter, Finset.mem_range, req.isArrivalTime_eq_true_iff,
          Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨htr, j, hj1, hjeq⟩
          exact ⟨j, ⟨hj1, req.r_le_iff.1 (hjeq ▸ Nat.succ_le_of_lt htr)⟩, by omega⟩
        · rintro ⟨j, ⟨hj1, hjN⟩, rfl⟩
          have hrj1 : 1 ≤ req.r j := req.one_le_r hj1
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
    have hcnt_step := slotPrefixReqCount_succ slots (req.r N - 1)
    rw [hsucc, hcnt_all, harr] at hcnt_step
    simp only [ite_true] at hcnt_step
    have hnth : 1 ≤ req.r N ∧ slotPrefixReqCount slots (req.r N - 1) = N - 1 ∧
        slots (req.r N - 1) = true := ⟨hr1, by omega, harr⟩
    have hex : ∃ T, 1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧
        slots (T - 1) = true := ⟨req.r N, hnth⟩
    have hfind : Nat.find hex = req.r N :=
      isNthSlotArrival_unique hN1 (Nat.find_spec hex) hnth
    classical
    have hval : slotPeriodicStaleness f d slots N =
        ∑ t ∈ Finset.Icc 1 (req.r N), if slots (t - 1) then f (t % d) else 0 := by
      simp only [slotPeriodicStaleness, hN0, ↓reduceIte, hex, ↓reduceDIte, hfind]
    rw [hval, stalenessCostTotal_def]
    have hfilt :
        (∑ t ∈ Finset.Icc 1 (req.r N), if slots (t - 1) then f (t % d) else 0) =
          ∑ t ∈ (Finset.Icc 1 (req.r N)).filter (fun t ↦ slots (t - 1) = true),
            f (t % d) := by
      rw [Finset.sum_filter]
    have himg :
        (Finset.Icc 1 (req.r N)).filter (fun t ↦ slots (t - 1) = true) =
          (Finset.Icc 1 N).image req.r := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨ht1, htr⟩, hst⟩
        have hsucc_t : (t - 1) + 1 = t := by omega
        rw [hslots, hsucc_t, req.isArrivalTime_eq_true_iff] at hst
        rcases hst with ⟨j, hj1, rfl⟩
        exact Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨hj1, req.r_le_iff.1 htr⟩, rfl⟩
      · intro ht
        rcases Finset.mem_image.1 ht with ⟨j, hj, rfl⟩
        rw [Finset.mem_Icc] at hj
        have hrj1 : 1 ≤ req.r j := req.one_le_r hj.1
        have hsucc_r : (req.r j - 1) + 1 = req.r j := by omega
        refine ⟨⟨hrj1, req.r_le_iff.2 hj.2⟩, ?_⟩
        rw [hslots, hsucc_r]
        exact req.isArrivalTime_r hj.1
    rw [hfilt, himg, Finset.sum_image (fun i _ j _ h ↦ req.injective h)]
    apply Finset.sum_congr rfl
    intro j _
    rw [aoi_periodicSchedule hd]

private theorem abs_slotPeriodicStaleness_le (f : ℕ → ℝ) (hf0 : f 0 = 0)
    {d : ℕ} (hd : 1 ≤ d) (slots : ℕ → Bool) (N : ℕ) :
    |slotPeriodicStaleness f d slots N| ≤ (N : ℝ) * ∑ t ∈ Finset.Icc 1 (d - 1), |f t| := by
  by_cases hN0 : N = 0
  · subst hN0
    simp [slotPeriodicStaleness]
  · classical
    by_cases hex : ∃ T, 1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧
        slots (T - 1) = true
    · set T₀ := Nat.find hex
      have hspec : 1 ≤ T₀ ∧ slotPrefixReqCount slots (T₀ - 1) = N - 1 ∧
          slots (T₀ - 1) = true := Nat.find_spec hex
      have hval : slotPeriodicStaleness f d slots N =
          ∑ t ∈ Finset.Icc 1 T₀, if slots (t - 1) then f (t % d) else 0 := by
        simp only [slotPeriodicStaleness, hN0, ↓reduceIte, hex, ↓reduceDIte, T₀]
      rw [hval]
      have hfilt_card :
          ((Finset.Icc 1 T₀).filter (fun t ↦ slots (t - 1) = true)).card = N := by
        have hbij :
            ((Finset.Icc 1 T₀).filter (fun t ↦ slots (t - 1) = true)).card =
              slotPrefixReqCount slots T₀ := by
          rw [slotPrefixReqCount_def]
          refine Finset.card_bij (fun t _ ↦ t - 1) ?_ ?_ ?_
          · intro t ht
            obtain ⟨htIcc, hst⟩ := Finset.mem_filter.1 ht
            rw [Finset.mem_Icc] at htIcc
            exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hst⟩
          · intro t₁ ht₁ t₂ ht₂ h
            have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 ht₁).1).1
            have h2 := (Finset.mem_Icc.1 (Finset.mem_filter.1 ht₂).1).1
            omega
          · intro s hs
            obtain ⟨hsr, hss⟩ := Finset.mem_filter.1 hs
            rw [Finset.mem_range] at hsr
            exact ⟨s + 1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hss⟩,
              by omega⟩
        have hsucc : (T₀ - 1) + 1 = T₀ := by omega
        have hc := slotPrefixReqCount_succ slots (T₀ - 1)
        rw [hsucc, hspec.2.1, hspec.2.2] at hc
        simp only [ite_true] at hc
        omega
      let M := ∑ t ∈ Finset.Icc 1 (d - 1), |f t|
      have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
      have hterm : ∀ t : ℕ,
          |if slots (t - 1) then f (t % d) else 0| ≤ if slots (t - 1) then M else 0 := by
        intro t
        by_cases hst : slots (t - 1) = true
        · simp only [hst, ite_true]
          by_cases hmod0 : t % d = 0
          · simp [hmod0, hf0, hM_nn]
          · have hmem : t % d ∈ Finset.Icc 1 (d - 1) := by
              rw [Finset.mem_Icc]
              have hlt : t % d < d := Nat.mod_lt t hd
              omega
            exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (f x)) hmem
        · have hsf : slots (t - 1) = false := Bool.eq_false_iff.2 hst
          simp [hsf]
      calc |∑ t ∈ Finset.Icc 1 T₀, if slots (t - 1) then f (t % d) else 0|
          ≤ ∑ t ∈ Finset.Icc 1 T₀, |if slots (t - 1) then f (t % d) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.Icc 1 T₀, (if slots (t - 1) then M else 0) :=
            Finset.sum_le_sum (fun t _ ↦ hterm t)
        _ = ((Finset.Icc 1 T₀).filter (fun t ↦ slots (t - 1) = true)).card • M := by
            rw [Finset.card_filter, Finset.sum_smul]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases h : slots (t - 1) = true <;> simp [h]
        _ = (N : ℝ) * M := by rw [hfilt_card, nsmul_eq_mul]
    · have hval : slotPeriodicStaleness f d slots N = 0 := by
        simp only [slotPeriodicStaleness, hN0, ↓reduceIte, hex, ↓reduceDIte]
      rw [hval, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg N) (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))

private theorem block_partition_map_bernoulliSlotMeasure
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    (bernoulliSlotMeasure lam h0 h1).map
        (fun slots : ℕ → Bool ↦ fun (k : ℕ) (i : Fin d) ↦ slots (k * d + i.1)) =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun _ : Fin d ↦ bernoulliBoolMeasure lam h0 h1))
        := by
  classical
  let μb := bernoulliBoolMeasure lam h0 h1
  let μd := Measure.pi (fun _ : Fin d ↦ μb)
  let Φ : (ℕ → Bool) → (ℕ → Fin d → Bool) := fun slots k i ↦ slots (k * d + i.1)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.2 (fun k ↦ measurable_pi_iff.2 (fun i ↦ measurable_pi_apply (k * d + i.1)))
  apply Measure.eq_infinitePi
  intro s A hA
  rw [Measure.map_apply hΦ_meas (MeasurableSet.pi s.countable_toSet (fun k _ ↦ hA k))]
  let K := s.sup id + 1
  have hsK : ∀ k ∈ s, k < K := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  let V : Finset (Fin K → Fin d → Bool) :=
    Finset.univ.filter (fun v : Fin K → Fin d → Bool ↦ ∀ k : Fin K, k.1 ∈ s → v k ∈ A k.1)
  have hpre :
      Φ ⁻¹' ((s : Set ℕ).pi A) =
        ⋃ v ∈ V, {slots : ℕ → Bool | ∀ (k : Fin K) (i : Fin d), slots (k.1 * d + i.1) = v k i} := by
    ext slots
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq,
      V, Φ]
    constructor
    · intro h
      refine ⟨fun k i ↦ slots (k.1 * d + i.1), ?_, fun _ _ ↦ rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun k hk ↦ h k.1 hk
    · rintro ⟨v, hvA, hveq⟩ k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvA
      have heq_fun : (fun i : Fin d ↦ slots (k * d + i.1)) = v ⟨k, hsK k hk⟩ := by
        ext i; exact hveq ⟨k, hsK k hk⟩ i
      rw [heq_fun]
      exact hvA ⟨k, hsK k hk⟩ hk
  have hdisj : (V : Set (Fin K → Fin d → Bool)).PairwiseDisjoint
      (fun v ↦ {slots : ℕ → Bool | ∀ (k : Fin K) (i : Fin d), slots (k.1 * d + i.1) = v k i}) := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro slots h1' h2'
    apply hne
    ext k i
    rw [← h1' k i, ← h2' k i]
  have hmeas_v : ∀ v : Fin K → Fin d → Bool,
      MeasurableSet
        {slots : ℕ → Bool | ∀ (k : Fin K) (i : Fin d), slots (k.1 * d + i.1) = v k i} := by
    intro v
    have : {slots : ℕ → Bool | ∀ (k : Fin K) (i : Fin d), slots (k.1 * d + i.1) = v k i} =
        ⋂ k : Fin K, ⋂ i : Fin d, {slots : ℕ → Bool | slots (k.1 * d + i.1) = v k i} := by
      ext slots; simp
    rw [this]
    exact MeasurableSet.iInter (fun k ↦ MeasurableSet.iInter (fun i ↦
      (measurable_pi_apply (k.1 * d + i.1)) (MeasurableSet.singleton _)))
  rw [hpre, measure_biUnion_finset hdisj (fun v _ ↦ hmeas_v v)]
  have hcyl : ∀ v : Fin K → Fin d → Bool,
      bernoulliSlotMeasure lam h0 h1
          {slots : ℕ → Bool | ∀ (k : Fin K) (i : Fin d), slots (k.1 * d + i.1) = v k i} =
        ∏ k : Fin K, μd {v k} := by
    intro v
    let B : ℕ → Set Bool := fun t ↦
      if h : t < K * d then
        {v ⟨t / d, (Nat.div_lt_iff_lt_mul hd).2 h⟩ ⟨t % d, Nat.mod_lt t hd⟩}
      else Set.univ
    have hset_eq :
        {slots : ℕ → Bool | ∀ (k : Fin K) (i : Fin d), slots (k.1 * d + i.1) = v k i} =
          ((Finset.range (K * d) : Finset ℕ) : Set ℕ).pi B := by
      ext slots
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, B]
      constructor
      · intro h t ht; simp only [ht, dite_true, Set.mem_singleton_iff]
        have hdiv : (t / d) * d + t % d = t := by rw [mul_comm]; exact Nat.div_add_mod t d
        simpa [hdiv] using h ⟨t / d, (Nat.div_lt_iff_lt_mul hd).2 ht⟩ ⟨t % d, Nat.mod_lt t hd⟩
      · intro h k i
        have hlt : k.1 * d + i.1 < K * d :=
          (Nat.add_lt_add_left i.2 (k.1 * d)).trans_le
            (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d k.2)
        have ht := h (k.1 * d + i.1) hlt
        simp only [hlt, dite_true, Set.mem_singleton_iff] at ht
        have hq : (k.1 * d + i.1) / d = k.1 := by
          rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.2, add_zero]
        have hr : (k.1 * d + i.1) % d = i.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
        have hidx1 : (⟨(k.1 * d + i.1) / d, (Nat.div_lt_iff_lt_mul hd).2 hlt⟩ : Fin K) = k :=
          Fin.ext hq
        have hidx2 : (⟨(k.1 * d + i.1) % d, Nat.mod_lt _ hd⟩ : Fin d) = i := Fin.ext hr
        rw [hidx1, hidx2] at ht; exact ht
    rw [hset_eq, bernoulliSlotMeasure_def,
      Measure.infinitePi_pi _ (fun t _ ↦ MeasurableSet.of_discrete)]
    have hpi_single : ∀ k : Fin K, μd {v k} = ∏ i : Fin d, μb {v k i} := by
      intro k
      have hsetk : ({v k} : Set (Fin d → Bool)) = Set.univ.pi (fun i : Fin d ↦ {v k i}) := by
        ext b; simp [funext_iff]
      rw [hsetk]; exact Measure.pi_pi (fun _ : Fin d ↦ μb) (fun i : Fin d ↦ {v k i})
    simp_rw [hpi_single]; rw [← Finset.prod_product']
    refine Finset.prod_bij (fun t ht ↦
        (⟨t / d, (Nat.div_lt_iff_lt_mul hd).2 (Finset.mem_range.1 ht)⟩, ⟨t % d, Nat.mod_lt t hd⟩))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ h
      have hq : t₁ / d = t₂ / d := congrArg (fun p ↦ p.1.1) h
      have hr : t₁ % d = t₂ % d := congrArg (fun p ↦ p.2.1) h
      rw [← Nat.div_add_mod' t₁ d, ← Nat.div_add_mod' t₂ d, hq, hr]
    · rintro ⟨k, i⟩ _
      have hlt : k.1 * d + i.1 < K * d :=
        (Nat.add_lt_add_left i.2 (k.1 * d)).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d k.2)
      refine ⟨k.1 * d + i.1, Finset.mem_range.2 hlt, ?_⟩
      ext <;> dsimp only
      · rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt i.2, add_zero]
      · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    · intro t ht; simp only [B, Finset.mem_range.1 ht, ↓reduceDIte]; rfl
  simp_rw [hcyl]
  have hprod_sum :
      (∑ v ∈ V, ∏ k : Fin K, μd {v k}) =
        ∏ k : Fin K, ∑ b ∈ (Finset.univ : Finset (Fin d → Bool)).filter
          (fun b ↦ k.1 ∈ s → b ∈ A k.1), μd {b} := by
    symm; rw [Finset.prod_sum]
    refine Finset.sum_bij (fun p _ k ↦ p k (Finset.mem_univ k)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_pi, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]; exact fun k hk ↦ hp k trivial hk
    · intro p₁ _ p₂ _ h; ext k hk i; exact congrArg (fun f ↦ f k i) h
    · intro v hv
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨fun k _ ↦ v k, Finset.mem_pi.2 (fun k _ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hv k), rfl⟩
    · intro p _
      exact Finset.prod_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, hk⟩, Finset.mem_univ _,
          rfl⟩) (fun _ _ ↦ rfl)
  rw [hprod_sum]
  have hterm (k : Fin K) :
      (∑ b ∈ (Finset.univ : Finset (Fin d → Bool)).filter (fun b ↦ k.1 ∈ s → b ∈ A k.1), μd {b}) =
        if k.1 ∈ s then μd (A k.1) else 1 := by
    by_cases hks : k.1 ∈ s
    · rw [ite_eq_left hks]
      have hset :
          ((Finset.univ.filter (fun b : Fin d → Bool ↦ k.1 ∈ s → b ∈ A k.1) :
            Finset (Fin d → Bool)) : Set (Fin d → Bool)) = A k.1 := by ext b; simp [hks]
      conv_rhs => rw [← hset]
      exact sum_measure_singleton (μ := μd)
    · rw [ite_eq_right hks]
      have hfilt : (Finset.univ : Finset (Fin d → Bool)).filter
          (fun b ↦ k.1 ∈ s → b ∈ A k.1) = Finset.univ := by ext b; simp [hks]
      rw [hfilt]
      exact (sum_measure_singleton (s := (Finset.univ : Finset (Fin d → Bool))) (μ := μd)).trans
        (by simp only [Finset.coe_univ, measure_univ])
  simp_rw [hterm]; rw [Finset.prod_fin_eq_prod_range]
  have hsplit : (Finset.range K) = s ∪ ((Finset.range K) \ s) := by
    ext k; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · intro hk; by_cases h : k ∈ s <;> [left; right] <;> simp_all
    · rintro (hk | hk); exacts [hsK k hk, hk.1]
  have hrew : (∏ k ∈ Finset.range K, if hk : k < K then (if k ∈ s then μd (A k) else 1) else 1) =
      ∏ k ∈ Finset.range K, (if k ∈ s then μd (A k) else 1) :=
    Finset.prod_congr rfl (fun k hk ↦ by simp [Finset.mem_range.1 hk])
  rw [hrew, hsplit, Finset.prod_union disjoint_sdiff_self_right]
  have h1' : ∏ k ∈ s, (if k ∈ s then μd (A k) else 1) = ∏ k ∈ s, μd (A k) :=
    Finset.prod_congr rfl (fun k hk ↦ by simp [hk])
  have h2' : ∏ k ∈ (Finset.range K) \ s, (if k ∈ s then μd (A k) else 1) = 1 :=
    Finset.prod_eq_one (fun k hk ↦ by simp [(Finset.mem_sdiff.1 hk).2])
  rw [h1', h2', mul_one]

private def blockReqCount {d : ℕ} (b : Fin d → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin d)).filter (fun i ↦ b i = true)).card

private def blockStaleCost (f : ℕ → ℝ) {d : ℕ} (b : Fin d → Bool) : ℝ :=
  ∑ i : Fin d, if b i then f ((i.1 + 1) % d) else 0

private theorem integrable_block_pi_ite {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {d : ℕ} (w : Fin d → ℝ) (s : Finset (Fin d)) :
    Integrable (fun b : Fin d → Bool ↦ ∑ i ∈ s, if b i then w i else (0 : ℝ))
      (Measure.pi (fun _ : Fin d ↦ bernoulliBoolMeasure lam h0 h1)) := by
  classical
  let μd := Measure.pi (fun _ : Fin d ↦ bernoulliBoolMeasure lam h0 h1)
  have hint_term : ∀ i : Fin d,
      Integrable (fun b : Fin d → Bool ↦ if b i then w i else (0 : ℝ)) μd := by
    intro i
    have hm : Measurable (fun b : Fin d → Bool ↦ if b i then w i else (0 : ℝ)) :=
      (Measurable.of_discrete (f := fun x : Bool ↦ if x then w i else (0 : ℝ))).comp
        (measurable_pi_apply i)
    refine Integrable.of_bound hm.aestronglyMeasurable |w i|
      (Filter.Eventually.of_forall fun b ↦ ?_)
    rw [Real.norm_eq_abs]; cases b i <;> simp
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hint_term a).add ih

private theorem integral_block_pi_ite {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {d : ℕ} (w : Fin d → ℝ) (s : Finset (Fin d)) :
    ∫ b : Fin d → Bool, (∑ i ∈ s, if b i then w i else (0 : ℝ))
      ∂(Measure.pi (fun _ : Fin d ↦ bernoulliBoolMeasure lam h0 h1)) =
      ∑ i ∈ s, lam * w i := by
  classical
  let μd := Measure.pi (fun _ : Fin d ↦ bernoulliBoolMeasure lam h0 h1)
  let μb := bernoulliBoolMeasure lam h0 h1
  have hint_term : ∀ i : Fin d,
      Integrable (fun b : Fin d → Bool ↦ if b i then w i else (0 : ℝ)) μd := by
    intro i
    have hm : Measurable (fun b : Fin d → Bool ↦ if b i then w i else (0 : ℝ)) :=
      (Measurable.of_discrete (f := fun x : Bool ↦ if x then w i else (0 : ℝ))).comp
        (measurable_pi_apply i)
    refine Integrable.of_bound hm.aestronglyMeasurable |w i|
      (Filter.Eventually.of_forall fun b ↦ ?_)
    rw [Real.norm_eq_abs]; cases b i <;> simp
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hint_term a) (integrable_block_pi_ite h0 h1 w s), ih]
    congr 1
    have hmap : μd.map (fun b : Fin d → Bool ↦ b a) = μb := by
      have heval := Measure.pi_map_eval (fun _ : Fin d ↦ μb) a
      simp only [measure_univ, Finset.prod_const_one, one_smul] at heval; exact heval
    let g : Bool → ℝ := fun x ↦ if x then w a else 0
    have hint_eq : ∫ b : Fin d → Bool, g (b a) ∂μd = ∫ x, g x ∂μb := by
      rw [← hmap, integral_map (measurable_pi_apply a).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    rw [hint_eq]; dsimp only [μb]
    rw [bernoulliBoolMeasure_def,
      ProbabilityTheory.integral_bernoulliMeasure true false (rateUnitInterval lam h0 h1) g]
    simp [g]

private theorem integral_blockReqCount {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (d : ℕ) :
    ∫ b : Fin d → Bool, (blockReqCount b : ℝ)
      ∂(Measure.pi (fun _ : Fin d ↦ bernoulliBoolMeasure lam h0 h1)) = lam * (d : ℝ) := by
  have hcast : ∀ b : Fin d → Bool,
      (blockReqCount b : ℝ) = ∑ i : Fin d, if b i then (1 : ℝ) else 0 := by
    intro b; unfold blockReqCount; rw [Finset.card_filter]; push_cast; rfl
  simp_rw [hcast, integral_block_pi_ite]; simp [mul_comm]

private theorem integral_blockStaleCost {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (f : ℕ → ℝ) (hf0 : f 0 = 0) {d : ℕ} (hd : 1 ≤ d) :
    ∫ b : Fin d → Bool, blockStaleCost f b
      ∂(Measure.pi (fun _ : Fin d ↦ bernoulliBoolMeasure lam h0 h1)) =
      lam * ∑ t ∈ Finset.Icc 1 (d - 1), f t := by
  unfold blockStaleCost; rw [integral_block_pi_ite, ← Finset.mul_sum]; congr 1
  have hsplit : (Finset.univ : Finset (Fin d)) =
      insert ⟨d - 1, by omega⟩ ((Finset.univ : Finset (Fin d)).filter (fun i ↦ i.1 < d - 1)) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hlast : f (((⟨d - 1, by omega⟩ : Fin d).1 + 1) % d) = 0 := by
    have hadd : (d - 1) + 1 = d := by omega
    simp [hadd, hf0]
  rw [hlast, zero_add]
  refine Finset.sum_bij (fun (i : Fin d) _ ↦ i.1 + 1) ?_ ?_ ?_ ?_
  · intro i hi; have hilt : i.1 < d - 1 := (Finset.mem_filter.1 hi).2; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ h; exact Fin.ext (by omega)
  · intro t ht; rw [Finset.mem_Icc] at ht
    refine ⟨⟨t - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Nat.sub_add_cancel ht.1⟩
    dsimp only; omega
  · intro i hi; have hilt : i.1 < d - 1 :=
    (Finset.mem_filter.1 hi).2; rw [Nat.mod_eq_of_lt (by omega)]

private theorem slotPrefixReqCount_block_decomp (slots : ℕ → Bool) (d Q : ℕ) :
    slotPrefixReqCount slots (Q * d) =
      ∑ k ∈ Finset.range Q, blockReqCount (fun i : Fin d ↦ slots (k * d + i.1)) := by
  rw [slotPrefixReqCount_def]; unfold blockReqCount
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hsplit : Finset.range ((Q + 1) * d) =
      Finset.range (Q * d) ∪ Finset.Ico (Q * d) ((Q + 1) * d) := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : Q * d ≤ (Q + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ Q); omega
    have hdisj : Disjoint (Finset.range (Q * d)) (Finset.Ico (Q * d) ((Q + 1) * d)) :=
      Finset.disjoint_left.2 (fun _ h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      ih, Finset.sum_range_succ]
    congr 1; have hmul : (Q + 1) * d = Q * d + d := Nat.succ_mul Q d
    refine Finset.card_bij (fun t ht ↦ ⟨t - Q * d, by
      have htIco := Finset.mem_Ico.1 (Finset.mem_filter.1 ht).1; omega⟩) ?_ ?_ ?_
    · intro t ht; obtain ⟨htIco, hst⟩ := Finset.mem_filter.1 ht; rw [Finset.mem_Ico] at htIco
      have hadd : Q * d + (t - Q * d) = t := by omega
      simp [hadd, hst]
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 := (Finset.mem_Ico.1 (Finset.mem_filter.1 ht₁).1).1
      have h2 := (Finset.mem_Ico.1 (Finset.mem_filter.1 ht₂).1).1
      have hsub : t₁ - Q * d = t₂ - Q * d := congrArg Fin.val h; omega
    · intro i hi; have hsi : slots (Q * d + i.1) = true := (Finset.mem_filter.1 hi).2
      refine ⟨Q * d + i.1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, hsi⟩, ?_⟩
      ext; dsimp only; omega

private theorem periodicPrefixStaleness_block_decomp (f : ℕ → ℝ) (d : ℕ)
    (slots : ℕ → Bool) (Q : ℕ) :
    (∑ t ∈ Finset.Icc 1 (Q * d), if slots (t - 1) then f (t % d) else 0) =
      ∑ k ∈ Finset.range Q, blockStaleCost f (fun i : Fin d ↦ slots (k * d + i.1)) := by
  unfold blockStaleCost
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hsplit : Finset.Icc 1 ((Q + 1) * d) =
        Finset.Icc 1 (Q * d) ∪ Finset.Ico (Q * d + 1) ((Q + 1) * d + 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      have : Q * d ≤ (Q + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ Q); omega
    have hdisj : Disjoint (Finset.Icc 1 (Q * d)) (Finset.Ico (Q * d + 1) ((Q + 1) * d + 1)) :=
      Finset.disjoint_left.2 (fun _ h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega)
    rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
    congr 1; have hmul : (Q + 1) * d = Q * d + d := Nat.succ_mul Q d
    refine Finset.sum_bij (fun t ht ↦ ⟨t - Q * d -
      1, by rw [Finset.mem_Ico] at ht; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Ico] at ht₁ ht₂
      have hsub : t₁ - Q * d - 1 = t₂ - Q * d - 1 := congrArg Fin.val h; omega
    · intro i _; refine ⟨Q * d + (i.1 +
      1), Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩; ext; dsimp only; omega
    · intro t ht; rw [Finset.mem_Ico] at ht
      have hsub : t - 1 = Q * d + (t - Q * d - 1) := by omega
      have hmod : t % d = ((t - Q * d - 1) + 1) % d := by
        have hteq : t = ((t - Q * d - 1) + 1) + Q * d := by omega
        conv_lhs => rw [hteq, Nat.add_mul_mod_self_right]
      rw [hsub, hmod]

private theorem inv_mul_sum_sub_const (a : ℕ → ℝ) (c : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (a k - c) + c = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, a k := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ hK_ne, one_mul, sub_add_cancel]

private theorem ae_tendsto_slotPeriodicStaleness_div
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (f : ℕ → ℝ) (hf0 : f 0 = 0) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ slots ∂(bernoulliSlotMeasure lam h0.le h1),
      Tendsto (fun N : ℕ ↦ slotPeriodicStaleness f d slots N / (N : ℝ))
        atTop (nhds ((∑ t ∈ Finset.Icc 1 (d - 1), f t) / (d : ℝ))) := by
  let μb := bernoulliBoolMeasure lam h0.le h1
  let μd := Measure.pi (fun _ : Fin d ↦ μb)
  let Pblock := Measure.infinitePi (fun _ : ℕ ↦ μd)
  let Φ : (ℕ → Bool) → (ℕ → Fin d → Bool) := fun slots k i ↦ slots (k * d + i.1)
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.2 (fun k ↦ measurable_pi_iff.2 (fun i ↦ measurable_pi_apply (k * d + i.1)))
  have hindep_req : iIndepFun (fun k (ω : ℕ → Fin d → Bool) ↦ (blockReqCount (ω k) : ℝ)) Pblock :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ b ↦ (blockReqCount b : ℝ))
      (fun _ ↦ Measurable.of_discrete)
  have hslln_req := ProbabilityTheory.strong_law_ae_real_of_uniform_bdd hindep_req
    (fun k ↦ ((Measurable.of_discrete (f := fun b : Fin d → Bool ↦ (blockReqCount b : ℝ))).comp
      (measurable_pi_apply k)).aemeasurable)
    ⟨(d : ℝ), fun k ω ↦ by
      rw [Nat.abs_cast]; exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)⟩
  have hindep_cost : iIndepFun (fun k (ω : ℕ → Fin d → Bool) ↦ blockStaleCost f (ω k)) Pblock :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ b ↦ blockStaleCost f b)
      (fun _ ↦ Measurable.of_discrete)
  let B := ∑ t ∈ Finset.Icc 1 (d - 1), |f t|
  have hslln_cost := ProbabilityTheory.strong_law_ae_real_of_uniform_bdd hindep_cost
    (fun k ↦ ((Measurable.of_discrete (f := blockStaleCost f)).comp
      (measurable_pi_apply k)).aemeasurable)
    ⟨B, fun k ω ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i : Fin d, |if (ω k) i then f ((i.1 + 1) % d) else 0| ≤
          if i.1 < d - 1 then |f (i.1 + 1)| else 0 := by
        intro i; by_cases hilt : i.1 < d - 1
        · rw [ite_eq_left hilt, Nat.mod_eq_of_lt (by omega)]; cases (ω k) i <;> simp
        · have hieq : i.1 = d - 1 := by omega
          have hadd : i.1 + 1 = d := by omega
          rw [ite_eq_right hilt, hadd, Nat.mod_self, hf0]; simp
      refine (Finset.sum_le_sum (fun i _ ↦ hterm i)).trans_eq ?_
      have hsplit : (Finset.univ : Finset (Fin d)) =
          insert ⟨d - 1, by omega⟩ ((Finset.univ : Finset (Fin d)).filter (fun i ↦ i.1 < d -
            1)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
          Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [lt_self_iff_false, ↓reduceIte, zero_add]
      refine Finset.sum_bij (fun (i : Fin d) _ ↦ i.1 + 1)
        (fun i hi ↦ Finset.mem_Icc.2 ⟨by omega, by have := (Finset.mem_filter.1 hi).2; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun t ht ↦ ⟨⟨t - 1, by rw [Finset.mem_Icc] at ht; omega⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; rw [Finset.mem_Icc] at ht; omega⟩,
          Nat.sub_add_cancel (Finset.mem_Icc.1 ht).1⟩)
        (fun i hi ↦ by simp [(Finset.mem_filter.1 hi).2])⟩
  have hae_block :
      ∀ᵐ ω ∂Pblock,
        Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, (blockReqCount (ω k) : ℝ))
          atTop (nhds (lam * (d : ℝ))) ∧
        Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, blockStaleCost f (ω k))
          atTop (nhds (lam * ∑ t ∈ Finset.Icc 1 (d - 1), f t)) := by
    filter_upwards [hslln_req, hslln_cost] with ω hreq hcost
    refine ⟨?_, ?_⟩
    · refine Tendsto.congr' ?_ (by simpa using hreq.add_const (lam * (d : ℝ)))
      filter_upwards [eventually_ge_atTop 1] with Q hQ1
      have hsum : (∑ k ∈ Finset.range Q, ∫ ω', (blockReqCount (ω' k) : ℝ) ∂Pblock) =
          ∑ _k ∈ Finset.range Q, (lam * (d : ℝ)) := by
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        have hmap : Pblock.map (fun ω' : ℕ → Fin d → Bool ↦ ω' k) = μd :=
          Measure.infinitePi_map_eval _ k
        have hint_eq : ∫ ω', (blockReqCount (ω' k) : ℝ) ∂Pblock =
            ∫ b : Fin d → Bool, (blockReqCount b : ℝ) ∂μd := by
          rw [← hmap, integral_map (measurable_pi_apply k).aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
        rw [hint_eq, integral_blockReqCount h0.le h1 d]
      rw [hsum, ← Finset.sum_sub_distrib]
      exact inv_mul_sum_sub_const (fun k ↦ (blockReqCount (ω k) : ℝ)) _ hQ1
    · refine Tendsto.congr' ?_
        (by simpa using hcost.add_const (lam * ∑ t ∈ Finset.Icc 1 (d - 1), f t))
      filter_upwards [eventually_ge_atTop 1] with Q hQ1
      have hsum : (∑ k ∈ Finset.range Q, ∫ ω', blockStaleCost f (ω' k) ∂Pblock) =
          ∑ _k ∈ Finset.range Q, (lam * ∑ t ∈ Finset.Icc 1 (d - 1), f t) := by
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        have hmap : Pblock.map (fun ω' : ℕ → Fin d → Bool ↦ ω' k) = μd :=
          Measure.infinitePi_map_eval _ k
        have hint_eq : ∫ ω', blockStaleCost f (ω' k) ∂Pblock =
            ∫ b : Fin d → Bool, blockStaleCost f b ∂μd := by
          rw [← hmap, integral_map (measurable_pi_apply k).aemeasurable
            Measurable.of_discrete.aestronglyMeasurable]
        rw [hint_eq, integral_blockStaleCost h0.le h1 f hf0 hd]
      rw [hsum, ← Finset.sum_sub_distrib]
      exact inv_mul_sum_sub_const (fun k ↦ blockStaleCost f (ω k)) _ hQ1
  have hmap_eq : (bernoulliSlotMeasure lam h0.le h1).map Φ = Pblock :=
    block_partition_map_bernoulliSlotMeasure h0.le h1 hd
  have hmeas_set : MeasurableSet
      {ω : ℕ → Fin d → Bool |
        Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, (blockReqCount (ω k) : ℝ))
          atTop (nhds (lam * (d : ℝ))) ∧
        Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, blockStaleCost f (ω k))
          atTop (nhds (lam * ∑ t ∈ Finset.Icc 1 (d - 1), f t))} := by
    have hm1 := measurableSet_tendsto (l := (Filter.atTop : Filter ℕ)) (nhds (lam * (d : ℝ)))
      (f := fun Q (ω : ℕ → Fin d →
        Bool) ↦ (Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, (blockReqCount (ω k) : ℝ))
      (fun Q ↦ measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (Measurable.of_discrete (f :=
          fun b : Fin d → Bool ↦ (blockReqCount b : ℝ))).comp (measurable_pi_apply k)))
    have hm2 := measurableSet_tendsto (l := (Filter.atTop : Filter ℕ))
      (nhds (lam * ∑ t ∈ Finset.Icc 1 (d - 1), f t))
      (f := fun Q (ω : ℕ → Fin d → Bool) ↦ (Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, blockStaleCost f (ω k))
      (fun Q ↦ measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (Measurable.of_discrete (f := blockStaleCost f)).comp (measurable_pi_apply k)))
    exact hm1.inter hm2
  rw [← hmap_eq, ae_map_iff hΦ_meas.aemeasurable hmeas_set] at hae_block
  filter_upwards [hae_block] with slots ⟨hreq_lim, hcost_lim⟩
  have hlamd_pos : 0 < lam * (d : ℝ) := mul_pos h0 (Nat.cast_pos.2 hd)
  have hinf : ∀ M : ℕ, ∃ T : ℕ, M ≤ slotPrefixReqCount slots T := by
    by_contra hex; push Not at hex; obtain ⟨M, hM⟩ := hex
    have hQ_lim : Tendsto (fun Q : ℕ ↦
        (Q : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, (blockReqCount (Φ slots k) : ℝ)) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (M : ℝ))
      filter_upwards [eventually_ge_atTop 1] with Q _
      rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast,
        abs_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _))]
      have hsum_eq : (∑ k ∈ Finset.range Q, (blockReqCount (Φ slots k) : ℝ)) =
          (slotPrefixReqCount slots (Q * d) : ℝ) := by
        exact_mod_cast (slotPrefixReqCount_block_decomp slots d Q).symm
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hM (Q * d)).le)
        (inv_nonneg.2 (Nat.cast_nonneg _))
    linarith [tendsto_nhds_unique hQ_lim hreq_lim]
  have hT_spec : ∀ N : ℕ, 1 ≤ N →
      ∃ T : ℕ, 1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧ slots (T - 1) = true := by
    intro N hN1; classical obtain ⟨T₁, hT₁⟩ := hinf N
    have hexN : ∃ t, N ≤ slotPrefixReqCount slots t := ⟨T₁, hT₁⟩
    let T := Nat.find hexN; have hT_ge : N ≤ slotPrefixReqCount slots T := Nat.find_spec hexN
    have hT_ne : T ≠ 0 := fun h0' ↦ by rw [h0', slotPrefixReqCount_zero] at hT_ge; omega
    have hT_prev : slotPrefixReqCount slots (T - 1) < N :=
      Nat.lt_of_not_ge (Nat.find_min hexN (by omega : T - 1 < T))
    have hstep := slotPrefixReqCount_succ slots (T - 1)
    have hsucc : (T - 1) + 1 = T := by omega
    rw [hsucc] at hstep
    have hhit : slots (T - 1) = true := by
      by_contra hfalse; rw [Bool.eq_false_iff.2 hfalse] at hstep
      simp only [Bool.false_eq_true, ite_false, add_zero] at hstep; omega
    rw [hhit] at hstep; simp only [ite_true] at hstep; exact ⟨T, by omega, by omega, hhit⟩
  let Tof : ℕ → ℕ := fun N ↦ if h : 1 ≤ N then Nat.find (hT_spec N h) else 0
  have hTof_spec : ∀ {N : ℕ}, 1 ≤ N →
      1 ≤ Tof N ∧ slotPrefixReqCount slots (Tof N - 1) = N - 1 ∧ slots (Tof N - 1) = true :=
    fun {N} hN1 ↦ by simpa [Tof, hN1] using Nat.find_spec (hT_spec N hN1)
  have hTof_ge_N : ∀ {N : ℕ}, 1 ≤ N → N ≤ Tof N := by
    intro N hN1; obtain ⟨hT1, hcnt, hs⟩ := hTof_spec hN1
    have hstep := slotPrefixReqCount_succ slots (Tof N - 1)
    have hsucc : (Tof N - 1) + 1 = Tof N := by omega
    rw [hsucc, hcnt, hs] at hstep; simp only [ite_true] at hstep
    have hle : slotPrefixReqCount slots (Tof N) ≤ Tof N := by
      rw [slotPrefixReqCount_def]; exact (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  let Qof : ℕ → ℕ := fun N ↦ Tof N / d
  have hQof_atTop : Tendsto Qof atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; refine ⟨max 1 ((b + 1) * d), fun N hN ↦ ?_⟩
    have hNb : (b + 1) * d ≤ Tof N :=
      ((le_max_right _ _).trans hN).trans (hTof_ge_N ((le_max_left _ _).trans hN))
    exact (Nat.le_div_iff_mul_le hd).2 (by linarith)
  have hinvQ_zero : Tendsto (fun N ↦ ((Qof N : ℝ))⁻¹) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hQof_atTop
  have hreq_comp := hreq_lim.comp hQof_atTop
  have hcost_comp := hcost_lim.comp hQof_atTop
  have hreq_diff : Tendsto (fun N : ℕ ↦
      ((Qof N : ℝ))⁻¹ * ((N : ℝ) - ∑ k ∈ Finset.range (Qof N), (blockReqCount (Φ slots k) : ℝ)))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hinvQ_zero.mul_const (d : ℝ))
    filter_upwards [eventually_ge_atTop 1] with N hN1
    obtain ⟨hT1, hcnt, hs⟩ := hTof_spec hN1
    have hstep := slotPrefixReqCount_succ slots (Tof N - 1)
    have hsucc : (Tof N - 1) + 1 = Tof N := by omega
    rw [hsucc, hcnt, hs] at hstep; simp only [ite_true] at hstep
    have hN_eq : slotPrefixReqCount slots (Tof N) = N := by omega
    have hdiv_le : Qof N * d ≤ Tof N := Nat.div_mul_le_self (Tof N) d
    have hlt_succ : Tof N < (Qof N + 1) * d := by
      change Tof N < (Tof N / d + 1) * d
      have h1' : (Tof N / d + 1) * d = Tof N / d * d + d := by ring
      have hmod := Nat.mod_lt (Tof N) hd; have hdm := Nat.div_add_mod' (Tof N) d; omega
    have h1' : slotPrefixReqCount slots (Qof N * d) ≤ N :=
      (slotPrefixReqCount_mono slots hdiv_le).trans_eq hN_eq
    have h2' : N ≤ slotPrefixReqCount slots (Qof N * d) + d := by
      have hsplit : Finset.range (Tof N) =
        Finset.range (Qof N * d) ∪ Finset.Ico (Qof N * d) (Tof N) := by
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (Qof N * d)) (Finset.Ico (Qof N * d) (Tof N)) :=
        Finset.disjoint_left.2 (fun _ a b ↦ by simp at a b; omega)
      have hcard_le : slotPrefixReqCount slots (Tof N) ≤
        slotPrefixReqCount slots (Qof N * d) + d := by
        rw [slotPrefixReqCount_def, slotPrefixReqCount_def, hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
        have hcard_ico : ((Finset.Ico (Qof N * d) (Tof N)).filter (fun t ↦ slots t =
          true)).card ≤ d := by
          refine (Finset.card_filter_le _ _).trans ?_; rw [Nat.card_Ico]
          have : (Qof N + 1) * d = Qof N * d + d := by ring
          omega
        omega
      linarith [hN_eq]
    have hsum_eq : (∑ k ∈ Finset.range (Qof N), (blockReqCount (Φ slots k) : ℝ)) =
        (slotPrefixReqCount slots (Qof N * d) : ℝ) := by
      exact_mod_cast (slotPrefixReqCount_block_decomp slots d (Qof N)).symm
    rw [hsum_eq]
    have h1r : (slotPrefixReqCount slots (Qof N * d) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 h1'
    have h2r : (N : ℝ) ≤ (slotPrefixReqCount slots (Qof N * d) : ℝ) + (d : ℝ) := by
      exact_mod_cast h2'
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hcost_diff : Tendsto (fun N : ℕ ↦
      ((Qof N : ℝ))⁻¹ * (slotPeriodicStaleness f d slots N -
        ∑ k ∈ Finset.range (Qof N), blockStaleCost f (Φ slots k)))
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hinvQ_zero.mul_const B)
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN0 : N ≠ 0 := by omega
    have hex : ∃ T, 1 ≤ T ∧ slotPrefixReqCount slots (T - 1) = N - 1 ∧ slots (T - 1) = true :=
      ⟨Tof N, hTof_spec hN1⟩
    have hfind : Nat.find hex = Tof N :=
      isNthSlotArrival_unique hN1 (Nat.find_spec hex) (hTof_spec hN1)
    have hval : slotPeriodicStaleness f d slots N =
        ∑ t ∈ Finset.Icc 1 (Tof N), if slots (t - 1) then f (t % d) else 0 := by
      simp only [slotPeriodicStaleness, hN0, ↓reduceIte, hex, ↓reduceDIte, hfind]
    have hsum_eq : (∑ k ∈ Finset.range (Qof N), blockStaleCost f (Φ slots k)) =
        ∑ t ∈ Finset.Icc 1 (Qof N * d), if slots (t - 1) then f (t % d) else 0 :=
      (periodicPrefixStaleness_block_decomp f d slots (Qof N)).symm
    rw [hval, hsum_eq]
    have hdiv_le : Qof N * d ≤ Tof N := Nat.div_mul_le_self (Tof N) d
    have hlt_succ : Tof N < (Qof N + 1) * d := by
      change Tof N < (Tof N / d + 1) * d
      have : (Tof N / d + 1) * d = Tof N / d * d + d := by ring
      have hmod := Nat.mod_lt (Tof N) hd; have hdm := Nat.div_add_mod' (Tof N) d; omega
    have hsplit : Finset.Icc 1 (Tof N) =
        Finset.Icc 1 (Qof N * d) ∪ Finset.Ico (Qof N * d + 1) (Tof N + 1) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Icc 1 (Qof N * d)) (Finset.Ico (Qof N * d + 1) (Tof N + 1)) :=
      Finset.disjoint_left.2 (fun _ a b ↦ by simp at a b; omega)
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    have hrem_abs :
        |∑ t ∈ Finset.Ico (Qof N * d + 1) (Tof N + 1), if slots (t - 1) then f (t % d) else 0| ≤
          B := by
      have hle_sum :
          |∑ t ∈ Finset.Ico (Qof N * d + 1) (Tof N + 1), if slots (t - 1) then f (t % d) else 0| ≤
            ∑ t ∈ Finset.Ico (Qof N * d + 1) (Tof N + 1), |f (t % d)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ by cases slots (t -
          1) <;> simp)
      have hinj : Set.InjOn (fun t ↦ t % d) (Finset.Ico (Qof N * d + 1) (Tof N + 1)) := by
        intro t₁ ht₁ t₂ ht₂ hmod
        rw [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
        have : (Qof N + 1) * d = Qof N * d + d := by ring
        have hq1 : t₁ / d = Qof N := by
          have hteq : t₁ = (t₁ - Qof N * d) + Qof N * d := by omega
          rw [hteq, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
        have hq2 : t₂ / d = Qof N := by
          have hteq : t₂ = (t₂ - Qof N * d) + Qof N * d := by omega
          rw [hteq, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
        have hmod' : t₁ % d = t₂ % d := hmod
        rw [← Nat.div_add_mod' t₁ d, ← Nat.div_add_mod' t₂ d, hq1, hq2, hmod']
      have himg : (Finset.Ico (Qof N * d + 1) (Tof N +
        1)).image (fun t ↦ t % d) ⊆ Finset.Icc 1 (d - 1) := by
        intro r hr; rcases Finset.mem_image.1 hr with ⟨t, ht, rfl⟩; rw [Finset.mem_Ico] at ht
        have : (Qof N + 1) * d = Qof N * d + d := by ring
        have hteq : t = (t - Qof N * d) + Qof N * d := by omega
        have hmod : t % d = t - Qof N * d := by
          conv_lhs => rw [hteq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [Finset.mem_Icc, hmod]; omega
      rw [(Finset.sum_image (f := fun r ↦ |f r|) hinj).symm] at hle_sum
      exact hle_sum.trans (Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ abs_nonneg _))
    rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hrem_abs (inv_nonneg.2 (Nat.cast_nonneg _))
  have hnum_lim := hcost_comp.add hcost_diff
  have hden_lim := hreq_comp.add hreq_diff
  rw [add_zero] at hnum_lim hden_lim
  have hratio := hnum_lim.div hden_lim hlamd_pos.ne'
  have hlim_eq : (lam * ∑ t ∈ Finset.Icc 1 (d - 1), f t) / (lam * (d : ℝ)) =
      (∑ t ∈ Finset.Icc 1 (d - 1), f t) / (d : ℝ) := by field_simp [h0.ne']
  rw [hlim_eq] at hratio
  refine Tendsto.congr' ?_ hratio
  filter_upwards [eventually_ge_atTop (d + 1)] with N hN_big
  have hN1 : 1 ≤ N := by omega
  have hT_ge : d + 1 ≤ Tof N := hN_big.trans (hTof_ge_N hN1)
  have hQ_pos : 1 ≤ Qof N := (Nat.le_div_iff_mul_le hd).2 (by omega)
  have hQ_ne : (Qof N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only [Function.comp_apply, Pi.div_apply]; field_simp [hQ_ne, hN_ne]; ring

private theorem integrable_interarrivalTime_div {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (d N : ℕ) :
    Integrable (fun ξ : ℕ → ℕ ↦ ((interarrivalTime ξ N / d : ℕ) : ℝ))
      (bernoulliArrivalMeasure lam h0.le h1) := by
  have hmeas : Measurable (fun ξ : ℕ → ℕ ↦ ((interarrivalTime ξ N / d : ℕ) : ℝ)) := by
    let restrictN : (ℕ → ℕ) → (Fin N → ℕ) := fun ξ i ↦ ξ i.1
    let evalN : (Fin N → ℕ) → ℝ := fun u ↦
      ((interarrivalTime (fun i ↦ if h : i < N then u ⟨i, h⟩ else 0) N / d : ℕ) : ℝ)
    have heq : (fun ξ : ℕ → ℕ ↦ ((interarrivalTime ξ N / d : ℕ) : ℝ)) = evalN ∘ restrictN := by
      ext ξ; dsimp only [Function.comp_apply, evalN, restrictN]
      have hc : interarrivalTime ξ N =
          interarrivalTime (fun i ↦ if h : i < N then ξ i else 0) N :=
        interarrivalTime_congr (fun i hi ↦ by simp [hi])
      rw [hc]
    rw [heq]
    exact Measurable.of_discrete.comp (measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1))
  refine Integrable.mono' (integrable_interarrivalTime h0 h1 N) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, Nat.abs_cast]; exact Nat.cast_le.2 (Nat.div_le_self _ d)

theorem hasBernoulliLongTermAvgCost_periodicPolicy {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) (hf0 : f 0 = 0) {d : ℕ} (hd : 1 ≤ d) :
    HasBernoulliLongTermAvgCost lam h0.le h1 f p (periodicPolicy d)
      (periodicAvgCostFormula f p lam d) := by
  let P := bernoulliArrivalMeasure lam h0.le h1
  let Ps := bernoulliSlotMeasure lam h0.le h1
  have htotal_eq : ∀ N ξ,
      totalCost f p (periodicPolicy d (geometricInterarrivalStream ξ))
          (geometricInterarrivalStream ξ) N =
        slotPeriodicStaleness f d (interarrivalsToSlots ξ) N +
          p * ((interarrivalTime ξ N / d : ℕ) : ℝ) := by
    intro N ξ
    rw [totalCost_def, periodicPolicy_apply,
      updateCount_periodicSchedule hd (geometricInterarrivalStream ξ) N,
      geometricInterarrivalStream_r, slotPeriodicStaleness_interarrivalsToSlots f hd ξ N]
  have hint_stal : ∀ N,
    Integrable (fun ξ ↦ slotPeriodicStaleness f d (interarrivalsToSlots ξ) N) P := by
    intro N
    have hslot_int : Integrable (fun slots ↦ slotPeriodicStaleness f d slots N) Ps := by
      refine Integrable.of_bound (measurable_slotPeriodicStaleness f d N).aestronglyMeasurable
        ((N : ℝ) * ∑ t ∈ Finset.Icc 1 (d - 1), |f t|) (Filter.Eventually.of_forall fun slots ↦ ?_)
      rw [Real.norm_eq_abs]; exact abs_slotPeriodicStaleness_le f hf0 hd slots N
    have hslot_int' : Integrable (fun slots ↦ slotPeriodicStaleness f d slots N)
        (P.map interarrivalsToSlots) := by
      rw [map_interarrivalsToSlots_bernoulliArrivalMeasure h0 h1]; exact hslot_int
    exact (integrable_map_measure (measurable_slotPeriodicStaleness f d N).aestronglyMeasurable
      measurable_interarrivalsToSlots.aemeasurable).1 hslot_int'
  have hint_upd : ∀ N, Integrable (fun ξ ↦ p * ((interarrivalTime ξ N / d : ℕ) : ℝ)) P :=
    fun N ↦ (integrable_interarrivalTime_div h0 h1 d N).const_mul p
  rw [hasBernoulliLongTermAvgCost_iff]
  refine ⟨fun N ↦ ?_, ?_⟩
  · have hfn : (fun ξ ↦ totalCost f p (periodicPolicy d (geometricInterarrivalStream ξ))
        (geometricInterarrivalStream ξ) N) =
        (fun ξ ↦ slotPeriodicStaleness f d (interarrivalsToSlots ξ) N +
          p * ((interarrivalTime ξ N / d : ℕ) : ℝ)) := funext (htotal_eq N)
    rw [hfn]; exact (hint_stal N).add (hint_upd N)
  · have hlim_stal :
        Tendsto (fun N : ℕ ↦ (∫ ξ,
          slotPeriodicStaleness f d (interarrivalsToSlots ξ) N ∂P) / (N : ℝ))
          atTop (nhds ((∑ t ∈ Finset.Icc 1 (d - 1), f t) / (d : ℝ))) := by
      let B := ∑ t ∈ Finset.Icc 1 (d - 1), |f t|
      let F : ℕ → (ℕ → Bool) → ℝ := fun N slots ↦ slotPeriodicStaleness f d slots N / (N : ℝ)
      have h_dom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun N ↦ ((measurable_slotPeriodicStaleness f d N).div_const (N : ℝ)).aestronglyMeasurable)
        (integrable_const B)
        (fun N ↦ Filter.Eventually.of_forall fun slots ↦ by
          rw [Real.norm_eq_abs]
          by_cases hN0 : N = 0
          · subst hN0; simp [slotPeriodicStaleness, B, Finset.sum_nonneg]
          · rw [abs_div, Nat.abs_cast]
            exact (div_le_iff₀ (Nat.cast_pos.2 (by omega))).2
              (by simpa [mul_comm] using abs_slotPeriodicStaleness_le f hf0 hd slots N))
        (ae_tendsto_slotPeriodicStaleness_div h0 h1 f hf0 hd)
      rw [(by simp [integral_const] :
        ∫ _slots, ((∑ t ∈ Finset.Icc 1 (d - 1), f t) / (d : ℝ)) ∂Ps =
          (∑ t ∈ Finset.Icc 1 (d - 1), f t) / (d : ℝ))] at h_dom
      refine Tendsto.congr (fun N ↦ ?_) h_dom
      change ∫ x, slotPeriodicStaleness f d x N / (N : ℝ) ∂Ps =
        (∫ ξ, slotPeriodicStaleness f d (interarrivalsToSlots ξ) N ∂P) / (N : ℝ)
      rw [integral_div]; congr 1; dsimp only [Ps, P]
      rw [← map_interarrivalsToSlots_bernoulliArrivalMeasure h0 h1,
        integral_map measurable_interarrivalsToSlots.aemeasurable
          (measurable_slotPeriodicStaleness f d N).aestronglyMeasurable]
    have hlim_upd :
        Tendsto (fun N : ℕ ↦ (∫ ξ, p * ((interarrivalTime ξ N / d : ℕ) : ℝ) ∂P) / (N : ℝ))
          atTop (nhds (p / (lam * (d : ℝ)))) := by
      have hint_div : ∀ N, Integrable (fun ξ ↦ (interarrivalTime ξ N : ℝ) / (d : ℝ)) P :=
        fun N ↦ (integrable_interarrivalTime h0 h1 N).div_const (d : ℝ)
      have hint_q : ∀ N, Integrable (fun ξ ↦ ((interarrivalTime ξ N / d : ℕ) : ℝ)) P :=
        fun N ↦ integrable_interarrivalTime_div h0 h1 d N
      have hbounds : ∀ N : ℕ,
          (N : ℝ) / (lam * (d : ℝ)) - 1 ≤ ∫ ξ, ((interarrivalTime ξ N / d : ℕ) : ℝ) ∂P ∧
          ∫ ξ, ((interarrivalTime ξ N / d : ℕ) : ℝ) ∂P ≤ (N : ℝ) / (lam * (d : ℝ)) := by
        intro N; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
        have hpt_le : ∀ ξ, ((interarrivalTime ξ N / d : ℕ) : ℝ) ≤
          (interarrivalTime ξ N : ℝ) / (d : ℝ) := by
          intro ξ; rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self (interarrivalTime ξ N) d
        have hpt_ge : ∀ ξ, (interarrivalTime ξ N : ℝ) / (d : ℝ) - 1 ≤
          ((interarrivalTime ξ N / d : ℕ) : ℝ) := by
          intro ξ; rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
          have hdm := Nat.div_add_mod' (interarrivalTime ξ N) d
          have hmod : interarrivalTime ξ N % d < d := Nat.mod_lt _ hd
          have hreal : (interarrivalTime ξ N : ℝ) ≤
              ((interarrivalTime ξ N / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by
            exact_mod_cast (by omega : interarrivalTime ξ N ≤ (interarrivalTime ξ N / d) * d + d)
          linarith
        have hint_val : ∫ ξ, ((interarrivalTime ξ N : ℝ) / (d : ℝ)) ∂P =
          (N : ℝ) / (lam * (d : ℝ)) := by
          rw [integral_div, integral_interarrivalTime h0 h1 N, div_div]
        refine ⟨?_, ?_⟩
        · have hle := integral_mono ((hint_div N).sub (integrable_const 1)) (hint_q N) hpt_ge
          have hsub : ∫ ξ, ((interarrivalTime ξ N : ℝ) / (d : ℝ) - 1) ∂P =
              (∫ ξ, ((interarrivalTime ξ N : ℝ) / (d : ℝ)) ∂P) - ∫ _ξ, (1 : ℝ) ∂P :=
            integral_sub (hint_div N) (integrable_const 1)
          change (∫ ξ, ((interarrivalTime ξ N : ℝ) / (d : ℝ) - 1) ∂P) ≤
              ∫ ξ, ((interarrivalTime ξ N / d : ℕ) : ℝ) ∂P at hle
          rw [hsub, integral_const, probReal_univ, one_smul, hint_val] at hle; exact hle
        · have hle := integral_mono (hint_q N) (hint_div N) hpt_le; rw [hint_val] at hle; exact hle
      have hq_lim : Tendsto (fun N : ℕ ↦ (∫ ξ, ((interarrivalTime ξ N / d : ℕ) : ℝ) ∂P) / (N : ℝ))
          atTop (nhds (1 / (lam * (d : ℝ)))) := by
        have hdiv0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
        have hlo : Tendsto (fun N : ℕ ↦ 1 / (lam * (d : ℝ)) - 1 / (N : ℝ))
            atTop (nhds (1 / (lam * (d : ℝ)))) := by simpa using tendsto_const_nhds.sub hdiv0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with N hN1
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
          have h1' := div_le_div_of_nonneg_right (hbounds N).1 hN_pos.le
          have h2' : ((N : ℝ) / (lam * (d : ℝ)) - 1) / (N : ℝ) =
            1 / (lam * (d : ℝ)) - 1 / (N : ℝ) := by
            field_simp [hN_pos.ne']
          linarith
        · filter_upwards [eventually_ge_atTop 1] with N hN1
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
          have h1' := div_le_div_of_nonneg_right (hbounds N).2 hN_pos.le
          have h2' : ((N : ℝ) / (lam * (d : ℝ))) / (N : ℝ) = 1 / (lam * (d : ℝ)) := by
            field_simp [hN_pos.ne']
          linarith
      have hmul := hq_lim.const_mul p
      have hmeq : p * (1 / (lam * (d : ℝ))) = p / (lam * (d : ℝ)) := by ring
      rw [hmeq] at hmul; refine Tendsto.congr (fun N ↦ ?_) hmul; rw [integral_const_mul,
        mul_div_assoc]
    have hsum_lim := hlim_stal.add hlim_upd
    have hlim_eq : (∑ t ∈ Finset.Icc 1 (d - 1), f t) / (d : ℝ) + p / (lam * (d : ℝ)) =
        periodicAvgCostFormula f p lam d := by
          rw [periodicAvgCostFormula_def]; field_simp [h0.ne']; ring
    rw [hlim_eq] at hsum_lim; refine Tendsto.congr (fun N ↦ ?_) hsum_lim
    rw [bernoulliExpectedAvgCostN_def, bernoulliExpectedTotalCost_def]
    have hfn : (fun ξ ↦ totalCost f p (periodicPolicy d (geometricInterarrivalStream ξ))
        (geometricInterarrivalStream ξ) N) =
        (fun ξ ↦ slotPeriodicStaleness f d (interarrivalsToSlots ξ) N +
          p * ((interarrivalTime ξ N / d : ℕ) : ℝ)) := funext (htotal_eq N)
    rw [hfn, integral_add (hint_stal N) (hint_upd N), add_div, add_comm]

end Papers.arxiv_2204_14123
