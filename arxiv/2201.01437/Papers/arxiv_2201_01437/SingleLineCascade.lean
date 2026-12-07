module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437v2, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01437.FirstOrderApproximation
public import Papers.arxiv_2201_01437.TransitSimulator

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Single-Direction Unit-Capacity Left-Behind Cascade and Unbounded Marginal Delay

This module formalizes the single-direction $N$-station unit-capacity bus line from Section 3.5,
Example 1 of Baichuan Mo, Haris N. Koutsopoulos, Max Zuo-Jun Shen, and Jinhua Zhao, *Robust Path
Recommendations During Public Transit Disruptions Under Demand Uncertainty* (`arXiv:2201.01437v2`),
evaluating the discrete-event first-come-first-serve (FCFS) simulator (`TransitSimulator`), matching
its finite difference with the simulation-based first-order approximation
(`FirstOrderApproximation`), and proving that marginal path travel times grow without bound in $N$.

## Main declarations

- **Single-line unit-capacity FCFS simulation** (`Papers.arxiv_2201_01437`): `unitCapVehicle`,
  `singleLineLeg`, `singleLineJourney`, `singleBusEvents`, `singleLineSchedule`,
  `tapOutTime_runEvents_singleLineSchedule`, `length_onboard_busZero_after_station`.
- **Left-behind cascade, FOA agreement, and unbounded marginal cost**
  (`Papers.arxiv_2201_01437`): `baselineStation`, `baselineJourney`, `baselineFinalLoading`,
  `perturbedJourney`, `perturbedFinalLoading`, `tapOutTime_baselineFinalLoading`,
  `tapOutTime_perturbedFinalLoading_zero`, `tapOutTime_perturbedFinalLoading_downstream`,
  `singleLine_addedWaitingTime_eq`, `baselineBusZeroFull`, `baselineBusZeroFull_eq_sim_full`,
  `queuingBehindCost_singleLine_baseline`, `onboardStationCost_singleLine_baseline`,
  `singleLine_systemTravelTime_sub`, `singleLine_systemTravelTime_sub_eq_marginalTravelTime`,
  `singleLine_systemTravelTime_sub_eq_of_zero`, `singleLine_systemTravelTime_sub_gt_of_pos`,
  `singleLine_systemTravelTime_sub_ne_of_pos`, `exists_singleLine_marginalTravelTime_gt`.

## Source correspondence

- `main.tex`, Section 3.5, Example 1 (lines 611–620) and Figure 3: `unitCapVehicle`,
  `singleBusEvents`, `singleLineSchedule`, `tapOutTime_runEvents_singleLineSchedule`,
  `baselineFinalLoading`, `perturbedFinalLoading`, `singleLine_addedWaitingTime_eq`,
  `singleLine_systemTravelTime_sub`, `singleLine_systemTravelTime_sub_eq_marginalTravelTime`,
  `exists_singleLine_marginalTravelTime_gt`.

## Formalization Notes

- `arXiv:2201.01437v2`, Section 3.5, Example 1 (line 612): Example 1
  states that adding one passenger at the first station of a single-direction $N$-station
  unit-capacity bus line with fixed headway $W$ produces total added system travel time $(N - 1) W$.
  Here $(N - 1) W$ is the total added waiting time $T_{hkr}^{\mathrm{O}}$ imposed on the $N - 1$
  downstream waiting passengers (`singleLine_addedWaitingTime_eq`), whereas by Section 3.3
  (line 345) the total system travel-time change
  $Z(\tilde{\boldsymbol{f}} + \boldsymbol{e}_{hkr}) - Z(\tilde{\boldsymbol{f}})$ also includes the
  new passenger's own travel time $T_{hkr}^{\mathrm{A}} \ge 0$, giving
  $T_{hkr}^{\mathrm{A}} + (N - 1) W$ (`singleLine_systemTravelTime_sub`). This equals $(N - 1) W$
  when $T_{hkr}^{\mathrm{A}} = 0$ (`singleLine_systemTravelTime_sub_eq_of_zero`) and strictly
  exceeds $(N - 1) W$ whenever $T_{hkr}^{\mathrm{A}} > 0$
  (`singleLine_systemTravelTime_sub_gt_of_pos`, `singleLine_systemTravelTime_sub_ne_of_pos`). Since
  $T_{hkr}^{\mathrm{A}} \ge 0$, Example 1's conclusion that $\beta_{hkr}(\tilde{\boldsymbol{f}})$
  can be arbitrarily large as $N$ grows holds unchanged
  (`exists_singleLine_marginalTravelTime_gt`).
-/

public section

namespace Papers.arxiv_2201_01437

/-! ### 1. Single-direction unit-capacity bus line schedule and FCFS invariants -/

section SingleLineLargeBeta

/-- Unit-capacity vehicle fleet on a single transit line `Unit`. -/
def unitCapVehicle : ℕ → TransitVehicle Unit := fun _ ↦ ⟨(), 1⟩

theorem unitCapVehicle_def (b : ℕ) : unitCapVehicle b = ⟨(), 1⟩ := by rfl

@[simp, grind =]
theorem line_unitCapVehicle (b : ℕ) : (unitCapVehicle b).line = () := by rfl

@[simp, grind =]
theorem capacity_unitCapVehicle (b : ℕ) : (unitCapVehicle b).capacity = 1 := by rfl

/-- Single-leg ride from boarding station `s.castSucc : Fin (N + 1)` to terminus `Fin.last N`. -/
def singleLineLeg (N : ℕ) (s : Fin N) : RideLeg (Fin (N + 1)) Unit :=
  ⟨s.castSucc, Fin.last N, (), 0⟩

theorem singleLineLeg_def (N : ℕ) (s : Fin N) :
    singleLineLeg N s = ⟨s.castSucc, Fin.last N, (), 0⟩ := by rfl

@[simp, grind =]
theorem boardStation_singleLineLeg (N : ℕ) (s : Fin N) :
    (singleLineLeg N s).boardStation = s.castSucc := by rfl

@[simp, grind =]
theorem alightStation_singleLineLeg (N : ℕ) (s : Fin N) :
    (singleLineLeg N s).alightStation = Fin.last N := by rfl

@[simp, grind =]
theorem line_singleLineLeg (N : ℕ) (s : Fin N) : (singleLineLeg N s).line = () := by rfl

@[simp, grind =]
theorem transferTime_singleLineLeg (N : ℕ) (s : Fin N) :
    (singleLineLeg N s).transferTime = 0 := by rfl

/-- Passenger journeys for `m` passengers stationed at boarding stations `st : Fin m → Fin N` with
cumulative running time `rideTime`. -/
def singleLineJourney {N m : ℕ} (st : Fin m → Fin N) (rideTime : Fin (N + 1) → ℝ)
    (j : Fin m) : PassengerJourney (Fin (N + 1)) Unit :=
  ⟨rideTime (st j).castSucc, [singleLineLeg N (st j)], 0⟩

theorem singleLineJourney_def {N m : ℕ} (st : Fin m → Fin N) (rideTime : Fin (N + 1) → ℝ)
    (j : Fin m) :
    singleLineJourney st rideTime j =
      ⟨rideTime (st j).castSucc, [singleLineLeg N (st j)], 0⟩ := by rfl

@[simp, grind =]
theorem tapInTime_singleLineJourney {N m : ℕ} (st : Fin m → Fin N) (rideTime : Fin (N + 1) → ℝ)
    (j : Fin m) :
    (singleLineJourney st rideTime j).tapInTime = rideTime (st j).castSucc := by rfl

@[simp, grind =]
theorem legs_singleLineJourney {N m : ℕ} (st : Fin m → Fin N) (rideTime : Fin (N + 1) → ℝ)
    (j : Fin m) :
    (singleLineJourney st rideTime j).legs = [singleLineLeg N (st j)] := by rfl

@[simp, grind =]
theorem egressTime_singleLineJourney {N m : ℕ} (st : Fin m → Fin N) (rideTime : Fin (N + 1) → ℝ)
    (j : Fin m) : (singleLineJourney st rideTime j).egressTime = 0 := by rfl

/-- Event sequence for bus `b` departing stations `0, ..., N - 1` and arriving at `Fin.last N`. -/
def singleBusEvents (N : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) (b : ℕ) :
    List (TransitEvent (Fin (N + 1))) :=
  (List.finRange N).map (fun s : Fin N ↦
    TransitEvent.departure b s.castSucc ((b : ℝ) * W + rideTime s.castSucc)) ++
    [TransitEvent.arrival b (Fin.last N) ((b : ℝ) * W + rideTime (Fin.last N))]

theorem singleBusEvents_def (N : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) (b : ℕ) :
    singleBusEvents N W rideTime b =
      (List.finRange N).map (fun s : Fin N ↦
        TransitEvent.departure b s.castSucc ((b : ℝ) * W + rideTime s.castSucc)) ++
        [TransitEvent.arrival b (Fin.last N) ((b : ℝ) * W + rideTime (Fin.last N))] := by rfl

/-- Multi-bus timetable running `B` consecutive buses (`b = 0, ..., B - 1`) with headway `W`. -/
def singleLineSchedule (N B : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) :
    List (TransitEvent (Fin (N + 1))) :=
  (List.range B).flatMap (singleBusEvents N W rideTime)

theorem singleLineSchedule_def (N B : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) :
    singleLineSchedule N B W rideTime =
      (List.range B).flatMap (singleBusEvents N W rideTime) := by rfl

section SingleLineProofs

variable {N m : ℕ} {st : Fin m → Fin N} {W : ℝ} {rideTime : Fin (N + 1) → ℝ}

private def CompletedAtBus (st : Fin m → Fin N) (W : ℝ) (rideTime : Fin (N + 1) → ℝ)
    (S : NetworkLoading (Fin (N + 1)) Unit (Fin m)) (j : Fin m) : Prop :=
  S.entered j = true ∧ S.remLegs j = [] ∧ S.queue ((st j).castSucc, ()) = [] ∧
    S.tapOutTime j = (j.1 : ℝ) * W + rideTime (Fin.last N)

private def WaitingAtBus (st : Fin m → Fin N) (b : ℕ)
    (S : NetworkLoading (Fin (N + 1)) Unit (Fin m)) (j : Fin m) : Prop :=
  S.remLegs j = [singleLineLeg N (st j)] ∧ S.entered j = decide (0 < b) ∧
    S.queue ((st j).castSucc, ()) = if b = 0 then [] else [j]

private def SingleLineBusInv (st : Fin m → Fin N) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) (b : ℕ)
    (S : NetworkLoading (Fin (N + 1)) Unit (Fin m)) : Prop :=
  (∀ v, S.onboard v = []) ∧
  (∀ j : Fin m, if j.1 < b then CompletedAtBus st W rideTime S j else WaitingAtBus st b S j) ∧
  (∀ s : Fin (N + 1), (∀ j : Fin m, s ≠ (st j).castSucc) → S.queue (s, ()) = []) ∧
  (∀ sl, S.pendingTransfers sl = [])

private lemma singleLineBusInv_zero (st : Fin m → Fin N) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) :
    SingleLineBusInv st W rideTime 0 (initialLoading (singleLineJourney st rideTime)) :=
  ⟨fun _ ↦ onboard_initialLoading _ _, fun j ↦ by simp [WaitingAtBus],
    fun _ _ ↦ queue_initialLoading _ _, fun _ ↦ pendingTransfers_initialLoading _ _⟩

private def SingleBusSweepInv (st : Fin m → Fin N) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) (b k : ℕ)
    (S : NetworkLoading (Fin (N + 1)) Unit (Fin m)) : Prop :=
  (∀ v, v ≠ b → S.onboard v = []) ∧
  (S.onboard b = if hb : b < m then (if (st ⟨b, hb⟩).1 < k then [⟨b, hb⟩] else []) else []) ∧
  (∀ j : Fin m,
    if j.1 < b then CompletedAtBus st W rideTime S j
    else if (st j).1 < k then S.remLegs j = [singleLineLeg N (st j)] ∧ S.entered j = true ∧
      S.queue ((st j).castSucc, ()) = if j.1 = b then [] else [j]
    else WaitingAtBus st b S j) ∧
  (∀ s : Fin (N + 1), (∀ j : Fin m, s ≠ (st j).castSucc) → S.queue (s, ()) = []) ∧
  (∀ sl, S.pendingTransfers sl = [])

private lemma singleBusSweepInv_zero {b : ℕ} {S : NetworkLoading (Fin (N + 1)) Unit (Fin m)}
    (hinv : SingleLineBusInv st W rideTime b S) : SingleBusSweepInv st W rideTime b 0 S := by
  rcases hinv with ⟨honb, hj, hq, hpend⟩
  refine ⟨fun v _ ↦ honb v, ?_, fun j ↦ ?_, hq, hpend⟩
  · simp only [Nat.not_lt_zero, ↓reduceIte, dite_eq_ite, ite_self]
    exact honb b
  · simpa only [Nat.not_lt_zero, ↓reduceIte] using hj j

private lemma station_queue_dichotomy (hst : StrictMono st) {b : ℕ} (s : Fin N)
    {S : NetworkLoading (Fin (N + 1)) Unit (Fin m)}
    (hsweep : SingleBusSweepInv st W rideTime b s.1 S) :
    (∀ j : Fin m, st j = s → j.1 < b) ∧ S.queue (s.castSucc, ()) = [] ∧
      newTapInPassengers (singleLineJourney st rideTime) (List.finRange m) S s.castSucc ()
        ((b : ℝ) * W + rideTime s.castSucc) = [] ∨
    ∃ j : Fin m, st j = s ∧ b ≤ j.1 ∧
      (newTapInPassengers (singleLineJourney st rideTime) (List.finRange m) S s.castSucc ()
        ((b : ℝ) * W + rideTime s.castSucc) = if b = 0 then [j] else []) ∧
      preDepartureQueue (singleLineJourney st rideTime) unitCapVehicle (List.finRange m) S
        b s.castSucc ((b : ℝ) * W + rideTime s.castSucc) = [j] := by
  rcases hsweep with ⟨_, _, hj_all, hq_other, hpend⟩
  let t_s : ℝ := (b : ℝ) * W + rideTime s.castSucc
  have hnot_mem : ∀ j' : Fin m, st j' ≠ s →
      j' ∉ newTapInPassengers (singleLineJourney st rideTime) (List.finRange m) S s.castSucc ()
        t_s := fun j' hj'ne hmem ↦ by
    rcases (mem_newTapInPassengers_iff _ _ _ _ _ _ _).mp hmem with
      ⟨_, hent, _, leg, rest, hlegs, hbs, _⟩
    have hj' := hj_all j'
    by_cases hlt : j'.1 < b
    · simp only [hlt, ↓reduceIte, CompletedAtBus] at hj'
      simp [hj'.2.1] at hlegs
    · have hrem : S.remLegs j' = [singleLineLeg N (st j')] := by
        simp only [hlt, ↓reduceIte, WaitingAtBus] at hj'
        split_ifs at hj' <;> exact hj'.1
      rw [hrem] at hlegs
      injection hlegs with hleg _
      rw [← hleg, boardStation_singleLineLeg] at hbs
      exact hj'ne (Fin.castSucc_inj.mp hbs)
  by_cases hex : ∃ j : Fin m, st j = s ∧ b ≤ j.1
  · rcases hex with ⟨j, hjs, hble⟩
    refine Or.inr ⟨j, hjs, hble, ?_⟩
    have hnot_lt_s : ¬ (st j).1 < s.1 := by rw [hjs]; exact Nat.lt_irrefl _
    have hj := hj_all j
    simp only [not_lt_of_ge hble, hnot_lt_s, ↓reduceIte, WaitingAtBus] at hj
    have hnew : newTapInPassengers (singleLineJourney st rideTime) (List.finRange m) S
        s.castSucc () t_s = if b = 0 then [j] else [] := by
      by_cases hb0 : b = 0
      · subst hb0
        simp only [↓reduceIte]
        refine newTapInPassengers_eq_singleton_of_nodup _ (List.nodup_finRange m) S
          s.castSucc () t_s (j := j) fun j' ↦ ⟨fun hmem ↦ ?_, fun heq ↦ ?_⟩
        · by_contra hne
          exact hnot_mem j' (fun h ↦ hne (hst.injective (h.trans hjs.symm))) hmem
        · subst j'
          rw [mem_newTapInPassengers_iff]
          refine ⟨List.mem_finRange j, by simpa using hj.2.1, ?_, singleLineLeg N (st j), [], hj.1,
            by simp [hjs], rfl⟩
          simp [t_s, hjs]
      · simp only [hb0, ↓reduceIte]
        refine List.eq_nil_iff_forall_not_mem.mpr fun j' hmem ↦ ?_
        by_cases heq : j' = j
        · subst heq
          have hent := (mem_newTapInPassengers_iff _ _ _ _ _ _ _).mp hmem |>.2.1
          rw [hj.2.1, decide_eq_false_iff_not] at hent
          exact hent (Nat.pos_of_ne_zero hb0)
        · exact hnot_mem j' (fun h ↦ heq (hst.injective (h.trans hjs.symm))) hmem
    refine ⟨hnew, ?_⟩
    have htr_nil : arrivedTransferPassengers S s.castSucc (unitCapVehicle b).line t_s = [] :=
      arrivedTransferPassengers_eq_nil_of_pendingTransfers_nil _ (hpend _)
    rw [preDepartureQueue_eq_queue_append_newTapIn_of_arrivedTransfer_nil _ _ _ _ htr_nil,
      line_unitCapVehicle, hnew, ← hjs, hj.2.2]
    by_cases hb0 : b = 0 <;> simp [hb0]
  · have hall_lt : ∀ j : Fin m, st j = s → j.1 < b := fun j hjs ↦
      lt_of_not_ge fun hge ↦ hex ⟨j, hjs, hge⟩
    refine Or.inl ⟨hall_lt, ?_, List.eq_nil_iff_forall_not_mem.mpr fun j' hmem ↦ ?_⟩
    · by_cases hex_s : ∃ j : Fin m, st j = s
      · rcases hex_s with ⟨j, hjs⟩
        have hj := hj_all j
        simp only [hall_lt j hjs, ↓reduceIte, CompletedAtBus] at hj
        simpa [hjs] using hj.2.2.1
      · exact hq_other s.castSucc fun j heq ↦ hex_s ⟨j, Fin.castSucc_inj.mp heq.symm⟩
    · by_cases hjs' : st j' = s
      · have hj' := hj_all j'
        simp only [hall_lt j' hjs', ↓reduceIte, CompletedAtBus] at hj'
        have hent := (mem_newTapInPassengers_iff _ _ _ _ _ _ _).mp hmem |>.2.1
        simp [hj'.1] at hent
      · exact hnot_mem j' hjs' hmem

private lemma singleBusSweepInv_step (hst : StrictMono st) {b : ℕ} (s : Fin N)
    {S : NetworkLoading (Fin (N + 1)) Unit (Fin m)}
    (hsweep : SingleBusSweepInv st W rideTime b s.1 S) :
    SingleBusSweepInv st W rideTime b (s.1 + 1)
      (stepDeparture (singleLineJourney st rideTime) unitCapVehicle (List.finRange m)
        S b s.castSucc ((b : ℝ) * W + rideTime s.castSucc)) := by
  classical
  have htr_nil : arrivedTransferPassengers S s.castSucc (unitCapVehicle b).line
      ((b : ℝ) * W + rideTime s.castSucc) = [] :=
    arrivedTransferPassengers_eq_nil_of_pendingTransfers_nil _ (hsweep.2.2.2.2 _)
  rcases station_queue_dichotomy hst s hsweep with ⟨hall_lt, hq_nil, hnew_nil⟩ |
    ⟨j₁, hj₁s, hble₁, hnew_eq, hpre_eq⟩
  · rw [stepDeparture_eq_self_of_empty _ _ _ _ hq_nil htr_nil hnew_nil]
    rcases hsweep with ⟨honb_ne, honb_b, hj_all, hq_other, hpend⟩
    refine ⟨honb_ne, ?_, fun j ↦ ?_, hq_other, hpend⟩
    · rw [honb_b]
      by_cases hb : b < m
      · simp only [hb, ↓reduceDIte]
        have hne : st ⟨b, hb⟩ ≠ s := fun h ↦ Nat.lt_irrefl b (hall_lt ⟨b, hb⟩ h)
        have hiff : ((st ⟨b, hb⟩).1 < s.1) ↔ ((st ⟨b, hb⟩).1 < s.1 + 1) := by
          have hnev : (st ⟨b, hb⟩).1 ≠ s.1 := fun hv ↦ hne (Fin.ext hv)
          omega
        by_cases hlt : (st ⟨b, hb⟩).1 < s.1
        · simp only [hlt, hiff.mp hlt, ↓reduceIte]
        · have hlt' : ¬ (st ⟨b, hb⟩).1 < s.1 + 1 := fun h ↦ hlt (hiff.mpr h)
          simp only [hlt, hlt', ↓reduceIte]
      · simp only [hb, ↓reduceDIte]
    · have hj := hj_all j
      by_cases hjb : j.1 < b
      · simp only [hjb, ↓reduceIte] at hj ⊢; exact hj
      · simp only [hjb, ↓reduceIte] at hj ⊢
        have hne : (st j).1 ≠ s.1 := fun hv ↦ hjb (hall_lt j (Fin.ext hv))
        by_cases hlt : (st j).1 < s.1
        · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte] at hj ⊢; exact hj
        · have hlt' : ¬ (st j).1 < s.1 + 1 := by omega
          simp only [hlt, hlt', ↓reduceIte] at hj ⊢; exact hj
  · rcases hsweep with ⟨honb_ne, honb_b, hj_all, hq_other, hpend⟩
    have hb : b < m := lt_of_le_of_lt hble₁ j₁.2
    set t_s := (b : ℝ) * W + rideTime s.castSucc
    set S' := stepDeparture (singleLineJourney st rideTime) unitCapVehicle (List.finRange m)
      S b s.castSucc t_s
    refine ⟨fun v hv ↦ by rw [onboard_stepDeparture_of_ne _ _ _ _ hv]; exact honb_ne v hv,
      ?_, fun j ↦ ?_, fun stn hstn ↦ ?_, fun sl ↦ ?_⟩
    · rw [onboard_stepDeparture_self, boardedOnDeparture_def, hpre_eq, honb_b,
        capacity_unitCapVehicle]
      simp only [hb, ↓reduceDIte]
      have hle_b : (st ⟨b, hb⟩).1 ≤ s.1 := by rw [← hj₁s]; exact hst.monotone hble₁
      have hlt_succ : (st ⟨b, hb⟩).1 < s.1 + 1 := Nat.lt_succ_of_le hle_b
      by_cases hlt : (st ⟨b, hb⟩).1 < s.1
      · simp only [hlt, hlt_succ, ↓reduceIte]; rfl
      · have heq_st : st ⟨b, hb⟩ = s := Fin.ext (by omega)
        have hj₁_eq : j₁ = ⟨b, hb⟩ := hst.injective (hj₁s.trans heq_st.symm)
        simp only [hlt, hlt_succ, hj₁_eq, ↓reduceIte]; rfl
    · have hj := hj_all j
      by_cases hjb : j.1 < b
      · simp only [hjb, ↓reduceIte, CompletedAtBus] at hj ⊢
        have hjs : st j ≠ s := fun h ↦ by have := hst.injective (h.trans hj₁s.symm); omega
        refine ⟨by simp [S', hnew_eq, hj.1], by simp [S', hj.2.1], ?_, by simp [S', hj.2.2.2]⟩
        rw [queue_stepDeparture_of_ne]
        · exact hj.2.2.1
        · simp [Fin.castSucc_inj, hjs]
      · simp only [hjb, ↓reduceIte] at hj ⊢
        by_cases hjs : st j = s
        · obtain rfl : j = j₁ := hst.injective (hjs.trans hj₁s.symm)
          have hlt_succ : (st j).1 < s.1 + 1 := by rw [hjs]; exact Nat.lt_succ_self _
          have hnot_lt : ¬ (st j).1 < s.1 := by rw [hjs]; exact Nat.lt_irrefl _
          simp only [hnot_lt, hlt_succ, ↓reduceIte, WaitingAtBus] at hj ⊢
          refine ⟨by simp [S', hj.1],
            by by_cases hb0 : b = 0 <;> simp [S', hnew_eq, hj.2.1, hb0, Nat.pos_of_ne_zero], ?_⟩
          rw [hjs, ← line_unitCapVehicle b, queue_stepDeparture_self, leftBehindOnDeparture_def,
            hpre_eq, capacity_unitCapVehicle, honb_b]
          simp only [hb, ↓reduceDIte]
          by_cases heq_jb : j.1 = b
          · have hj_eq : (⟨b, hb⟩ : Fin m) = j := Fin.ext heq_jb.symm
            rw [hj_eq]; simp [heq_jb, hnot_lt]
          · have hj₀_lt : (⟨b, hb⟩ : Fin m) < j :=
              lt_of_le_of_ne hble₁ fun heq ↦ heq_jb (congrArg Fin.val heq.symm)
            have hst_lt : (st ⟨b, hb⟩).1 < s.1 := by rw [← hjs]; exact hst hj₀_lt
            simp [heq_jb, hst_lt]
        · have hj_ne_j₁ : j ≠ j₁ := fun heq ↦ hjs (heq ▸ hj₁s)
          have hent_eq : S'.entered j = S.entered j := by
            rw [Bool.eq_iff_iff, entered_stepDeparture_eq_true_iff, line_unitCapVehicle]
            by_cases hb0 : b = 0 <;> simp [hnew_eq, hb0, hj_ne_j₁]
          have hq_eq : S'.queue ((st j).castSucc, ()) = S.queue ((st j).castSucc, ()) := by
            rw [queue_stepDeparture_of_ne]; simp [Fin.castSucc_inj, hjs]
          have hne_val : (st j).1 ≠ s.1 := fun hv ↦ hjs (Fin.ext hv)
          by_cases hlt_s : (st j).1 < s.1
          · simp only [hlt_s, Nat.lt_succ_of_lt hlt_s, ↓reduceIte] at hj ⊢
            exact ⟨by simp [S', hj.1], hent_eq.trans hj.2.1, hq_eq.trans hj.2.2⟩
          · have hlt_s' : ¬ (st j).1 < s.1 + 1 := by omega
            simp only [hlt_s, hlt_s', ↓reduceIte, WaitingAtBus] at hj ⊢
            exact ⟨by simp [S', hj.1], hent_eq.trans hj.2.1, hq_eq.trans hj.2.2⟩
    · have hne_stn : stn ≠ s.castSucc := fun heq ↦ hstn j₁ (heq.trans (by rw [hj₁s]))
      rw [queue_stepDeparture_of_ne]
      · exact hq_other stn hstn
      · simp [hne_stn]
    · by_cases hsl : sl = (s.castSucc, (unitCapVehicle b).line)
      · subst hsl
        rw [pendingTransfers_stepDeparture_self, hpend _]
        rfl
      · rw [pendingTransfers_stepDeparture_of_ne _ _ _ _ b s.castSucc t_s hsl]
        exact hpend sl

private lemma singleBusSweepInv_all_departures (hst : StrictMono st) {b : ℕ}
    {S : NetworkLoading (Fin (N + 1)) Unit (Fin m)}
    (hinv : SingleLineBusInv st W rideTime b S) :
    ∀ k : ℕ, k ≤ N → SingleBusSweepInv st W rideTime b k
      (runEvents (singleLineJourney st rideTime) unitCapVehicle (List.finRange m) S
        (((List.finRange N).take k).map fun s : Fin N ↦
          TransitEvent.departure b s.castSucc ((b : ℝ) * W + rideTime s.castSucc))) := by
  intro k hk
  induction k with
  | zero => simpa using singleBusSweepInv_zero hinv
  | succ k ih =>
    have hk_lt : k < N := hk
    have htake : (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [⟨k, hk_lt⟩] := by
      have hget : (List.finRange N)[k]'(by simp [hk_lt]) = ⟨k, hk_lt⟩ := by simp
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk_lt]), hget, Option.toList_some]
    rw [htake, List.map_append, List.map_singleton, runEvents_append, runEvents_cons,
      runEvents_nil, stepEvent_departure]
    exact singleBusSweepInv_step hst ⟨k, hk_lt⟩ (ih (Nat.le_of_lt hk_lt))

private lemma singleLineBusInv_step_bus (hst : StrictMono st) (b : ℕ)
    {S : NetworkLoading (Fin (N + 1)) Unit (Fin m)}
    (hinv : SingleLineBusInv st W rideTime b S) :
    SingleLineBusInv st W rideTime (b + 1)
      (runEvents (singleLineJourney st rideTime) unitCapVehicle (List.finRange m) S
        (singleBusEvents N W rideTime b)) := by
  have hsweepN := singleBusSweepInv_all_departures hst hinv N le_rfl
  rw [List.take_of_length_le (by simp)] at hsweepN
  rw [singleBusEvents_def, runEvents_append, runEvents_cons, runEvents_nil, stepEvent_arrival]
  set S_dep := runEvents (singleLineJourney st rideTime) unitCapVehicle (List.finRange m) S
    ((List.finRange N).map fun s : Fin N ↦
      TransitEvent.departure b s.castSucc ((b : ℝ) * W + rideTime s.castSucc))
  rcases hsweepN with ⟨honb_ne, honb_b, hj_all, hq_other, hpend⟩
  by_cases hb : b < m
  · let j₀ : Fin m := ⟨b, hb⟩
    have hj₀_val : j₀.1 = b := rfl
    have honb_eq : S_dep.onboard b = [j₀] := by rw [honb_b]; simp [hb, j₀, (st j₀).2]
    have hj₀_info := hj_all j₀
    simp only [hj₀_val, lt_irrefl, (st j₀).2, ↓reduceIte] at hj₀_info
    rw [stepArrival_of_onboard_singleton_final (singleLineJourney st rideTime)
      (station := Fin.last N) ((b : ℝ) * W + rideTime (Fin.last N)) honb_eq hj₀_info.1
      (alightStation_singleLineLeg N (st j₀))]
    refine ⟨fun v ↦ ?_, fun j ↦ ?_, fun s hs ↦ hq_other s hs, hpend⟩
    · by_cases hvb : v = b
      · subst hvb; simp
      · simp [hvb, honb_ne v hvb]
    · by_cases hlt_succ : j.1 < b + 1
      · simp only [hlt_succ, ↓reduceIte, CompletedAtBus]
        by_cases hjb : j.1 < b
        · have hj_ne : j ≠ j₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl b hjb
          have hj := hj_all j
          simp only [hjb, ↓reduceIte, CompletedAtBus] at hj
          simp [hj_ne, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
        · obtain rfl : j = j₀ := Fin.ext (by omega)
          simp [hj₀_info.2.1, hj₀_info.2.2, hj₀_val]
      · simp only [hlt_succ, ↓reduceIte, WaitingAtBus]
        have hnot_lt_b : ¬ j.1 < b := by omega
        have hj_ne_b : j.1 ≠ b := by omega
        have hj_ne : j ≠ j₀ := fun heq ↦ hj_ne_b (congrArg Fin.val heq)
        have hj := hj_all j
        simp only [hnot_lt_b, (st j).2, hj_ne_b, ↓reduceIte] at hj
        simp [hj_ne, hj.1, hj.2.1, hj.2.2]
  · simp only [hb, ↓reduceDIte] at honb_b
    rw [stepArrival_eq_self_of_onboard_nil (singleLineJourney st rideTime) honb_b]
    refine ⟨fun v ↦ ?_, fun j ↦ ?_, hq_other, hpend⟩
    · by_cases hvb : v = b
      · subst hvb; exact honb_b
      · exact honb_ne v hvb
    · have hjb : j.1 < b := lt_of_lt_of_le j.2 (not_lt.mp hb)
      have hj := hj_all j
      simpa only [hjb, Nat.lt_succ_of_lt hjb, ↓reduceIte] using hj

private lemma singleLineBusInv_runSchedule (hst : StrictMono st) (W : ℝ)
    (rideTime : Fin (N + 1) → ℝ) (B : ℕ) :
    SingleLineBusInv st W rideTime B
      (runEvents (singleLineJourney st rideTime) unitCapVehicle (List.finRange m)
        (initialLoading (singleLineJourney st rideTime))
        (singleLineSchedule N B W rideTime)) := by
  induction B with
  | zero => simpa [singleLineSchedule] using singleLineBusInv_zero st W rideTime
  | succ B ih =>
    have hflat : singleLineSchedule N (B + 1) W rideTime =
        singleLineSchedule N B W rideTime ++ singleBusEvents N W rideTime B := by
      simp [singleLineSchedule, List.range_succ]
    rw [hflat, runEvents_append]
    exact singleLineBusInv_step_bus hst B ih

end SingleLineProofs

/-! ### 2. Master FCFS evaluation, baseline vs. perturbed cascade, and unbounded delay -/

/-- Master FCFS simulation theorem for a single-direction unit-capacity bus line: for `m`
passengers at strictly increasing boarding stations `st : Fin m → Fin N`, after `B ≥ m` buses
separated by headway `W` have operated, passenger `j : Fin m` boards bus `j.1` and completes with
`tapOutTime j = j.1 * W + rideTime (Fin.last N)`. -/
theorem tapOutTime_runEvents_singleLineSchedule {N m B : ℕ} {st : Fin m → Fin N}
    (hst : StrictMono st) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) (hmB : m ≤ B) (j : Fin m) :
    (runEvents (singleLineJourney st rideTime) unitCapVehicle (List.finRange m)
        (initialLoading (singleLineJourney st rideTime))
        (singleLineSchedule N B W rideTime)).tapOutTime j =
      (j.1 : ℝ) * W + rideTime (Fin.last N) := by
  have hinv := (singleLineBusInv_runSchedule hst W rideTime B).2.1 j
  have hjB : j.1 < B := lt_of_lt_of_le j.2 hmB
  simp only [hjB, ↓reduceIte, CompletedAtBus] at hinv
  exact hinv.2.2.2

/-- Exact onboard passenger count on bus `0` immediately after departing station `s.castSucc`: when
`0 < m`, bus `0` is full (`1`) at every `s ≥ st 0` and empty (`0`) at every `s < st 0`. -/
theorem length_onboard_busZero_after_station {N m : ℕ} {st : Fin m → Fin N} (hst : StrictMono st)
    (W : ℝ) (rideTime : Fin (N + 1) → ℝ) (hm : 0 < m) (s : Fin N) :
    ((runEvents (singleLineJourney st rideTime) unitCapVehicle (List.finRange m)
        (initialLoading (singleLineJourney st rideTime))
        (((List.finRange N).take (s.1 + 1)).map fun u : Fin N ↦
          TransitEvent.departure 0 u.castSucc (((0 : ℕ) : ℝ) * W + rideTime u.castSucc))).onboard
        0).length =
      if st ⟨0, hm⟩ ≤ s then 1 else 0 := by
  have hsweep := (singleBusSweepInv_all_departures hst
    (singleLineBusInv_zero st W rideTime) (s.1 + 1) s.2).2.1
  rw [hsweep]
  simp only [hm, ↓reduceDIte]
  have hiff : ((st ⟨0, hm⟩).1 < s.1 + 1) ↔ st ⟨0, hm⟩ ≤ s := Nat.lt_succ_iff
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hiff.mp h₁) h₂
  · exact absurd (hiff.mpr h₂) h₁
  · rfl

/-- Boarding station `i + 1 : Fin N` of baseline passenger `i : Fin (N - 1)`. -/
def baselineStation (N : ℕ) (i : Fin (N - 1)) : Fin N := ⟨i.1 + 1, by omega⟩

theorem baselineStation_def (N : ℕ) (i : Fin (N - 1)) :
    baselineStation N i = ⟨i.1 + 1, by omega⟩ := by rfl

private lemma strictMono_baselineStation (N : ℕ) : StrictMono (baselineStation N) :=
  fun _ _ hij ↦ Nat.succ_lt_succ hij

/-- Baseline journeys for the `N - 1` waiting passengers at stations `1, ..., N - 1`. -/
def baselineJourney (N : ℕ) (rideTime : Fin (N + 1) → ℝ) :
    Fin (N - 1) → PassengerJourney (Fin (N + 1)) Unit :=
  singleLineJourney (baselineStation N) rideTime

theorem baselineJourney_def (N : ℕ) (rideTime : Fin (N + 1) → ℝ) :
    baselineJourney N rideTime = singleLineJourney (baselineStation N) rideTime := by rfl

/-- Final FCFS network loading of the baseline `N - 1` waiting passengers after `N` buses. -/
noncomputable def baselineFinalLoading (N : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) :
    NetworkLoading (Fin (N + 1)) Unit (Fin (N - 1)) :=
  runEvents (baselineJourney N rideTime) unitCapVehicle (List.finRange (N - 1))
    (initialLoading (baselineJourney N rideTime)) (singleLineSchedule N N W rideTime)

theorem baselineFinalLoading_def (N : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) :
    baselineFinalLoading N W rideTime =
      runEvents (baselineJourney N rideTime) unitCapVehicle (List.finRange (N - 1))
        (initialLoading (baselineJourney N rideTime)) (singleLineSchedule N N W rideTime) := by rfl

/-- Perturbed journeys for `N` passengers (`0` added at station `0`, plus `1, ..., N - 1`). -/
def perturbedJourney (N : ℕ) (rideTime : Fin (N + 1) → ℝ) :
    Fin N → PassengerJourney (Fin (N + 1)) Unit :=
  singleLineJourney id rideTime

theorem perturbedJourney_def (N : ℕ) (rideTime : Fin (N + 1) → ℝ) :
    perturbedJourney N rideTime = singleLineJourney id rideTime := by rfl

/-- Final FCFS network loading of the perturbed `N`-passenger population after `N` buses. -/
noncomputable def perturbedFinalLoading (N : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) :
    NetworkLoading (Fin (N + 1)) Unit (Fin N) :=
  runEvents (perturbedJourney N rideTime) unitCapVehicle (List.finRange N)
    (initialLoading (perturbedJourney N rideTime)) (singleLineSchedule N N W rideTime)

theorem perturbedFinalLoading_def (N : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) :
    perturbedFinalLoading N W rideTime =
      runEvents (perturbedJourney N rideTime) unitCapVehicle (List.finRange N)
        (initialLoading (perturbedJourney N rideTime)) (singleLineSchedule N N W rideTime) := by rfl

/-- Baseline outcome: passenger `i : Fin (N - 1)` boards bus `i.1` and completes at
`i.1 * W + rideTime (Fin.last N)`. -/
theorem tapOutTime_baselineFinalLoading (N : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) :
    (baselineFinalLoading N W rideTime).tapOutTime i = (i.1 : ℝ) * W + rideTime (Fin.last N) :=
  tapOutTime_runEvents_singleLineSchedule (strictMono_baselineStation N) W rideTime
    (Nat.sub_le N 1) i

/-- Perturbed outcome for passenger `0`: boards bus `0` and completes at `rideTime (Fin.last N)`. -/
theorem tapOutTime_perturbedFinalLoading_zero {N : ℕ} (hN : 1 ≤ N) (W : ℝ)
    (rideTime : Fin (N + 1) → ℝ) :
    (perturbedFinalLoading N W rideTime).tapOutTime ⟨0, hN⟩ = rideTime (Fin.last N) := by
  rw [perturbedFinalLoading, perturbedJourney]
  simpa using tapOutTime_runEvents_singleLineSchedule strictMono_id W rideTime le_rfl ⟨0, hN⟩

/-- Perturbed outcome for passenger `i : Fin (N - 1)` at station `i.1 + 1`: left behind one
additional time, boarding bus `i.1 + 1` (waiting `(i.1 + 1) * W`). -/
theorem tapOutTime_perturbedFinalLoading_downstream (N : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) :
    (perturbedFinalLoading N W rideTime).tapOutTime (baselineStation N i) =
      ((i.1 : ℝ) + 1) * W + rideTime (Fin.last N) := by
  rw [perturbedFinalLoading, perturbedJourney]
  simpa [baselineStation, Nat.cast_add, Nat.cast_one] using
    tapOutTime_runEvents_singleLineSchedule strictMono_id W rideTime le_rfl (baselineStation N i)

/-- Total added waiting time imposed on the `N - 1` existing passengers equals `(N - 1) * W`. -/
theorem singleLine_addedWaitingTime_eq (N : ℕ) (W : ℝ) (rideTime : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N - 1),
      (((perturbedFinalLoading N W rideTime).tapOutTime (baselineStation N i) -
          (perturbedJourney N rideTime (baselineStation N i)).tapInTime) -
        ((baselineFinalLoading N W rideTime).tapOutTime i -
          (baselineJourney N rideTime i).tapInTime)) = ((N - 1 : ℕ) : ℝ) * W := by
  have hdiff : ∀ i : Fin (N - 1),
      (((perturbedFinalLoading N W rideTime).tapOutTime (baselineStation N i) -
          (perturbedJourney N rideTime (baselineStation N i)).tapInTime) -
        ((baselineFinalLoading N W rideTime).tapOutTime i -
          (baselineJourney N rideTime i).tapInTime)) = W := fun i ↦ by
    rw [tapOutTime_perturbedFinalLoading_downstream, tapOutTime_baselineFinalLoading]
    simp only [perturbedJourney, baselineJourney, singleLineJourney, id_eq]
    ring
  simp [hdiff]

/-- Exact baseline full-departure indicator of bus `0` across stations `Fin (N + 1)`: bus `0`
departs station `0` empty and departs every intermediate station `1, ..., N - 1` full. -/
def baselineBusZeroFull (N : ℕ) (veh : ℕ) (s : Fin (N + 1)) : Bool :=
  decide (veh = 0 ∧ 0 < s.1 ∧ s.1 < N)

theorem baselineBusZeroFull_def (N : ℕ) (veh : ℕ) (s : Fin (N + 1)) :
    baselineBusZeroFull N veh s = decide (veh = 0 ∧ 0 < s.1 ∧ s.1 < N) := by rfl

/-- On the baseline `N`-station line (`2 ≤ N`), `baselineBusZeroFull` agrees at every boarding
station `s : Fin N` with whether bus `0` departs `s.castSucc` at full capacity `1`. -/
theorem baselineBusZeroFull_eq_sim_full {N : ℕ} (hN : 2 ≤ N) (W : ℝ)
    (rideTime : Fin (N + 1) → ℝ) (s : Fin N) :
    baselineBusZeroFull N 0 s.castSucc =
      decide (((runEvents (baselineJourney N rideTime) unitCapVehicle (List.finRange (N - 1))
        (initialLoading (baselineJourney N rideTime))
        (((List.finRange N).take (s.1 + 1)).map fun u : Fin N ↦
          TransitEvent.departure 0 u.castSucc (((0 : ℕ) : ℝ) * W + rideTime u.castSucc))).onboard
        0).length = (unitCapVehicle 0).capacity) := by
  have hm : 0 < N - 1 := by omega
  rw [baselineJourney, length_onboard_busZero_after_station (strictMono_baselineStation N) W
    rideTime hm s, capacity_unitCapVehicle]
  have hle_iff : baselineStation N ⟨0, hm⟩ ≤ s ↔ 0 < s.1 := by
    simp [Fin.le_iff_val_le_val, baselineStation, Nat.succ_le_iff]
  by_cases hs : 0 < s.1
  · simp [baselineBusZeroFull, hs, s.2, hle_iff.mpr hs]
  · have hnle : ¬ baselineStation N ⟨0, hm⟩ ≤ s := fun h ↦ hs (hle_iff.mp h)
    simp [baselineBusZeroFull, hs, hnle]

@[simp, grind =]
theorem queuingBehindCost_singleLine_baseline (N : ℕ) (headway : ℕ → Fin (N + 1) → ℝ) :
    queuingBehindCost ({0} : Finset (Fin (N + 1))) (fun _ ↦ ({0} : Finset ℕ))
      (baselineBusZeroFull N) headway = 0 := by simp [queuingBehindCost_def, baselineBusZeroFull]

/-- Evaluating `onboardStationCost` over `Finset.Ioo 0 (Fin.last N)` under `baselineBusZeroFull`
with uniform headway `W` gives `(N - 1) * W`. -/
theorem onboardStationCost_singleLine_baseline (N : ℕ) (W : ℝ) :
    onboardStationCost ({0} : Finset (Fin (N + 1))) (fun _ ↦ ({0} : Finset ℕ))
      (fun _ ↦ Finset.Ioo 0 (Fin.last N)) (baselineBusZeroFull N) (fun _ _ ↦ W) =
      ((N - 1 : ℕ) : ℝ) * W := by
  have hcard : (Finset.Ioo (0 : Fin (N + 1)) (Fin.last N)).card = N - 1 := by
    rw [Fin.card_Ioo]; simp
  simpa using onboardStationCost_eq_card_mul_of_saturated
    ({0} : Finset (Fin (N + 1))) (fun _ ↦ ({0} : Finset ℕ))
    (fun _ ↦ Finset.Ioo 0 (Fin.last N)) (baselineBusZeroFull N) (fun _ _ ↦ W) (N - 1) W
    (fun b _ ↦ ⟨Finset.singleton_nonempty 0, fun v hv ↦ by
      rw [Finset.mem_singleton] at hv
      subst hv
      refine ⟨hcard, fun a ha ↦ ?_⟩
      rw [Finset.mem_Ioo] at ha
      have ha1 : 0 < a.1 := Fin.lt_def.mp ha.1
      have ha2 : a.1 < N := Fin.lt_def.mp ha.2
      exact ⟨by simp [baselineBusZeroFull, ha1, ha2], rfl⟩⟩)

/-- Exact system travel time difference on the FCFS simulator when adding one passenger at station
`0` of an `N`-station unit-capacity bus line (`1 ≤ N`): `Z_after - Z_before` equals
`T_own + (N - 1) * W`. -/
theorem singleLine_systemTravelTime_sub {N : ℕ} (hN : 1 ≤ N) (W : ℝ)
    (rideTime : Fin (N + 1) → ℝ) :
    systemTravelTime (perturbedJourney N rideTime) (perturbedFinalLoading N W rideTime) -
        systemTravelTime (baselineJourney N rideTime) (baselineFinalLoading N W rideTime) =
      (rideTime (Fin.last N) - rideTime 0) + ((N - 1 : ℕ) : ℝ) * W := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [Nat.add_sub_cancel]
  rw [systemTravelTime_def, Fin.sum_univ_succ]
  have hzero : (perturbedFinalLoading (m + 1) W rideTime).tapOutTime 0 -
      (perturbedJourney (m + 1) rideTime 0).tapInTime =
      rideTime (Fin.last (m + 1)) - rideTime 0 := by
    change (perturbedFinalLoading (m + 1) W rideTime).tapOutTime ⟨0, Nat.succ_pos m⟩ - _ = _
    rw [tapOutTime_perturbedFinalLoading_zero (Nat.succ_le_succ (Nat.zero_le m))]
    rfl
  have hsucc : ∀ i : Fin m,
      (perturbedFinalLoading (m + 1) W rideTime).tapOutTime i.succ -
        (perturbedJourney (m + 1) rideTime i.succ).tapInTime =
      ((baselineFinalLoading (m + 1) W rideTime).tapOutTime i -
        (baselineJourney (m + 1) rideTime i).tapInTime) + W := fun i ↦ by
    have hi_eq : i.succ = baselineStation (m + 1) i := rfl
    rw [hi_eq, tapOutTime_perturbedFinalLoading_downstream, tapOutTime_baselineFinalLoading]
    simp only [perturbedJourney, baselineJourney, singleLineJourney, id_eq]
    ring
  simp_rw [hzero, hsucc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← systemTravelTime_def]
  ring

/-- Exact agreement between the FCFS simulator finite difference `Z_after - Z_before` and the FOA
formula `marginalTravelTime` on the `N`-station unit-capacity bus line. -/
theorem singleLine_systemTravelTime_sub_eq_marginalTravelTime {N : ℕ} (hN : 1 ≤ N) (W : ℝ)
    (rideTime : Fin (N + 1) → ℝ) :
    systemTravelTime (perturbedJourney N rideTime) (perturbedFinalLoading N W rideTime) -
        systemTravelTime (baselineJourney N rideTime) (baselineFinalLoading N W rideTime) =
      marginalTravelTime (rideTime (Fin.last N) - rideTime 0)
        ({0} : Finset (Fin (N + 1))) (fun _ ↦ ({0} : Finset ℕ))
        (fun _ ↦ Finset.Ioo 0 (Fin.last N)) (baselineBusZeroFull N) (fun _ _ ↦ W) := by
  rw [singleLine_systemTravelTime_sub hN, marginalTravelTime_def,
    queuingBehindCost_singleLine_baseline, onboardStationCost_singleLine_baseline, add_zero]

/-- When `rideTime (Fin.last N) = rideTime 0`, added system travel time equals `(N - 1) * W`. -/
theorem singleLine_systemTravelTime_sub_eq_of_zero {N : ℕ} (hN : 1 ≤ N) (W : ℝ)
    {rideTime : Fin (N + 1) → ℝ} (hzero : rideTime (Fin.last N) = rideTime 0) :
    systemTravelTime (perturbedJourney N rideTime) (perturbedFinalLoading N W rideTime) -
        systemTravelTime (baselineJourney N rideTime) (baselineFinalLoading N W rideTime) =
      ((N - 1 : ℕ) : ℝ) * W := by
  rw [singleLine_systemTravelTime_sub hN, hzero, sub_self, zero_add]

/-- Whenever `rideTime 0 < rideTime (Fin.last N)`, total added system travel time strictly exceeds
`(N - 1) * W`. -/
theorem singleLine_systemTravelTime_sub_gt_of_pos {N : ℕ} (hN : 1 ≤ N) (W : ℝ)
    {rideTime : Fin (N + 1) → ℝ} (hpos : rideTime 0 < rideTime (Fin.last N)) :
    ((N - 1 : ℕ) : ℝ) * W <
      systemTravelTime (perturbedJourney N rideTime) (perturbedFinalLoading N W rideTime) -
        systemTravelTime (baselineJourney N rideTime) (baselineFinalLoading N W rideTime) := by
  rw [singleLine_systemTravelTime_sub hN]
  linarith

/-- Concrete non-degenerate discrepancy witness (`N = 2` stations, `W = 1`, `rideTime s = s`):
total added system travel time on the FCFS simulator is `3 ≠ (2 - 1) * 1`. -/
theorem singleLine_systemTravelTime_sub_ne_of_pos :
    systemTravelTime (perturbedJourney 2 fun s : Fin 3 ↦ (s.1 : ℝ))
        (perturbedFinalLoading 2 1 fun s : Fin 3 ↦ (s.1 : ℝ)) -
      systemTravelTime (baselineJourney 2 fun s : Fin 3 ↦ (s.1 : ℝ))
        (baselineFinalLoading 2 1 fun s : Fin 3 ↦ (s.1 : ℝ)) ≠ ((2 - 1 : ℕ) : ℝ) * 1 :=
  ne_of_gt (singleLine_systemTravelTime_sub_gt_of_pos (by decide) 1 (by norm_num))

/-- Arbitrarily large marginal travel time (Example 1): for any `0 < W`, `0 ≤ T_own`, and `M : ℝ`,
there exists `N ≥ 2` and a monotone schedule `rideTime` with `rideTime 0 = 0` and
`rideTime (Fin.last N) = T_own` whose exact FCFS marginal travel time strictly exceeds `M`. -/
theorem exists_singleLine_marginalTravelTime_gt {W T_own : ℝ} (hW : 0 < W) (hT : 0 ≤ T_own)
    (M : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ rideTime : Fin (N + 1) → ℝ,
      Monotone rideTime ∧ rideTime 0 = 0 ∧ rideTime (Fin.last N) = T_own ∧
      M < systemTravelTime (perturbedJourney N rideTime) (perturbedFinalLoading N W rideTime) -
        systemTravelTime (baselineJourney N rideTime) (baselineFinalLoading N W rideTime) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (M / W) 1)
  have hk_ge_one : 1 ≤ k := by exact_mod_cast ((le_max_right (M / W) 1).trans_lt hk).le
  let rt : Fin (k + 2) → ℝ := fun s ↦ if s = Fin.last (k + 1) then T_own else 0
  have hrt0 : rt 0 = 0 := by
    have hne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    simp [rt, hne]
  have hrtL : rt (Fin.last (k + 1)) = T_own := by simp [rt]
  refine ⟨k + 1, by omega, rt, fun a b hab ↦ ?_, hrt0, hrtL, ?_⟩
  · simp only [rt]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact absurd (le_antisymm (Fin.le_last b) (ha ▸ hab)) hb
    · exact hT
    · exact le_rfl
  · rw [singleLine_systemTravelTime_sub (by omega), hrt0, hrtL, sub_zero, Nat.add_sub_cancel]
    linarith [(div_lt_iff₀ hW).mp ((le_max_left (M / W) 1).trans_lt hk)]

end SingleLineLargeBeta

end Papers.arxiv_2201_01437
