module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v1), https://arxiv.org/abs/2209.13423v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_13423.ProductSchedule
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Known Contention Protocol (`SloFI`) and Random Schedule Dynamics

This module formalizes the Slow Frequency Increase (`SloFI`) protocol, maximal block and segment
structure, random product-Bernoulli schedule distribution, acknowledgment-model filtration and
conditional slice identities, single-round success lower bounds, and cross-segment load drift
from Section 2 (`\label{s:known-k}`, up to Lemma 2.2) of De Marco, Kowalski, and Stachowiak
(`arXiv:2209.13423v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_13423.slofiMaxPhase`, `Papers.arxiv_2209_13423.slofiNumPhases`,
  `Papers.arxiv_2209_13423.slofiDuration`, `Papers.arxiv_2209_13423.SlofiCoord`,
  `Papers.arxiv_2209_13423.SlofiArray`, `Papers.arxiv_2209_13423.slofiSchedule`:
  Protocol `SloFI` schedule representation of duration
  `(2 * Nat.clog 2 k + 1) * T`.
* `Papers.arxiv_2209_13423.slofi_card_meaningfulRounds_le`,
  `slofi_exists_block_partition`: maximal contiguous block partition into at most `k` disjoint
  closed blocks of length at most
  `k * slofiDuration k T`.
* `Papers.arxiv_2209_13423.slofiPhaseProb`, `Papers.arxiv_2209_13423.slofiLocalProb`,
  `Papers.arxiv_2209_13423.slofiCoordProb`, `Papers.arxiv_2209_13423.slofiProb`,
  `Papers.arxiv_2209_13423.slofiCondProb`, `Papers.arxiv_2209_13423.slofiSigma`,
  `Papers.arxiv_2209_13423.slofiCoordTime`: random schedule distribution
  and active load sum `σ(t)` in the acknowledgment setting.
* `Papers.arxiv_2209_13423.dependsBefore_activeStationsAck_slofiSchedule`,
  `Papers.arxiv_2209_13423.dependsBefore_slofiSigma_slofiSchedule`,
  `Papers.arxiv_2209_13423.dependsLe_succeedsAtAck_slofiSchedule`,
  `Papers.arxiv_2209_13423.dependsLe_exists_succeedsAtAck_slofiSchedule`,
  `Papers.arxiv_2209_13423.avgCoords_slofi_succeedsAtAck_eq`,
  `Papers.arxiv_2209_13423.avgCoords_slofi_exists_succeedsAtAck_eq`: coordinate-time filtration
  and exact single-round conditional success identities in the `ack` model.
* `Papers.arxiv_2209_13423.slofi_station_round_success_prob_gt`,
  `Papers.arxiv_2209_13423.slofi_last_phase_round_success_prob_gt_inv_32`,
  `Papers.arxiv_2209_13423.slofi_total_round_success_prob_ge_one_eighth`: conditional round
  success probability bounds.
* `Papers.arxiv_2209_13423.blockSegment`, `Papers.arxiv_2209_13423.slofiGoodSegment`,
  `Papers.arxiv_2209_13423.slofiGoodPrefix`,
  `Papers.arxiv_2209_13423.slofiSigma_segment_one_le_half`,
  `Papers.arxiv_2209_13423.slofiSigma_le_two_of_slofiGoodSegment`,
  `Papers.arxiv_2209_13423.slofiSigma_le_two_of_slofiGoodPrefix`: segment events and bounded
  next-segment load.

## Source correspondence

* `\label{alg:suniform}`, `\label{prt:known}`: `slofiMaxPhase`, `slofiNumPhases`, `slofiDuration`,
  `SlofiCoord`, `SlofiArray`, `slofiSchedule`, `hasDuration_slofiSchedule`.
* `\label{fact:kt}`: `slofi_card_meaningfulRounds_le`, `slofi_exists_block_partition`.
* `\label{def:sched}`: `slofiPhaseProb`, `slofiLocalProb`, `slofiCoordProb`, `slofiProb`,
  `slofiCondProb`, `slofiSigma`.
* `\label{lemma:cici}`: `slofi_station_round_success_prob_gt`,
  `slofi_last_phase_round_success_prob_gt_inv_32`, `slofi_total_round_success_prob_ge_one_eighth`.
* `\label{fact:aj}`: `blockSegment`, `slofiGoodSegment`, `slofiGoodPrefix`,
  `slofiSigma_segment_one_le_half`, `slofiSigma_le_two_of_slofiGoodSegment`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Protocol `SloFI` -/

/-- The final 0-indexed phase index `2 * ⌈log₂ k⌉` of Protocol `SloFI`. -/
def slofiMaxPhase (k : ℕ) : ℕ := 2 * Nat.clog 2 k
theorem slofiMaxPhase_def (k : ℕ) : slofiMaxPhase k = 2 * Nat.clog 2 k := by rfl
@[simp, grind =] theorem slofiMaxPhase_zero : slofiMaxPhase 0 = 0 := by simp [slofiMaxPhase]
@[simp, grind =] theorem slofiMaxPhase_one : slofiMaxPhase 1 = 0 := by simp [slofiMaxPhase]

/-- Total number of phases `2 * ⌈log₂ k⌉ + 1` in Protocol `SloFI`. -/
def slofiNumPhases (k : ℕ) : ℕ := slofiMaxPhase k + 1
theorem slofiNumPhases_def (k : ℕ) : slofiNumPhases k = slofiMaxPhase k + 1 := by rfl

/-- Positivity of `slofiNumPhases k` for every `k : ℕ`. -/
theorem slofiNumPhases_pos (k : ℕ) : 0 < slofiNumPhases k := Nat.succ_pos _

/-- Maximum local execution duration `(2 * ⌈log₂ k⌉ + 1) * T` of Protocol `SloFI`. -/
def slofiDuration (k T : ℕ) : ℕ := slofiNumPhases k * T
theorem slofiDuration_def (k T : ℕ) : slofiDuration k T = slofiNumPhases k * T := by rfl
@[simp, grind =] theorem slofiDuration_zero_right (k : ℕ) : slofiDuration k 0 = 0 := by
  simp [slofiDuration]

/-- Positivity of `slofiDuration k T` when `0 < T`. -/
theorem slofiDuration_pos (k : ℕ) {T : ℕ} (hT : 0 < T) : 0 < slofiDuration k T :=
  Nat.mul_pos (slofiNumPhases_pos k) hT

/-- Coordinate index `(v, i, j)` for station `v : Fin N`, 0-indexed phase
`i : Fin (slofiNumPhases k)`, and intra-phase round `j : Fin T` in Protocol `SloFI`. -/
abbrev SlofiCoord (N k T : ℕ) : Type := Fin N × Fin (slofiNumPhases k) × Fin T

/-- Binary schedule array `R_{v, i, j}` for Protocol `SloFI`. -/
abbrev SlofiArray (N k T : ℕ) : Type := SlofiCoord N k T → Bool

/-- Deterministic local-clock schedule `Schedule N` induced by `R : SlofiArray N k T`: for
0-indexed phase `i ∈ {0, ..., 2 * ⌈log₂ k⌉}` and 1-indexed intra-phase round `j ∈ {1, ..., T}`,
local clock round `r = i * T + j` transmits if and only if `R (v, ⟨i, _⟩, ⟨j - 1, _⟩) = true`. -/
def slofiSchedule {N k T : ℕ} (R : SlofiArray N k T) : Schedule N :=
  fun v r ↦
    if hT : 0 < T then
      if _hr : 1 ≤ r then
        if hi : (r - 1) / T < slofiNumPhases k then
          R (v, ⟨(r - 1) / T, hi⟩, ⟨(r - 1) % T, Nat.mod_lt _ hT⟩)
        else false
      else false
    else false

theorem slofiSchedule_def {N k T : ℕ} (R : SlofiArray N k T) (v : Fin N) (r : ℕ) :
    slofiSchedule R v r =
      if hT : 0 < T then
        if _hr : 1 ≤ r then
          if hi : (r - 1) / T < slofiNumPhases k then
            R (v, ⟨(r - 1) / T, hi⟩, ⟨(r - 1) % T, Nat.mod_lt _ hT⟩)
          else false
        else false
      else false := by rfl

@[simp, grind =]
theorem slofiSchedule_zero_right {N k T : ℕ} (R : SlofiArray N k T) (v : Fin N) :
    slofiSchedule R v 0 = false := by simp [slofiSchedule]

@[simp, grind =]
theorem slofiSchedule_zero_T {N k : ℕ} (R : SlofiArray N k 0) (v : Fin N) (r : ℕ) :
    slofiSchedule R v r = false := by simp [slofiSchedule]

@[simp, grind =]
theorem slofiSchedule_phase_round {N k T : ℕ} (R : SlofiArray N k T) (v : Fin N)
    (i : Fin (slofiNumPhases k)) (j : Fin T) :
    slofiSchedule R v (i.1 * T + j.1 + 1) = R (v, i, j) := by
  have hT : 0 < T := Nat.zero_lt_of_lt j.2
  have hdiv : (i.1 * T + j.1) / T = i.1 := by
    rw [Nat.mul_comm i.1 T, Nat.mul_add_div hT, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
  have hmod : (i.1 * T + j.1) % T = j.1 := by
    rw [Nat.mul_comm i.1 T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  simp [slofiSchedule, hT, hdiv, hmod, i.2]

/-- Evaluation of `slofiSchedule` at 0-indexed phase `i ≤ slofiMaxPhase k` and 1-indexed
intra-phase round `1 ≤ j ≤ T`. -/
theorem slofiSchedule_zero_indexed {N k T : ℕ} (R : SlofiArray N k T) (v : Fin N) {i j : ℕ}
    (hi : i ≤ slofiMaxPhase k) (hj1 : 1 ≤ j) (hj2 : j ≤ T) :
    slofiSchedule R v (i * T + j) =
      R (v, ⟨i, by rw [slofiNumPhases_def]; omega⟩, ⟨j - 1, by omega⟩) := by
  rw [show i * T + j = i * T + (j - 1) + 1 by omega]
  exact slofiSchedule_phase_round R v ⟨i, by rw [slofiNumPhases_def]; omega⟩ ⟨j - 1, by omega⟩

/-- Every schedule `slofiSchedule R` has finite duration `slofiDuration k T`. -/
theorem hasDuration_slofiSchedule {N k T : ℕ} (R : SlofiArray N k T) :
    HasDuration (slofiSchedule R) (slofiDuration k T) := by
  rw [hasDuration_iff]
  intro v r hr
  rw [slofiSchedule_def]
  split_ifs with hT hr1 hi
  · exfalso
    have hlt : r - 1 < slofiNumPhases k * T := (Nat.div_lt_iff_lt_mul hT).mp hi
    rw [slofiDuration_def] at hr; omega
  · rfl
  · rfl
  · rfl

/-! ### Meaningful rounds and maximal block partition -/

/-- Under Protocol `SloFI`, any wake-up pattern of at most `k` active stations has at most
`k * slofiDuration k T` meaningful global rounds. -/
theorem slofi_card_meaningfulRounds_le {N : ℕ} (W : WakeUpPattern N) (k T : ℕ)
    (hk : W.active.card ≤ k) :
    (meaningfulRounds W (slofiDuration k T)).card ≤ k * slofiDuration k T :=
  card_meaningfulRounds_le W k (slofiDuration k T) hk

private noncomputable def maximalBlockEnd (M : Finset ℕ) (a : ℕ) : ℕ :=
  have hex : ∃ m, a < m ∧ m ∉ M := ⟨max (M.sup id + 1) (a + 1), by omega, fun hm ↦ by
    have hle : max (M.sup id + 1) (a + 1) ≤ M.sup id := Finset.le_sup (f := id) hm
    omega⟩
  Nat.find hex - 1

private lemma maximalBlockEnd_spec {M : Finset ℕ} {a : ℕ} (ha : a ∈ M) :
    a ≤ maximalBlockEnd M a ∧
      Finset.Icc a (maximalBlockEnd M a) ⊆ M ∧
      maximalBlockEnd M a + 1 ∉ M := by
  classical
  have hex : ∃ m, a < m ∧ m ∉ M := ⟨max (M.sup id + 1) (a + 1), by omega, fun hm ↦ by
    have hle : max (M.sup id + 1) (a + 1) ≤ M.sup id := Finset.le_sup (f := id) hm
    omega⟩
  have hspec := Nat.find_spec hex
  have hbeq : maximalBlockEnd M a = Nat.find hex - 1 := rfl
  refine ⟨by omega, fun x hx ↦ ?_, by rw [hbeq, Nat.sub_add_cancel (by omega)]; exact hspec.2⟩
  rw [Finset.mem_Icc, hbeq] at hx
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · exact ha
  · by_contra hxM; exact Nat.find_min hex (by omega) ⟨hlt, hxM⟩

private lemma exists_start_of_mem_finset (M : Finset ℕ) :
    ∀ t ∈ M, ∃ a ∈ M.filter (fun a ↦ a = 0 ∨ a - 1 ∉ M), a ≤ t ∧ Finset.Icc a t ⊆ M := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    by_cases hstart : t = 0 ∨ t - 1 ∉ M
    · refine ⟨t, Finset.mem_filter.mpr ⟨ht, hstart⟩, le_rfl, fun x hx ↦ ?_⟩
      rw [Finset.mem_Icc] at hx; rwa [show x = t by omega]
    · push Not at hstart
      rcases ih (t - 1) (by omega) hstart.2 with ⟨a, ha, hat, hsub⟩
      refine ⟨a, ha, by omega, fun x hx ↦ ?_⟩
      rw [Finset.mem_Icc] at hx
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact ht
      · exact hsub (Finset.mem_Icc.mpr ⟨hx.1, by omega⟩)

/-- Any execution of Protocol `SloFI` with `W.active.card ≤ k` partitions its meaningful rounds
into at most `k` pairwise-disjoint maximal contiguous blocks `[a, b]`, each of length
`b - a + 1 ≤ k * slofiDuration k T` and separated from other meaningful rounds at both endpoints. -/
theorem slofi_exists_block_partition {N : ℕ} (W : WakeUpPattern N) (k T : ℕ)
    (hk : W.active.card ≤ k) :
    ∃ B : Finset (ℕ × ℕ),
      B.card ≤ k ∧
      (∀ p ∈ B, p.1 ≤ p.2 ∧
        p.2 - p.1 + 1 ≤ k * slofiDuration k T ∧
        (p.1 = 0 ∨ p.1 - 1 ∉ meaningfulRounds W (slofiDuration k T)) ∧
        p.2 + 1 ∉ meaningfulRounds W (slofiDuration k T)) ∧
      (B : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ Finset.Icc p.1 p.2) ∧
      B.biUnion (fun p ↦ Finset.Icc p.1 p.2) = meaningfulRounds W (slofiDuration k T) := by
  classical
  set D := slofiDuration k T
  set M := meaningfulRounds W D
  let starts := M.filter fun a ↦ a = 0 ∨ a - 1 ∉ M
  let B : Finset (ℕ × ℕ) := starts.image fun a ↦ (a, maximalBlockEnd M a)
  have hstarts_sub : starts ⊆ W.active.image W.wakeTime := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haM, hleft⟩
    rcases (mem_meaningfulRounds_iff W D a).mp haM with ⟨v, hv, hav⟩
    rw [mem_stationMeaningfulRounds_iff] at hav
    refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
    rcases hleft with rfl | hnot
    · omega
    · by_contra hne
      exact hnot (stationMeaningfulRounds_subset_meaningfulRounds W D hv
        ((mem_stationMeaningfulRounds_iff W D v (a - 1)).mpr ⟨by omega, by omega⟩))
  have hB_card : B.card ≤ k :=
    Finset.card_image_le.trans
      ((Finset.card_le_card hstarts_sub).trans (Finset.card_image_le.trans hk))
  have hB_props : ∀ p ∈ B, p.1 ≤ p.2 ∧ p.2 - p.1 + 1 ≤ k * D ∧
      (p.1 = 0 ∨ p.1 - 1 ∉ M) ∧ p.2 + 1 ∉ M ∧ Finset.Icc p.1 p.2 ⊆ M := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_filter.mp ha with ⟨haM, hleft⟩
    rcases maximalBlockEnd_spec haM with ⟨hle, hsub, hright⟩
    have hcard_Icc := Nat.card_Icc a (maximalBlockEnd M a)
    have hcard_le : (Finset.Icc a (maximalBlockEnd M a)).card ≤ k * D :=
      (Finset.card_le_card hsub).trans (card_meaningfulRounds_le W k D hk)
    exact ⟨hle, by omega, hleft, hright, hsub⟩
  refine ⟨B, hB_card, fun p hp ↦ ?_, ?_, ?_⟩
  · rcases hB_props p hp with ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (Finset.Icc p₁.1 p₁.2) (Finset.Icc p₂.1 p₂.2)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hp₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨a₂, ha₂, rfl⟩
    have hne_a : a₁ ≠ a₂ := fun h ↦ hne (by subst h; rfl)
    rw [Finset.mem_Icc] at hx₁ hx₂
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · have hm : a₂ - 1 ∈ M := (hB_props _ hp₁).2.2.2.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rcases (Finset.mem_filter.mp ha₂).2 with h0 | hnot <;> [omega; exact hnot hm]
    · exact hne_a rfl
    · have hm : a₁ - 1 ∈ M := (hB_props _ hp₂).2.2.2.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rcases (Finset.mem_filter.mp ha₁).2 with h0 | hnot <;> [omega; exact hnot hm]
  · ext t; rw [Finset.mem_biUnion]
    refine ⟨fun ⟨p, hp, ht⟩ ↦ (hB_props p hp).2.2.2.2 ht, fun ht ↦ ?_⟩
    rcases exists_start_of_mem_finset M t ht with ⟨a, ha, hat, hsub_at⟩
    refine ⟨(a, maximalBlockEnd M a), Finset.mem_image_of_mem _ ha, Finset.mem_Icc.mpr ⟨hat, ?_⟩⟩
    by_contra hgt
    exact (maximalBlockEnd_spec (Finset.mem_filter.mp ha).1).2.2
      (hsub_at (Finset.mem_Icc.mpr ⟨(maximalBlockEnd_spec (Finset.mem_filter.mp ha).1).1.trans
        (Nat.le_succ _), by omega⟩))

/-- Any station `v ∈ W.active` waking up inside a maximal block `[a, b]`
(`b + 1 ∉ meaningfulRounds`) has its entire meaningful execution window contained in `[a, b]`. -/
theorem slofi_stationMeaningfulRounds_subset_Icc {N k T : ℕ} {W : WakeUpPattern N} {a b : ℕ}
    {v : Fin N} (hv : v ∈ W.active) (ha : a ≤ W.wakeTime v) (hb : W.wakeTime v ≤ b)
    (hmax : b + 1 ∉ meaningfulRounds W (slofiDuration k T)) :
    stationMeaningfulRounds W (slofiDuration k T) v ⊆ Finset.Icc a b := by
  intro t ht
  rw [mem_stationMeaningfulRounds_iff] at ht
  refine Finset.mem_Icc.mpr ⟨ha.trans ht.1, ?_⟩
  by_contra hgt
  exact hmax (stationMeaningfulRounds_subset_meaningfulRounds W (slofiDuration k T) hv
    ((mem_stationMeaningfulRounds_iff W (slofiDuration k T) v (b + 1)).mpr ⟨by omega, by omega⟩))

/-! ### Random schedule distribution -/

/-- Phase transmission probability `min(1 / 2, 2^{i / 2} / (2 * k))` in Protocol `SloFI`, guarded
to `0` when `k = 0`. -/
noncomputable def slofiPhaseProb (k i : ℕ) : ℝ :=
  if k = 0 then 0 else min (1 / 2) ((2 : ℝ) ^ ((i : ℝ) / 2) / (2 * (k : ℝ)))

theorem slofiPhaseProb_def (k i : ℕ) :
    slofiPhaseProb k i =
      if k = 0 then 0 else min (1 / 2) ((2 : ℝ) ^ ((i : ℝ) / 2) / (2 * (k : ℝ))) := by rfl

@[simp, grind =] theorem slofiPhaseProb_zero_left (i : ℕ) : slofiPhaseProb 0 i = 0 := by
  simp [slofiPhaseProb]

/-- Formula for `slofiPhaseProb k i` when `1 ≤ k`. -/
theorem slofiPhaseProb_of_pos {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    slofiPhaseProb k i = min (1 / 2) ((2 : ℝ) ^ ((i : ℝ) / 2) / (2 * (k : ℝ))) := by
  have hk0 : k ≠ 0 := by omega
  simp [slofiPhaseProb, hk0]

/-- Nonnegativity of `slofiPhaseProb`. -/
theorem slofiPhaseProb_nonneg (k i : ℕ) : 0 ≤ slofiPhaseProb k i := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [slofiPhaseProb, hk, ↓reduceIte, le_min_iff]; exact ⟨by norm_num, by positivity⟩

/-- Positivity of `slofiPhaseProb k i` when `1 ≤ k`. -/
theorem slofiPhaseProb_pos {k : ℕ} (hk : 1 ≤ k) (i : ℕ) : 0 < slofiPhaseProb k i := by
  rw [slofiPhaseProb_of_pos hk, lt_min_iff]; exact ⟨by norm_num, by positivity⟩

/-- Upper bound `slofiPhaseProb k i ≤ 1 / 2`. -/
theorem slofiPhaseProb_le_half (k i : ℕ) : slofiPhaseProb k i ≤ 1 / 2 := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [slofiPhaseProb, hk, ↓reduceIte]; exact min_le_left _ _

/-- Monotonicity of `slofiPhaseProb k` in the phase index `i`. -/
theorem slofiPhaseProb_mono (k : ℕ) {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) :
    slofiPhaseProb k i₁ ≤ slofiPhaseProb k i₂ := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [slofiPhaseProb, hk, ↓reduceIte]
    refine min_le_min_left (1 / 2) (div_le_div_of_nonneg_right ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (by exact_mod_cast hi) (by norm_num))

/-- Advancing by two phases at most doubles `slofiPhaseProb`. -/
theorem slofiPhaseProb_add_two_le (k i : ℕ) :
    slofiPhaseProb k (i + 2) ≤ 2 * slofiPhaseProb k i := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    rw [slofiPhaseProb_of_pos hk1, slofiPhaseProb_of_pos hk1]
    have hexp : ((i + 2 : ℕ) : ℝ) / 2 = (i : ℝ) / 2 + 1 := by push_cast; ring
    have hrpow : (2 : ℝ) ^ (((i + 2 : ℕ) : ℝ) / 2) = 2 * (2 : ℝ) ^ ((i : ℝ) / 2) := by
      rw [hexp, Real.rpow_add (by norm_num), Real.rpow_one]; ring
    rw [hrpow, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact min_le_min (by norm_num) (le_of_eq (mul_div_assoc' _ _ _).symm)

/-- Initial phase probability `slofiPhaseProb k 0 = 1 / (2 * k)` for `1 ≤ k`. -/
theorem slofiPhaseProb_zero_right {k : ℕ} (hk : 1 ≤ k) :
    slofiPhaseProb k 0 = 1 / (2 * (k : ℝ)) := by
  rw [slofiPhaseProb_of_pos hk]; simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact min_eq_right (one_div_le_one_div_of_le (by norm_num) (by linarith))

/-- Second-phase upper bound `slofiPhaseProb k 1 ≤ √2 / (2 * k)` for `1 ≤ k`. -/
theorem slofiPhaseProb_one_le {k : ℕ} (hk : 1 ≤ k) :
    slofiPhaseProb k 1 ≤ Real.sqrt 2 / (2 * (k : ℝ)) := by
  rw [slofiPhaseProb_of_pos hk, Real.sqrt_eq_rpow]; simp

/-- Final-phase probability `slofiPhaseProb k (slofiMaxPhase k) = 1 / 2` for `1 ≤ k`. -/
theorem slofiPhaseProb_maxPhase {k : ℕ} (hk : 1 ≤ k) :
    slofiPhaseProb k (slofiMaxPhase k) = 1 / 2 := by
  rw [slofiPhaseProb_of_pos hk, slofiMaxPhase_def]
  have hexp : ((2 * Nat.clog 2 k : ℕ) : ℝ) / 2 = (Nat.clog 2 k : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]
  have hclog : (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 k := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) k
  refine min_eq_left ?_; rw [le_div_iff₀ (by positivity)]; linarith

/-- Local-round transmission probability of Protocol `SloFI` at local clock round `r`, equal to
`slofiPhaseProb k ((r - 1) / T)` during `[1, slofiDuration k T]` (`T ≥ 1`) and `0` otherwise. -/
noncomputable def slofiLocalProb (k T r : ℕ) : ℝ :=
  if 1 ≤ T ∧ 1 ≤ r ∧ r ≤ slofiDuration k T then slofiPhaseProb k ((r - 1) / T) else 0

theorem slofiLocalProb_def (k T r : ℕ) :
    slofiLocalProb k T r =
      if 1 ≤ T ∧ 1 ≤ r ∧ r ≤ slofiDuration k T then slofiPhaseProb k ((r - 1) / T) else 0 := by
  rfl

/-- Nonnegativity of `slofiLocalProb`. -/
theorem slofiLocalProb_nonneg (k T r : ℕ) : 0 ≤ slofiLocalProb k T r := by
  rw [slofiLocalProb_def]; split_ifs; exacts [slofiPhaseProb_nonneg _ _, by norm_num]

/-- Upper bound `slofiLocalProb k T r ≤ 1 / 2`. -/
theorem slofiLocalProb_le_half (k T r : ℕ) : slofiLocalProb k T r ≤ 1 / 2 := by
  rw [slofiLocalProb_def]; split_ifs; exacts [slofiPhaseProb_le_half _ _, by norm_num]

/-- Upper bound `slofiLocalProb k T r ≤ 1`. -/
theorem slofiLocalProb_le_one (k T r : ℕ) : slofiLocalProb k T r ≤ 1 :=
  (slofiLocalProb_le_half k T r).trans (by norm_num)

/-- Value of `slofiLocalProb k T r` inside `[1, slofiDuration k T]` when `1 ≤ T`. -/
theorem slofiLocalProb_of_mem {k T r : ℕ} (hT : 1 ≤ T) (hr1 : 1 ≤ r)
    (hr2 : r ≤ slofiDuration k T) :
    slofiLocalProb k T r = slofiPhaseProb k ((r - 1) / T) := by
  simp [slofiLocalProb_def, hT, hr1, hr2]

/-- Outside the protocol execution window (`slofiDuration k T < r`), `slofiLocalProb k T r = 0`. -/
theorem slofiLocalProb_of_gt_duration {k T r : ℕ} (hr : slofiDuration k T < r) :
    slofiLocalProb k T r = 0 := by
  simp [slofiLocalProb_def, show ¬ (1 ≤ T ∧ 1 ≤ r ∧ r ≤ slofiDuration k T) by omega]

/-- During the last phase `(slofiMaxPhase k * T, slofiDuration k T]`, `slofiLocalProb k T r = 1 / 2`
for `1 ≤ k` and `1 ≤ T`. -/
theorem slofiLocalProb_last_phase {k T r : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hr1 : slofiMaxPhase k * T < r) (hr2 : r ≤ slofiDuration k T) :
    slofiLocalProb k T r = 1 / 2 := by
  rw [slofiLocalProb_of_mem hT (by omega) hr2]
  rw [slofiDuration_def, slofiNumPhases_def] at hr2
  have hlo : slofiMaxPhase k ≤ (r - 1) / T := (Nat.le_div_iff_mul_le hT).mpr (by omega)
  have hhi : (r - 1) / T < slofiMaxPhase k + 1 := (Nat.div_lt_iff_lt_mul hT).mpr (by omega)
  rw [show (r - 1) / T = slofiMaxPhase k by omega, slofiPhaseProb_maxPhase hk]

/-- Coordinate Bernoulli parameter `Pr(R_{v, i, j} = 1) = slofiPhaseProb k i`. -/
noncomputable def slofiCoordProb (N k T : ℕ) : SlofiCoord N k T → ℝ :=
  fun c ↦ slofiPhaseProb k c.2.1.1

theorem slofiCoordProb_def (N k T : ℕ) :
    slofiCoordProb N k T = fun c ↦ slofiPhaseProb k c.2.1.1 := by rfl

@[simp, grind =] theorem slofiCoordProb_apply {N k T : ℕ} (c : SlofiCoord N k T) :
    slofiCoordProb N k T c = slofiPhaseProb k c.2.1.1 := by rfl

/-- Nonnegativity of `slofiCoordProb`. -/
theorem slofiCoordProb_nonneg {N k T : ℕ} (c : SlofiCoord N k T) : 0 ≤ slofiCoordProb N k T c :=
  slofiPhaseProb_nonneg k c.2.1.1

/-- Upper bound `slofiCoordProb N k T c ≤ 1 / 2`. -/
theorem slofiCoordProb_le_half {N k T : ℕ} (c : SlofiCoord N k T) :
    slofiCoordProb N k T c ≤ 1 / 2 := slofiPhaseProb_le_half k c.2.1.1

/-- Upper bound `slofiCoordProb N k T c ≤ 1`. -/
theorem slofiCoordProb_le_one {N k T : ℕ} (c : SlofiCoord N k T) : slofiCoordProb N k T c ≤ 1 :=
  (slofiCoordProb_le_half c).trans (by norm_num)

/-- Probability of a decidable event `E : SlofiArray N k T → Prop` under the product-Bernoulli
random schedule distribution of Protocol `SloFI`. -/
noncomputable def slofiProb {N k T : ℕ} (E : SlofiArray N k T → Prop) [DecidablePred E] : ℝ :=
  prodProb (slofiCoordProb N k T) E

theorem slofiProb_def {N k T : ℕ} (E : SlofiArray N k T → Prop) [DecidablePred E] :
    slofiProb E = prodProb (slofiCoordProb N k T) E := by rfl

/-- Conditional probability `Pr(E | G)` under the product-Bernoulli random schedule distribution of
Protocol `SloFI`. -/
noncomputable def slofiCondProb {N k T : ℕ} (E G : SlofiArray N k T → Prop)
    [DecidablePred E] [DecidablePred G] : ℝ :=
  condProdProb (slofiCoordProb N k T) E G

theorem slofiCondProb_def {N k T : ℕ} (E G : SlofiArray N k T → Prop)
    [DecidablePred E] [DecidablePred G] :
    slofiCondProb E G = condProdProb (slofiCoordProb N k T) E G := by rfl

/-- Sum of transmission probabilities `σ(t) = ∑_{v ∈ V(t)} p_v(t)` over stations currently active
at global round `t` in the acknowledgment setting. -/
noncomputable def slofiSigma {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (k T t : ℕ) : ℝ :=
  roundSigma (activeStationsAck S W t) (fun v ↦ slofiLocalProb k T (W.localRound v t))

theorem slofiSigma_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (k T t : ℕ) :
    slofiSigma S W k T t =
      roundSigma (activeStationsAck S W t) (fun v ↦ slofiLocalProb k T (W.localRound v t)) := by
  rfl

/-- Nonnegativity of `slofiSigma`. -/
theorem slofiSigma_nonneg {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (k T t : ℕ) :
    0 ≤ slofiSigma S W k T t :=
  roundSigma_nonneg fun _ _ ↦ slofiLocalProb_nonneg _ _ _

/-- Global round `W.wakeTime v + i * T + j` at which coordinate `c = (v, i, j) : SlofiCoord N k T`
is consulted under wake-up pattern `W`. -/
def slofiCoordTime {N k T : ℕ} (W : WakeUpPattern N) (c : SlofiCoord N k T) : ℕ :=
  W.wakeTime c.1 + c.2.1.1 * T + c.2.2.1

theorem slofiCoordTime_def {N k T : ℕ} (W : WakeUpPattern N) (c : SlofiCoord N k T) :
    slofiCoordTime W c = W.wakeTime c.1 + c.2.1.1 * T + c.2.2.1 := by rfl

@[simp, grind =] theorem slofiCoordTime_apply {N k T : ℕ} (W : WakeUpPattern N) (u : Fin N)
    (i : Fin (slofiNumPhases k)) (j : Fin T) :
    slofiCoordTime W (u, i, j) = W.wakeTime u + i.1 * T + j.1 := by rfl

/-! ### Filtration and conditional slice identities in the acknowledgment model -/

private lemma slofi_transmittingAck_eq_of_eq_on {N k T : ℕ} (W : WakeUpPattern N) (t : ℕ)
    {ω₁ ω₂ : SlofiArray N k T}
    (hprev : succeededBeforeAck (slofiSchedule ω₁) W t =
      succeededBeforeAck (slofiSchedule ω₂) W t)
    (ht : ∀ c, slofiCoordTime W c = t → ω₁ c = ω₂ c) :
    transmittingAck (slofiSchedule ω₁) W t = transmittingAck (slofiSchedule ω₂) W t := by
  ext u
  simp only [mem_transmittingAck_iff, transmitsAck_iff, hprev, slofiSchedule_def]
  by_cases hwt : W.wakeTime u ≤ t
  · split_ifs with hT hr1 hi
    · have htime : slofiCoordTime W
          (u, ⟨(W.localRound u t - 1) / T, hi⟩, ⟨(W.localRound u t - 1) % T, Nat.mod_lt _ hT⟩) =
          t := by
        rw [slofiCoordTime_apply]; simp only [WakeUpPattern.localRound_def, Nat.add_sub_cancel]
        have hdiv := Nat.div_add_mod (t - W.wakeTime u) T
        rw [Nat.mul_comm] at hdiv; omega
      rw [ht _ htime]
    · rfl
    · rfl
    · rfl
  · simp [hwt]

private lemma dependsBefore_succeededBeforeAck_slofiSchedule {N k T : ℕ} (W : WakeUpPattern N) :
    ∀ t : ℕ, DependsBefore (slofiCoordTime W) t
      (fun ω : SlofiArray N k T ↦ succeededBeforeAck (slofiSchedule ω) W t)
  | 0 => (dependsBefore_iff _ _ _).mpr fun _ _ _ ↦ by simp
  | t + 1 => (dependsBefore_iff _ _ _).mpr fun ω₁ ω₂ hlt ↦ by
    have hprev := (dependsBefore_iff _ _ _).mp
      (dependsBefore_succeededBeforeAck_slofiSchedule W t)
      (fun c hc ↦ hlt c (Nat.lt_succ_of_lt hc))
    have htx := slofi_transmittingAck_eq_of_eq_on W t hprev
      (fun c hc ↦ hlt c (hc ▸ Nat.lt_succ_self t))
    ext u
    rw [mem_succeededBeforeAck_succ_iff, mem_succeededBeforeAck_succ_iff, hprev,
      succeedsAtAck_def, succeedsAtAck_def, htx]

/-- The active station set `activeStationsAck (slofiSchedule ω) W t` at global round `t` depends
only on schedule coordinates consulted strictly before round `t`. -/
theorem dependsBefore_activeStationsAck_slofiSchedule {N k T : ℕ} (W : WakeUpPattern N) (t : ℕ) :
    DependsBefore (slofiCoordTime W) t
      (fun ω : SlofiArray N k T ↦ activeStationsAck (slofiSchedule ω) W t) :=
  (dependsBefore_iff _ _ _).mpr fun _ _ hlt ↦ by
    have hsucc := (dependsBefore_iff _ _ _).mp
      (dependsBefore_succeededBeforeAck_slofiSchedule W t) hlt
    ext u; simp [mem_activeStationsAck_iff, isActiveAck_iff, hsucc]

/-- The active load sum `slofiSigma (slofiSchedule ω) W k T t` at global round `t` depends only on
schedule coordinates consulted strictly before round `t`. -/
theorem dependsBefore_slofiSigma_slofiSchedule {N k T : ℕ} (W : WakeUpPattern N) (t : ℕ) :
    DependsBefore (slofiCoordTime W) t
      (fun ω : SlofiArray N k T ↦ slofiSigma (slofiSchedule ω) W k T t) :=
  (dependsBefore_iff _ _ _).mpr fun _ _ hlt ↦ by
    rw [slofiSigma_def, slofiSigma_def,
      (dependsBefore_iff _ _ _).mp (dependsBefore_activeStationsAck_slofiSchedule W t) hlt]

/-- Station `v`'s single-round success indicator at global round `t` in the `ack` setting depends
only on schedule coordinates with `slofiCoordTime W c ≤ t`. -/
theorem dependsLe_succeedsAtAck_slofiSchedule {N k T : ℕ} (W : WakeUpPattern N) (v : Fin N)
    (t : ℕ) :
    DependsLe (slofiCoordTime W) t
      (fun ω : SlofiArray N k T ↦ decide (succeedsAtAck (slofiSchedule ω) W v t)) :=
  (dependsLe_iff _ _ _).mpr fun _ _ hle ↦ by
    have hprev := (dependsBefore_iff _ _ _).mp
      (dependsBefore_succeededBeforeAck_slofiSchedule W t) fun c hc ↦ hle c hc.le
    have htx := slofi_transmittingAck_eq_of_eq_on W t hprev fun c hc ↦ hle c hc.le
    simp [succeedsAtAck_def, htx]

/-- Total single-round success at global round `t` in the `ack` setting depends only on schedule
coordinates with `slofiCoordTime W c ≤ t`. -/
theorem dependsLe_exists_succeedsAtAck_slofiSchedule {N k T : ℕ} (W : WakeUpPattern N) (t : ℕ) :
    DependsLe (slofiCoordTime W) t
      (fun ω : SlofiArray N k T ↦ decide (∃ v, succeedsAtAck (slofiSchedule ω) W v t)) :=
  (dependsLe_iff _ _ _).mpr fun _ _ hle ↦ by
    have hprev := (dependsBefore_iff _ _ _).mp
      (dependsBefore_succeededBeforeAck_slofiSchedule W t) fun c hc ↦ hle c hc.le
    have htx := slofi_transmittingAck_eq_of_eq_on W t hprev fun c hc ↦ hle c hc.le
    simp [succeedsAtAck_def, htx]

private lemma stationRoundSuccessProb_filter_zero_eq {α : Type*} [DecidableEq α]
    (V : Finset α) (P : α → Prop) [DecidablePred P] (p : α → ℝ)
    (hp_zero : ∀ u ∈ V, ¬ P u → p u = 0) (v : α) :
    stationRoundSuccessProb (V.filter P) p v = stationRoundSuccessProb V p v := by
  by_cases hvV : v ∈ V
  · by_cases hvP : P v
    · have hv_mem : v ∈ V.filter P := Finset.mem_filter.mpr ⟨hvV, hvP⟩
      rw [stationRoundSuccessProb_of_mem p hv_mem, stationRoundSuccessProb_of_mem p hvV]
      congr 1
      have hsub : (V.filter P).erase v ⊆ V.erase v :=
        Finset.erase_subset_erase v (Finset.filter_subset P V)
      rw [← Finset.prod_sdiff hsub]
      have h1 : (∏ w ∈ V.erase v \ (V.filter P).erase v, (1 - p w)) = 1 := by
        refine Finset.prod_eq_one fun w hw ↦ ?_
        rcases Finset.mem_sdiff.mp hw with ⟨hw_er, hw_not⟩
        rcases Finset.mem_erase.mp hw_er with ⟨hwv, hwV⟩
        have hnotP : ¬ P w := fun hPw ↦
          hw_not (Finset.mem_erase.mpr ⟨hwv, Finset.mem_filter.mpr ⟨hwV, hPw⟩⟩)
        simp [hp_zero w hwV hnotP]
      rw [h1, one_mul]
    · have hv_not : v ∉ V.filter P := fun hm ↦ hvP (Finset.mem_filter.mp hm).2
      rw [stationRoundSuccessProb_of_notMem p hv_not, stationRoundSuccessProb_of_mem p hvV,
        hp_zero v hvV hvP, zero_mul]
  · have hv_not : v ∉ V.filter P := fun hm ↦ hvV (Finset.mem_filter.mp hm).1
    rw [stationRoundSuccessProb_of_notMem p hv_not, stationRoundSuccessProb_of_notMem p hvV]

private def slofiRoundCoord {N k T : ℕ} (W : WakeUpPattern N) (t : ℕ) (hT : 0 < T)
    (u : Fin N) : SlofiCoord N k T :=
  if hi : (W.localRound u t - 1) / T < slofiNumPhases k then
    (u, ⟨(W.localRound u t - 1) / T, hi⟩, ⟨(W.localRound u t - 1) % T, Nat.mod_lt _ hT⟩)
  else
    (u, ⟨0, slofiNumPhases_pos k⟩, ⟨0, hT⟩)

private lemma slofi_slice_setup {N k T : ℕ} (W : WakeUpPattern N) (t : ℕ) (hT : 0 < T)
    (ω : SlofiArray N k T) :
    let C_t := Finset.univ.filter fun c : SlofiCoord N k T ↦ slofiCoordTime W c = t
    let V_win := (activeStationsAck (slofiSchedule ω) W t).filter
      fun u ↦ W.localRound u t ≤ slofiDuration k T
    let coord := slofiRoundCoord (k := k) W t hT
    Set.InjOn coord V_win ∧
      (∀ u ∈ V_win, coord u ∈ C_t) ∧
      (∀ u ∈ V_win, slofiCoordProb N k T (coord u) = slofiLocalProb k T (W.localRound u t)) ∧
      ∀ σ : SlofiArray N k T, (∀ x, x ∉ C_t → σ x = ω x) →
        (∀ u ∈ V_win, transmitsAck (slofiSchedule σ) W u t ↔ σ (coord u) = true) ∧
        (∀ u ∉ V_win, ¬ transmitsAck (slofiSchedule σ) W u t) := by
  intro C_t V_win coord
  have hwin_div : ∀ u ∈ V_win, (W.localRound u t - 1) / T < slofiNumPhases k := by
    intro u hu
    have hle := (Finset.mem_filter.mp hu).2
    have hr1 := WakeUpPattern.localRound_pos W u t
    rw [slofiDuration_def] at hle
    exact (Nat.div_lt_iff_lt_mul hT).mpr (by omega)
  refine ⟨fun u₁ _ u₂ _ h ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun σ hσ ↦ ?_⟩
  · dsimp [coord, slofiRoundCoord] at h
    split_ifs at h <;> exact congrArg Prod.fst h
  · have hwt : W.wakeTime u ≤ t :=
      ((isActiveAck_iff _ _ _ _).mp
        ((mem_activeStationsAck_iff _ _ _ _).mp (Finset.mem_filter.mp hu).1)).2.1
    have hi := hwin_div u hu
    simp only [C_t, Finset.mem_filter, Finset.mem_univ, true_and, coord, slofiRoundCoord, hi,
      ↓reduceDIte, slofiCoordTime_apply]
    rw [WakeUpPattern.localRound_def, Nat.add_sub_cancel]
    have hdiv := Nat.div_add_mod (t - W.wakeTime u) T
    rw [Nat.mul_comm] at hdiv; omega
  · have hi := hwin_div u hu
    have hle := (Finset.mem_filter.mp hu).2
    simp [coord, slofiRoundCoord, hi,
      slofiLocalProb_of_mem hT (WakeUpPattern.localRound_pos W u t) hle]
  · have hact_eq : activeStationsAck (slofiSchedule σ) W t =
        activeStationsAck (slofiSchedule ω) W t :=
      (dependsBefore_iff _ _ _).mp (dependsBefore_activeStationsAck_slofiSchedule W t)
        fun c hc ↦ hσ c (by simp [C_t]; omega)
    refine ⟨fun u hu ↦ ?_, fun u hu htx ↦ ?_⟩
    · have huV : isActiveAck (slofiSchedule σ) W u t :=
        (mem_activeStationsAck_iff _ _ _ _).mp (hact_eq.symm ▸ (Finset.mem_filter.mp hu).1)
      have hi := hwin_div u hu
      have hr1 : 1 ≤ W.localRound u t := WakeUpPattern.localRound_pos W u t
      rw [transmitsAck_def, and_iff_right huV, slofiSchedule_def]
      simp [hT, hr1, hi, coord, slofiRoundCoord]
    · rcases (transmitsAck_def _ _ _ _ ▸ htx) with ⟨hu_act, hS⟩
      have huV : u ∈ activeStationsAck (slofiSchedule ω) W t :=
        hact_eq ▸ (mem_activeStationsAck_iff _ _ _ _).mpr hu_act
      have hnot_le : ¬ W.localRound u t ≤ slofiDuration k T := fun hle ↦
        hu (Finset.mem_filter.mpr ⟨huV, hle⟩)
      rw [((hasDuration_iff _ _).mp (hasDuration_slofiSchedule σ)) u _ (by omega)] at hS
      exact Bool.false_ne_true hS

/-- Exact conditional single-round station success identity for Protocol `SloFI` in the `ack`
setting: resampling the round-`t` coordinates `slofiCoordTime W c = t` yields
`stationRoundSuccessProb (activeStationsAck (slofiSchedule ω) W t) (...) v`. -/
theorem avgCoords_slofi_succeedsAtAck_eq {N k T : ℕ} (W : WakeUpPattern N) (v : Fin N) (t : ℕ)
    (ω : SlofiArray N k T) :
    avgCoords (slofiCoordProb N k T)
      (Finset.univ.filter fun c : SlofiCoord N k T ↦ slofiCoordTime W c = t)
      (fun σ ↦ if succeedsAtAck (slofiSchedule σ) W v t then 1 else 0) ω =
      stationRoundSuccessProb (activeStationsAck (slofiSchedule ω) W t)
        (fun u ↦ slofiLocalProb k T (W.localRound u t)) v := by
  let C_t := Finset.univ.filter fun c : SlofiCoord N k T ↦ slofiCoordTime W c = t
  let V := activeStationsAck (slofiSchedule ω) W t
  let p_loc : Fin N → ℝ := fun u ↦ slofiLocalProb k T (W.localRound u t)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hno : ∀ σ : SlofiArray N k 0, ¬ succeedsAtAck (slofiSchedule σ) W v t := fun σ hs ↦ by
      have htx := ((succeedsAtAck_iff (slofiSchedule σ) W v t).mp hs).1
      rw [transmitsAck_iff] at htx; simp at htx
    have h1 : avgCoords (slofiCoordProb N k 0) C_t
        (fun σ ↦ if succeedsAtAck (slofiSchedule σ) W v t then 1 else 0) ω = 0 :=
      (avgCoords_congr_fun (slofiCoordProb N k 0) C_t fun σ _ ↦ by simp [hno σ]).trans
        (avgCoords_const _ _ 0 ω)
    have h2 : stationRoundSuccessProb V p_loc v = 0 := by
      by_cases hv : v ∈ V
      · rw [stationRoundSuccessProb_of_mem _ hv]; simp [p_loc, slofiLocalProb_def]
      · exact stationRoundSuccessProb_of_notMem _ hv
    exact h1.trans h2.symm
  · let V_win := V.filter fun u ↦ W.localRound u t ≤ slofiDuration k T
    have hp_zero : ∀ u ∈ V, ¬ W.localRound u t ≤ slofiDuration k T → p_loc u = 0 :=
      fun u _ hnot ↦ slofiLocalProb_of_gt_duration (by omega)
    rw [← stationRoundSuccessProb_filter_zero_eq V _ p_loc hp_zero v]
    rcases slofi_slice_setup W t hT ω with ⟨hinj, hVC, hp_eq, htx_slice⟩
    by_cases hv_win : v ∈ V_win
    · have hev : ∀ σ, (∀ x, x ∉ C_t → σ x = ω x) →
          (succeedsAtAck (slofiSchedule σ) W v t ↔
            σ (slofiRoundCoord W t hT v) = true ∧
              ∀ w ∈ V_win.erase v, σ (slofiRoundCoord W t hT w) = false) := by
        intro σ hσ
        rcases htx_slice σ hσ with ⟨hin, hout⟩
        rw [succeedsAtAck_iff, hin v hv_win]
        refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h w hne ↦ ?_⟩
        · rcases Finset.mem_erase.mp hw with ⟨hne, hw_win⟩
          exact Bool.eq_false_iff.mpr ((hin w hw_win).not.mp (h w hne))
        · by_cases hw_win : w ∈ V_win
          · rw [hin w hw_win, h w (Finset.mem_erase.mpr ⟨hne, hw_win⟩)]; exact Bool.false_ne_true
          · exact hout w hw_win
      rw [avgCoords_ite_stationSuccess_eq (slofiCoordProb N k T) hinj hVC hv_win hev,
        stationRoundSuccessProb_of_mem _ hv_win, stationRoundSuccessProb_of_mem _ hv_win,
        hp_eq v hv_win]
      congr 1
      exact Finset.prod_congr rfl fun w hw ↦ by rw [hp_eq w (Finset.mem_of_mem_erase hw)]
    · rw [stationRoundSuccessProb_of_notMem _ hv_win]
      refine (avgCoords_congr_fun (slofiCoordProb N k T) C_t fun σ hσ ↦ ?_).trans
        (avgCoords_const _ _ 0 ω)
      have hnot : ¬ succeedsAtAck (slofiSchedule σ) W v t := fun hs ↦
        (htx_slice σ hσ).2 v hv_win ((succeedsAtAck_iff _ _ _ _).mp hs).1
      simp [hnot]

/-- Exact conditional single-round total success identity for Protocol `SloFI` in the `ack`
setting: resampling the round-`t` coordinates `slofiCoordTime W c = t` yields
`totalRoundSuccessProb (activeStationsAck (slofiSchedule ω) W t) (...)`. -/
theorem avgCoords_slofi_exists_succeedsAtAck_eq {N k T : ℕ} (W : WakeUpPattern N) (t : ℕ)
    (ω : SlofiArray N k T) :
    avgCoords (slofiCoordProb N k T)
      (Finset.univ.filter fun c : SlofiCoord N k T ↦ slofiCoordTime W c = t)
      (fun σ ↦ if ∃ v, succeedsAtAck (slofiSchedule σ) W v t then 1 else 0) ω =
      totalRoundSuccessProb (activeStationsAck (slofiSchedule ω) W t)
        (fun u ↦ slofiLocalProb k T (W.localRound u t)) := by
  let C_t := Finset.univ.filter fun c : SlofiCoord N k T ↦ slofiCoordTime W c = t
  let V := activeStationsAck (slofiSchedule ω) W t
  have hind : ∀ σ : SlofiArray N k T, (∀ x, x ∉ C_t → σ x = ω x) →
      (if ∃ v, succeedsAtAck (slofiSchedule σ) W v t then (1 : ℝ) else 0) =
        ∑ v ∈ V, if succeedsAtAck (slofiSchedule σ) W v t then 1 else 0 := by
    intro σ hσ
    have hact_eq : activeStationsAck (slofiSchedule σ) W t = V :=
      (dependsBefore_iff _ _ _).mp (dependsBefore_activeStationsAck_slofiSchedule W t)
        fun c hc ↦ hσ c (by simp [C_t]; omega)
    by_cases hex : ∃ v, succeedsAtAck (slofiSchedule σ) W v t
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨v₀, hv₀⟩
      have hv₀_act : isActiveAck (slofiSchedule σ) W v₀ t :=
        (transmitsAck_def _ _ _ _ ▸ ((succeedsAtAck_iff _ _ _ _).mp hv₀).1).1
      have hv₀V : v₀ ∈ V := hact_eq ▸ (mem_activeStationsAck_iff _ _ _ _).mpr hv₀_act
      rw [Finset.sum_eq_single v₀]
      · simp [hv₀]
      · intro v _ hne
        have hns : ¬ succeedsAtAck (slofiSchedule σ) W v t :=
          fun hs ↦ hne (succeedsAtAck_unique hs hv₀)
        simp [hns]
      · intro hnot; exact False.elim (hnot hv₀V)
    · simp only [hex, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hns : ¬ succeedsAtAck (slofiSchedule σ) W v t := fun hs ↦ hex ⟨v, hs⟩
      simp [hns]
  refine (avgCoords_congr_fun (slofiCoordProb N k T) C_t hind).trans ?_
  rw [avgCoords_def, totalRoundSuccessProb_def]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← avgCoords_def]
  exact avgCoords_slofi_succeedsAtAck_eq W v t ω

/-! ### Conditional single-round success lower bounds -/

/-- When `slofiSigma (slofiSchedule ω) W k T t ≤ 2`, any active station `v` with positive
transmission probability `p_v(t) > 0` succeeds at round `t` with conditional probability strictly
larger than `p_v(t) / 16`. -/
theorem slofi_station_round_success_prob_gt {N k T : ℕ} {W : WakeUpPattern N} {v : Fin N}
    {t : ℕ} {ω : SlofiArray N k T}
    (hv : v ∈ activeStationsAck (slofiSchedule ω) W t)
    (hpv : 0 < slofiLocalProb k T (W.localRound v t))
    (hσ : slofiSigma (slofiSchedule ω) W k T t ≤ 2) :
    slofiLocalProb k T (W.localRound v t) / 16 <
      avgCoords (slofiCoordProb N k T)
        (Finset.univ.filter fun c : SlofiCoord N k T ↦ slofiCoordTime W c = t)
        (fun σ ↦ if succeedsAtAck (slofiSchedule σ) W v t then 1 else 0) ω := by
  rw [avgCoords_slofi_succeedsAtAck_eq]
  exact stationRoundSuccessProb_gt_div_sixteen hv hpv
    (fun _ _ ↦ slofiLocalProb_nonneg _ _ _) (fun _ _ ↦ slofiLocalProb_le_half _ _ _) hσ

/-- During its final phase `(slofiMaxPhase k * T, slofiDuration k T]`, any still-active station `v`
at a round `t` with `slofiSigma (slofiSchedule ω) W k T t ≤ 2` (`1 ≤ k`, `1 ≤ T`) succeeds with
conditional probability strictly larger than `1 / 32`. -/
theorem slofi_last_phase_round_success_prob_gt_inv_32 {N k T : ℕ} {W : WakeUpPattern N}
    {v : Fin N} {t : ℕ} {ω : SlofiArray N k T}
    (hv : v ∈ activeStationsAck (slofiSchedule ω) W t)
    (hσ : slofiSigma (slofiSchedule ω) W k T t ≤ 2)
    (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hr1 : slofiMaxPhase k * T < W.localRound v t)
    (hr2 : W.localRound v t ≤ slofiDuration k T) :
    (1 / 32 : ℝ) <
      avgCoords (slofiCoordProb N k T)
        (Finset.univ.filter fun c : SlofiCoord N k T ↦ slofiCoordTime W c = t)
        (fun σ ↦ if succeedsAtAck (slofiSchedule σ) W v t then 1 else 0) ω := by
  have hp : slofiLocalProb k T (W.localRound v t) = 1 / 2 :=
    slofiLocalProb_last_phase hk hT hr1 hr2
  have hgt := slofi_station_round_success_prob_gt hv (by rw [hp]; norm_num) hσ
  rw [hp] at hgt; linarith

/-- Whenever `1 / 2 ≤ slofiSigma (slofiSchedule ω) W k T t ≤ 2`, the conditional probability that
some station transmits successfully at round `t` is at least `1 / 8`. -/
theorem slofi_total_round_success_prob_ge_one_eighth {N k T : ℕ} {W : WakeUpPattern N} {t : ℕ}
    {ω : SlofiArray N k T}
    (hσ1 : 1 / 2 ≤ slofiSigma (slofiSchedule ω) W k T t)
    (hσ2 : slofiSigma (slofiSchedule ω) W k T t ≤ 2) :
    (1 / 8 : ℝ) ≤
      avgCoords (slofiCoordProb N k T)
        (Finset.univ.filter fun c : SlofiCoord N k T ↦ slofiCoordTime W c = t)
        (fun σ ↦ if ∃ v, succeedsAtAck (slofiSchedule σ) W v t then 1 else 0) ω := by
  rw [avgCoords_slofi_exists_succeedsAtAck_eq]
  exact totalRoundSuccessProb_ge_one_eighth
    (fun _ _ ↦ slofiLocalProb_nonneg _ _ _) (fun _ _ ↦ slofiLocalProb_le_half _ _ _) hσ1 hσ2

/-! ### Block segments and cross-segment load bound -/

/-- The `ℓ`-th 1-indexed segment `[b₀ + (ℓ - 1) * T, b₀ + ℓ * T)` of length `T` starting from a
block origin `b₀`. -/
def blockSegment (b₀ T ℓ : ℕ) : Finset ℕ := Finset.Ico (b₀ + (ℓ - 1) * T) (b₀ + ℓ * T)
theorem blockSegment_def (b₀ T ℓ : ℕ) :
    blockSegment b₀ T ℓ = Finset.Ico (b₀ + (ℓ - 1) * T) (b₀ + ℓ * T) := by rfl
@[simp, grind =] theorem mem_blockSegment_iff (b₀ T ℓ t : ℕ) :
    t ∈ blockSegment b₀ T ℓ ↔ b₀ + (ℓ - 1) * T ≤ t ∧ t < b₀ + ℓ * T := by simp [blockSegment]

/-- Event `𝒜_ℓ` that at least one global round `t` in segment `ℓ` has active load sum
`slofiSigma (slofiSchedule ω) W k T t < 1 / 2`. -/
def slofiGoodSegment {N : ℕ} (W : WakeUpPattern N) (k T b₀ ℓ : ℕ) (ω : SlofiArray N k T) : Prop :=
  ∃ t ∈ blockSegment b₀ T ℓ, slofiSigma (slofiSchedule ω) W k T t < 1 / 2

/-- Classical decidability of `slofiGoodSegment`. -/
noncomputable instance instDecidableSlofiGoodSegment {N : ℕ} (W : WakeUpPattern N) (k T b₀ ℓ : ℕ)
    (ω : SlofiArray N k T) : Decidable (slofiGoodSegment W k T b₀ ℓ ω) :=
  inferInstanceAs
    (Decidable (∃ t ∈ blockSegment b₀ T ℓ, slofiSigma (slofiSchedule ω) W k T t < 1 / 2))

theorem slofiGoodSegment_def {N : ℕ} (W : WakeUpPattern N) (k T b₀ ℓ : ℕ)
    (ω : SlofiArray N k T) :
    slofiGoodSegment W k T b₀ ℓ ω =
      (∃ t ∈ blockSegment b₀ T ℓ, slofiSigma (slofiSchedule ω) W k T t < 1 / 2) := by rfl

@[simp, grind =] theorem slofiGoodSegment_iff {N : ℕ} (W : WakeUpPattern N) (k T b₀ ℓ : ℕ)
    (ω : SlofiArray N k T) :
    slofiGoodSegment W k T b₀ ℓ ω ↔
      ∃ t ∈ blockSegment b₀ T ℓ, slofiSigma (slofiSchedule ω) W k T t < 1 / 2 := by rfl

/-- Intersection `⋂_{1 ≤ i < ℓ} 𝒜_i` of the good-segment events across all segments strictly
preceding segment `ℓ`. -/
def slofiGoodPrefix {N : ℕ} (W : WakeUpPattern N) (k T b₀ ℓ : ℕ) (ω : SlofiArray N k T) : Prop :=
  ∀ i ∈ Finset.Ico 1 ℓ, slofiGoodSegment W k T b₀ i ω

/-- Classical decidability of `slofiGoodPrefix`. -/
noncomputable instance instDecidableSlofiGoodPrefix {N : ℕ} (W : WakeUpPattern N) (k T b₀ ℓ : ℕ)
    (ω : SlofiArray N k T) : Decidable (slofiGoodPrefix W k T b₀ ℓ ω) :=
  inferInstanceAs (Decidable (∀ i ∈ Finset.Ico 1 ℓ, slofiGoodSegment W k T b₀ i ω))

theorem slofiGoodPrefix_def {N : ℕ} (W : WakeUpPattern N) (k T b₀ ℓ : ℕ)
    (ω : SlofiArray N k T) :
    slofiGoodPrefix W k T b₀ ℓ ω =
      (∀ i ∈ Finset.Ico 1 ℓ, slofiGoodSegment W k T b₀ i ω) := by rfl

@[simp, grind =] theorem slofiGoodPrefix_iff {N : ℕ} (W : WakeUpPattern N) (k T b₀ ℓ : ℕ)
    (ω : SlofiArray N k T) :
    slofiGoodPrefix W k T b₀ ℓ ω ↔
      ∀ i ∈ Finset.Ico 1 ℓ, slofiGoodSegment W k T b₀ i ω := by rfl

/-- The prefix event `slofiGoodPrefix W k T b₀ ℓ` depends only on schedule coordinates consulted
strictly before the start `b₀ + (ℓ - 1) * T` of segment `ℓ`. -/
theorem dependsBefore_slofiGoodPrefix {N k T : ℕ} (W : WakeUpPattern N) (b₀ ℓ : ℕ) :
    DependsBefore (slofiCoordTime W) (b₀ + (ℓ - 1) * T)
      (fun ω : SlofiArray N k T ↦ decide (slofiGoodPrefix W k T b₀ ℓ ω)) := by
  rw [dependsBefore_iff]; intro ω₁ ω₂ hlt; refine decide_eq_decide.mpr ?_
  rw [slofiGoodPrefix_iff, slofiGoodPrefix_iff]
  refine forall_congr' fun i ↦ imp_congr_right fun hi ↦ ?_
  rw [Finset.mem_Ico] at hi; rw [slofiGoodSegment_iff, slofiGoodSegment_iff]
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  rw [mem_blockSegment_iff] at ht
  have htle : i * T ≤ (ℓ - 1) * T := Nat.mul_le_mul_right T (by omega)
  have hσ := (dependsBefore_iff _ _ _).mp
    ((dependsBefore_slofiSigma_slofiSchedule (k := k) (T := T) W t).mono (by omega)) hlt
  rw [hσ]

/-- In the first segment `blockSegment b₀ T 1` of any block starting at `b₀`
(`b₀ = 0 ∨ b₀ - 1 ∉ meaningfulRounds W (slofiDuration k T)`), every round `t` unconditionally
satisfies `slofiSigma (slofiSchedule ω) W k T t ≤ 1 / 2` when `W.active.card ≤ k` and `1 ≤ k`. -/
theorem slofiSigma_segment_one_le_half {N k T : ℕ} {W : WakeUpPattern N} {b₀ t : ℕ}
    (hb₀ : b₀ = 0 ∨ b₀ - 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hcard : W.active.card ≤ k) (hk : 1 ≤ k)
    (ht : t ∈ blockSegment b₀ T 1) (ω : SlofiArray N k T) :
    slofiSigma (slofiSchedule ω) W k T t ≤ 1 / 2 := by
  rw [mem_blockSegment_iff] at ht; simp only [Nat.sub_self, zero_mul, add_zero, one_mul] at ht
  have hterm : ∀ u ∈ activeStationsAck (slofiSchedule ω) W t,
      slofiLocalProb k T (W.localRound u t) ≤ 1 / (2 * (k : ℝ)) := by
    intro u hu
    rcases (isActiveAck_iff _ _ _ _).mp ((mem_activeStationsAck_iff _ _ _ _).mp hu) with
      ⟨huA, hwt, _⟩
    by_cases hbefore : W.wakeTime u < b₀
    · rcases hb₀ with rfl | hnot
      · omega
      · have hnot_u : b₀ - 1 ∉ stationMeaningfulRounds W (slofiDuration k T) u := fun hm ↦
          hnot (stationMeaningfulRounds_subset_meaningfulRounds W _ huA hm)
        rw [mem_stationMeaningfulRounds_iff] at hnot_u
        rw [slofiLocalProb_of_gt_duration (by rw [WakeUpPattern.localRound_def]; omega)]
        positivity
    · rw [slofiLocalProb_def]; split_ifs with hmem
      · have hdiv : (W.localRound u t - 1) / T = 0 := by
          rw [WakeUpPattern.localRound_def, Nat.add_sub_cancel]
          exact Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
        rw [hdiv, slofiPhaseProb_zero_right hk]
      · positivity
  rw [slofiSigma_def, roundSigma_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hcard_le : ((activeStationsAck (slofiSchedule ω) W t).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (card_activeStationsAck_le (slofiSchedule ω) W t).trans hcard
  calc (∑ u ∈ activeStationsAck (slofiSchedule ω) W t, slofiLocalProb k T (W.localRound u t))
      ≤ ∑ _u ∈ activeStationsAck (slofiSchedule ω) W t, (1 / (2 * (k : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((activeStationsAck (slofiSchedule ω) W t).card : ℝ) * (1 / (2 * (k : ℝ))) := by simp
    _ ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 1 / 2 := by field_simp [hk_pos.ne']

/-- If `slofiGoodSegment W k T b₀ ℓ ω` holds for segment `ℓ ≥ 1` (`W.active.card ≤ k`, `1 ≤ k`,
`1 ≤ T`), then `slofiSigma (slofiSchedule ω) W k T t ≤ 2` holds for all rounds `t` in the next
segment `blockSegment b₀ T (ℓ + 1)`. -/
theorem slofiSigma_le_two_of_slofiGoodSegment {N k T : ℕ} {W : WakeUpPattern N} {b₀ ℓ t : ℕ}
    {ω : SlofiArray N k T}
    (hcard : W.active.card ≤ k) (hk : 1 ≤ k) (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ)
    (hgood : slofiGoodSegment W k T b₀ ℓ ω)
    (ht : t ∈ blockSegment b₀ T (ℓ + 1)) :
    slofiSigma (slofiSchedule ω) W k T t ≤ 2 := by
  rcases hgood with ⟨t₀, ht₀_mem, hσ₀⟩
  rw [mem_blockSegment_iff] at ht₀_mem ht; simp only [Nat.add_sub_cancel] at ht
  have ht₀_le : t₀ ≤ t := by omega
  have ht_lt_2T : t < t₀ + 2 * T := by
    have h1 : (ℓ + 1) * T = (ℓ - 1) * T + 2 * T := by
      rw [show ℓ + 1 = (ℓ - 1) + 2 by omega, Nat.add_mul]
    omega
  let V := activeStationsAck (slofiSchedule ω) W t
  let p_t : Fin N → ℝ := fun u ↦ slofiLocalProb k T (W.localRound u t)
  let p_t₀ : Fin N → ℝ := fun u ↦ slofiLocalProb k T (W.localRound u t₀)
  rw [slofiSigma_def, roundSigma_def,
    ← Finset.sum_filter_add_sum_filter_not V (fun u ↦ W.wakeTime u ≤ t₀)]
  have hold_sub : V.filter (fun u ↦ W.wakeTime u ≤ t₀) ⊆
      activeStationsAck (slofiSchedule ω) W t₀ := fun u hu ↦
    mem_activeStationsAck_of_le ht₀_le (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
  have hold_prob : ∀ u ∈ V.filter (fun u ↦ W.wakeTime u ≤ t₀), p_t u ≤ 2 * p_t₀ u := by
    intro u hu
    have hwt : W.wakeTime u ≤ t₀ := (Finset.mem_filter.mp hu).2
    dsimp [p_t, p_t₀]
    by_cases hdur : W.localRound u t ≤ slofiDuration k T
    · have hdur₀ : W.localRound u t₀ ≤ slofiDuration k T := by
        refine le_trans ?_ hdur; rw [WakeUpPattern.localRound_def, WakeUpPattern.localRound_def]
        omega
      rw [slofiLocalProb_of_mem hT (WakeUpPattern.localRound_pos W u t) hdur,
        slofiLocalProb_of_mem hT (WakeUpPattern.localRound_pos W u t₀) hdur₀]
      have hdiv_le : (W.localRound u t - 1) / T ≤ (W.localRound u t₀ - 1) / T + 2 :=
        (Nat.div_le_div_right (by
          rw [WakeUpPattern.localRound_def, WakeUpPattern.localRound_def]; omega)).trans_eq
          (Nat.add_mul_div_right _ 2 hT)
      exact (slofiPhaseProb_mono k hdiv_le).trans (slofiPhaseProb_add_two_le k _)
    · rw [slofiLocalProb_of_gt_duration (by omega)]
      exact mul_nonneg (by norm_num) (slofiLocalProb_nonneg _ _ _)
  have hold_sum : (∑ u ∈ V.filter (fun u ↦ W.wakeTime u ≤ t₀), p_t u) < 1 := by
    calc (∑ u ∈ V.filter (fun u ↦ W.wakeTime u ≤ t₀), p_t u)
        ≤ ∑ u ∈ V.filter (fun u ↦ W.wakeTime u ≤ t₀), 2 * p_t₀ u := Finset.sum_le_sum hold_prob
      _ ≤ ∑ u ∈ activeStationsAck (slofiSchedule ω) W t₀, 2 * p_t₀ u :=
          Finset.sum_le_sum_of_subset_of_nonneg hold_sub fun _ _ _ ↦
            mul_nonneg (by norm_num) (slofiLocalProb_nonneg _ _ _)
      _ = 2 * slofiSigma (slofiSchedule ω) W k T t₀ := by
          rw [← Finset.mul_sum, slofiSigma_def, roundSigma_def]
      _ < 1 := by linarith
  have hnew_prob : ∀ u ∈ V.filter (fun u ↦ ¬ W.wakeTime u ≤ t₀),
      p_t u ≤ Real.sqrt 2 / (2 * (k : ℝ)) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huV, hnot⟩
    have hwt_t : W.wakeTime u ≤ t :=
      ((isActiveAck_iff _ _ _ _).mp ((mem_activeStationsAck_iff _ _ _ _).mp huV)).2.1
    dsimp [p_t]; rw [slofiLocalProb_def]
    split_ifs with hmem
    · have hlt2 : (W.localRound u t - 1) / T < 2 :=
        (Nat.div_lt_iff_lt_mul hT).mpr (by rw [WakeUpPattern.localRound_def]; omega)
      exact (slofiPhaseProb_mono k (by omega)).trans (slofiPhaseProb_one_le hk)
    · positivity
  have hnew_card : ((V.filter fun u ↦ ¬ W.wakeTime u ≤ t₀).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans
      ((card_activeStationsAck_le (slofiSchedule ω) W t).trans hcard)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnew_sum : (∑ u ∈ V.filter (fun u ↦ ¬ W.wakeTime u ≤ t₀), p_t u) < 1 := by
    calc (∑ u ∈ V.filter (fun u ↦ ¬ W.wakeTime u ≤ t₀), p_t u)
        ≤ ∑ _u ∈ V.filter (fun u ↦ ¬ W.wakeTime u ≤ t₀), (Real.sqrt 2 / (2 * (k : ℝ))) :=
          Finset.sum_le_sum hnew_prob
      _ = ((V.filter fun u ↦ ¬ W.wakeTime u ≤ t₀).card : ℝ) * (Real.sqrt 2 / (2 * (k : ℝ))) := by
          simp
      _ ≤ (k : ℝ) * (Real.sqrt 2 / (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right hnew_card (by positivity)
      _ = Real.sqrt 2 / 2 := by field_simp [hk_pos.ne']
      _ < 1 := by linarith
  linarith

/-- Whenever `slofiGoodPrefix W k T b₀ ℓ ω` holds for a block starting at `b₀` (`ℓ ≥ 1`), every
round `t ∈ blockSegment b₀ T ℓ` satisfies `slofiSigma (slofiSchedule ω) W k T t ≤ 2`. -/
theorem slofiSigma_le_two_of_slofiGoodPrefix {N k T : ℕ} {W : WakeUpPattern N} {b₀ ℓ t : ℕ}
    {ω : SlofiArray N k T}
    (hb₀ : b₀ = 0 ∨ b₀ - 1 ∉ meaningfulRounds W (slofiDuration k T))
    (hcard : W.active.card ≤ k) (hk : 1 ≤ k) (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ)
    (hpref : slofiGoodPrefix W k T b₀ ℓ ω)
    (ht : t ∈ blockSegment b₀ T ℓ) :
    slofiSigma (slofiSchedule ω) W k T t ≤ 2 := by
  rcases eq_or_lt_of_le hℓ with rfl | hlt
  · exact (slofiSigma_segment_one_le_half hb₀ hcard hk ht ω).trans (by norm_num)
  · have hmem : ℓ - 1 ∈ Finset.Ico 1 ℓ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hseg : t ∈ blockSegment b₀ T ((ℓ - 1) + 1) := by rwa [Nat.sub_add_cancel hℓ]
    exact slofiSigma_le_two_of_slofiGoodSegment hcard hk hT (by omega) (hpref (ℓ - 1) hmem) hseg

end Papers.arxiv_2209_13423
end
