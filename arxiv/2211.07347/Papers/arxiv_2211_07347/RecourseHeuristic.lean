module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Bongiovanni, Nikolas Geroliminis,
   Mor Kaspi, "A ride time-oriented scheduling algorithm for dial-a-ride problems",
   arXiv:2211.07347v2, https://arxiv.org/abs/2211.07347v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07347.SchedulingProcedure
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Recourse Heuristic and Full Scheduling Algorithm (Algorithm 2 / Section 3.2)

Formalization of the recourse heuristic (Algorithm `\ref{alg:algorithm_rec}`) and its integration
into the restart loop of Algorithm `\ref{alg:algorithm1}` (line 263) from Section 3.2
(`\label{recourse_heur}`) of Claudia Bongiovanni, Nikolas Geroliminis, and Mor Kaspi, *A ride
time-oriented scheduling algorithm for dial-a-ride problems* (arXiv:2211.07347).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2211.07347»`:

- **Tight ride-time detection & suffix zeroing**: `tightRidePickups`, `zeroAfter`,
  `cumWait_zeroAfter_of_le`, `cumWait_zeroAfter_of_gt`, `cumWait_sub_zeroAfter_le`.
- **Recourse candidate search (Algorithm `\ref{alg:algorithm_rec}`)**: `recourseTryCandidates`,
  `recourseStep`, `recourseStep_preserves_inv`.
- **Full scheduling algorithm with recourse restarts**: `darpScheduleLoop`,
  `darpScheduleWithRecourse`.
- **Complexity, soundness, and unconstrained optimality**:
  `darpScheduleWithRecourse_steps_le`, `darpScheduleWithRecourse_sound`,
  `darpScheduleWithRecourse_eq_alg1Schedule_of_none`,
  `darpScheduleWithRecourse_lp2_optimal_of_rideTime_unconstrained`,
  `darpScheduleWithRecourse_lp1_optimal_of_rideTime_unconstrained`.

## Source correspondence

Corresponds to Section 3 (`\label{route_eval}`, lines 242–243, `\label{alg:algorithm1}` line 263)
and Section 3.2 (`\label{recourse_heur}`, lines 299–325, `\label{alg:algorithm_rec}`) of
`template.tex` (arXiv:2211.07347):

- Algorithm `\ref{alg:algorithm_rec}` line 308: `tightRidePickups` collects pickup nodes
  `j_l < failIdx` of requests whose ride-time slack is nonpositive.
- Algorithm `\ref{alg:algorithm_rec}` lines 309–320: `zeroAfter`, `recourseTryCandidates`, and
  `recourseStep` iterate candidates in increasing index order, zero waiting times strictly after
  `j_l`, compute the step increment `δ` via `nodeStepCap`, and return `(j_l + 1, w̃')` at the
  first candidate with `δ > 0`.
- Algorithm `\ref{alg:algorithm1}` line 263 & line 242 (`O(n \bar{M}^2)`): `darpScheduleLoop`,
  `darpScheduleWithRecourse` (defaulting to `maxRestarts = n`), `darpScheduleWithRecourse_sound`,
  and `darpScheduleWithRecourse_steps_le`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07347

/-! ### Tight ride-time pickups and suffix zeroing -/

section SuffixZeroing

/-- Finset of pickup nodes `j < failIdx` belonging to requests that have reached (or exceeded)
their maximum ride-time waiting capacity under waiting vector `w`, restricted to `j < failIdx` so
that restarting at `j + 1` satisfies `j + 1 ≤ failIdx`. -/
noncomputable def tightRidePickups {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (cap : Fin n → ℝ) (w : Fin (m + 1) → ℝ) (failIdx : Fin (m + 1)) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun j ↦
    j < failIdx ∧ ∃ r : Fin n, pickup r = j ∧ rideTimeSlack pickup dropoff cap w r ≤ 0

lemma tightRidePickups_def {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (cap : Fin n → ℝ) (w : Fin (m + 1) → ℝ) (failIdx : Fin (m + 1)) :
    tightRidePickups pickup dropoff cap w failIdx =
      Finset.univ.filter fun j ↦
        j < failIdx ∧ ∃ r : Fin n, pickup r = j ∧ rideTimeSlack pickup dropoff cap w r ≤ 0 := rfl

@[simp]
lemma mem_tightRidePickups_iff {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (cap : Fin n → ℝ) (w : Fin (m + 1) → ℝ) (failIdx j : Fin (m + 1)) :
    j ∈ tightRidePickups pickup dropoff cap w failIdx ↔
      j < failIdx ∧ ∃ r : Fin n, pickup r = j ∧ rideTimeSlack pickup dropoff cap w r ≤ 0 := by
  simp [tightRidePickups]

/-- Waiting vector obtained by keeping waiting times at nodes `≤ j` and re-initializing waiting
times at all nodes strictly following `j` to `0`. -/
def zeroAfter {m : ℕ} (j : Fin (m + 1)) (w : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun k ↦ if k ≤ j then w k else 0

lemma zeroAfter_def {m : ℕ} (j : Fin (m + 1)) (w : Fin (m + 1) → ℝ) :
    zeroAfter j w = fun k ↦ if k ≤ j then w k else 0 := rfl

@[simp]
lemma zeroAfter_of_le {m : ℕ} (j : Fin (m + 1)) (w : Fin (m + 1) → ℝ) {k : Fin (m + 1)}
    (hk : k ≤ j) : zeroAfter j w k = w k := by
  simp [zeroAfter, hk]

@[simp]
lemma zeroAfter_of_gt {m : ℕ} (j : Fin (m + 1)) (w : Fin (m + 1) → ℝ) {k : Fin (m + 1)}
    (hk : j < k) : zeroAfter j w k = 0 := by
  simp [zeroAfter, not_le.mpr hk]

lemma zeroAfter_nonneg {m : ℕ} (j : Fin (m + 1)) {w : Fin (m + 1) → ℝ}
    (hnn : ∀ k, 0 ≤ w k) (k : Fin (m + 1)) : 0 ≤ zeroAfter j w k := by
  dsimp only [zeroAfter]; split_ifs
  · exact hnn k
  · exact le_rfl

lemma zeroAfter_le {m : ℕ} (j : Fin (m + 1)) {w : Fin (m + 1) → ℝ}
    (hnn : ∀ k, 0 ≤ w k) (k : Fin (m + 1)) : zeroAfter j w k ≤ w k := by
  dsimp only [zeroAfter]; split_ifs
  · exact le_rfl
  · exact hnn k

/-- Cumulative waiting time under `zeroAfter j w` agrees with `cumWait w` on all prefixes
`k ≤ j`. -/
theorem cumWait_zeroAfter_of_le {m : ℕ} (j : Fin (m + 1)) (w : Fin (m + 1) → ℝ)
    {k : Fin (m + 1)} (hk : k ≤ j) :
    Scheduling.cumWait (zeroAfter j w) k = Scheduling.cumWait w k := by
  simp only [Scheduling.cumWait_def]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  exact zeroAfter_of_le j w (le_trans (Finset.mem_filter.mp hr).2 hk)

/-- Cumulative waiting time under `zeroAfter j w` stays constant at `cumWait w j` for all
nodes `k ≥ j`. -/
theorem cumWait_zeroAfter_of_ge {m : ℕ} (j : Fin (m + 1)) (w : Fin (m + 1) → ℝ)
    {k : Fin (m + 1)} (hk : j ≤ k) :
    Scheduling.cumWait (zeroAfter j w) k = Scheduling.cumWait w j := by
  have hsub := Scheduling.cumWait_sub_eq_sum (zeroAfter j w) hk
  have hzero : (∑ r : Fin (m + 1) with j < r ∧ r ≤ k, zeroAfter j w r) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ zeroAfter_of_gt j w (Finset.mem_filter.mp hr).2.1
  rw [hzero] at hsub
  linarith [cumWait_zeroAfter_of_le j w (le_refl j)]

/-- Zeroing nonnegative waiting times strictly after `j` cannot increase any request's in-vehicle
waiting sum `cumWait w (dropoff r) - cumWait w (pickup r)`. -/
theorem cumWait_sub_zeroAfter_le {m n : ℕ} (j : Fin (m + 1))
    (pickup dropoff : Fin n → Fin (m + 1)) {w : Fin (m + 1) → ℝ}
    (hnn : ∀ k, 0 ≤ w k) {r : Fin n} (hprec : pickup r < dropoff r) :
    Scheduling.cumWait (zeroAfter j w) (dropoff r) -
        Scheduling.cumWait (zeroAfter j w) (pickup r) ≤
      Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r) := by
  rw [Scheduling.cumWait_sub_eq_sum (zeroAfter j w) (le_of_lt hprec),
    Scheduling.cumWait_sub_eq_sum w (le_of_lt hprec)]
  exact Finset.sum_le_sum fun k _ ↦ zeroAfter_le j hnn k

end SuffixZeroing

/-! ### Recourse candidate search (Algorithm `\ref{alg:algorithm_rec}`) -/

section RecourseSearch

/-- Sequentially tests candidate pickup nodes `j_l` in `cands`. At the first candidate
`j_l < failIdx` whose step capacity `δ = nodeStepCap Δ Θ pickup dropoff cap (zeroAfter j_l w)
failIdx j_l` is strictly positive, returns `some (j_l + 1, Function.update (zeroAfter j_l w) j_l
(w j_l + δ))`. -/
noncomputable def recourseTryCandidates {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (failIdx : Fin (m + 1)) :
    List (Fin (m + 1)) → Option (Fin (m + 1) × (Fin (m + 1) → ℝ))
  | [] => none
  | j :: rest =>
    if hlt : j < failIdx then
      let wTilde := zeroAfter j w
      let δ := nodeStepCap Δ Θ pickup dropoff cap wTilde failIdx j
      if 0 < δ then
        let nextStart : Fin (m + 1) := ⟨j.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ hlt) failIdx.2⟩
        some (nextStart, Function.update wTilde j (wTilde j + δ))
      else
        recourseTryCandidates Δ Θ pickup dropoff cap w failIdx rest
    else
      recourseTryCandidates Δ Θ pickup dropoff cap w failIdx rest

@[simp]
lemma recourseTryCandidates_nil {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (failIdx : Fin (m + 1)) :
    recourseTryCandidates Δ Θ pickup dropoff cap w failIdx [] = none := rfl

lemma recourseTryCandidates_cons {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (failIdx j : Fin (m + 1)) (rest : List (Fin (m + 1))) :
    recourseTryCandidates Δ Θ pickup dropoff cap w failIdx (j :: rest) =
      if hlt : j < failIdx then
        let wTilde := zeroAfter j w
        let δ := nodeStepCap Δ Θ pickup dropoff cap wTilde failIdx j
        if 0 < δ then
          let nextStart : Fin (m + 1) :=
            ⟨j.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ hlt) failIdx.2⟩
          some (nextStart, Function.update wTilde j (wTilde j + δ))
        else
          recourseTryCandidates Δ Θ pickup dropoff cap w failIdx rest
      else
        recourseTryCandidates Δ Θ pickup dropoff cap w failIdx rest := rfl

/-- Single recourse search step: sorts `tightRidePickups` in increasing node order and selects the
first candidate `j_l < failIdx` admitting a strictly positive increment `δ > 0`. Returns
`some (j_l + 1, w̃')` on recovery or `none` if every candidate yields `δ ≤ 0`. -/
noncomputable def recourseStep {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (failIdx : Fin (m + 1)) :
    Option (Fin (m + 1) × (Fin (m + 1) → ℝ)) :=
  recourseTryCandidates Δ Θ pickup dropoff cap w failIdx
    ((tightRidePickups pickup dropoff cap w failIdx).sort (· ≤ ·))

lemma recourseStep_def {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (failIdx : Fin (m + 1)) :
    recourseStep Δ Θ pickup dropoff cap w failIdx =
      recourseTryCandidates Δ Θ pickup dropoff cap w failIdx
        ((tightRidePickups pickup dropoff cap w failIdx).sort (· ≤ ·)) := rfl

private lemma recourseTryCandidates_preserves_inv {m n : ℕ} {Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ}
    (hΔ_mono : Monotone Δ) (hprec : ∀ r, pickup r < dropoff r)
    {w : Fin (m + 1) → ℝ} {failIdx : Fin (m + 1)}
    (hnn : ∀ r, 0 ≤ w r)
    (hlower : ∀ r < failIdx, Δ r ≤ Scheduling.cumWait w r)
    (hupper : ∀ r ≤ failIdx, Scheduling.cumWait w r ≤ Θ r)
    (hride : ∀ r : Fin n,
      Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r) ≤ cap r) :
    ∀ (cands : List (Fin (m + 1))) (nextStart : Fin (m + 1)) (w' : Fin (m + 1) → ℝ),
      recourseTryCandidates Δ Θ pickup dropoff cap w failIdx cands = some (nextStart, w') →
      ∃ k₀ : Fin m,
        nextStart = k₀.succ ∧ Alg1PrefixInv Δ Θ pickup dropoff cap k₀.castSucc w' ∅ := by
  intro cands
  induction cands with
  | nil => intro nextStart w' h; simp at h
  | cons j rest ih =>
    intro nextStart w' h
    rw [recourseTryCandidates_cons] at h
    by_cases hlt : j < failIdx
    · simp only [hlt, ↓reduceDIte] at h
      set wTilde := zeroAfter j w
      set δ := nodeStepCap Δ Θ pickup dropoff cap wTilde failIdx j
      by_cases hδ : 0 < δ
      · simp only [hδ, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hstart, hw'⟩ := h
        have hjm : j.1 < m := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ failIdx.2)
        let k₀ : Fin m := ⟨j.1, hjm⟩
        have hk₀_cast : k₀.castSucc = j := Fin.ext rfl
        have hk₀_succ : k₀.succ = nextStart := by
          rw [← hstart]; exact Fin.ext rfl
        refine ⟨k₀, hk₀_succ.symm, ?_⟩
        rw [hk₀_cast, ← hw', alg1PrefixInv_def]
        refine ⟨?_, ?_, ?_, ?_, ?_, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim⟩
        · intro r hr
          simp only [Function.update_of_ne (ne_of_gt hr)]
          exact zeroAfter_of_gt j w hr
        · intro r
          by_cases hrj : r = j
          · subst hrj; simp only [Function.update_self]; linarith [zeroAfter_nonneg r hnn r]
          · simp only [Function.update_of_ne hrj]; exact zeroAfter_nonneg j hnn r
        · intro r hrj
          rw [Scheduling.cumWait_update_add]
          dsimp only [wTilde]
          by_cases heq : r = j
          · rw [heq]
            simp only [le_refl, ↓reduceIte, cumWait_zeroAfter_of_le j w (le_refl j)]
            have htw := le_trans
              (nodeStepCap_le_tw Δ Θ pickup dropoff cap (zeroAfter j w) failIdx j)
              (nodeTimeWindowCap_le_of_mem Θ (zeroAfter j w) le_rfl (le_of_lt hlt))
            rw [cumWait_zeroAfter_of_le j w (le_refl j)] at htw
            exact ⟨by linarith [hlower j hlt], by linarith⟩
          · have hrlt : r < j := lt_of_le_of_ne hrj heq
            simp only [not_le.mpr hrlt, ↓reduceIte, add_zero, cumWait_zeroAfter_of_le j w hrj]
            exact ⟨hlower r (lt_trans hrlt hlt), hupper r (le_of_lt (lt_trans hrlt hlt))⟩
        · intro r
          rw [cumWait_sub_update_add pickup dropoff wTilde j δ (hprec r)]
          dsimp only [wTilde]
          split_ifs with hact
          · have hrc := nodeStepCap_le_ride Δ Θ pickup dropoff cap (zeroAfter j w) failIdx j hact
            rw [rideTimeSlack_apply] at hrc
            linarith
          · rw [add_zero]
            exact le_trans (cumWait_sub_zeroAfter_le j pickup dropoff hnn (hprec r)) (hride r)
        · rw [Scheduling.cumWait_update_add]
          dsimp only [wTilde]
          simp only [le_refl, ↓reduceIte, cumWait_zeroAfter_of_le j w (le_refl j)]
          have hsh := nodeStepCap_le_shortage Δ Θ pickup dropoff cap (zeroAfter j w) failIdx j
          rw [cumWait_zeroAfter_of_ge j w (le_of_lt hlt)] at hsh
          have hmono := hΔ_mono (Fin.le_last failIdx)
          linarith
      · simp only [hδ, ↓reduceIte] at h
        exact ih nextStart w' h
    · simp only [hlt, ↓reduceDIte] at h
      exact ih nextStart w' h

/-- Whenever `w` satisfies the failure-stage invariant at `failIdx` and `recourseStep` succeeds
with `some (nextStart, w')`, the restart point `nextStart` is `k₀.succ` for some `k₀ : Fin m`
and `(w', ∅)` satisfies `Alg1PrefixInv` through `k₀.castSucc`. -/
theorem recourseStep_preserves_inv {m n : ℕ} {Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ}
    (hΔ_mono : Monotone Δ) (hprec : ∀ r, pickup r < dropoff r)
    {w : Fin (m + 1) → ℝ} {failIdx nextStart : Fin (m + 1)} {w' : Fin (m + 1) → ℝ}
    (hnn : ∀ r, 0 ≤ w r)
    (hlower : ∀ r < failIdx, Δ r ≤ Scheduling.cumWait w r)
    (hupper : ∀ r ≤ failIdx, Scheduling.cumWait w r ≤ Θ r)
    (hride : ∀ r : Fin n,
      Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r) ≤ cap r)
    (hrec : recourseStep Δ Θ pickup dropoff cap w failIdx = some (nextStart, w')) :
    ∃ k₀ : Fin m, nextStart = k₀.succ ∧ Alg1PrefixInv Δ Θ pickup dropoff cap k₀.castSucc w' ∅ :=
  recourseTryCandidates_preserves_inv hΔ_mono hprec hnn hlower hupper hride
    ((tightRidePickups pickup dropoff cap w failIdx).sort (· ≤ ·)) nextStart w' hrec

end RecourseSearch

/-! ### Integrated Algorithm 1 + Recourse restart loop -/

section FullProcedure

/-- Bounded-restart driver coupling `alg1RunFrom` with `recourseStep`, executing at most `fuel`
recourse restarts starting from `(startNode, w₀, ∅, steps₀)`. Returns `(w, fail?, totalSteps)`. -/
noncomputable def darpScheduleLoop {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) :
    ℕ → Fin (m + 1) → (Fin (m + 1) → ℝ) → ℕ →
      (Fin (m + 1) → ℝ) × Option (Fin (m + 1)) × ℕ
  | 0, startNode, w₀, steps₀ =>
    let res := alg1RunFrom L Δ Θ pickup dropoff cap startNode (w₀, ∅, none, steps₀)
    (res.1, res.2.2.1, res.2.2.2)
  | fuel + 1, startNode, w₀, steps₀ =>
    let res := alg1RunFrom L Δ Θ pickup dropoff cap startNode (w₀, ∅, none, steps₀)
    match res.2.2.1 with
    | none => (res.1, none, res.2.2.2)
    | some failIdx =>
      match recourseStep Δ Θ pickup dropoff cap res.1 failIdx with
      | none => (res.1, some failIdx, res.2.2.2)
      | some (nextStart, w') =>
        darpScheduleLoop L Δ Θ pickup dropoff cap fuel nextStart w' res.2.2.2

lemma darpScheduleLoop_zero {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (startNode : Fin (m + 1)) (w₀ : Fin (m + 1) → ℝ) (steps₀ : ℕ) :
    darpScheduleLoop L Δ Θ pickup dropoff cap 0 startNode w₀ steps₀ =
      let res := alg1RunFrom L Δ Θ pickup dropoff cap startNode (w₀, ∅, none, steps₀)
      (res.1, res.2.2.1, res.2.2.2) := rfl

lemma darpScheduleLoop_succ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (fuel : ℕ) (startNode : Fin (m + 1)) (w₀ : Fin (m + 1) → ℝ) (steps₀ : ℕ) :
    darpScheduleLoop L Δ Θ pickup dropoff cap (fuel + 1) startNode w₀ steps₀ =
      let res := alg1RunFrom L Δ Θ pickup dropoff cap startNode (w₀, ∅, none, steps₀)
      match res.2.2.1 with
      | none => (res.1, none, res.2.2.2)
      | some failIdx =>
        match recourseStep Δ Θ pickup dropoff cap res.1 failIdx with
        | none => (res.1, some failIdx, res.2.2.2)
        | some (nextStart, w') =>
          darpScheduleLoop L Δ Θ pickup dropoff cap fuel nextStart w' res.2.2.2 := rfl

/-- Complete ride time-oriented scheduling procedure with recourse restarts, permitting at most
`maxRestarts` recourse restarts (defaulting to the number of requests `n`). Returns
`(w, fail?, totalSteps)`. -/
noncomputable def darpScheduleWithRecourse {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (maxRestarts : ℕ := n) :
    (Fin (m + 1) → ℝ) × Option (Fin (m + 1)) × ℕ :=
  darpScheduleLoop L Δ Θ pickup dropoff cap maxRestarts 0 0 0

lemma darpScheduleWithRecourse_def {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (maxRestarts : ℕ) :
    darpScheduleWithRecourse L Δ Θ pickup dropoff cap maxRestarts =
      darpScheduleLoop L Δ Θ pickup dropoff cap maxRestarts 0 0 0 := rfl

/-! ### Step-count complexity (`O(n \bar{M}^2)`) and soundness -/

private lemma darpScheduleLoop_steps_le {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) :
    ∀ (fuel : ℕ) (startNode : Fin (m + 1)) (w₀ : Fin (m + 1) → ℝ) (steps₀ : ℕ),
      (darpScheduleLoop L Δ Θ pickup dropoff cap fuel startNode w₀ steps₀).2.2 ≤
        steps₀ + (fuel + 1) * (2 * (m + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro startNode w₀ steps₀
    rw [darpScheduleLoop_zero]
    have hstep := alg1RunFrom_steps_le L Δ Θ pickup dropoff cap startNode (w₀, ∅, none, steps₀)
    dsimp only at hstep ⊢
    simp only [Finset.card_empty, add_zero] at hstep
    omega
  | succ fuel ih =>
    intro startNode w₀ steps₀
    rw [darpScheduleLoop_succ]
    have hstep := alg1RunFrom_steps_le L Δ Θ pickup dropoff cap startNode (w₀, ∅, none, steps₀)
    have hmul : (fuel + 1 + 1) * (2 * (m + 1)) =
        2 * (m + 1) + (fuel + 1) * (2 * (m + 1)) := by ring
    rcases hres : alg1RunFrom L Δ Θ pickup dropoff cap startNode (w₀, ∅, none, steps₀) with
      ⟨w, Ω, fail?, steps⟩
    rw [hres] at hstep
    dsimp only at hstep ⊢
    simp only [Finset.card_empty, add_zero] at hstep
    cases fail? with
    | none => dsimp only; omega
    | some failIdx =>
      dsimp only
      cases hrec : recourseStep Δ Θ pickup dropoff cap w failIdx with
      | none => dsimp only; omega
      | some p =>
        dsimp only
        have hrec_steps := ih p.1 p.2 steps
        omega

/-- Worst-case inner-step bound for `darpScheduleWithRecourse`: with at most `maxRestarts`
recourse restarts, the total number of inner wait-augmentation steps is at most
`(maxRestarts + 1) * (2 * (m + 1))` (at `maxRestarts = n`, `(n + 1) * (2 * (m + 1))`, with each
augmentation evaluating `O(m + 1)` candidate terms). -/
theorem darpScheduleWithRecourse_steps_le {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (maxRestarts : ℕ := n) :
    (darpScheduleWithRecourse L Δ Θ pickup dropoff cap maxRestarts).2.2 ≤
      (maxRestarts + 1) * (2 * (m + 1)) := by
  rw [darpScheduleWithRecourse_def]
  have h := darpScheduleLoop_steps_le L Δ Θ pickup dropoff cap maxRestarts 0 0 0
  omega

private lemma darpScheduleLoop_sound {m n : ℕ} {arr dep service : Fin (m + 1) → ℝ}
    {travel : Fin m → ℝ} {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ}
    {L : Fin (m + 1) → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    ∀ (fuel : ℕ) (startNode : Fin (m + 1)) (w₀ : Fin (m + 1) → ℝ) (steps₀ : ℕ),
      ((startNode = 0 ∧ w₀ = 0 ∧ ∀ r : Fin n, 0 ≤ cap r) ∨
        ∃ k₀ : Fin m, startNode = k₀.succ ∧
          Alg1PrefixInv Δ Θ pickup dropoff cap k₀.castSucc w₀ ∅) →
      let out := darpScheduleLoop L Δ Θ pickup dropoff cap fuel startNode w₀ steps₀
      out.2.1 = none →
        IsLP2Feasible arr dep service travel pickup dropoff maxRide out.1 ∧
        IsLP1Feasible arr dep service travel pickup dropoff maxRide
          (Scheduling.scheduleOfWait (arr 0) step out.1) ∧
        ∑ j : Fin (m + 1), out.1 j = Δ (Fin.last m) := by
  intro step Δ Θ cap fuel
  induction fuel with
  | zero =>
    intro startNode w₀ steps₀ hinit
    rw [darpScheduleLoop_zero]
    have hinit' : (startNode = 0 ∧ w₀ = 0 ∧ (∅ : Finset (Fin (m + 1))) = ∅ ∧
          ∀ r : Fin n, 0 ≤ cap r) ∨
        ∃ k₀ : Fin m, startNode = k₀.succ ∧
          Alg1PrefixInv Δ Θ pickup dropoff cap k₀.castSucc w₀ ∅ :=
      hinit.elim (fun h ↦ Or.inl ⟨h.1, h.2.1, rfl, h.2.2⟩) Or.inr
    exact (alg1RunFrom_sound (L := L) (steps₀ := steps₀) hprec hwin hinit').1
  | succ fuel ih =>
    intro startNode w₀ steps₀ hinit
    rw [darpScheduleLoop_succ]
    have hinit' : (startNode = 0 ∧ w₀ = 0 ∧ (∅ : Finset (Fin (m + 1))) = ∅ ∧
          ∀ r : Fin n, 0 ≤ cap r) ∨
        ∃ k₀ : Fin m, startNode = k₀.succ ∧
          Alg1PrefixInv Δ Θ pickup dropoff cap k₀.castSucc w₀ ∅ :=
      hinit.elim (fun h ↦ Or.inl ⟨h.1, h.2.1, rfl, h.2.2⟩) Or.inr
    have hrun := alg1RunFrom_sound (L := L) (steps₀ := steps₀) hprec hwin hinit'
    set res := alg1RunFrom L Δ Θ pickup dropoff cap startNode (w₀, ∅, none, steps₀)
    dsimp only [res] at hrun ⊢
    cases hfail : res.2.2.1 with
    | none =>
      intro _
      exact hrun.1 hfail
    | some failIdx =>
      dsimp only
      cases hrec : recourseStep Δ Θ pickup dropoff cap res.1 failIdx with
      | none =>
        intro hcontra; simp at hcontra
      | some p =>
        dsimp only
        obtain ⟨_, hnn, hlower, hupper, hride, _⟩ := hrun.2 failIdx hfail
        have hnext := recourseStep_preserves_inv (Scheduling.minCumWait_mono arr step) hprec
          hnn hlower hupper hride hrec
        exact ih p.1 p.2 res.2.2.2 (Or.inr hnext)

/-- Soundness of the full scheduling algorithm with recourse (`darpScheduleWithRecourse`):
whenever `pickup r < dropoff r`, tightened windows are nonempty (`minCumWait ≤ maxCumWait`),
every request has nonnegative ride-time waiting capacity, and `darpScheduleWithRecourse` returns
`fail? = none` (`check = true`), the output waiting vector solves `(LP2)` feasibly, its
reconstructed schedule solves `(LP1)` feasibly, and total waiting time equals `Δ (Fin.last m)`. -/
theorem darpScheduleWithRecourse_sound {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ} {L : Fin (m + 1) → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hcap : ∀ r : Fin n, 0 ≤ rideTimeWaitCap travel service pickup dropoff maxRide r)
    (maxRestarts : ℕ := n) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let out := darpScheduleWithRecourse L Δ Θ pickup dropoff cap maxRestarts
    out.2.1 = none →
      IsLP2Feasible arr dep service travel pickup dropoff maxRide out.1 ∧
      IsLP1Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.scheduleOfWait (arr 0) step out.1) ∧
      ∑ j : Fin (m + 1), out.1 j = Δ (Fin.last m) :=
  darpScheduleLoop_sound hprec hwin maxRestarts 0 0 0 (Or.inl ⟨rfl, rfl, hcap⟩)

/-- Whenever base Algorithm 1 (`alg1Schedule`) already succeeds (`fail? = none`),
`darpScheduleWithRecourse` returns the exact same waiting vector, feasibility flag, and step count
without triggering any recourse restart. -/
theorem darpScheduleWithRecourse_eq_alg1Schedule_of_none {m n : ℕ}
    (L Δ Θ : Fin (m + 1) → ℝ) (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (maxRestarts : ℕ := n)
    (hnone : (alg1Schedule L Δ Θ pickup dropoff cap).2.2.1 = none) :
    let base := alg1Schedule L Δ Θ pickup dropoff cap
    darpScheduleWithRecourse L Δ Θ pickup dropoff cap maxRestarts =
      (base.1, none, base.2.2.2) := by
  rw [darpScheduleWithRecourse_def]
  cases maxRestarts with
  | zero =>
    rw [darpScheduleLoop_zero]
    rw [alg1Schedule_def] at hnone ⊢
    dsimp only
    rw [hnone]
  | succ fuel =>
    rw [darpScheduleLoop_succ]
    rw [alg1Schedule_def] at hnone ⊢
    dsimp only
    rw [hnone]

/-- When tightened time windows are nonempty, request loads are nonnegative, and ride-time waiting
capacities never bind, `darpScheduleWithRecourse` succeeds without restarts and solves `(LP2)`
globally in at most `2 * (m + 1)` inner augmentations. -/
theorem darpScheduleWithRecourse_lp2_optimal_of_rideTime_unconstrained {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {reqLoad maxRide : Fin n → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hload : ∀ r, 0 ≤ reqLoad r)
    (huncon : ∀ r : Fin n,
      Scheduling.maxCumWait arr dep (routeStep travel service) (dropoff r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r)
    (maxRestarts : ℕ := n) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let c := onboardLoad pickup dropoff reqLoad
    let out := darpScheduleWithRecourse c Δ Θ pickup dropoff cap maxRestarts
    out.2.1 = none ∧
      IsLP2Feasible arr dep service travel pickup dropoff maxRide out.1 ∧
      (∀ w, IsLP2Feasible arr dep service travel pickup dropoff maxRide w →
        ∑ j : Fin (m + 1), c j * out.1 j ≤ ∑ j : Fin (m + 1), c j * w j) ∧
      out.2.2 ≤ 2 * (m + 1) := by
  intro step Δ Θ cap c out
  obtain ⟨hnone, hlp2, hopt, hsteps⟩ :=
    alg1Schedule_lp2_optimal_of_rideTime_unconstrained hprec hwin hload huncon
  have heq := darpScheduleWithRecourse_eq_alg1Schedule_of_none c Δ Θ pickup dropoff cap
    maxRestarts hnone
  dsimp only [out]
  rw [heq]
  exact ⟨rfl, hlp2, hopt, hsteps⟩

/-- When tightened time windows are nonempty, request loads are nonnegative, and ride-time waiting
capacities never bind, the schedule reconstructed from `darpScheduleWithRecourse` solves `(LP1)`
globally in at most `2 * (m + 1)` inner augmentations. -/
theorem darpScheduleWithRecourse_lp1_optimal_of_rideTime_unconstrained {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {directTravel reqLoad maxRide : Fin n → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hload : ∀ r, 0 ≤ reqLoad r)
    (huncon : ∀ r : Fin n,
      Scheduling.maxCumWait arr dep (routeStep travel service) (dropoff r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r)
    (maxRestarts : ℕ := n) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let c := onboardLoad pickup dropoff reqLoad
    let out := darpScheduleWithRecourse c Δ Θ pickup dropoff cap maxRestarts
    let TOpt := Scheduling.scheduleOfWait (arr 0) step out.1
    out.2.1 = none ∧
      IsLP1Feasible arr dep service travel pickup dropoff maxRide TOpt ∧
      (∀ T, IsLP1Feasible arr dep service travel pickup dropoff maxRide T →
        weightedExcessRideTime service pickup dropoff directTravel reqLoad TOpt ≤
          weightedExcessRideTime service pickup dropoff directTravel reqLoad T) ∧
      out.2.2 ≤ 2 * (m + 1) := by
  intro step Δ Θ cap c out TOpt
  obtain ⟨hnone, hlp2, hopt2, hsteps⟩ :=
    darpScheduleWithRecourse_lp2_optimal_of_rideTime_unconstrained hprec hwin hload huncon
      maxRestarts
  obtain ⟨hlp1, hopt1⟩ :=
    (lp1_optimal_iff_lp2_optimal arr dep service travel pickup dropoff directTravel reqLoad
      maxRide out.1 hprec).mpr ⟨hlp2, hopt2⟩
  exact ⟨hnone, hlp1, hopt1, hsteps⟩

end FullProcedure

end Papers.arxiv_2211_07347
