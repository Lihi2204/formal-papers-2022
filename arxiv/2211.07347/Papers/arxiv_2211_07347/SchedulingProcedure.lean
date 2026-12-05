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

public import Papers.arxiv_2211_07347.SchedulingLP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ride Time-Oriented Scheduling Procedure (Algorithm 1)

Formalization of the base ride time-oriented scheduling procedure (Algorithm `\ref{alg:algorithm1}`,
lines 1–15) from Section 3 (`\label{route_eval}`) of Claudia Bongiovanni, Nikolas Geroliminis, and
Mor Kaspi, *A ride time-oriented scheduling algorithm for dial-a-ride problems* (arXiv:2211.07347).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2211.07347»`:

- **Slacks & repaired step capacity**: `rideTimeSlack`, `nodeTimeWindowCap`, `nodeStepCap`,
  `cumWait_sub_update_add`.
- **Algorithm 1 core**: `alg1PickNode`, `alg1InnerLoop`, `alg1StageStep`, `alg1RunFromState`,
  `alg1RunFrom`, `alg1Schedule`.
- **Step-count complexity**: `alg1RunFrom_steps_le`, `alg1Schedule_steps_le`.
- **Feasibility invariants & soundness**: `Alg1PrefixInv`, `alg1RunFrom_sound`,
  `alg1Schedule_sound`.
- **Unconstrained ride-time completeness & optimality**:
  `alg1Schedule_check_true_of_rideTime_unconstrained`,
  `alg1Schedule_lp2_optimal_of_rideTime_unconstrained`,
  `alg1Schedule_lp1_optimal_of_rideTime_unconstrained`.

## Source correspondence

Corresponds to Section 3 (`\label{route_eval}`, lines 239–266, `\label{alg:algorithm1}`) of
`template.tex` (arXiv:2211.07347):

- Line 241 & `\label{alg:algorithm1}` lines 250–262: `alg1PickNode` (least-index argmin over
  `\Omega`), `nodeStepCap`, `alg1InnerLoop`, `alg1StageStep`, `alg1RunFrom`, `alg1Schedule`.
- Line 242 worst-case complexity bound (`O(\bar{M}^2)`): `alg1RunFrom_steps_le`,
  `alg1Schedule_steps_le` (at most `2 * (m + 1)` inner augmentations across all `m + 1` stages).
- Section 3 soundness and unconstrained optimality: `alg1Schedule_sound`,
  `alg1Schedule_check_true_of_rideTime_unconstrained`,
  `alg1Schedule_lp2_optimal_of_rideTime_unconstrained`,
  `alg1Schedule_lp1_optimal_of_rideTime_unconstrained`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07347

/-! ### Ride-time slack, time-window capacity, and waiting-update identity -/

section StepCapacities

/-- Remaining waiting-time slack of request `r` relative to ride-time waiting capacity `cap r`
under waiting-time vector `w`. -/
def rideTimeSlack {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (r : Fin n) : ℝ :=
  cap r - (Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r))

lemma rideTimeSlack_def {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (r : Fin n) :
    rideTimeSlack pickup dropoff cap w r =
      cap r - (Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r)) := rfl

@[simp, grind =]
lemma rideTimeSlack_apply {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (r : Fin n) :
    rideTimeSlack pickup dropoff cap w r =
      cap r - (Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r)) := rfl

/-- Incrementing `w j` by `δ` shifts a request's in-vehicle waiting time
`cumWait w (dropoff r) - cumWait w (pickup r)` by `δ` if `r ∈ activeRequestsAt pickup dropoff j`
and leaves it unchanged otherwise (assuming `pickup r < dropoff r`). -/
theorem cumWait_sub_update_add {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (w : Fin (m + 1) → ℝ) (j : Fin (m + 1)) (δ : ℝ) {r : Fin n}
    (hprec : pickup r < dropoff r) :
    Scheduling.cumWait (Function.update w j (w j + δ)) (dropoff r) -
        Scheduling.cumWait (Function.update w j (w j + δ)) (pickup r) =
      (Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r)) +
        if r ∈ activeRequestsAt pickup dropoff j then δ else 0 := by
  rw [Scheduling.cumWait_update_add, Scheduling.cumWait_update_add]
  by_cases h1 : j ≤ pickup r
  · have h2 : j ≤ dropoff r := le_trans h1 (le_of_lt hprec)
    have hnot : r ∉ activeRequestsAt pickup dropoff j := by
      rw [mem_activeRequestsAt_iff]; exact fun h ↦ not_lt_of_ge h1 h.1
    simp [h1, h2, hnot]
  · have hp : pickup r < j := lt_of_not_ge h1
    by_cases h2 : j ≤ dropoff r
    · have hmem : r ∈ activeRequestsAt pickup dropoff j :=
        (mem_activeRequestsAt_iff ..).mpr ⟨hp, h2⟩
      simp only [h1, h2, hmem, ↓reduceIte, add_zero]
      ring
    · have hnot : r ∉ activeRequestsAt pickup dropoff j := by
        rw [mem_activeRequestsAt_iff]; exact fun h ↦ h2 h.2
      simp [h1, h2, hnot]

/-- Suffix-minimum time-window waiting capacity at node `j` across all prefixes `r ∈ [j, i]`:
equals `min_{j ≤ r ≤ i} (Θ r - cumWait w r)` when `j ≤ i`, and `0` otherwise. -/
noncomputable def nodeTimeWindowCap {m : ℕ} (Θ w : Fin (m + 1) → ℝ)
    (i j : Fin (m + 1)) : ℝ :=
  if h : j ≤ i then
    (Finset.Icc j i).inf' (⟨j, Finset.left_mem_Icc.mpr h⟩ : (Finset.Icc j i).Nonempty)
      (fun r ↦ Θ r - Scheduling.cumWait w r)
  else
    0

lemma nodeTimeWindowCap_def {m : ℕ} (Θ w : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    nodeTimeWindowCap Θ w i j =
      if h : j ≤ i then
        (Finset.Icc j i).inf' (⟨j, Finset.left_mem_Icc.mpr h⟩ : (Finset.Icc j i).Nonempty)
          (fun r ↦ Θ r - Scheduling.cumWait w r)
      else 0 := rfl

lemma nodeTimeWindowCap_of_le {m : ℕ} (Θ w : Fin (m + 1) → ℝ) {i j : Fin (m + 1)} (hji : j ≤ i) :
    nodeTimeWindowCap Θ w i j =
      (Finset.Icc j i).inf' (⟨j, Finset.left_mem_Icc.mpr hji⟩ : (Finset.Icc j i).Nonempty)
        (fun r ↦ Θ r - Scheduling.cumWait w r) := by
  simp [nodeTimeWindowCap_def, hji]

lemma nodeTimeWindowCap_le_of_mem {m : ℕ} (Θ w : Fin (m + 1) → ℝ) {i j r : Fin (m + 1)}
    (hjr : j ≤ r) (hri : r ≤ i) :
    nodeTimeWindowCap Θ w i j ≤ Θ r - Scheduling.cumWait w r := by
  rw [nodeTimeWindowCap_of_le Θ w (le_trans hjr hri)]
  exact Finset.inf'_le (fun k ↦ Θ k - Scheduling.cumWait w k) (Finset.mem_Icc.mpr ⟨hjr, hri⟩)

lemma le_nodeTimeWindowCap_iff {m : ℕ} (Θ w : Fin (m + 1) → ℝ) {i j : Fin (m + 1)}
    (hji : j ≤ i) (x : ℝ) :
    x ≤ nodeTimeWindowCap Θ w i j ↔ ∀ r, j ≤ r → r ≤ i → x ≤ Θ r - Scheduling.cumWait w r := by
  rw [nodeTimeWindowCap_of_le Θ w hji]
  have hne : (Finset.Icc j i).Nonempty := ⟨j, Finset.left_mem_Icc.mpr hji⟩
  rw [Finset.le_inf'_iff hne]
  constructor
  · intro h r hjr hri; exact h r (Finset.mem_Icc.mpr ⟨hjr, hri⟩)
  · intro h r hr; rw [Finset.mem_Icc] at hr; exact h r hr.1 hr.2

/-- Maximum feasible waiting-time increment at node `j` during outer stage `i`, combining the
remaining shortage `Δ i - cumWait w i`, the suffix-minimum time-window cap `nodeTimeWindowCap`,
and the minimum ride-time slack over all requests active at `j`. -/
noncomputable def nodeStepCap {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) : ℝ :=
  let base := min (Δ i - Scheduling.cumWait w i) (nodeTimeWindowCap Θ w i j)
  let A := activeRequestsAt pickup dropoff j
  if hA : A.Nonempty then
    min base (A.inf' hA (fun r ↦ rideTimeSlack pickup dropoff cap w r))
  else
    base

lemma nodeStepCap_def {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    nodeStepCap Δ Θ pickup dropoff cap w i j =
      (let base := min (Δ i - Scheduling.cumWait w i) (nodeTimeWindowCap Θ w i j)
      let A := activeRequestsAt pickup dropoff j
      if hA : A.Nonempty then
        min base (A.inf' hA (fun r ↦ rideTimeSlack pickup dropoff cap w r))
      else base) := rfl

lemma nodeStepCap_le_shortage {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    nodeStepCap Δ Θ pickup dropoff cap w i j ≤ Δ i - Scheduling.cumWait w i := by
  rw [nodeStepCap_def]; dsimp only
  split_ifs
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact min_le_left _ _

lemma nodeStepCap_le_tw {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    nodeStepCap Δ Θ pickup dropoff cap w i j ≤ nodeTimeWindowCap Θ w i j := by
  rw [nodeStepCap_def]; dsimp only
  split_ifs
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact min_le_right _ _

lemma nodeStepCap_le_ride {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (w : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) {r : Fin n}
    (hr : r ∈ activeRequestsAt pickup dropoff j) :
    nodeStepCap Δ Θ pickup dropoff cap w i j ≤ rideTimeSlack pickup dropoff cap w r := by
  rw [nodeStepCap_def]; dsimp only
  have hA : (activeRequestsAt pickup dropoff j).Nonempty := ⟨r, hr⟩
  simp only [hA, ↓reduceDIte]
  exact le_trans (min_le_right _ _)
    (Finset.inf'_le (fun k ↦ rideTimeSlack pickup dropoff cap w k) hr)

lemma nodeStepCap_nonneg {m n : ℕ} {Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ}
    {w : Fin (m + 1) → ℝ} {i j : Fin (m + 1)} (hji : j ≤ i)
    (hshort : Scheduling.cumWait w i ≤ Δ i)
    (htw : ∀ r, j ≤ r → r ≤ i → Scheduling.cumWait w r ≤ Θ r)
    (hride : ∀ r ∈ activeRequestsAt pickup dropoff j,
      0 ≤ rideTimeSlack pickup dropoff cap w r) :
    0 ≤ nodeStepCap Δ Θ pickup dropoff cap w i j := by
  rw [nodeStepCap_def]; dsimp only
  have hbase : 0 ≤ min (Δ i - Scheduling.cumWait w i) (nodeTimeWindowCap Θ w i j) := by
    refine le_min (sub_nonneg.mpr hshort) ?_
    exact (le_nodeTimeWindowCap_iff Θ w hji 0).mpr fun r hjr hri ↦ sub_nonneg.mpr (htw r hjr hri)
  split_ifs with hA
  · exact le_min hbase ((Finset.le_inf'_iff hA _).mpr hride)
  · exact hbase

end StepCapacities

/-! ### Base Algorithm 1 (without recourse) -/

section BaseAlgorithm1

/-- Selects the first (least-index) candidate node `j ∈ Ω` minimizing the node load `L`. -/
noncomputable def alg1PickNode {m : ℕ} (L : Fin (m + 1) → ℝ) {Ω : Finset (Fin (m + 1))}
    (hΩ : Ω.Nonempty) : Fin (m + 1) :=
  (Ω.filter fun k ↦ ∀ x ∈ Ω, L k ≤ L x).min' (Scheduling.greedyBestIndex_exists hΩ)

lemma alg1PickNode_def {m : ℕ} (L : Fin (m + 1) → ℝ) {Ω : Finset (Fin (m + 1))}
    (hΩ : Ω.Nonempty) :
    alg1PickNode L hΩ =
      (Ω.filter fun k ↦ ∀ x ∈ Ω, L k ≤ L x).min' (Scheduling.greedyBestIndex_exists hΩ) := rfl

lemma alg1PickNode_mem {m : ℕ} (L : Fin (m + 1) → ℝ) {Ω : Finset (Fin (m + 1))}
    (hΩ : Ω.Nonempty) : alg1PickNode L hΩ ∈ Ω :=
  Finset.mem_of_mem_filter _ (Finset.min'_mem _ _)

lemma alg1PickNode_min {m : ℕ} (L : Fin (m + 1) → ℝ) {Ω : Finset (Fin (m + 1))}
    (hΩ : Ω.Nonempty) {k : Fin (m + 1)} (hk : k ∈ Ω) :
    L (alg1PickNode L hΩ) ≤ L k :=
  (Finset.mem_filter.mp (Finset.min'_mem (Ω.filter fun x ↦ ∀ y ∈ Ω, L x ≤ L y)
    (Scheduling.greedyBestIndex_exists hΩ))).2 k hk

lemma alg1PickNode_le_of_min {m : ℕ} (L : Fin (m + 1) → ℝ) {Ω : Finset (Fin (m + 1))}
    (hΩ : Ω.Nonempty) {k : Fin (m + 1)} (hk : k ∈ Ω) (hmin : ∀ x ∈ Ω, L k ≤ L x) :
    alg1PickNode L hΩ ≤ k :=
  Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hk, hmin⟩)

/-- Inner augmentation loop of Algorithm 1 at outer stage `i`, executing up to `fuel` steps while
`cumWait w i < Δ i` and `Ω.Nonempty`. -/
noncomputable def alg1InnerLoop {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1)) :
    ℕ → (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × ℕ →
      (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × ℕ
  | 0, state => state
  | fuel + 1, (w, Ω, steps) =>
      if h : Scheduling.cumWait w i < Δ i ∧ Ω.Nonempty then
        let j := alg1PickNode L h.2
        let δ := max 0 (nodeStepCap Δ Θ pickup dropoff cap w i j)
        let w' := Function.update w j (w j + δ)
        if Scheduling.cumWait w' i < Δ i then
          alg1InnerLoop L Δ Θ pickup dropoff cap i fuel (w', Ω.erase j, steps + 1)
        else
          (w', Ω, steps + 1)
      else
        (w, Ω, steps)

lemma alg1InnerLoop_zero {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (state : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × ℕ) :
    alg1InnerLoop L Δ Θ pickup dropoff cap i 0 state = state := rfl

lemma alg1InnerLoop_succ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (fuel : ℕ) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ) :
    alg1InnerLoop L Δ Θ pickup dropoff cap i (fuel + 1) (w, Ω, steps) =
      if h : Scheduling.cumWait w i < Δ i ∧ Ω.Nonempty then
        let j := alg1PickNode L h.2
        let δ := max 0 (nodeStepCap Δ Θ pickup dropoff cap w i j)
        let w' := Function.update w j (w j + δ)
        if Scheduling.cumWait w' i < Δ i then
          alg1InnerLoop L Δ Θ pickup dropoff cap i fuel (w', Ω.erase j, steps + 1)
        else
          (w', Ω, steps + 1)
      else
        (w, Ω, steps) := rfl

/-- Single outer stage `i` of Algorithm 1: if no earlier failure occurred, inserts `i` into `Ω`,
runs `alg1InnerLoop` with fuel `m + 1`, and records `some i` if a waiting shortage remains. -/
noncomputable def alg1StageStep {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (state : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) :
    (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ :=
  let w := state.1
  let Ω := state.2.1
  let fail? := state.2.2.1
  let steps := state.2.2.2
  if fail?.isSome then
    (w, Ω, fail?, steps)
  else
    let res := alg1InnerLoop L Δ Θ pickup dropoff cap i (m + 1) (w, insert i Ω, steps)
    if Scheduling.cumWait res.1 i < Δ i then
      (res.1, res.2.1, some i, res.2.2)
    else
      (res.1, res.2.1, none, res.2.2)

lemma alg1StageStep_def {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (state : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) :
    alg1StageStep L Δ Θ pickup dropoff cap i state =
      (if state.2.2.1.isSome then state
      else
        let res := alg1InnerLoop L Δ Θ pickup dropoff cap i (m + 1)
          (state.1, insert i state.2.1, state.2.2.2)
        if Scheduling.cumWait res.1 i < Δ i then (res.1, res.2.1, some i, res.2.2)
        else (res.1, res.2.1, none, res.2.2)) := rfl

lemma alg1StageStep_of_some {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i idx : Fin (m + 1))
    (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ) :
    alg1StageStep L Δ Θ pickup dropoff cap i (w, Ω, some idx, steps) =
      (w, Ω, some idx, steps) := rfl

lemma alg1StageStep_of_none {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ) :
    alg1StageStep L Δ Θ pickup dropoff cap i (w, Ω, none, steps) =
      (let res := alg1InnerLoop L Δ Θ pickup dropoff cap i (m + 1) (w, insert i Ω, steps)
      if Scheduling.cumWait res.1 i < Δ i then (res.1, res.2.1, some i, res.2.2)
      else (res.1, res.2.1, none, res.2.2)) := rfl

/-- Prefix state of Algorithm 1 scanning nodes `0, ..., k` while skipping stages strictly before
`startNode` (supporting restarts from any `startNode`). -/
noncomputable def alg1RunFromState {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) :
    Fin (m + 1) → (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ :=
  Fin.induction
    (if startNode ≤ 0 then alg1StageStep L Δ Θ pickup dropoff cap 0 init else init)
    (fun k prev ↦
      if startNode ≤ k.succ then alg1StageStep L Δ Θ pickup dropoff cap k.succ prev else prev)

lemma alg1RunFromState_zero {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) :
    alg1RunFromState L Δ Θ pickup dropoff cap startNode init 0 =
      if startNode ≤ 0 then alg1StageStep L Δ Θ pickup dropoff cap 0 init else init :=
  Fin.induction_zero _ _

lemma alg1RunFromState_succ {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) (k : Fin m) :
    alg1RunFromState L Δ Θ pickup dropoff cap startNode init k.succ =
      if startNode ≤ k.succ then
        alg1StageStep L Δ Θ pickup dropoff cap k.succ
          (alg1RunFromState L Δ Θ pickup dropoff cap startNode init k.castSucc)
      else
        alg1RunFromState L Δ Θ pickup dropoff cap startNode init k.castSucc :=
  Fin.induction_succ _ _ k

/-- Final state of Algorithm 1 run from `startNode` through `Fin.last m`. -/
noncomputable def alg1RunFrom {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) :
    (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ :=
  alg1RunFromState L Δ Θ pickup dropoff cap startNode init (Fin.last m)

lemma alg1RunFrom_def {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) :
    alg1RunFrom L Δ Θ pickup dropoff cap startNode init =
      alg1RunFromState L Δ Θ pickup dropoff cap startNode init (Fin.last m) := rfl

/-- Base Algorithm 1 (without recourse) initialized with `w = 0`, `Ω = ∅`, `fail? = none`,
`steps = 0`, scanning all nodes `0, ..., m`. Returns `(w, Ω, fail?, steps)` where
`fail?.isNone` is the feasibility flag `check`. -/
noncomputable def alg1Schedule {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) :
    (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ :=
  alg1RunFrom L Δ Θ pickup dropoff cap 0 (0, ∅, none, 0)

lemma alg1Schedule_def {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) :
    alg1Schedule L Δ Θ pickup dropoff cap =
      alg1RunFrom L Δ Θ pickup dropoff cap 0 (0, ∅, none, 0) := rfl

end BaseAlgorithm1

/-! ### Unconditional step-count bound (`O(\bar{M}^2)`) -/

section StepBound

private lemma alg1InnerLoop_steps_card {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1)) :
    ∀ (fuel : ℕ) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ),
      let res := alg1InnerLoop L Δ Θ pickup dropoff cap i fuel (w, Ω, steps)
      res.2.2 + res.2.1.card ≤ steps + Ω.card + 1 := by
  intro fuel
  induction fuel with
  | zero => intro w Ω steps; simp [alg1InnerLoop_zero]
  | succ fuel ih =>
    intro w Ω steps
    dsimp only
    rw [alg1InnerLoop_succ]
    by_cases h : Scheduling.cumWait w i < Δ i ∧ Ω.Nonempty
    · simp only [h, and_self, ↓reduceDIte]
      by_cases hshort : Scheduling.cumWait
          (Function.update w (alg1PickNode L h.2)
            (w (alg1PickNode L h.2) +
              max 0 (nodeStepCap Δ Θ pickup dropoff cap w i (alg1PickNode L h.2)))) i < Δ i
      · simp only [hshort, ↓reduceIte]
        have hj : alg1PickNode L h.2 ∈ Ω := alg1PickNode_mem L h.2
        have hcard : (Ω.erase (alg1PickNode L h.2)).card + 1 = Ω.card :=
          Finset.card_erase_add_one hj
        have hrec := ih
          (Function.update w (alg1PickNode L h.2)
            (w (alg1PickNode L h.2) +
              max 0 (nodeStepCap Δ Θ pickup dropoff cap w i (alg1PickNode L h.2))))
          (Ω.erase (alg1PickNode L h.2)) (steps + 1)
        dsimp only at hrec ⊢; omega
      · simp only [hshort, ↓reduceIte]; omega
    · simp only [h, ↓reduceDIte]; omega

private lemma alg1StageStep_steps_card {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (state : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) :
    let out := alg1StageStep L Δ Θ pickup dropoff cap i state
    out.2.2.2 + out.2.1.card ≤ state.2.2.2 + state.2.1.card + 2 := by
  rcases state with ⟨w, Ω, fail?, steps⟩
  cases fail? with
  | some idx => rw [alg1StageStep_of_some]; dsimp only; omega
  | none =>
    rw [alg1StageStep_of_none]
    have h1 := alg1InnerLoop_steps_card L Δ Θ pickup dropoff cap i (m + 1) w (insert i Ω) steps
    have h2 : (insert i Ω).card ≤ Ω.card + 1 := Finset.card_insert_le i Ω
    dsimp only at h1 ⊢
    split_ifs <;> dsimp only <;> omega

/-- Unconditional inner-step bound for `alg1RunFrom`: running from any `startNode` adds at most
`init.2.1.card + 2 * (m + 1)` inner augmentations. -/
theorem alg1RunFrom_steps_le {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) :
    (alg1RunFrom L Δ Θ pickup dropoff cap startNode init).2.2.2 ≤
      init.2.2.2 + init.2.1.card + 2 * (m + 1) := by
  have hmain : ∀ k : Fin (m + 1),
      let st := alg1RunFromState L Δ Θ pickup dropoff cap startNode init k
      st.2.2.2 + st.2.1.card ≤ init.2.2.2 + init.2.1.card + 2 * (k.1 + 1) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [alg1RunFromState_zero]
      split_ifs
      · have h := alg1StageStep_steps_card L Δ Θ pickup dropoff cap 0 init
        dsimp only at h ⊢; omega
      · dsimp only; omega
    | succ j ih =>
      rw [alg1RunFromState_succ]
      split_ifs
      · have h := alg1StageStep_steps_card L Δ Θ pickup dropoff cap j.succ
          (alg1RunFromState L Δ Θ pickup dropoff cap startNode init j.castSucc)
        dsimp only at h ih ⊢; simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega
      · dsimp only at ih ⊢; simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢; omega
  have hlast := hmain (Fin.last m)
  rw [alg1RunFrom_def]; dsimp only at hlast; simp only [Fin.val_last] at hlast; omega

/-- Unconditional step bound for base Algorithm 1: across all `m + 1` stages, `alg1Schedule`
performs at most `2 * (m + 1)` inner augmentations (yielding `O((m + 1)^2)` worst-case runtime
with at most `m + 1` candidates scanned per augmentation). -/
theorem alg1Schedule_steps_le {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) :
    (alg1Schedule L Δ Θ pickup dropoff cap).2.2.2 ≤ 2 * (m + 1) := by
  rw [alg1Schedule_def]
  simpa using alg1RunFrom_steps_le L Δ Θ pickup dropoff cap 0 (0, ∅, none, 0)

end StepBound

/-! ### Prefix invariants and LP2 / LP1 soundness -/

section Soundness

/-- Prefix feasibility invariant maintained at outer stage `k` by `alg1RunFrom` (and preserved
across recourse restarts): `w` is supported on `≤ k`, nonnegative, lies within `[Δ r, Θ r]` for
every `r ≤ k`, satisfies every request's ride-time capacity `cap`, has terminal prefix
`cumWait w k ≤ Δ (Fin.last m)`, and keeps `Ω ⊆ {0, ..., k}`. -/
def Alg1PrefixInv {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (k : Fin (m + 1)) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) : Prop :=
  (∀ r, k < r → w r = 0) ∧
    (∀ r, 0 ≤ w r) ∧
    (∀ r ≤ k, Δ r ≤ Scheduling.cumWait w r ∧ Scheduling.cumWait w r ≤ Θ r) ∧
    (∀ r : Fin n, Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r) ≤ cap r) ∧
    Scheduling.cumWait w k ≤ Δ (Fin.last m) ∧
    (∀ j ∈ Ω, j ≤ k)

lemma alg1PrefixInv_def {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (k : Fin (m + 1)) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) :
    Alg1PrefixInv Δ Θ pickup dropoff cap k w Ω =
      ((∀ r, k < r → w r = 0) ∧
        (∀ r, 0 ≤ w r) ∧
        (∀ r ≤ k, Δ r ≤ Scheduling.cumWait w r ∧ Scheduling.cumWait w r ≤ Θ r) ∧
        (∀ r : Fin n,
          Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r) ≤ cap r) ∧
        Scheduling.cumWait w k ≤ Δ (Fin.last m) ∧
        (∀ j ∈ Ω, j ≤ k)) := rfl

private structure StageLoopInv {m n : ℕ} (Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (i : Fin (m + 1)) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) : Prop where
  supp : ∀ r, i < r → w r = 0
  nonneg : ∀ r, 0 ≤ w r
  lower_lt : ∀ r < i, Δ r ≤ Scheduling.cumWait w r
  upper : ∀ r ≤ i, Scheduling.cumWait w r ≤ Θ r
  ride : ∀ r : Fin n,
    Scheduling.cumWait w (dropoff r) - Scheduling.cumWait w (pickup r) ≤ cap r
  total_le : Scheduling.cumWait w i ≤ Δ (Fin.last m)
  omega_le : ∀ j ∈ Ω, j ≤ i

private lemma stageLoopInv_update {m n : ℕ} {Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ}
    (hΔ_mono : Monotone Δ) (hprec : ∀ r, pickup r < dropoff r)
    {i j : Fin (m + 1)} {w : Fin (m + 1) → ℝ} {Ω Ω' : Finset (Fin (m + 1))}
    (hinv : StageLoopInv Δ Θ pickup dropoff cap i w Ω)
    (hshort : Scheduling.cumWait w i < Δ i) (hji : j ≤ i) (hΩ' : ∀ k ∈ Ω', k ≤ i) :
    let δ := max 0 (nodeStepCap Δ Θ pickup dropoff cap w i j)
    StageLoopInv Δ Θ pickup dropoff cap i (Function.update w j (w j + δ)) Ω' := by
  intro δ
  have hcap_nn : 0 ≤ nodeStepCap Δ Θ pickup dropoff cap w i j :=
    nodeStepCap_nonneg hji (le_of_lt hshort) (fun r _ hri ↦ hinv.upper r hri)
      (fun r _ ↦ sub_nonneg.mpr (hinv.ride r))
  have hδ_eq : δ = nodeStepCap Δ Θ pickup dropoff cap w i j := max_eq_right hcap_nn
  have hδ_nn : 0 ≤ δ := le_max_left 0 _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hΩ'⟩
  · intro r hr
    simp only [Function.update_of_ne (ne_of_gt (lt_of_le_of_lt hji hr))]
    exact hinv.supp r hr
  · intro r
    by_cases hrj : r = j
    · subst hrj; simp only [Function.update_self]; linarith [hinv.nonneg r]
    · simp only [Function.update_of_ne hrj]; exact hinv.nonneg r
  · intro r hr
    rw [Scheduling.cumWait_update_add]
    have hadd : 0 ≤ if j ≤ r then δ else 0 := by split_ifs <;> linarith
    linarith [hinv.lower_lt r hr]
  · intro r hri
    rw [Scheduling.cumWait_update_add]
    split_ifs with hjr
    · have htw := le_trans (hδ_eq ▸ nodeStepCap_le_tw Δ Θ pickup dropoff cap w i j)
        (nodeTimeWindowCap_le_of_mem Θ w hjr hri)
      linarith
    · rw [add_zero]; exact hinv.upper r hri
  · intro r
    rw [cumWait_sub_update_add pickup dropoff w j δ (hprec r)]
    split_ifs with hr
    · have hrc := hδ_eq ▸ nodeStepCap_le_ride Δ Θ pickup dropoff cap w i j hr
      rw [rideTimeSlack_apply] at hrc; linarith
    · rw [add_zero]; exact hinv.ride r
  · rw [Scheduling.cumWait_update_add]
    simp only [hji, ↓reduceIte]
    have hsh := hδ_eq ▸ nodeStepCap_le_shortage Δ Θ pickup dropoff cap w i j
    have hmono := hΔ_mono (Fin.le_last i)
    linarith

private lemma alg1InnerLoop_preserves_stageInv {m n : ℕ} {L Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ}
    (hΔ_mono : Monotone Δ) (hprec : ∀ r, pickup r < dropoff r) (i : Fin (m + 1)) :
    ∀ (fuel : ℕ) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ),
      StageLoopInv Δ Θ pickup dropoff cap i w Ω →
      let res := alg1InnerLoop L Δ Θ pickup dropoff cap i fuel (w, Ω, steps)
      StageLoopInv Δ Θ pickup dropoff cap i res.1 res.2.1 := by
  intro fuel
  induction fuel with
  | zero => intro w Ω steps hinv; exact hinv
  | succ fuel ih =>
    intro w Ω steps hinv
    dsimp only
    rw [alg1InnerLoop_succ]
    by_cases h : Scheduling.cumWait w i < Δ i ∧ Ω.Nonempty
    · simp only [h, and_self, ↓reduceDIte]
      have hji : alg1PickNode L h.2 ≤ i := hinv.omega_le _ (alg1PickNode_mem L h.2)
      by_cases hshort : Scheduling.cumWait
          (Function.update w (alg1PickNode L h.2)
            (w (alg1PickNode L h.2) +
              max 0 (nodeStepCap Δ Θ pickup dropoff cap w i (alg1PickNode L h.2)))) i < Δ i
      · simp only [hshort, ↓reduceIte]
        exact ih _ (Ω.erase (alg1PickNode L h.2)) (steps + 1)
          (stageLoopInv_update hΔ_mono hprec hinv h.1 hji
            (fun k hk ↦ hinv.omega_le k (Finset.mem_of_mem_erase hk)))
      · simp only [hshort, ↓reduceIte]
        exact stageLoopInv_update hΔ_mono hprec hinv h.1 hji hinv.omega_le
    · simp only [h, ↓reduceDIte]; exact hinv

private lemma alg1StageStep_preserves_inv {m n : ℕ} {L Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ}
    (hΔ_mono : Monotone Δ) (hprec : ∀ r, pickup r < dropoff r) (i : Fin (m + 1))
    {w : Fin (m + 1) → ℝ} {Ω : Finset (Fin (m + 1))} {steps : ℕ}
    (hinv : StageLoopInv Δ Θ pickup dropoff cap i w (insert i Ω)) :
    let out := alg1StageStep L Δ Θ pickup dropoff cap i (w, Ω, none, steps)
    (out.2.2.1 = none → Alg1PrefixInv Δ Θ pickup dropoff cap i out.1 out.2.1) ∧
      (∀ idx, out.2.2.1 = some idx → idx = i ∧ StageLoopInv Δ Θ pickup dropoff cap i out.1 out.2.1)
    := by
  rw [alg1StageStep_of_none]
  set res := alg1InnerLoop L Δ Θ pickup dropoff cap i (m + 1) (w, insert i Ω, steps)
  have hres : StageLoopInv Δ Θ pickup dropoff cap i res.1 res.2.1 :=
    alg1InnerLoop_preserves_stageInv hΔ_mono hprec i (m + 1) w (insert i Ω) steps hinv
  dsimp only
  split_ifs with hlt
  · refine ⟨fun h ↦ absurd h (by simp), fun idx hidx ↦ ?_⟩
    cases hidx; exact ⟨rfl, hres⟩
  · refine ⟨fun _ ↦ ?_, fun idx hidx ↦ absurd hidx (by simp)⟩
    have hge : Δ i ≤ Scheduling.cumWait res.1 i := not_lt.mp hlt
    refine ⟨hres.supp, hres.nonneg, fun r hri ↦ ⟨?_, hres.upper r hri⟩, hres.ride,
      hres.total_le, hres.omega_le⟩
    by_cases heq : r = i
    · subst heq; exact hge
    · exact hres.lower_lt r (lt_of_le_of_ne hri heq)

private lemma stageLoopInv_lift {m n : ℕ} {Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ}
    (hΘ_mono : Monotone Θ) {k : Fin m} {w : Fin (m + 1) → ℝ} {Ω : Finset (Fin (m + 1))}
    (hinv : Alg1PrefixInv Δ Θ pickup dropoff cap k.castSucc w Ω) :
    StageLoopInv Δ Θ pickup dropoff cap k.succ w (insert k.succ Ω) := by
  obtain ⟨hsupp, hnn, hwin, hride, htot, hΩ⟩ := hinv
  have hlt : k.castSucc < k.succ := Fin.castSucc_lt_succ
  have hcw_succ : Scheduling.cumWait w k.succ = Scheduling.cumWait w k.castSucc := by
    rw [Scheduling.cumWait_succ, hsupp k.succ hlt, add_zero]
  refine ⟨fun r hr ↦ hsupp r (lt_trans hlt hr), hnn, ?_, ?_, hride, ?_, ?_⟩
  · intro r hr
    have hle : r ≤ k.castSucc := by change r.1 ≤ k.1; have h1 : r.1 < k.1 + 1 := hr; omega
    exact (hwin r hle).1
  · intro r hr
    by_cases heq : r = k.succ
    · subst heq; rw [hcw_succ]
      exact le_trans (hwin k.castSucc le_rfl).2 (hΘ_mono (Fin.castSucc_le_succ k))
    · have hle : r ≤ k.castSucc := by
        change r.1 ≤ k.1; have h1 : r.1 ≤ k.1 + 1 := hr
        have h2 : r.1 ≠ k.1 + 1 := fun h ↦ heq (Fin.ext h); omega
      exact (hwin r hle).2
  · rw [hcw_succ]; exact htot
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjΩ
    · exact le_rfl
    · exact le_trans (hΩ j hjΩ) (Fin.castSucc_le_succ k)

/-- General soundness of `alg1RunFrom`: starting from any `startNode` whose preceding prefix
satisfies `Alg1PrefixInv` (or from `startNode = 0` with `w = 0`, `Ω = ∅`), whenever `alg1RunFrom`
exits with `fail? = none`, its output waiting vector satisfies `IsLP2Feasible`, its reconstructed
schedule satisfies `IsLP1Feasible`, and total waiting time equals `Δ (Fin.last m)`. -/
theorem alg1RunFrom_sound {m n : ℕ} {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ} {L : Fin (m + 1) → ℝ}
    {startNode : Fin (m + 1)} {w₀ : Fin (m + 1) → ℝ} {Ω₀ : Finset (Fin (m + 1))} {steps₀ : ℕ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hinit :
      (startNode = 0 ∧ w₀ = 0 ∧ Ω₀ = ∅ ∧
        ∀ r : Fin n, 0 ≤ rideTimeWaitCap travel service pickup dropoff maxRide r) ∨
      ∃ k₀ : Fin m, startNode = k₀.succ ∧
        Alg1PrefixInv (Scheduling.minCumWait arr (routeStep travel service))
          (Scheduling.maxCumWait arr dep (routeStep travel service))
          pickup dropoff (rideTimeWaitCap travel service pickup dropoff maxRide)
          k₀.castSucc w₀ Ω₀) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let out := alg1RunFrom L Δ Θ pickup dropoff cap startNode (w₀, Ω₀, none, steps₀)
    (out.2.2.1 = none →
      IsLP2Feasible arr dep service travel pickup dropoff maxRide out.1 ∧
      IsLP1Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.scheduleOfWait (arr 0) step out.1) ∧
      ∑ j : Fin (m + 1), out.1 j = Δ (Fin.last m)) ∧
    (∀ idx, out.2.2.1 = some idx →
      (∀ r, idx < r → out.1 r = 0) ∧
      (∀ r, 0 ≤ out.1 r) ∧
      (∀ r < idx, Δ r ≤ Scheduling.cumWait out.1 r) ∧
      (∀ r ≤ idx, Scheduling.cumWait out.1 r ≤ Θ r) ∧
      (∀ r : Fin n,
        Scheduling.cumWait out.1 (dropoff r) - Scheduling.cumWait out.1 (pickup r) ≤ cap r) ∧
      Scheduling.cumWait out.1 idx ≤ Δ (Fin.last m)) := by
  intro step Δ Θ cap out
  have hΔ_mono : Monotone Δ := Scheduling.minCumWait_mono arr step
  have hΘ_mono : Monotone Θ := Scheduling.maxCumWait_mono arr dep step
  have hΔ0 : 0 ≤ Δ 0 := Scheduling.minCumWait_nonneg arr step 0
  have hstate : ∀ k : Fin (m + 1),
      let st := alg1RunFromState L Δ Θ pickup dropoff cap startNode (w₀, Ω₀, none, steps₀) k
      (k < startNode → st = (w₀, Ω₀, none, steps₀)) ∧
      (startNode ≤ k →
        (st.2.2.1 = none → Alg1PrefixInv Δ Θ pickup dropoff cap k st.1 st.2.1) ∧
        (∀ idx, st.2.2.1 = some idx → idx ≤ k ∧
          StageLoopInv Δ Θ pickup dropoff cap idx st.1 st.2.1)) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      rw [alg1RunFromState_zero]
      constructor
      · intro hlt; simp [not_le.mpr hlt]
      · intro hle
        simp only [hle, ↓reduceIte]
        have hstart0 : startNode = 0 := le_antisymm hle (Fin.zero_le startNode)
        rcases hinit with ⟨_, hw0, hΩ0, hcap0⟩ | ⟨k₀, hk0, _⟩
        · subst hw0; subst hΩ0
          have hstage0 : StageLoopInv Δ Θ pickup dropoff cap 0 (0 : Fin (m + 1) → ℝ) (insert 0 ∅) :=
            ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl,
              fun r hr ↦ absurd hr (not_lt_of_ge (Fin.zero_le r)),
              fun r hr ↦ by
                rw [le_antisymm hr (Fin.zero_le r), Scheduling.cumWait_zero]
                change (0 : ℝ) ≤ Θ 0; exact le_trans hΔ0 (hwin 0),
              fun r ↦ by
                have hzero : Scheduling.cumWait (0 : Fin (m + 1) → ℝ) (dropoff r) -
                    Scheduling.cumWait (0 : Fin (m + 1) → ℝ) (pickup r) = 0 := by
                  simp [Scheduling.cumWait_def]
                rw [hzero]; exact hcap0 r,
              by
                rw [Scheduling.cumWait_zero]; change (0 : ℝ) ≤ Δ (Fin.last m)
                exact le_trans hΔ0 (hΔ_mono (Fin.zero_le (Fin.last m))),
              fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h.le)
                (fun h ↦ (Finset.notMem_empty j h).elim)⟩
          obtain ⟨hnone, hsome⟩ := alg1StageStep_preserves_inv (L := L) hΔ_mono hprec 0 hstage0
          exact ⟨hnone, fun idx hidx ↦ ⟨(hsome idx hidx).1 ▸ le_rfl,
            (hsome idx hidx).1 ▸ (hsome idx hidx).2⟩⟩
        · exact absurd (hstart0.symm.trans hk0) (Fin.succ_ne_zero k₀).symm
    | succ j ih =>
      rw [alg1RunFromState_succ]
      set prev := alg1RunFromState L Δ Θ pickup dropoff cap startNode (w₀, Ω₀, none, steps₀)
        j.castSucc
      constructor
      · intro hlt; simp only [not_le.mpr hlt, ↓reduceIte]
        exact ih.1 (lt_trans Fin.castSucc_lt_succ hlt)
      · intro hle
        simp only [hle, ↓reduceIte]
        by_cases hprev_lt : j.castSucc < startNode
        · have heq_start : startNode = j.succ := by
            apply Fin.ext
            have h1 : j.1 < startNode.1 := by simpa [Fin.lt_def] using hprev_lt
            have h2 : startNode.1 ≤ j.1 + 1 := by simpa [Fin.le_def] using hle
            simp only [Fin.val_succ]; omega
          rw [ih.1 hprev_lt]
          rcases hinit with ⟨h0, _, _, _⟩ | ⟨k₀, hk0, hinv0⟩
          · exact absurd (heq_start.symm.trans h0) (Fin.succ_ne_zero j)
          · have hk0_eq : k₀ = j := Fin.succ_inj.mp (hk0.symm.trans heq_start)
            subst hk0_eq
            obtain ⟨hnone, hsome⟩ :=
              alg1StageStep_preserves_inv (L := L) hΔ_mono hprec k₀.succ
                (stageLoopInv_lift hΘ_mono hinv0)
            exact ⟨hnone, fun idx hidx ↦ ⟨(hsome idx hidx).1 ▸ le_rfl,
              (hsome idx hidx).1 ▸ (hsome idx hidx).2⟩⟩
        · obtain ⟨hprev_none, hprev_some⟩ := ih.2 (le_of_not_gt hprev_lt)
          rcases hprev_eq : prev with ⟨wp, Ωp, failp, stepsp⟩
          cases failp with
          | some idx =>
            rw [alg1StageStep_of_some]
            have hidx := hprev_some idx (by rw [hprev_eq])
            rw [hprev_eq] at hidx
            refine ⟨fun h ↦ absurd h (by simp), fun idx' hidx' ↦ ?_⟩
            cases hidx'; exact ⟨le_trans hidx.1 (Fin.castSucc_le_succ j), hidx.2⟩
          | none =>
            have hinv_p : Alg1PrefixInv Δ Θ pickup dropoff cap j.castSucc wp Ωp := by
              have h := hprev_none (by rw [hprev_eq]); rwa [hprev_eq] at h
            obtain ⟨hnone, hsome⟩ :=
              alg1StageStep_preserves_inv (L := L) hΔ_mono hprec j.succ
                (stageLoopInv_lift hΘ_mono hinv_p)
            exact ⟨hnone, fun idx hidx ↦ ⟨(hsome idx hidx).1 ▸ le_rfl,
              (hsome idx hidx).1 ▸ (hsome idx hidx).2⟩⟩
  obtain ⟨hlast_none, hlast_some⟩ := (hstate (Fin.last m)).2 (Fin.le_last startNode)
  refine ⟨fun hnone ↦ ?_, fun idx hidx ↦ ?_⟩
  · obtain ⟨_, hnn, hbound, hride, htot, _⟩ := hlast_none hnone
    have hpref : Scheduling.IsPrefixWaitFeasible Δ Θ out.1 :=
      (Scheduling.isPrefixWaitFeasible_iff Δ Θ out.1).mpr
        ⟨hnn, fun i ↦ hbound i (Fin.le_last i)⟩
    have hlp2 : IsLP2Feasible arr dep service travel pickup dropoff maxRide out.1 :=
      (isLP2Feasible_iff ..).mpr ⟨hpref, hride⟩
    have hlp1 : IsLP1Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.scheduleOfWait (arr 0) step out.1) :=
      (isLP1Feasible_scheduleOfWait_iff ..).mpr hlp2
    have hsum : ∑ j : Fin (m + 1), out.1 j = Δ (Fin.last m) := by
      rw [← Scheduling.cumWait_last]
      exact le_antisymm htot (hbound (Fin.last m) le_rfl).1
    exact ⟨hlp2, hlp1, hsum⟩
  · obtain ⟨_, hstage⟩ := hlast_some idx hidx
    exact ⟨hstage.supp, hstage.nonneg, hstage.lower_lt, hstage.upper, hstage.ride, hstage.total_le⟩

/-- Soundness of base Algorithm 1 (`alg1Schedule`): whenever `pickup r < dropoff r`, tightened
windows are nonempty (`minCumWait ≤ maxCumWait`), every request has nonnegative ride-time waiting
capacity, and `alg1Schedule` returns `fail? = none` (`check = true`), the output waiting vector
solves `(LP2)` feasibly, its reconstructed schedule solves `(LP1)` feasibly, and total waiting
time equals the terminal minimum cumulative wait `Δ (Fin.last m)`. -/
theorem alg1Schedule_sound {m n : ℕ} {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ} {L : Fin (m + 1) → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hcap : ∀ r : Fin n, 0 ≤ rideTimeWaitCap travel service pickup dropoff maxRide r) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let out := alg1Schedule L Δ Θ pickup dropoff cap
    out.2.2.1 = none →
      IsLP2Feasible arr dep service travel pickup dropoff maxRide out.1 ∧
      IsLP1Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.scheduleOfWait (arr 0) step out.1) ∧
      ∑ j : Fin (m + 1), out.1 j = Δ (Fin.last m) :=
  (alg1RunFrom_sound hprec hwin (Or.inl ⟨rfl, rfl, rfl, hcap⟩)).1

end Soundness

/-! ### Completeness and global optimality when ride-time caps do not bind -/

section UnconstrainedOptimality

private lemma nodeStepCap_eq_base_of_unconstrained {m n : ℕ} {Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ} {w : Fin (m + 1) → ℝ}
    {i j : Fin (m + 1)} (hΘ_mono : Monotone Θ) (hji : j ≤ i)
    (hsupp : ∀ r, i < r → w r = 0) (hnn : ∀ r, 0 ≤ w r)
    (huncon : ∀ r : Fin n, Θ (dropoff r) ≤ cap r) :
    nodeStepCap Δ Θ pickup dropoff cap w i j =
      min (Δ i - Scheduling.cumWait w i) (nodeTimeWindowCap Θ w i j) := by
  rw [nodeStepCap_def]; dsimp only
  split_ifs with hA
  · refine min_eq_left (le_trans (min_le_right _ _) ((Finset.le_inf'_iff hA _).mpr fun r hr ↦ ?_))
    rw [mem_activeRequestsAt_iff] at hr
    rw [rideTimeSlack_apply]
    have hwp_nn : 0 ≤ Scheduling.cumWait w (pickup r) := by
      rw [Scheduling.cumWait_def]; exact Finset.sum_nonneg fun k _ ↦ hnn k
    by_cases hdi : dropoff r ≤ i
    · have htw := nodeTimeWindowCap_le_of_mem Θ w hr.2 hdi; linarith [huncon r]
    · have hid : i < dropoff r := lt_of_not_ge hdi
      have hcw_eq : Scheduling.cumWait w (dropoff r) = Scheduling.cumWait w i := by
        have hsub := Scheduling.cumWait_sub_eq_sum w (le_of_lt hid)
        have hzero : (∑ k : Fin (m + 1) with i < k ∧ k ≤ dropoff r, w k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ hsupp k (Finset.mem_filter.mp hk).2.1
        linarith
      have htw := nodeTimeWindowCap_le_of_mem Θ w hji le_rfl
      have hΘ_le : Θ i ≤ Θ (dropoff r) := hΘ_mono (le_of_lt hid)
      linarith [huncon r]
  · rfl

private structure Alg1DualInv {m : ℕ} (L Δ Θ : Fin (m + 1) → ℝ) (i : Fin (m + 1))
    (w p : Fin (m + 1) → ℝ) : Prop where
  supp : ∀ k, i < k → p k = 0
  nonneg : ∀ k, 0 ≤ p k
  le_cost : ∀ k, p k ≤ L k
  cs_w : ∀ k, 0 < w k → p k = L k
  cs_drop : ∀ r : Fin m, r.succ ≤ i → p r.succ < p r.castSucc →
    Scheduling.cumWait w r.castSucc = Δ r.castSucc
  cs_rise : ∀ r : Fin m, r.succ ≤ i → p r.castSucc < p r.succ →
    Scheduling.cumWait w r.castSucc = Θ r.castSucc

private lemma alg1DualInv_antitone_on_unsat {m : ℕ} {L Δ Θ : Fin (m + 1) → ℝ} {i : Fin (m + 1)}
    {w p : Fin (m + 1) → ℝ} (hd : Alg1DualInv L Δ Θ i w p)
    {a b : Fin (m + 1)} (ha : a ∈ Scheduling.greedyUnsatIndices Θ w i)
    (hb : b ∈ Scheduling.greedyUnsatIndices Θ w i) (hab : a ≤ b) :
    p b ≤ p a := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
  induction k generalizing b with
  | zero => have heq : a = b := Fin.ext (by omega); subst heq; exact le_rfl
  | succ k ih =>
    let r : Fin m := ⟨b.1 - 1, by omega⟩
    have hr_succ : r.succ = b := Fin.ext (by simp [r]; omega)
    have ha_le : a ≤ r.castSucc := by change a.1 ≤ b.1 - 1; omega
    have hbi : b ≤ i := ((Scheduling.mem_greedyUnsatIndices_iff Θ w i b).mp hb).1
    have hri : r.castSucc ≤ i := le_trans (Fin.castSucc_le_succ r) (hr_succ ▸ hbi)
    have hr_mem : r.castSucc ∈ Scheduling.greedyUnsatIndices Θ w i := by
      rw [Scheduling.mem_greedyUnsatIndices_iff] at ha ⊢
      exact ⟨hri, fun t hrt hti ↦ ha.2 t (le_trans ha_le hrt) hti⟩
    have hstep : p r.succ ≤ p r.castSucc := by
      by_contra hlt; push Not at hlt
      have hsat := hd.cs_rise r (hr_succ ▸ hbi) hlt
      have hstrict :=
        ((Scheduling.mem_greedyUnsatIndices_iff Θ w i r.castSucc).mp hr_mem).2 r.castSucc le_rfl hri
      linarith
    exact le_trans (hr_succ ▸ hstep) (ih hr_mem ha_le (by simp [r]; omega))

private lemma alg1DualInv_step {m : ℕ} {L Δ Θ : Fin (m + 1) → ℝ} {i j : Fin (m + 1)}
    {w p : Fin (m + 1) → ℝ} {δ : ℝ}
    (hd : Alg1DualInv L Δ Θ i w p) (hupper : ∀ r ≤ i, Scheduling.cumWait w r ≤ Θ r)
    (hjS : j ∈ Scheduling.greedyUnsatIndices Θ w i)
    (hjmin : ∀ k ∈ Scheduling.greedyUnsatIndices Θ w i, L j ≤ L k) :
    Alg1DualInv L Δ Θ i (Function.update w j (w j + δ))
      (fun k ↦ if k ∈ Scheduling.greedyUnsatIndices Θ w i then max (p k) (L j) else p k) := by
  set S := Scheduling.greedyUnsatIndices Θ w i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hkS : k ∉ S := fun hm ↦
      not_lt_of_ge ((Scheduling.mem_greedyUnsatIndices_iff Θ w i k).mp hm).1 hk
    simp [hkS, hd.supp k hk]
  · intro k; split_ifs
    · exact le_trans (hd.nonneg k) (le_max_left _ _)
    · exact hd.nonneg k
  · intro k; split_ifs with hkS
    · exact max_le (hd.le_cost k) (hjmin k hkS)
    · exact hd.le_cost k
  · intro k hwk'
    by_cases hkj : k = j
    · subst hkj; simp only [hjS, ↓reduceIte]; exact max_eq_right (hd.le_cost k)
    · simp only [Function.update_of_ne hkj] at hwk'
      split_ifs with hkS
      · rw [hd.cs_w k hwk']; exact max_eq_left (hjmin k hkS)
      · exact hd.cs_w k hwk'
  · intro r hri hdrop
    have hr_le : r.castSucc ≤ i := le_trans (Fin.castSucc_le_succ r) hri
    by_cases h1 : r.castSucc ∈ S
    · have h2 : r.succ ∈ S := by
        rw [Scheduling.mem_greedyUnsatIndices_iff] at h1 ⊢
        exact ⟨hri, fun t ht1 ht2 ↦ h1.2 t (le_trans (Fin.castSucc_le_succ r) ht1) ht2⟩
      simp only [h1, h2, ↓reduceIte] at hdrop
      have hlt_orig : p r.succ < p r.castSucc := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (max_le_max_right (L j) hge) hdrop
      have hcj_lt : L j < p r.castSucc := by
        by_contra hge; push Not at hge
        have h1eq : max (p r.castSucc) (L j) = L j := max_eq_right hge
        linarith [le_max_right (p r.succ) (L j)]
      have hlt_j : r.castSucc < j := by
        by_contra hge; push Not at hge
        linarith [alg1DualInv_antitone_on_unsat hd hjS h1 hge, hd.le_cost j]
      simp only [Scheduling.cumWait_update_add, not_le.mpr hlt_j, ↓reduceIte, add_zero]
      exact hd.cs_drop r hri hlt_orig
    · have hlt_j : r.castSucc < j := by
        by_contra hge; push Not at hge
        exact h1 ((Scheduling.mem_greedyUnsatIndices_iff Θ w i r.castSucc).mpr
          ⟨hr_le, fun t ht1 ht2 ↦
            ((Scheduling.mem_greedyUnsatIndices_iff Θ w i j).mp hjS).2 t (le_trans hge ht1) ht2⟩)
      have hlt_orig : p r.succ < p r.castSucc := by
        simp only [h1, ↓reduceIte] at hdrop
        split_ifs at hdrop with h2
        · exact lt_of_le_of_lt (le_max_left _ _) hdrop
        · exact hdrop
      simp only [Scheduling.cumWait_update_add, not_le.mpr hlt_j, ↓reduceIte, add_zero]
      exact hd.cs_drop r hri hlt_orig
  · intro r hri hrise
    have hr_le : r.castSucc ≤ i := le_trans (Fin.castSucc_le_succ r) hri
    by_cases h1 : r.castSucc ∈ S
    · have h2 : r.succ ∈ S := by
        rw [Scheduling.mem_greedyUnsatIndices_iff] at h1 ⊢
        exact ⟨hri, fun t ht1 ht2 ↦ h1.2 t (le_trans (Fin.castSucc_le_succ r) ht1) ht2⟩
      simp only [h1, h2, ↓reduceIte] at hrise
      have hanti := alg1DualInv_antitone_on_unsat hd h1 h2 (Fin.castSucc_le_succ r)
      exact absurd hrise (not_lt_of_ge (max_le_max_right (L j) hanti))
    · have hlt_j : r.castSucc < j := by
        by_contra hge; push Not at hge
        exact h1 ((Scheduling.mem_greedyUnsatIndices_iff Θ w i r.castSucc).mpr
          ⟨hr_le, fun t ht1 ht2 ↦
            ((Scheduling.mem_greedyUnsatIndices_iff Θ w i j).mp hjS).2 t (le_trans hge ht1) ht2⟩)
      simp only [Scheduling.cumWait_update_add, not_le.mpr hlt_j, ↓reduceIte, add_zero]
      by_cases h2 : r.succ ∈ S
      · have hnot : ¬ ∀ t : Fin (m + 1), r.castSucc ≤ t → t ≤ i →
            Scheduling.cumWait w t < Θ t := fun hall ↦
          h1 ((Scheduling.mem_greedyUnsatIndices_iff Θ w i r.castSucc).mpr ⟨hr_le, hall⟩)
        push Not at hnot
        obtain ⟨t, hrt, hti, htsat⟩ := hnot
        have hteq : t = r.castSucc := by
          by_contra hne
          have hsucc_le : r.succ ≤ t := by
            have h1' : r.1 ≤ t.1 := hrt
            have h2' : t.1 ≠ r.1 := fun h ↦ hne (Fin.ext h)
            change r.1 + 1 ≤ t.1; omega
          linarith [((Scheduling.mem_greedyUnsatIndices_iff Θ w i r.succ).mp h2).2 t hsucc_le hti]
        subst hteq; exact le_antisymm (hupper r.castSucc hr_le) htsat
      · simp only [h1, h2, ↓reduceIte] at hrise; exact hd.cs_rise r hri hrise

private lemma alg1InnerLoop_unconstrained {m n : ℕ} {L Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ}
    (hΔ_mono : Monotone Δ) (hΘ_mono : Monotone Θ) (hΔΘ : ∀ k, Δ k ≤ Θ k)
    (hprec : ∀ r, pickup r < dropoff r) (huncon : ∀ r : Fin n, Θ (dropoff r) ≤ cap r)
    (i : Fin (m + 1)) :
    ∀ (fuel : ℕ) (w p : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ),
      StageLoopInv Δ Θ pickup dropoff cap i w Ω →
      Scheduling.cumWait w i ≤ Δ i →
      Ω.card ≤ fuel →
      (∀ k ∈ Scheduling.greedyUnsatIndices Θ w i, k ∈ Ω) →
      let res := alg1InnerLoop L Δ Θ pickup dropoff cap i fuel (w, Ω, steps)
      Scheduling.cumWait res.1 i = Δ i ∧
      (∀ k ∈ Scheduling.greedyUnsatIndices Θ res.1 i, k ∈ res.2.1) ∧
      (Alg1DualInv L Δ Θ i w p → ∃ p', Alg1DualInv L Δ Θ i res.1 p') := by
  intro fuel
  induction fuel with
  | zero =>
    intro w p Ω steps hinv hle hcard hcov
    rw [alg1InnerLoop_zero]
    have hΩ0 : Ω = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hge : Δ i ≤ Scheduling.cumWait w i := by
      by_contra hlt; push Not at hlt
      have hiS : i ∈ Scheduling.greedyUnsatIndices Θ w i :=
        (Scheduling.mem_greedyUnsatIndices_iff Θ w i i).mpr ⟨le_rfl, fun r h1 h2 ↦ by
          have heq : r = i := le_antisymm h2 h1
          subst heq; exact lt_of_lt_of_le hlt (hΔΘ r)⟩
      exact absurd (hcov i hiS) (by simp [hΩ0])
    exact ⟨le_antisymm hle hge, hcov, fun hd ↦ ⟨p, hd⟩⟩
  | succ fuel ih =>
    intro w p Ω steps hinv hle hcard hcov
    dsimp only
    rw [alg1InnerLoop_succ]
    by_cases h : Scheduling.cumWait w i < Δ i ∧ Ω.Nonempty
    · simp only [h, and_self, ↓reduceDIte]
      set j := alg1PickNode L h.2
      have hjΩ : j ∈ Ω := alg1PickNode_mem L h.2
      have hji : j ≤ i := hinv.omega_le j hjΩ
      have hstep_eq : nodeStepCap Δ Θ pickup dropoff cap w i j =
          min (Δ i - Scheduling.cumWait w i) (nodeTimeWindowCap Θ w i j) :=
        nodeStepCap_eq_base_of_unconstrained hΘ_mono hji hinv.supp hinv.nonneg huncon
      have hcap_nn : 0 ≤ nodeStepCap Δ Θ pickup dropoff cap w i j :=
        nodeStepCap_nonneg hji (le_of_lt h.1) (fun r _ hri ↦ hinv.upper r hri)
          (fun r _ ↦ sub_nonneg.mpr (hinv.ride r))
      set δ := max 0 (nodeStepCap Δ Θ pickup dropoff cap w i j)
      have hδ_eq : δ = min (Δ i - Scheduling.cumWait w i) (nodeTimeWindowCap Θ w i j) := by
        dsimp only [δ]; rw [max_eq_right hcap_nn, hstep_eq]
      have hδ_nn : 0 ≤ δ := le_max_left 0 _
      set w' := Function.update w j (w j + δ)
      have hcov_sub : ∀ k ∈ Scheduling.greedyUnsatIndices Θ w' i, k ∈ Ω := by
        intro k hk; refine hcov k ?_
        rw [Scheduling.mem_greedyUnsatIndices_iff] at hk ⊢
        refine ⟨hk.1, fun r hkr hri ↦ ?_⟩
        have hlt := hk.2 r hkr hri
        rw [Scheduling.cumWait_update_add] at hlt
        have hadd : 0 ≤ if j ≤ r then δ else 0 := by split_ifs <;> linarith
        linarith
      by_cases hshort : Scheduling.cumWait w' i < Δ i
      · simp only [hshort, ↓reduceIte]
        have hinv' : StageLoopInv Δ Θ pickup dropoff cap i w' (Ω.erase j) :=
          stageLoopInv_update hΔ_mono hprec hinv h.1 hji
            (fun k hk ↦ hinv.omega_le k (Finset.mem_of_mem_erase hk))
        have hcard' : (Ω.erase j).card ≤ fuel := by
          have h1 := Finset.card_erase_add_one hjΩ; omega
        have hj_not_unsat' : j ∉ Scheduling.greedyUnsatIndices Θ w' i := by
          intro hj'
          have htw_lt : nodeTimeWindowCap Θ w i j < Δ i - Scheduling.cumWait w i := by
            by_contra hge; push Not at hge
            have hδ_sh : δ = Δ i - Scheduling.cumWait w i := by rw [hδ_eq, min_eq_left hge]
            have heq : Scheduling.cumWait w' i = Δ i := by
              simp only [w', Scheduling.cumWait_update_add, hji, ↓reduceIte, hδ_sh]; ring
            linarith
          have hδ_tw : δ = nodeTimeWindowCap Θ w i j := by
            rw [hδ_eq, min_eq_right (le_of_lt htw_lt)]
          have hne : (Finset.Icc j i).Nonempty := ⟨j, Finset.left_mem_Icc.mpr hji⟩
          obtain ⟨r₀, hr₀mem, hr₀eq⟩ := Finset.exists_mem_eq_inf' hne
            (fun r ↦ Θ r - Scheduling.cumWait w r)
          rw [Finset.mem_Icc] at hr₀mem
          have hsat : Scheduling.cumWait w' r₀ = Θ r₀ := by
            have htw_eq : nodeTimeWindowCap Θ w i j = Θ r₀ - Scheduling.cumWait w r₀ := by
              rw [nodeTimeWindowCap_of_le Θ w hji]; exact hr₀eq
            simp only [w', Scheduling.cumWait_update_add, hr₀mem.1, ↓reduceIte, hδ_tw, htw_eq]
            ring
          have hlt := ((Scheduling.mem_greedyUnsatIndices_iff Θ w' i j).mp hj').2
            r₀ hr₀mem.1 hr₀mem.2
          linarith
        have hcov' : ∀ k ∈ Scheduling.greedyUnsatIndices Θ w' i, k ∈ Ω.erase j := fun k hk ↦
          Finset.mem_erase.mpr ⟨fun hkj ↦ hj_not_unsat' (hkj ▸ hk), hcov_sub k hk⟩
        by_cases hjS : j ∈ Scheduling.greedyUnsatIndices Θ w i
        · let p1 : Fin (m + 1) → ℝ :=
            fun k ↦ if k ∈ Scheduling.greedyUnsatIndices Θ w i then max (p k) (L j) else p k
          have hrec := ih w' p1 (Ω.erase j) (steps + 1) hinv' (le_of_lt hshort) hcard' hcov'
          refine ⟨hrec.1, hrec.2.1, fun hd ↦ hrec.2.2 (alg1DualInv_step hd hinv.upper hjS
            (fun k hk ↦ alg1PickNode_min L h.2 (hcov k hk)))⟩
        · have hδ0 : δ = 0 := by
            have hnot : ¬ ∀ r : Fin (m + 1), j ≤ r → r ≤ i → Scheduling.cumWait w r < Θ r :=
              fun hall ↦ hjS ((Scheduling.mem_greedyUnsatIndices_iff Θ w i j).mpr ⟨hji, hall⟩)
            push Not at hnot
            obtain ⟨r₀, hjr₀, hr₀i, hsat⟩ := hnot
            have htw_le0 : nodeTimeWindowCap Θ w i j ≤ 0 :=
              le_trans (nodeTimeWindowCap_le_of_mem Θ w hjr₀ hr₀i) (by linarith)
            exact le_antisymm (hδ_eq ▸ le_trans (min_le_right _ _) htw_le0) hδ_nn
          have hw'_eq : w' = w := by simp [w', hδ0]
          have hrec := ih w' p (Ω.erase j) (steps + 1) hinv' (le_of_lt hshort) hcard' hcov'
          exact ⟨hrec.1, hrec.2.1, fun hd ↦ hrec.2.2 (hw'_eq.symm ▸ hd)⟩
      · simp only [hshort, ↓reduceIte]
        have hwi' : Scheduling.cumWait w' i = Δ i := by
          have hge : Δ i ≤ Scheduling.cumWait w' i := not_lt.mp hshort
          have hle' : Scheduling.cumWait w' i ≤ Δ i := by
            simp only [w', Scheduling.cumWait_update_add, hji, ↓reduceIte, hδ_eq]
            linarith [min_le_left (Δ i - Scheduling.cumWait w i) (nodeTimeWindowCap Θ w i j)]
          exact le_antisymm hle' hge
        have hδ_pos : 0 < δ := by
          have h1 : Scheduling.cumWait w' i = Scheduling.cumWait w i + δ := by
            simp [w', Scheduling.cumWait_update_add, hji]
          linarith [h.1]
        have hjS : j ∈ Scheduling.greedyUnsatIndices Θ w i := by
          rw [Scheduling.mem_greedyUnsatIndices_iff]
          refine ⟨hji, fun r hjr hri ↦ ?_⟩
          have htw_pos : 0 < nodeTimeWindowCap Θ w i j :=
            lt_of_lt_of_le hδ_pos (hδ_eq ▸ min_le_right _ _)
          linarith [nodeTimeWindowCap_le_of_mem Θ w hjr hri]
        exact ⟨hwi', hcov_sub, fun hd ↦ ⟨_, alg1DualInv_step hd hinv.upper hjS
          (fun k hk ↦ alg1PickNode_min L h.2 (hcov k hk))⟩⟩
    · simp only [h, ↓reduceDIte]
      have hge : Δ i ≤ Scheduling.cumWait w i := by
        by_contra hlt; push Not at hlt
        have hiS : i ∈ Scheduling.greedyUnsatIndices Θ w i :=
          (Scheduling.mem_greedyUnsatIndices_iff Θ w i i).mpr ⟨le_rfl, fun r h1 h2 ↦ by
            have heq : r = i := le_antisymm h2 h1
            subst heq; exact lt_of_lt_of_le hlt (hΔΘ r)⟩
        exact h ⟨hlt, ⟨i, hcov i hiS⟩⟩
      exact ⟨le_antisymm hle hge, hcov, fun hd ↦ ⟨p, hd⟩⟩

private lemma alg1Schedule_unconstrained_core {m n : ℕ} {L Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ}
    (hΔ_mono : Monotone Δ) (hΘ_mono : Monotone Θ) (hΔ0 : 0 ≤ Δ 0) (hΔΘ : ∀ i, Δ i ≤ Θ i)
    (hprec : ∀ r, pickup r < dropoff r) (huncon : ∀ r : Fin n, Θ (dropoff r) ≤ cap r) :
    ∀ k : Fin (m + 1),
      let st := alg1RunFromState L Δ Θ pickup dropoff cap 0 (0, ∅, none, 0) k
      st.2.2.1 = none ∧
      Alg1PrefixInv Δ Θ pickup dropoff cap k st.1 st.2.1 ∧
      Scheduling.cumWait st.1 k = Δ k ∧
      (∀ j ∈ Scheduling.greedyUnsatIndices Θ st.1 k, j ∈ st.2.1) ∧
      ((∀ j, 0 ≤ L j) → ∃ p, Alg1DualInv L Δ Θ k st.1 p) := by
  intro k
  induction k using Fin.induction with
  | zero =>
    rw [alg1RunFromState_zero]; simp only [le_refl, ↓reduceIte]; rw [alg1StageStep_of_none]
    have hcap0 : ∀ r : Fin n, 0 ≤ cap r := fun r ↦
      le_trans (le_trans hΔ0 (hΔ_mono (Fin.zero_le (dropoff r))))
        (le_trans (hΔΘ (dropoff r)) (huncon r))
    have hstage0 : StageLoopInv Δ Θ pickup dropoff cap 0 (0 : Fin (m + 1) → ℝ)
        (insert 0 (∅ : Finset (Fin (m + 1)))) :=
      ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl,
        fun r hr ↦ absurd hr (not_lt_of_ge (Fin.zero_le r)),
        fun r hr ↦ by rw [le_antisymm hr (Fin.zero_le r)]; simpa using le_trans hΔ0 (hΔΘ 0),
        fun r ↦ by
          have hzero : Scheduling.cumWait (0 : Fin (m + 1) → ℝ) (dropoff r) -
              Scheduling.cumWait (0 : Fin (m + 1) → ℝ) (pickup r) = 0 := by
            simp [Scheduling.cumWait_def]
          rw [hzero]; exact hcap0 r,
        by simpa using le_trans hΔ0 (hΔ_mono (Fin.zero_le (Fin.last m))),
        fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ h.le)
          (fun h ↦ (Finset.notMem_empty j h).elim)⟩
    have hcov0 : ∀ j ∈ Scheduling.greedyUnsatIndices Θ (0 : Fin (m + 1) → ℝ) 0,
        j ∈ insert (0 : Fin (m + 1)) (∅ : Finset (Fin (m + 1))) := by
      intro j hj
      have hj0 := le_antisymm ((Scheduling.mem_greedyUnsatIndices_iff ..).mp hj).1 (Fin.zero_le j)
      simp [hj0]
    set res := alg1InnerLoop L Δ Θ pickup dropoff cap 0 (m + 1) (0, insert 0 ∅, 0)
    obtain ⟨hwi, hcov', hdex⟩ := alg1InnerLoop_unconstrained (L := L) hΔ_mono hΘ_mono hΔΘ hprec
      huncon 0 (m + 1) 0 0 (insert 0 ∅) 0 hstage0 (by simpa using hΔ0) (by simp) hcov0
    have hinv_res :=
      alg1InnerLoop_preserves_stageInv (L := L) hΔ_mono hprec 0 (m + 1) 0 (insert 0 ∅) 0 hstage0
    have hnot : ¬ Scheduling.cumWait res.1 0 < Δ 0 := by linarith [hwi]
    dsimp only; simp only [hnot, ↓reduceIte]
    refine ⟨trivial, ⟨hinv_res.supp, hinv_res.nonneg, fun r hr ↦ ⟨?_, hinv_res.upper r hr⟩,
      hinv_res.ride, hinv_res.total_le, hinv_res.omega_le⟩, hwi, hcov', fun hL ↦ hdex ?_⟩
    · rw [le_antisymm hr (Fin.zero_le r)]; exact le_of_eq hwi.symm
    · exact ⟨fun _ _ ↦ rfl, fun _ ↦ le_rfl, hL, fun _ h ↦ absurd h (lt_irrefl _),
        fun r hr ↦ absurd hr (not_le.mpr (Fin.succ_pos r)),
        fun r hr ↦ absurd hr (not_le.mpr (Fin.succ_pos r))⟩
  | succ k ih =>
    rw [alg1RunFromState_succ]; simp only [Fin.zero_le, ↓reduceIte]
    rcases hprev : alg1RunFromState L Δ Θ pickup dropoff cap 0 (0, ∅, none, 0) k.castSucc with
      ⟨w, Ω, fail?, steps⟩
    rw [hprev] at ih; dsimp only at ih
    obtain ⟨hfail, hinv_p, hEq_p, hcov_p, hd_p⟩ := ih
    subst hfail
    rw [alg1StageStep_of_none]
    have hstage := stageLoopInv_lift hΘ_mono hinv_p
    have hlt_k : k.castSucc < k.succ := Fin.castSucc_lt_succ
    have hcw_succ : Scheduling.cumWait w k.succ = Δ k.castSucc := by
      rw [Scheduling.cumWait_succ, hEq_p, hinv_p.1 k.succ hlt_k, add_zero]
    have hcov_lift : ∀ j ∈ Scheduling.greedyUnsatIndices Θ w k.succ, j ∈ insert k.succ Ω := by
      intro j hj
      by_cases heq : j = k.succ
      · exact Finset.mem_insert.mpr (Or.inl heq)
      · refine Finset.mem_insert.mpr (Or.inr (hcov_p j ?_))
        rw [Scheduling.mem_greedyUnsatIndices_iff] at hj ⊢
        have hle : j ≤ k.castSucc := by
          change j.1 ≤ k.1; have h1 : j.1 ≤ k.1 + 1 := hj.1
          have h2 : j.1 ≠ k.1 + 1 := fun h ↦ heq (Fin.ext h); omega
        exact ⟨hle, fun r hjr hrk ↦ hj.2 r hjr (le_trans hrk (Fin.castSucc_le_succ k))⟩
    have hcard_le : (insert k.succ Ω).card ≤ m + 1 :=
      le_trans (Finset.card_le_univ _) (by simp)
    set res := alg1InnerLoop L Δ Θ pickup dropoff cap k.succ (m + 1) (w, insert k.succ Ω, steps)
    have hinv_res := alg1InnerLoop_preserves_stageInv (L := L) hΔ_mono hprec k.succ (m + 1) w
      (insert k.succ Ω) steps hstage
    have hbase := alg1InnerLoop_unconstrained (L := L) hΔ_mono hΘ_mono hΔΘ hprec huncon k.succ
      (m + 1) w 0 (insert k.succ Ω) steps hstage
      (hcw_succ.symm ▸ hΔ_mono (Fin.castSucc_le_succ k)) hcard_le hcov_lift
    have hnot : ¬ Scheduling.cumWait res.1 k.succ < Δ k.succ := by linarith [hbase.1]
    dsimp only; simp only [hnot, ↓reduceIte]
    refine ⟨trivial, ⟨hinv_res.supp, hinv_res.nonneg, fun r hr ↦ ⟨?_, hinv_res.upper r hr⟩,
      hinv_res.ride, hinv_res.total_le, hinv_res.omega_le⟩, hbase.1, hbase.2.1, fun hL ↦ ?_⟩
    · by_cases heq : r = k.succ
      · subst heq; exact le_of_eq hbase.1.symm
      · exact hinv_res.lower_lt r (lt_of_le_of_ne hr heq)
    · obtain ⟨p, hp⟩ := hd_p hL
      have hp_lift : Alg1DualInv L Δ Θ k.succ w p := by
        refine ⟨fun j hj ↦ hp.supp j (lt_trans hlt_k hj), hp.nonneg, hp.le_cost, hp.cs_w, ?_, ?_⟩
        · intro r hr hdrop
          by_cases heq : r = k
          · subst heq; exact hEq_p
          · have h1 : r.1 + 1 ≤ k.1 + 1 := hr; have h2 : r.1 ≠ k.1 := fun h ↦ heq (Fin.ext h)
            exact hp.cs_drop r (show r.1 + 1 ≤ k.1 by omega) hdrop
        · intro r hr hrise
          by_cases heq : r = k
          · rw [heq] at hrise; have hzero : p k.succ = 0 := hp.supp k.succ hlt_k
            linarith [hp.nonneg k.castSucc]
          · have h1 : r.1 + 1 ≤ k.1 + 1 := hr; have h2 : r.1 ≠ k.1 := fun h ↦ heq (Fin.ext h)
            exact hp.cs_rise r (show r.1 + 1 ≤ k.1 by omega) hrise
      exact (alg1InnerLoop_unconstrained (L := L) hΔ_mono hΘ_mono hΔΘ hprec huncon k.succ
        (m + 1) w p (insert k.succ Ω) steps hstage
        (hcw_succ.symm ▸ hΔ_mono (Fin.castSucc_le_succ k)) hcard_le hcov_lift).2.2 hp_lift

/-- When tightened time windows are nonempty and ride-time waiting capacities never bind
(`∀ r, Θ (dropoff r) ≤ rideTimeWaitCap ... r`), base Algorithm 1 never returns a false
infeasibility declaration (`fail? = none`). -/
theorem alg1Schedule_check_true_of_rideTime_unconstrained {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {maxRide : Fin n → ℝ} {L : Fin (m + 1) → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (huncon : ∀ r : Fin n,
      Scheduling.maxCumWait arr dep (routeStep travel service) (dropoff r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    (alg1Schedule L Δ Θ pickup dropoff cap).2.2.1 = none :=
  (alg1Schedule_unconstrained_core (L := L) (Scheduling.minCumWait_mono arr _)
    (Scheduling.maxCumWait_mono arr dep _) (Scheduling.minCumWait_nonneg arr _ 0)
    hwin hprec huncon (Fin.last m)).1

/-- When tightened time windows are nonempty, request loads are nonnegative, and ride-time waiting
capacities never bind, base Algorithm 1 succeeds and solves `(LP2)` globally in at most
`2 * (m + 1)` inner augmentations. -/
theorem alg1Schedule_lp2_optimal_of_rideTime_unconstrained {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {reqLoad maxRide : Fin n → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hload : ∀ r, 0 ≤ reqLoad r)
    (huncon : ∀ r : Fin n,
      Scheduling.maxCumWait arr dep (routeStep travel service) (dropoff r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let c := onboardLoad pickup dropoff reqLoad
    let out := alg1Schedule c Δ Θ pickup dropoff cap
    out.2.2.1 = none ∧
      IsLP2Feasible arr dep service travel pickup dropoff maxRide out.1 ∧
      (∀ w, IsLP2Feasible arr dep service travel pickup dropoff maxRide w →
        ∑ j : Fin (m + 1), c j * out.1 j ≤ ∑ j : Fin (m + 1), c j * w j) ∧
      out.2.2.2 ≤ 2 * (m + 1) := by
  intro step Δ Θ cap c out
  have hcore := alg1Schedule_unconstrained_core (L := c) (Scheduling.minCumWait_mono arr step)
    (Scheduling.maxCumWait_mono arr dep step) (Scheduling.minCumWait_nonneg arr step 0)
    hwin hprec huncon (Fin.last m)
  have hcap0 : ∀ r : Fin n, 0 ≤ cap r := fun r ↦
    le_trans (Scheduling.minCumWait_nonneg arr step (dropoff r))
      (le_trans (hwin (dropoff r)) (huncon r))
  have hlp2 := (alg1Schedule_sound (L := c) hprec hwin hcap0 hcore.1).1
  obtain ⟨p, hp⟩ := hcore.2.2.2.2 (onboardLoad_nonneg pickup dropoff hload)
  refine ⟨hcore.1, hlp2, fun w hw ↦ ?_, alg1Schedule_steps_le c Δ Θ pickup dropoff cap⟩
  refine Scheduling.sum_mul_le_of_complementary_slackness ((isLP2Feasible_iff ..).mp hlp2).1
    hp.le_cost hp.cs_w ?_ ?_ ((isLP2Feasible_iff ..).mp hw).1
  · intro i hlt
    cases i using Fin.lastCases with
    | last => exact hcore.2.2.1
    | cast r =>
      rw [Scheduling.dualPotentialNext_castSucc] at hlt
      exact hp.cs_drop r (Fin.le_last r.succ) hlt
  · intro i hlt
    cases i using Fin.lastCases with
    | last => rw [Scheduling.dualPotentialNext_last] at hlt; linarith [hp.nonneg (Fin.last m)]
    | cast r =>
      rw [Scheduling.dualPotentialNext_castSucc] at hlt
      exact hp.cs_rise r (Fin.le_last r.succ) hlt

/-- When tightened time windows are nonempty, request loads are nonnegative, and ride-time waiting
capacities never bind, the schedule reconstructed from base Algorithm 1 solves `(LP1)` globally in
at most `2 * (m + 1)` inner augmentations. -/
theorem alg1Schedule_lp1_optimal_of_rideTime_unconstrained {m n : ℕ}
    {arr dep service : Fin (m + 1) → ℝ} {travel : Fin m → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {directTravel reqLoad maxRide : Fin n → ℝ}
    (hprec : ∀ r, pickup r < dropoff r)
    (hwin : ∀ i,
      Scheduling.minCumWait arr (routeStep travel service) i ≤
        Scheduling.maxCumWait arr dep (routeStep travel service) i)
    (hload : ∀ r, 0 ≤ reqLoad r)
    (huncon : ∀ r : Fin n,
      Scheduling.maxCumWait arr dep (routeStep travel service) (dropoff r) ≤
        rideTimeWaitCap travel service pickup dropoff maxRide r) :
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let c := onboardLoad pickup dropoff reqLoad
    let out := alg1Schedule c Δ Θ pickup dropoff cap
    let TOpt := Scheduling.scheduleOfWait (arr 0) step out.1
    out.2.2.1 = none ∧
      IsLP1Feasible arr dep service travel pickup dropoff maxRide TOpt ∧
      (∀ T, IsLP1Feasible arr dep service travel pickup dropoff maxRide T →
        weightedExcessRideTime service pickup dropoff directTravel reqLoad TOpt ≤
          weightedExcessRideTime service pickup dropoff directTravel reqLoad T) ∧
      out.2.2.2 ≤ 2 * (m + 1) := by
  intro step Δ Θ cap c out TOpt
  obtain ⟨hnone, hlp2, hopt2, hsteps⟩ :=
    alg1Schedule_lp2_optimal_of_rideTime_unconstrained hprec hwin hload huncon
  obtain ⟨hlp1, hopt1⟩ :=
    (lp1_optimal_iff_lp2_optimal arr dep service travel pickup dropoff directTravel reqLoad
      maxRide out.1 hprec).mpr ⟨hlp2, hopt2⟩
  exact ⟨hnone, hlp1, hopt1, hsteps⟩

end UnconstrainedOptimality

end Papers.arxiv_2211_07347
