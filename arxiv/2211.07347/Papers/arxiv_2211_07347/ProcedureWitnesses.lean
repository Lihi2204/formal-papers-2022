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

public import Papers.arxiv_2211_07347.RecourseHeuristic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Concrete Witnesses for Algorithm 1 (Section 3 & Section 3.1)

Machine-checked concrete route instances demonstrating two core behavioral phenomena of Algorithm 1
from Section 3 (`\label{route_eval}`) and Section 3.1 (`\label{incorrect_infeas}`,
`\label{fig:example}`) of Claudia Bongiovanni, Nikolas Geroliminis, and Mor Kaspi, *A ride
time-oriented scheduling algorithm for dial-a-ride problems* (arXiv:2211.07347):

1. `alg1_incorrect_infeas_and_recourse_recovery_witness`: a 7-node, 3-request route with unit
   travel times and genuine onboard loads where base Algorithm 1 (`alg1Schedule`) prematurely
   declares infeasibility (`fail? = some 5`), while `darpScheduleWithRecourse` recovers an
   `(LP2)`/`(LP1)`-feasible schedule in one recourse restart (`fail? = none`).
2. `alg1_suboptimal_feasible_witness`: a 7-node, 3-request route where base Algorithm 1 succeeds
   (`fail? = none`) yet produces a strictly suboptimal `(LP2)` and `(LP1)` schedule (objective `55`
   vs. feasible objective `15`), illustrating Section 3 line 243.

Also exports lightweight symbolic-evaluation lemmas (`alg1PickNode_eq_of_unique_min`,
`alg1StageStep_skip`, `alg1InnerLoop_erase_zero`, `alg1InnerLoop_finish_step`,
`alg1InnerLoop_partial_step`, `alg1StageStep_fail_of_zero_cap`, `alg1RunFromState_fail_persist`,
`alg1RunFromState_eq_of_lt`, `alg1RunFromState_skip_zero_prefix`, and unit-travel reductions)
reused by `Papers.«arxiv-2211.07347».RecourseWitness`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07347

/-! ### Symbolic evaluation lemmas for concrete Algorithm 1 & recourse witnesses -/

section WitnessEvalHelpers

/-- Characterizes `alg1PickNode` when `j ∈ Ω` is the unique least-index minimizer of `L` on `Ω`. -/
lemma alg1PickNode_eq_of_unique_min {m : ℕ} {L : Fin (m + 1) → ℝ}
    {Ω : Finset (Fin (m + 1))} (hΩ : Ω.Nonempty) {j : Fin (m + 1)} (hj : j ∈ Ω)
    (hmin : ∀ k ∈ Ω, L j ≤ L k) (hle : ∀ k ∈ Ω, L k ≤ L j → j ≤ k) :
    alg1PickNode L hΩ = j :=
  le_antisymm (alg1PickNode_le_of_min L hΩ hj hmin)
    (hle _ (alg1PickNode_mem L hΩ) (alg1PickNode_min L hΩ hj))

/-- When stage `i` already satisfies `Δ i ≤ cumWait w i`, `alg1StageStep` inserts `i` into `Ω`
without modifying `w`, `fail?`, or `steps`. -/
lemma alg1StageStep_skip {m n : ℕ} {L Δ Θ : Fin (m + 1) → ℝ}
    {pickup dropoff : Fin n → Fin (m + 1)} {cap : Fin n → ℝ} {i : Fin (m + 1)}
    {w : Fin (m + 1) → ℝ} {Ω : Finset (Fin (m + 1))} {steps : ℕ}
    (hge : Δ i ≤ Scheduling.cumWait w i) :
    alg1StageStep L Δ Θ pickup dropoff cap i (w, Ω, none, steps) =
      (w, insert i Ω, none, steps) := by
  rw [alg1StageStep_of_none, alg1InnerLoop_succ]
  simp only [not_lt.mpr hge, false_and, ↓reduceDIte, ↓reduceIte]

/-- Single zero-capacity step of `alg1InnerLoop`: erases `j` without altering `w`. -/
lemma alg1InnerLoop_erase_zero {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (fuel : ℕ) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ)
    (hshort : Scheduling.cumWait w i < Δ i) (hΩ : Ω.Nonempty) {j : Fin (m + 1)}
    (hpick : alg1PickNode L hΩ = j)
    (hcap : nodeStepCap Δ Θ pickup dropoff cap w i j ≤ 0) :
    alg1InnerLoop L Δ Θ pickup dropoff cap i (fuel + 1) (w, Ω, steps) =
      alg1InnerLoop L Δ Θ pickup dropoff cap i fuel (w, Ω.erase j, steps + 1) := by
  rw [alg1InnerLoop_succ]
  have hcond : Scheduling.cumWait w i < Δ i ∧ Ω.Nonempty := ⟨hshort, hΩ⟩
  simp only [hcond, and_self, ↓reduceDIte, hpick, max_eq_left hcap, add_zero,
    Function.update_eq_self, ↓reduceIte]

/-- Single shortage-clearing step of `alg1InnerLoop`: adds the full shortage at `j` and stops. -/
lemma alg1InnerLoop_finish_step {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (fuel : ℕ) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ)
    (hshort : Scheduling.cumWait w i < Δ i) (hΩ : Ω.Nonempty) {j : Fin (m + 1)}
    (hpick : alg1PickNode L hΩ = j) (hji : j ≤ i) {δ : ℝ}
    (hcap : nodeStepCap Δ Θ pickup dropoff cap w i j = δ)
    (hδ : δ = Δ i - Scheduling.cumWait w i) :
    alg1InnerLoop L Δ Θ pickup dropoff cap i (fuel + 1) (w, Ω, steps) =
      (Function.update w j (w j + δ), Ω, steps + 1) := by
  rw [alg1InnerLoop_succ]
  have hcond : Scheduling.cumWait w i < Δ i ∧ Ω.Nonempty := ⟨hshort, hΩ⟩
  have hδnn : 0 ≤ δ := by linarith
  have hcw : Scheduling.cumWait (Function.update w j (w j + δ)) i = Δ i := by
    rw [Scheduling.cumWait_update_add]; simp only [hji, ↓reduceIte]; linarith
  simp only [hcond, and_self, ↓reduceDIte, hpick, hcap, max_eq_right hδnn, hcw, lt_irrefl,
    ↓reduceIte]

/-- Single partial augmentation step of `alg1InnerLoop`: adds `δ ≥ 0` at `j`, erases `j`, and
continues while `cumWait w i + δ < Δ i`. -/
lemma alg1InnerLoop_partial_step {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (fuel : ℕ) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ)
    (hshort : Scheduling.cumWait w i < Δ i) (hΩ : Ω.Nonempty) {j : Fin (m + 1)}
    (hpick : alg1PickNode L hΩ = j) (hji : j ≤ i) {δ : ℝ}
    (hcap : nodeStepCap Δ Θ pickup dropoff cap w i j = δ) (hδnn : 0 ≤ δ)
    (hstill : Scheduling.cumWait w i + δ < Δ i) :
    alg1InnerLoop L Δ Θ pickup dropoff cap i (fuel + 1) (w, Ω, steps) =
      alg1InnerLoop L Δ Θ pickup dropoff cap i fuel
        (Function.update w j (w j + δ), Ω.erase j, steps + 1) := by
  rw [alg1InnerLoop_succ]
  have hcond : Scheduling.cumWait w i < Δ i ∧ Ω.Nonempty := ⟨hshort, hΩ⟩
  have hcw : Scheduling.cumWait (Function.update w j (w j + δ)) i =
      Scheduling.cumWait w i + δ := by
    rw [Scheduling.cumWait_update_add]; simp only [hji, ↓reduceIte]
  simp only [hcond, and_self, ↓reduceDIte, hpick, hcap, max_eq_right hδnn, hcw, hstill, ↓reduceIte]

private lemma alg1InnerLoop_zero_cap_all {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1)) :
    ∀ (fuel : ℕ) (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ),
      Scheduling.cumWait w i < Δ i →
      Ω.card ≤ fuel →
      (∀ j ∈ Ω, nodeStepCap Δ Θ pickup dropoff cap w i j ≤ 0) →
      let res := alg1InnerLoop L Δ Θ pickup dropoff cap i fuel (w, Ω, steps)
      res.1 = w ∧ res.2.1 = ∅ := by
  intro fuel
  induction fuel with
  | zero =>
    intro w Ω steps _ hcard _
    have hΩ : Ω = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [alg1InnerLoop_zero, hΩ]
  | succ fuel ih =>
    intro w Ω steps hshort hcard hzero
    by_cases hΩ : Ω.Nonempty
    · have hpick_mem := alg1PickNode_mem L hΩ
      rw [alg1InnerLoop_erase_zero L Δ Θ pickup dropoff cap i fuel w Ω steps hshort hΩ rfl
        (hzero _ hpick_mem)]
      have hcard' : (Ω.erase (alg1PickNode L hΩ)).card ≤ fuel := by
        have h1 := Finset.card_erase_add_one hpick_mem; omega
      exact ih w (Ω.erase (alg1PickNode L hΩ)) (steps + 1) hshort hcard'
        (fun j hj ↦ hzero j (Finset.mem_of_mem_erase hj))
    · rw [Finset.not_nonempty_iff_eq_empty] at hΩ
      subst hΩ; rw [alg1InnerLoop_succ]; simp

/-- If `cumWait w i < Δ i` and every candidate `j ∈ insert i Ω` has nonpositive `nodeStepCap`,
then `alg1StageStep` exhausts `Ω` without altering `w` and records failure `some i`. -/
lemma alg1StageStep_fail_of_zero_cap {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) (i : Fin (m + 1))
    (w : Fin (m + 1) → ℝ) (Ω : Finset (Fin (m + 1))) (steps : ℕ)
    (hshort : Scheduling.cumWait w i < Δ i)
    (hzero : ∀ j ∈ insert i Ω, nodeStepCap Δ Θ pickup dropoff cap w i j ≤ 0) :
    let out := alg1StageStep L Δ Θ pickup dropoff cap i (w, Ω, none, steps)
    out.1 = w ∧ out.2.1 = ∅ ∧ out.2.2.1 = some i := by
  rw [alg1StageStep_of_none]
  have hcard : (insert i Ω).card ≤ m + 1 := le_trans (Finset.card_le_univ _) (by simp)
  have hres := alg1InnerLoop_zero_cap_all L Δ Θ pickup dropoff cap i (m + 1) w (insert i Ω)
    steps hshort hcard hzero
  dsimp only at hres ⊢
  rw [hres.1, hres.2]
  simp only [hshort, ↓reduceIte, and_self]

/-- Once `alg1RunFromState` records `some idx` at stage `k`, `(w, Ω, some idx)` persists unchanged
through every later stage `r ≥ k`. -/
lemma alg1RunFromState_fail_persist {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ)
    {k : Fin (m + 1)} {w : Fin (m + 1) → ℝ} {Ω : Finset (Fin (m + 1))} {idx : Fin (m + 1)}
    (hfail : (alg1RunFromState L Δ Θ pickup dropoff cap startNode init k).1 = w ∧
      (alg1RunFromState L Δ Θ pickup dropoff cap startNode init k).2.1 = Ω ∧
      (alg1RunFromState L Δ Θ pickup dropoff cap startNode init k).2.2.1 = some idx) :
    ∀ r : Fin (m + 1), k ≤ r →
      (alg1RunFromState L Δ Θ pickup dropoff cap startNode init r).1 = w ∧
      (alg1RunFromState L Δ Θ pickup dropoff cap startNode init r).2.1 = Ω ∧
      (alg1RunFromState L Δ Θ pickup dropoff cap startNode init r).2.2.1 = some idx := by
  intro r
  induction r using Fin.induction with
  | zero =>
    intro hle; have hk0 : k = 0 := le_antisymm hle (Fin.zero_le k); subst hk0; exact hfail
  | succ j ih =>
    intro hle
    by_cases heq : k = j.succ
    · subst heq; exact hfail
    · have hlt : k ≤ j.castSucc := by
        change k.1 ≤ j.1
        have h1 : k.1 ≤ j.1 + 1 := hle
        have h2 : k.1 ≠ j.1 + 1 := fun h ↦ heq (Fin.ext h)
        omega
      obtain ⟨hw, hΩ, hf⟩ := ih hlt
      rw [alg1RunFromState_succ]
      split_ifs
      · rcases hprev : alg1RunFromState L Δ Θ pickup dropoff cap startNode init j.castSucc with
          ⟨wp, Ωp, failp, stepsp⟩
        rw [hprev] at hw hΩ hf; dsimp only at hw hΩ hf; subst hw hΩ hf
        rw [alg1StageStep_of_some]; exact ⟨rfl, rfl, rfl⟩
      · exact ⟨hw, hΩ, hf⟩

/-- For any stage `k < startNode`, `alg1RunFromState` returns the initial state `init` unchanged. -/
lemma alg1RunFromState_eq_of_lt {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ)
    (startNode : Fin (m + 1))
    (init : (Fin (m + 1) → ℝ) × Finset (Fin (m + 1)) × Option (Fin (m + 1)) × ℕ) :
    ∀ k : Fin (m + 1), k < startNode →
      alg1RunFromState L Δ Θ pickup dropoff cap startNode init k = init := by
  intro k
  induction k using Fin.induction with
  | zero =>
    intro hlt; rw [alg1RunFromState_zero]; simp only [not_le.mpr hlt, ↓reduceIte]
  | succ j ih =>
    intro hlt; rw [alg1RunFromState_succ]; simp only [not_le.mpr hlt, ↓reduceIte]
    exact ih (lt_trans Fin.castSucc_lt_succ hlt)

/-- When `startNode = 0`, `w = 0`, and `Δ r ≤ 0` on `r ≤ k`, `alg1RunFromState` leaves `w = 0`
and accumulates `Ω = Finset.Iic k` with zero inner steps. -/
lemma alg1RunFromState_skip_zero_prefix {m n : ℕ} (L Δ Θ : Fin (m + 1) → ℝ)
    (pickup dropoff : Fin n → Fin (m + 1)) (cap : Fin n → ℝ) :
    ∀ k : Fin (m + 1), (∀ r ≤ k, Δ r ≤ 0) →
      alg1RunFromState L Δ Θ pickup dropoff cap 0 (0, ∅, none, 0) k =
        (0, Finset.Iic k, none, 0) := by
  have hcw0 : ∀ i : Fin (m + 1), Scheduling.cumWait (0 : Fin (m + 1) → ℝ) i = 0 := fun i ↦ by
    simp [Scheduling.cumWait_def]
  intro k
  induction k using Fin.induction with
  | zero =>
    intro hΔ
    rw [alg1RunFromState_zero]; simp only [le_refl, ↓reduceIte]
    rw [alg1StageStep_skip (by rw [hcw0]; exact hΔ 0 le_rfl)]
    simp only [Prod.mk.injEq, true_and, and_true]
    ext x; simp
  | succ j ih =>
    intro hΔ
    rw [alg1RunFromState_succ]; simp only [Fin.zero_le, ↓reduceIte]
    rw [ih (fun r hr ↦ hΔ r (le_trans hr (Fin.castSucc_le_succ j)))]
    rw [alg1StageStep_skip (by rw [hcw0]; exact hΔ j.succ le_rfl)]
    simp only [Prod.mk.injEq, true_and, and_true]
    ext x
    simp only [Finset.mem_insert, Finset.mem_Iic, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro (rfl | h)
      · exact le_rfl
      · exact Nat.le_succ_of_le h
    · intro h
      by_cases heq : x = j.succ
      · exact Or.inl heq
      · have hne : x.1 ≠ j.1 + 1 := fun h1 ↦ heq (Fin.ext h1)
        exact Or.inr (by omega)

/-- Under unit arc travel times `travel = 1` and zero service durations `service = 0`,
`cumStep` equals the node index `(i : ℕ)`. -/
lemma cumStep_unitTravel {m : ℕ} (i : Fin (m + 1)) :
    Scheduling.cumStep (routeStep (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin (m + 1) ↦ (0 : ℝ))) i =
      (i.1 : ℝ) := by
  induction i using Fin.induction with
  | zero => rw [Scheduling.cumStep_zero]; simp
  | succ k ih => rw [Scheduling.cumStep_succ, ih, routeStep_def]; simp

/-- Under unit arc travel times and monotone `Δ₀` with `Δ₀ 0 = 0`, `minCumWait` of
`arr k = k + Δ₀ k` equals `Δ₀`. -/
lemma minCumWait_unitTravel {m : ℕ} {Δ₀ : Fin (m + 1) → ℝ} (hΔ : Monotone Δ₀)
    (hΔ0 : Δ₀ 0 = 0) (i : Fin (m + 1)) :
    Scheduling.minCumWait (fun k : Fin (m + 1) ↦ (k.1 : ℝ) + Δ₀ k)
      (routeStep (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin (m + 1) ↦ (0 : ℝ))) i = Δ₀ i := by
  have het : ∀ j : Fin (m + 1),
      Scheduling.earliestStart (fun k : Fin (m + 1) ↦ (k.1 : ℝ) + Δ₀ k)
        (routeStep (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin (m + 1) ↦ (0 : ℝ))) j =
        (j.1 : ℝ) + Δ₀ j := by
    intro j
    induction j using Fin.induction with
    | zero => rw [Scheduling.earliestStart_zero]
    | succ k ih =>
      rw [Scheduling.earliestStart_succ, ih, routeStep_def]
      have hle : Δ₀ k.castSucc ≤ Δ₀ k.succ := hΔ (Fin.castSucc_le_succ k)
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_zero]
      rw [max_eq_left (by linarith)]
  rw [Scheduling.minCumWait_def, het, cumStep_unitTravel]; simp [hΔ0]

/-- Under unit arc travel times and monotone `Θ₀`, `maxCumWait` of `arr k = k + Δ₀ k`
(with `Δ₀ 0 = 0`) and `dep k = k + Θ₀ k` equals `Θ₀`. -/
lemma maxCumWait_unitTravel {m : ℕ} {Δ₀ Θ₀ : Fin (m + 1) → ℝ} (hΘ : Monotone Θ₀)
    (hΔ0 : Δ₀ 0 = 0) (i : Fin (m + 1)) :
    Scheduling.maxCumWait (fun k : Fin (m + 1) ↦ (k.1 : ℝ) + Δ₀ k)
      (fun k : Fin (m + 1) ↦ (k.1 : ℝ) + Θ₀ k)
      (routeStep (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin (m + 1) ↦ (0 : ℝ))) i = Θ₀ i := by
  have hlt : ∀ j : Fin (m + 1),
      Scheduling.latestStart (fun k : Fin (m + 1) ↦ (k.1 : ℝ) + Θ₀ k)
        (routeStep (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin (m + 1) ↦ (0 : ℝ))) j =
        (j.1 : ℝ) + Θ₀ j := by
    intro j
    induction j using Fin.reverseInduction with
    | last => rw [Scheduling.latestStart_last]
    | cast k ih =>
      rw [Scheduling.latestStart_castSucc, ih, routeStep_def]
      have hle : Θ₀ k.castSucc ≤ Θ₀ k.succ := hΘ (Fin.castSucc_le_succ k)
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one, add_zero]
      rw [min_eq_left (by linarith)]
  rw [Scheduling.maxCumWait_def, hlt, cumStep_unitTravel]; simp [hΔ0]

/-- Under unit arc travel times and zero service durations, `rideTimeWaitCap` for
`maxRide r = (dropoff r - pickup r) + cap₀ r` equals `cap₀ r`. -/
lemma rideTimeWaitCap_unitTravel {m n : ℕ} (pickup dropoff : Fin n → Fin (m + 1))
    (cap₀ : Fin n → ℝ) (r : Fin n) :
    rideTimeWaitCap (fun _ : Fin m ↦ (1 : ℝ)) (fun _ : Fin (m + 1) ↦ (0 : ℝ))
      pickup dropoff (fun q ↦ ((dropoff q).1 : ℝ) - ((pickup q).1 : ℝ) + cap₀ q) r = cap₀ r := by
  rw [rideTimeWaitCap_def, cumStep_unitTravel, cumStep_unitTravel]; ring

/-- Componentwise expansion of `Scheduling.cumWait` on `Fin 7`. -/
lemma cumWait_fin7 (w : Fin 7 → ℝ) :
    Scheduling.cumWait w 0 = w 0 ∧
    Scheduling.cumWait w 1 = w 0 + w 1 ∧
    Scheduling.cumWait w 2 = w 0 + w 1 + w 2 ∧
    Scheduling.cumWait w 3 = w 0 + w 1 + w 2 + w 3 ∧
    Scheduling.cumWait w 4 = w 0 + w 1 + w 2 + w 3 + w 4 ∧
    Scheduling.cumWait w 5 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 ∧
    Scheduling.cumWait w 6 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 := by
  have h0 : Scheduling.cumWait w 0 = w 0 := Scheduling.cumWait_zero w
  have h1 : Scheduling.cumWait w 1 = w 0 + w 1 := by
    change Scheduling.cumWait w (0 : Fin 6).succ = _
    rw [Scheduling.cumWait_succ, Fin.castSucc_zero, h0]; rfl
  have h2 : Scheduling.cumWait w 2 = w 0 + w 1 + w 2 := by
    change Scheduling.cumWait w (1 : Fin 6).succ = _
    rw [Scheduling.cumWait_succ]; change Scheduling.cumWait w 1 + w 2 = _; rw [h1]
  have h3 : Scheduling.cumWait w 3 = w 0 + w 1 + w 2 + w 3 := by
    change Scheduling.cumWait w (2 : Fin 6).succ = _
    rw [Scheduling.cumWait_succ]; change Scheduling.cumWait w 2 + w 3 = _; rw [h2]
  have h4 : Scheduling.cumWait w 4 = w 0 + w 1 + w 2 + w 3 + w 4 := by
    change Scheduling.cumWait w (3 : Fin 6).succ = _
    rw [Scheduling.cumWait_succ]; change Scheduling.cumWait w 3 + w 4 = _; rw [h3]
  have h5 : Scheduling.cumWait w 5 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 := by
    change Scheduling.cumWait w (4 : Fin 6).succ = _
    rw [Scheduling.cumWait_succ]; change Scheduling.cumWait w 4 + w 5 = _; rw [h4]
  have h6 : Scheduling.cumWait w 6 = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 := by
    change Scheduling.cumWait w (5 : Fin 6).succ = _
    rw [Scheduling.cumWait_succ]; change Scheduling.cumWait w 5 + w 6 = _; rw [h5]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

end WitnessEvalHelpers

/-! ### Witness 1: Incorrect infeasibility of base Algorithm 1 and recovery by Recourse -/

section IncorrectInfeasibilityAndRecourse

/-- Concrete 7-node, 3-request route with unit travel times, distinct pickup and dropoff nodes
(`r0: 1 → 3` load 2, `r1: 2 → 5` load 1 cap 5, `r2: 4 → 6` load 1), and genuine onboard load
`L = onboardLoad pickup dropoff reqLoad`:
- Base `alg1Schedule` greedily places waiting `5` at low-load node `4` (`L 4 = 1 < L 2 = 2`),
  saturating both `Θ 4` and request `r1`'s ride-time capacity, and prematurely declares
  infeasibility at node `5` (`fail? = some 5`).
- The full procedure with recourse (`darpScheduleWithRecourse`) detects tight request `r1`,
  re-initializes waits after `pickup r1 = 2`, shifts waiting `5` to node `2`, restarts from node
  `3`, and terminates with `fail? = none` and an `(LP2)`/`(LP1)`-feasible schedule achieving total
  waiting `10 = Δ (Fin.last 6)`. -/
theorem alg1_incorrect_infeas_and_recourse_recovery_witness :
    let travel : Fin 6 → ℝ := fun _ ↦ 1
    let service : Fin 7 → ℝ := fun _ ↦ 0
    let Δ₀ : Fin 7 → ℝ := ![0, 0, 0, 0, 5, 10, 10]
    let Θ₀ : Fin 7 → ℝ := ![0, 0, 5, 5, 5, 10, 10]
    let arr : Fin 7 → ℝ := fun k ↦ (k.1 : ℝ) + Δ₀ k
    let dep : Fin 7 → ℝ := fun k ↦ (k.1 : ℝ) + Θ₀ k
    let pickup : Fin 3 → Fin 7 := ![1, 2, 4]
    let dropoff : Fin 3 → Fin 7 := ![3, 5, 6]
    let reqLoad : Fin 3 → ℝ := ![2, 1, 1]
    let cap₀ : Fin 3 → ℝ := ![100, 5, 100]
    let maxRide : Fin 3 → ℝ := fun r ↦ ((dropoff r).1 : ℝ) - ((pickup r).1 : ℝ) + cap₀ r
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let L := onboardLoad pickup dropoff reqLoad
    let baseOut := alg1Schedule L Δ Θ pickup dropoff cap
    let recOut := darpScheduleWithRecourse L Δ Θ pickup dropoff cap
    baseOut.2.2.1 = some 5 ∧
      recOut.2.1 = none ∧
      IsLP2Feasible arr dep service travel pickup dropoff maxRide recOut.1 ∧
      IsLP1Feasible arr dep service travel pickup dropoff maxRide
        (Scheduling.scheduleOfWait (arr 0) step recOut.1) ∧
      ∑ j : Fin 7, recOut.1 j = Δ (Fin.last 6) := by
  intro travel service Δ₀ Θ₀ arr dep pickup dropoff reqLoad cap₀ maxRide step Δ Θ cap L
    baseOut recOut
  have hΔ_mono : Monotone Δ₀ := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | norm_num [Δ₀]
  have hΘ_mono : Monotone Θ₀ := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | norm_num [Θ₀]
  have hΔ_eq : Δ = Δ₀ := funext fun i ↦ minCumWait_unitTravel hΔ_mono (by simp [Δ₀]) i
  have hΘ_eq : Θ = Θ₀ := funext fun i ↦ maxCumWait_unitTravel hΘ_mono (by simp [Δ₀]) i
  have hcap_eq : cap = cap₀ := funext fun r ↦ rideTimeWaitCap_unitTravel pickup dropoff cap₀ r
  have hprec : ∀ r : Fin 3, pickup r < dropoff r := fun r ↦ by fin_cases r <;> decide
  have hwin : ∀ i : Fin 7, Δ i ≤ Θ i := by
    rw [hΔ_eq, hΘ_eq]; intro i; fin_cases i <;> norm_num [Δ₀, Θ₀]
  have hcap_nn : ∀ r : Fin 3, 0 ≤ cap r := by
    rw [hcap_eq]; intro r; fin_cases r <;> norm_num [cap₀]
  have hL : L = ![0, 0, 2, 3, 1, 2, 1] := by
    ext i; dsimp only [L]; rw [onboardLoad_def]
    match i with
    | 0 =>
      have h : activeRequestsAt pickup dropoff 0 = ∅ := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; simp
    | 1 =>
      have h : activeRequestsAt pickup dropoff 1 = ∅ := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; simp
    | 2 =>
      have h : activeRequestsAt pickup dropoff 2 = {0} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; norm_num [reqLoad]
    | 3 =>
      have h : activeRequestsAt pickup dropoff 3 = {0, 1} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num [reqLoad]
    | 4 =>
      have h : activeRequestsAt pickup dropoff 4 = {1} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; norm_num [reqLoad]
    | 5 =>
      have h : activeRequestsAt pickup dropoff 5 = {1, 2} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; norm_num [reqLoad]
    | 6 =>
      have h : activeRequestsAt pickup dropoff 6 = {2} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; norm_num [reqLoad]
  set w1 : Fin 7 → ℝ := Function.update (0 : Fin 7 → ℝ) 4 5
  set w2 : Fin 7 → ℝ := Function.update (0 : Fin 7 → ℝ) 2 5
  have hcw0 : ∀ i : Fin 7, Scheduling.cumWait (0 : Fin 7 → ℝ) i = 0 := fun i ↦ by
    simp [Scheduling.cumWait_def]
  have hcw_w1 : ∀ i : Fin 7, Scheduling.cumWait w1 i = if (4 : Fin 7) ≤ i then 5 else 0 := by
    intro i; dsimp only [w1]
    have h := Scheduling.cumWait_update_add (0 : Fin 7 → ℝ) 4 5 i
    simp only [Pi.zero_apply, zero_add] at h; rw [h, hcw0, zero_add]
  have hbase_run :
      let r0 := alg1RunFrom L Δ₀ Θ₀ pickup dropoff cap₀ 0 (0, ∅, none, 0)
      r0.1 = w1 ∧ r0.2.2.1 = some 5 := by
    rw [alg1RunFrom_def]
    set init : (Fin 7 → ℝ) × Finset (Fin 7) × Option (Fin 7) × ℕ := (0, ∅, none, 0)
    have hst3 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 3 =
        (0, {3, 2, 1, 0}, none, 0) := by
      rw [alg1RunFromState_skip_zero_prefix L Δ₀ Θ₀ pickup dropoff cap₀ 3
        (fun r hr ↦ by fin_cases r <;> simp_all [Δ₀])]
      have hIic : Finset.Iic (3 : Fin 7) = {3, 2, 1, 0} := by decide
      rw [hIic]
    have hst4 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 4 =
        (w1, {4, 3, 2}, none, 3) := by
      change alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init (3 : Fin 6).succ = _
      rw [alg1RunFromState_succ]; simp only [Fin.zero_le, ↓reduceIte]
      change alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 4
        (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 3) = _
      rw [hst3, alg1StageStep_of_none]
      have hshort4 : Scheduling.cumWait (0 : Fin 7 → ℝ) 4 < Δ₀ 4 := by rw [hcw0]; norm_num [Δ₀]
      have hcap0_4 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ 0 4 0 ≤ 0 := by
        have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ 0 4 0)
          (nodeTimeWindowCap_le_of_mem Θ₀ 0 le_rfl (by decide : (0 : Fin 7) ≤ 4))
        rw [hcw0] at h; norm_num [Θ₀] at h; exact h
      have hcap1_4 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ 0 4 1 ≤ 0 := by
        have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ 0 4 1)
          (nodeTimeWindowCap_le_of_mem Θ₀ 0 le_rfl (by decide : (1 : Fin 7) ≤ 4))
        rw [hcw0] at h; norm_num [Θ₀] at h; exact h
      have hcap4_4 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ 0 4 4 = 5 := by
        refine le_antisymm ?_ ?_
        · have h := nodeStepCap_le_shortage Δ₀ Θ₀ pickup dropoff cap₀ 0 4 4
          rw [hcw0] at h; norm_num [Δ₀] at h; exact h
        · rw [nodeStepCap_def]; dsimp only
          have htw : 5 ≤ nodeTimeWindowCap Θ₀ 0 4 4 :=
            (le_nodeTimeWindowCap_iff Θ₀ 0 le_rfl 5).mpr fun r h1 h2 ↦ by
              have hr : r = 4 := le_antisymm h2 h1; subst hr; rw [hcw0]; norm_num [Θ₀]
          split_ifs with hA
          · refine le_min (le_min (by rw [hcw0]; norm_num [Δ₀]) htw)
              ((Finset.le_inf'_iff hA _).mpr fun r _ ↦ ?_)
            rw [rideTimeSlack_apply, hcw0, hcw0]
            match r with
            | 0 => norm_num [cap₀]
            | 1 => norm_num [cap₀]
            | 2 => norm_num [cap₀]
          · exact le_min (by rw [hcw0]; norm_num [Δ₀]) htw
      have hΩ0 : ({4, 3, 2, 1, 0} : Finset (Fin 7)).Nonempty := ⟨0, by decide⟩
      have hp0 : alg1PickNode L hΩ0 = 0 :=
        alg1PickNode_eq_of_unique_min hΩ0 (by decide)
          (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
          (fun k _ _ ↦ Fin.zero_le k)
      have hΩ1 : ({4, 3, 2, 1} : Finset (Fin 7)).Nonempty := ⟨1, by decide⟩
      have hp1 : alg1PickNode L hΩ1 = 1 :=
        alg1PickNode_eq_of_unique_min hΩ1 (by decide)
          (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
          (fun k hk _ ↦ by fin_cases k <;> first | exact absurd hk (by decide) | decide)
      have hΩ2 : ({4, 3, 2} : Finset (Fin 7)).Nonempty := ⟨4, by decide⟩
      have hp2 : alg1PickNode L hΩ2 = 4 :=
        alg1PickNode_eq_of_unique_min hΩ2 (by decide)
          (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
          (fun k hk hle ↦ by
            rw [hL] at hle
            fin_cases k <;> first | decide | exact absurd hk (by decide) | norm_num at hle)
      have her0 : ({4, 3, 2, 1, 0} : Finset (Fin 7)).erase 0 = {4, 3, 2, 1} := by decide
      have her1 : ({4, 3, 2, 1} : Finset (Fin 7)).erase 1 = {4, 3, 2} := by decide
      have hloop :
          alg1InnerLoop L Δ₀ Θ₀ pickup dropoff cap₀ 4 7 (0, {4, 3, 2, 1, 0}, 0) =
            (w1, {4, 3, 2}, 3) := by
        rw [alg1InnerLoop_erase_zero L Δ₀ Θ₀ pickup dropoff cap₀ 4 6 0 {4, 3, 2, 1, 0} 0
          hshort4 hΩ0 hp0 hcap0_4, her0]
        rw [alg1InnerLoop_erase_zero L Δ₀ Θ₀ pickup dropoff cap₀ 4 5 0 {4, 3, 2, 1} 1
          hshort4 hΩ1 hp1 hcap1_4, her1]
        rw [alg1InnerLoop_finish_step L Δ₀ Θ₀ pickup dropoff cap₀ 4 4 0 {4, 3, 2} 2
          hshort4 hΩ2 hp2 le_rfl hcap4_4 (by rw [hcw0]; norm_num [Δ₀])]
        simp [w1]
      change (let res := alg1InnerLoop L Δ₀ Θ₀ pickup dropoff cap₀ 4 7 (0, {4, 3, 2, 1, 0}, 0);
        if Scheduling.cumWait res.1 4 < Δ₀ 4 then (res.1, res.2.1, some 4, res.2.2)
        else (res.1, res.2.1, none, res.2.2)) = _
      rw [hloop]; simp [hcw_w1 4, Δ₀]
    have hst5 :
        let s5 := alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 5
        s5.1 = w1 ∧ s5.2.1 = ∅ ∧ s5.2.2.1 = some 5 := by
      have hstep5 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 5 =
          alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 5 (w1, {4, 3, 2}, none, 3) := by
        change alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init (4 : Fin 6).succ = _
        rw [alg1RunFromState_succ]; simp only [Fin.zero_le, ↓reduceIte]
        change alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 5
          (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 4) = _
        rw [hst4]
      dsimp only; rw [hstep5]
      refine alg1StageStep_fail_of_zero_cap L Δ₀ Θ₀ pickup dropoff cap₀ 5 w1 {4, 3, 2} 3
        (by rw [hcw_w1]; norm_num [Δ₀]) fun j hj ↦ ?_
      have hj_cases : j = 5 ∨ j = 4 ∨ j = 3 ∨ j = 2 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hj
      rcases hj_cases with rfl | rfl | rfl | rfl
      · have hact : (1 : Fin 3) ∈ activeRequestsAt pickup dropoff 5 := by
          rw [mem_activeRequestsAt_iff]; norm_num [pickup, dropoff]
        have h := nodeStepCap_le_ride Δ₀ Θ₀ pickup dropoff cap₀ w1 5 5 hact
        rw [rideTimeSlack_apply] at h
        change nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ w1 5 5 ≤
          cap₀ 1 - (Scheduling.cumWait w1 5 - Scheduling.cumWait w1 2) at h
        rw [hcw_w1 5, hcw_w1 2] at h; norm_num [cap₀] at h; exact h
      · have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ w1 5 4)
          (nodeTimeWindowCap_le_of_mem Θ₀ w1 le_rfl (by decide : (4 : Fin 7) ≤ 5))
        rw [hcw_w1 4] at h; norm_num [Θ₀] at h; exact h
      · have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ w1 5 3)
          (nodeTimeWindowCap_le_of_mem Θ₀ w1 (by decide : (3 : Fin 7) ≤ 4)
            (by decide : (4 : Fin 7) ≤ 5))
        rw [hcw_w1 4] at h; norm_num [Θ₀] at h; exact h
      · have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ w1 5 2)
          (nodeTimeWindowCap_le_of_mem Θ₀ w1 (by decide : (2 : Fin 7) ≤ 4)
            (by decide : (4 : Fin 7) ≤ 5))
        rw [hcw_w1 4] at h; norm_num [Θ₀] at h; exact h
    have hlast := alg1RunFromState_fail_persist L Δ₀ Θ₀ pickup dropoff cap₀ 0 init hst5
      (Fin.last 6) (by decide)
    exact ⟨hlast.1, hlast.2.2⟩
  have hrec_step : recourseStep Δ₀ Θ₀ pickup dropoff cap₀ w1 5 = some (3, w2) := by
    rw [recourseStep_def]
    have htight : tightRidePickups pickup dropoff cap₀ w1 5 = {2} := by
      ext j; rw [mem_tightRidePickups_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨_, r, rfl, hle⟩
        rw [rideTimeSlack_apply] at hle
        match r with
        | 0 =>
          change cap₀ 0 - (Scheduling.cumWait w1 3 - Scheduling.cumWait w1 1) ≤ 0 at hle
          rw [hcw_w1 3, hcw_w1 1] at hle; norm_num [cap₀] at hle
        | 1 => rfl
        | 2 =>
          change cap₀ 2 - (Scheduling.cumWait w1 6 - Scheduling.cumWait w1 4) ≤ 0 at hle
          rw [hcw_w1 6, hcw_w1 4] at hle; norm_num [cap₀] at hle
      · rintro rfl
        refine ⟨by decide, 1, rfl, ?_⟩
        rw [rideTimeSlack_apply]
        change cap₀ 1 - (Scheduling.cumWait w1 5 - Scheduling.cumWait w1 2) ≤ 0
        rw [hcw_w1 5, hcw_w1 2]; norm_num [cap₀]
    rw [htight, Finset.sort_singleton, recourseTryCandidates_cons]
    simp only [show (2 : Fin 7) < 5 by decide, ↓reduceDIte]
    have hz : zeroAfter (2 : Fin 7) w1 = 0 := by
      ext k; rw [zeroAfter_def]; dsimp only [w1]
      match k with
      | 0 => simp | 1 => simp | 2 => simp | 3 => simp | 4 => simp | 5 => simp | 6 => simp
    have hcap2 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ 0 5 2 = 5 := by
      refine le_antisymm ?_ ?_
      · have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ 0 5 2)
          (nodeTimeWindowCap_le_of_mem Θ₀ 0 le_rfl (by decide : (2 : Fin 7) ≤ 5))
        rw [hcw0] at h; norm_num [Θ₀] at h; exact h
      · rw [nodeStepCap_def]; dsimp only
        have htw : 5 ≤ nodeTimeWindowCap Θ₀ 0 5 2 :=
          (le_nodeTimeWindowCap_iff Θ₀ 0 (by decide : (2 : Fin 7) ≤ 5) 5).mpr fun r h1 h2 ↦ by
            rw [hcw0]; fin_cases r <;> first | exact absurd h1 (by decide) | norm_num [Θ₀]
        split_ifs with hA
        · refine le_min (le_min (by rw [hcw0]; norm_num [Δ₀]) htw)
            ((Finset.le_inf'_iff hA _).mpr fun r _ ↦ ?_)
          rw [rideTimeSlack_apply, hcw0, hcw0]
          match r with
          | 0 => norm_num [cap₀]
          | 1 => norm_num [cap₀]
          | 2 => norm_num [cap₀]
        · exact le_min (by rw [hcw0]; norm_num [Δ₀]) htw
    rw [hz, hcap2]
    have hpos : (0 : ℝ) < 5 := by norm_num
    simp only [hpos, ↓reduceIte, Pi.zero_apply, zero_add]; rfl
  have hrun1 : ∀ steps₀ : ℕ,
      (alg1RunFrom L Δ₀ Θ₀ pickup dropoff cap₀ 3 (w2, ∅, none, steps₀)).2.2.1 = none := by
    intro steps₀; rw [alg1RunFrom_def]
    set init1 : (Fin 7 → ℝ) × Finset (Fin 7) × Option (Fin 7) × ℕ := (w2, ∅, none, steps₀)
    have hcw_w2 : ∀ i : Fin 7, Scheduling.cumWait w2 i = if (2 : Fin 7) ≤ i then 5 else 0 := by
      intro i; dsimp only [w2]
      have h := Scheduling.cumWait_update_add (0 : Fin 7 → ℝ) 2 5 i
      simp only [Pi.zero_apply, zero_add] at h; rw [h, hcw0, zero_add]
    have hs2 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 2 = init1 :=
      alg1RunFromState_eq_of_lt L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 2 (by decide)
    have hs3 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 3 =
        (w2, {3}, none, steps₀) := by
      change alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 (2 : Fin 6).succ = _
      rw [alg1RunFromState_succ]
      simp only [show (3 : Fin 7) ≤ (2 : Fin 6).succ by decide, ↓reduceIte]
      change alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 3
        (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 2) = _
      rw [hs2, alg1StageStep_skip (by rw [hcw_w2]; norm_num [Δ₀])]; simp
    have hs4 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 4 =
        (w2, {4, 3}, none, steps₀) := by
      change alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 (3 : Fin 6).succ = _
      rw [alg1RunFromState_succ]
      simp only [show (3 : Fin 7) ≤ (3 : Fin 6).succ by decide, ↓reduceIte]
      change alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 4
        (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 3) = _
      rw [hs3, alg1StageStep_skip (by rw [hcw_w2]; norm_num [Δ₀])]
    set w3 : Fin 7 → ℝ := Function.update w2 5 (w2 5 + 5)
    have hcw_w3 : ∀ i : Fin 7, Scheduling.cumWait w3 i =
        Scheduling.cumWait w2 i + if (5 : Fin 7) ≤ i then 5 else 0 := fun i ↦
      Scheduling.cumWait_update_add w2 5 5 i
    have hs5 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 5 =
        (w3, {5, 3}, none, steps₀ + 2) := by
      change alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 (4 : Fin 6).succ = _
      rw [alg1RunFromState_succ]
      simp only [show (3 : Fin 7) ≤ (4 : Fin 6).succ by decide, ↓reduceIte]
      change alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 5
        (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 4) = _
      rw [hs4, alg1StageStep_of_none]
      have hshort5 : Scheduling.cumWait w2 5 < Δ₀ 5 := by rw [hcw_w2]; norm_num [Δ₀]
      have hΩa : ({5, 4, 3} : Finset (Fin 7)).Nonempty := ⟨4, by decide⟩
      have hpa : alg1PickNode L hΩa = 4 :=
        alg1PickNode_eq_of_unique_min hΩa (by decide)
          (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
          (fun k hk hle ↦ by
            rw [hL] at hle
            fin_cases k <;> first | decide | exact absurd hk (by decide) | norm_num at hle)
      have hcap4 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ w2 5 4 ≤ 0 := by
        have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ w2 5 4)
          (nodeTimeWindowCap_le_of_mem Θ₀ w2 le_rfl (by decide : (4 : Fin 7) ≤ 5))
        rw [hcw_w2 4] at h; norm_num [Θ₀] at h; exact h
      have hΩb : ({5, 3} : Finset (Fin 7)).Nonempty := ⟨5, by decide⟩
      have hpb : alg1PickNode L hΩb = 5 :=
        alg1PickNode_eq_of_unique_min hΩb (by decide)
          (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
          (fun k hk hle ↦ by
            rw [hL] at hle
            fin_cases k <;> first | decide | exact absurd hk (by decide) | norm_num at hle)
      have hcap5 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ w2 5 5 = 5 := by
        refine le_antisymm ?_ ?_
        · have h := nodeStepCap_le_shortage Δ₀ Θ₀ pickup dropoff cap₀ w2 5 5
          rw [hcw_w2 5] at h; norm_num [Δ₀] at h; exact h
        · rw [nodeStepCap_def]; dsimp only
          have htw : 5 ≤ nodeTimeWindowCap Θ₀ w2 5 5 :=
            (le_nodeTimeWindowCap_iff Θ₀ w2 le_rfl 5).mpr fun r h1 h2 ↦ by
              have hr : r = 5 := le_antisymm h2 h1; subst hr; rw [hcw_w2 5]; norm_num [Θ₀]
          split_ifs with hA
          · refine le_min (le_min (by rw [hcw_w2 5]; norm_num [Δ₀]) htw)
              ((Finset.le_inf'_iff hA _).mpr fun r _ ↦ ?_)
            rw [rideTimeSlack_apply]
            match r with
            | 0 =>
              change 5 ≤ cap₀ 0 - (Scheduling.cumWait w2 3 - Scheduling.cumWait w2 1)
              rw [hcw_w2 3, hcw_w2 1]; norm_num [cap₀]
            | 1 =>
              change 5 ≤ cap₀ 1 - (Scheduling.cumWait w2 5 - Scheduling.cumWait w2 2)
              rw [hcw_w2 5, hcw_w2 2]; norm_num [cap₀]
            | 2 =>
              change 5 ≤ cap₀ 2 - (Scheduling.cumWait w2 6 - Scheduling.cumWait w2 4)
              rw [hcw_w2 6, hcw_w2 4]; norm_num [cap₀]
          · exact le_min (by rw [hcw_w2 5]; norm_num [Δ₀]) htw
      have hera : ({5, 4, 3} : Finset (Fin 7)).erase 4 = {5, 3} := by decide
      have hloop :
          alg1InnerLoop L Δ₀ Θ₀ pickup dropoff cap₀ 5 7 (w2, {5, 4, 3}, steps₀) =
            (w3, {5, 3}, steps₀ + 2) := by
        rw [alg1InnerLoop_erase_zero L Δ₀ Θ₀ pickup dropoff cap₀ 5 6 w2 {5, 4, 3} steps₀
          hshort5 hΩa hpa hcap4, hera]
        rw [alg1InnerLoop_finish_step L Δ₀ Θ₀ pickup dropoff cap₀ 5 5 w2 {5, 3} (steps₀ + 1)
          hshort5 hΩb hpb le_rfl hcap5 (by rw [hcw_w2 5]; norm_num [Δ₀])]
      change (let res := alg1InnerLoop L Δ₀ Θ₀ pickup dropoff cap₀ 5 7 (w2, {5, 4, 3}, steps₀);
        if Scheduling.cumWait res.1 5 < Δ₀ 5 then (res.1, res.2.1, some 5, res.2.2)
        else (res.1, res.2.1, none, res.2.2)) = _
      rw [hloop]
      have hcw_w3_5 : Scheduling.cumWait w3 5 = 10 := by rw [hcw_w3 5, hcw_w2 5]; norm_num
      simp [hcw_w3_5, Δ₀]
    change (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 (5 : Fin 6).succ).2.2.1 = none
    rw [alg1RunFromState_succ]
    simp only [show (3 : Fin 7) ≤ (5 : Fin 6).succ by decide, ↓reduceIte]
    change (alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 6
      (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 3 init1 5)).2.2.1 = none
    rw [hs5, alg1StageStep_skip (by rw [hcw_w3 6, hcw_w2 6]; norm_num [Δ₀])]
  have hbase_fail : baseOut.2.2.1 = some 5 := by
    dsimp only [baseOut]; rw [alg1Schedule_def, hΔ_eq, hΘ_eq, hcap_eq]; exact hbase_run.2
  have hrec_none : recOut.2.1 = none := by
    dsimp only [recOut]
    rw [darpScheduleWithRecourse_def, hΔ_eq, hΘ_eq, hcap_eq, darpScheduleLoop_succ]
    dsimp only; rw [hbase_run.2, hbase_run.1]; dsimp only; rw [hrec_step]
    dsimp only; rw [darpScheduleLoop_succ]; dsimp only; rw [hrun1]
  obtain ⟨hlp2, hlp1, hsum⟩ :=
    darpScheduleWithRecourse_sound (L := L) hprec hwin hcap_nn 3 hrec_none
  exact ⟨hbase_fail, hrec_none, hlp2, hlp1, hsum⟩

end IncorrectInfeasibilityAndRecourse

/-! ### Witness 2: Feasible yet strictly suboptimal output of Algorithm 1 -/

section SuboptimalFeasibleWitness

/-- Concrete 7-node, 3-request route with unit travel times and genuine onboard loads
(`r0: 1 → 3` load 2, `r1: 2 → 5` load 1 cap 5, `r2: 5 → 6` load 10):
- Base `alg1Schedule` succeeds (`fail? = none`), outputting `wAlg = ![0, 0, 0, 0, 5, 0, 5]`
  (feasible for `(LP2)` and `(LP1)`) with `(LP2)` objective `55`.
- The alternative feasible waiting vector `wOpt = ![0, 0, 5, 0, 0, 5, 0]` satisfies `(LP2)` (and
  its reconstructed schedule satisfies `(LP1)`) with strictly smaller `(LP2)` objective `15 < 55`
  and strictly smaller `(LP1)` weighted excess ride time. -/
theorem alg1_suboptimal_feasible_witness :
    let travel : Fin 6 → ℝ := fun _ ↦ 1
    let service : Fin 7 → ℝ := fun _ ↦ 0
    let Δ₀ : Fin 7 → ℝ := ![0, 0, 0, 0, 5, 5, 10]
    let Θ₀ : Fin 7 → ℝ := ![0, 0, 5, 5, 5, 10, 10]
    let arr : Fin 7 → ℝ := fun k ↦ (k.1 : ℝ) + Δ₀ k
    let dep : Fin 7 → ℝ := fun k ↦ (k.1 : ℝ) + Θ₀ k
    let pickup : Fin 3 → Fin 7 := ![1, 2, 5]
    let dropoff : Fin 3 → Fin 7 := ![3, 5, 6]
    let directTravel : Fin 3 → ℝ := fun r ↦ ((dropoff r).1 : ℝ) - ((pickup r).1 : ℝ)
    let reqLoad : Fin 3 → ℝ := ![2, 1, 10]
    let cap₀ : Fin 3 → ℝ := ![100, 5, 100]
    let maxRide : Fin 3 → ℝ := fun r ↦ directTravel r + cap₀ r
    let step := routeStep travel service
    let Δ := Scheduling.minCumWait arr step
    let Θ := Scheduling.maxCumWait arr dep step
    let cap := rideTimeWaitCap travel service pickup dropoff maxRide
    let L := onboardLoad pickup dropoff reqLoad
    let out := alg1Schedule L Δ Θ pickup dropoff cap
    let wOpt : Fin 7 → ℝ := ![0, 0, 5, 0, 0, 5, 0]
    out.2.2.1 = none ∧
      IsLP2Feasible arr dep service travel pickup dropoff maxRide out.1 ∧
      IsLP2Feasible arr dep service travel pickup dropoff maxRide wOpt ∧
      ∑ j : Fin 7, L j * wOpt j < ∑ j : Fin 7, L j * out.1 j ∧
      weightedExcessRideTime service pickup dropoff directTravel reqLoad
          (Scheduling.scheduleOfWait (arr 0) step wOpt) <
        weightedExcessRideTime service pickup dropoff directTravel reqLoad
          (Scheduling.scheduleOfWait (arr 0) step out.1) := by
  intro travel service Δ₀ Θ₀ arr dep pickup dropoff directTravel reqLoad cap₀ maxRide step Δ Θ
    cap L out wOpt
  have hΔ_mono : Monotone Δ₀ := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | norm_num [Δ₀]
  have hΘ_mono : Monotone Θ₀ := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | norm_num [Θ₀]
  have hΔ_eq : Δ = Δ₀ := funext fun i ↦ minCumWait_unitTravel hΔ_mono (by simp [Δ₀]) i
  have hΘ_eq : Θ = Θ₀ := funext fun i ↦ maxCumWait_unitTravel hΘ_mono (by simp [Δ₀]) i
  have hcap_eq : cap = cap₀ := funext fun r ↦ rideTimeWaitCap_unitTravel pickup dropoff cap₀ r
  have hprec : ∀ r : Fin 3, pickup r < dropoff r := fun r ↦ by fin_cases r <;> decide
  have hwin : ∀ i : Fin 7, Δ i ≤ Θ i := by
    rw [hΔ_eq, hΘ_eq]; intro i; fin_cases i <;> norm_num [Δ₀, Θ₀]
  have hcap_nn : ∀ r : Fin 3, 0 ≤ cap r := by
    rw [hcap_eq]; intro r; fin_cases r <;> norm_num [cap₀]
  have hL : L = ![0, 0, 2, 3, 1, 1, 10] := by
    ext i; dsimp only [L]; rw [onboardLoad_def]
    match i with
    | 0 =>
      have h : activeRequestsAt pickup dropoff 0 = ∅ := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; simp
    | 1 =>
      have h : activeRequestsAt pickup dropoff 1 = ∅ := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; simp
    | 2 =>
      have h : activeRequestsAt pickup dropoff 2 = {0} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; norm_num [reqLoad]
    | 3 =>
      have h : activeRequestsAt pickup dropoff 3 = {0, 1} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num [reqLoad]
    | 4 =>
      have h : activeRequestsAt pickup dropoff 4 = {1} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; norm_num [reqLoad]
    | 5 =>
      have h : activeRequestsAt pickup dropoff 5 = {1} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; norm_num [reqLoad]
    | 6 =>
      have h : activeRequestsAt pickup dropoff 6 = {2} := by
        ext r; fin_cases r <;> simp [mem_activeRequestsAt_iff, pickup, dropoff]
      rw [h]; norm_num [reqLoad]
  set w1 : Fin 7 → ℝ := Function.update (0 : Fin 7 → ℝ) 4 5
  set wAlg : Fin 7 → ℝ := Function.update w1 6 (w1 6 + 5)
  have hcw0 : ∀ i : Fin 7, Scheduling.cumWait (0 : Fin 7 → ℝ) i = 0 := fun i ↦ by
    simp [Scheduling.cumWait_def]
  have hcw_w1 : ∀ i : Fin 7, Scheduling.cumWait w1 i = if (4 : Fin 7) ≤ i then 5 else 0 := by
    intro i; dsimp only [w1]
    have h := Scheduling.cumWait_update_add (0 : Fin 7 → ℝ) 4 5 i
    simp only [Pi.zero_apply, zero_add] at h; rw [h, hcw0, zero_add]
  have hout_eval : out.1 = wAlg ∧ out.2.2.1 = none := by
    dsimp only [out]; rw [alg1Schedule_def, alg1RunFrom_def, hΔ_eq, hΘ_eq, hcap_eq]
    set init : (Fin 7 → ℝ) × Finset (Fin 7) × Option (Fin 7) × ℕ := (0, ∅, none, 0)
    have hst3 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 3 =
        (0, {3, 2, 1, 0}, none, 0) := by
      rw [alg1RunFromState_skip_zero_prefix L Δ₀ Θ₀ pickup dropoff cap₀ 3
        (fun r hr ↦ by fin_cases r <;> simp_all [Δ₀])]
      have hIic : Finset.Iic (3 : Fin 7) = {3, 2, 1, 0} := by decide
      rw [hIic]
    have hst4 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 4 =
        (w1, {4, 3, 2}, none, 3) := by
      change alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init (3 : Fin 6).succ = _
      rw [alg1RunFromState_succ]; simp only [Fin.zero_le, ↓reduceIte]
      change alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 4
        (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 3) = _
      rw [hst3, alg1StageStep_of_none]
      have hshort4 : Scheduling.cumWait (0 : Fin 7 → ℝ) 4 < Δ₀ 4 := by rw [hcw0]; norm_num [Δ₀]
      have hcap0_4 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ 0 4 0 ≤ 0 := by
        have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ 0 4 0)
          (nodeTimeWindowCap_le_of_mem Θ₀ 0 le_rfl (by decide : (0 : Fin 7) ≤ 4))
        rw [hcw0] at h; norm_num [Θ₀] at h; exact h
      have hcap1_4 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ 0 4 1 ≤ 0 := by
        have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ 0 4 1)
          (nodeTimeWindowCap_le_of_mem Θ₀ 0 le_rfl (by decide : (1 : Fin 7) ≤ 4))
        rw [hcw0] at h; norm_num [Θ₀] at h; exact h
      have hcap4_4 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ 0 4 4 = 5 := by
        refine le_antisymm ?_ ?_
        · have h := nodeStepCap_le_shortage Δ₀ Θ₀ pickup dropoff cap₀ 0 4 4
          rw [hcw0] at h; norm_num [Δ₀] at h; exact h
        · rw [nodeStepCap_def]; dsimp only
          have htw : 5 ≤ nodeTimeWindowCap Θ₀ 0 4 4 :=
            (le_nodeTimeWindowCap_iff Θ₀ 0 le_rfl 5).mpr fun r h1 h2 ↦ by
              have hr : r = 4 := le_antisymm h2 h1; subst hr; rw [hcw0]; norm_num [Θ₀]
          split_ifs with hA
          · refine le_min (le_min (by rw [hcw0]; norm_num [Δ₀]) htw)
              ((Finset.le_inf'_iff hA _).mpr fun r _ ↦ ?_)
            rw [rideTimeSlack_apply, hcw0, hcw0]
            match r with
            | 0 => norm_num [cap₀]
            | 1 => norm_num [cap₀]
            | 2 => norm_num [cap₀]
          · exact le_min (by rw [hcw0]; norm_num [Δ₀]) htw
      have hΩ0 : ({4, 3, 2, 1, 0} : Finset (Fin 7)).Nonempty := ⟨0, by decide⟩
      have hp0 : alg1PickNode L hΩ0 = 0 :=
        alg1PickNode_eq_of_unique_min hΩ0 (by decide)
          (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
          (fun k _ _ ↦ Fin.zero_le k)
      have hΩ1 : ({4, 3, 2, 1} : Finset (Fin 7)).Nonempty := ⟨1, by decide⟩
      have hp1 : alg1PickNode L hΩ1 = 1 :=
        alg1PickNode_eq_of_unique_min hΩ1 (by decide)
          (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
          (fun k hk _ ↦ by fin_cases k <;> first | exact absurd hk (by decide) | decide)
      have hΩ2 : ({4, 3, 2} : Finset (Fin 7)).Nonempty := ⟨4, by decide⟩
      have hp2 : alg1PickNode L hΩ2 = 4 :=
        alg1PickNode_eq_of_unique_min hΩ2 (by decide)
          (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
          (fun k hk hle ↦ by
            rw [hL] at hle
            fin_cases k <;> first | decide | exact absurd hk (by decide) | norm_num at hle)
      have her0 : ({4, 3, 2, 1, 0} : Finset (Fin 7)).erase 0 = {4, 3, 2, 1} := by decide
      have her1 : ({4, 3, 2, 1} : Finset (Fin 7)).erase 1 = {4, 3, 2} := by decide
      have hloop :
          alg1InnerLoop L Δ₀ Θ₀ pickup dropoff cap₀ 4 7 (0, {4, 3, 2, 1, 0}, 0) =
            (w1, {4, 3, 2}, 3) := by
        rw [alg1InnerLoop_erase_zero L Δ₀ Θ₀ pickup dropoff cap₀ 4 6 0 {4, 3, 2, 1, 0} 0
          hshort4 hΩ0 hp0 hcap0_4, her0]
        rw [alg1InnerLoop_erase_zero L Δ₀ Θ₀ pickup dropoff cap₀ 4 5 0 {4, 3, 2, 1} 1
          hshort4 hΩ1 hp1 hcap1_4, her1]
        rw [alg1InnerLoop_finish_step L Δ₀ Θ₀ pickup dropoff cap₀ 4 4 0 {4, 3, 2} 2
          hshort4 hΩ2 hp2 le_rfl hcap4_4 (by rw [hcw0]; norm_num [Δ₀])]
        simp [w1]
      change (let res := alg1InnerLoop L Δ₀ Θ₀ pickup dropoff cap₀ 4 7 (0, {4, 3, 2, 1, 0}, 0);
        if Scheduling.cumWait res.1 4 < Δ₀ 4 then (res.1, res.2.1, some 4, res.2.2)
        else (res.1, res.2.1, none, res.2.2)) = _
      rw [hloop]; simp [hcw_w1 4, Δ₀]
    have hst5 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 5 =
        (w1, {5, 4, 3, 2}, none, 3) := by
      change alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init (4 : Fin 6).succ = _
      rw [alg1RunFromState_succ]; simp only [Fin.zero_le, ↓reduceIte]
      change alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 5
        (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 4) = _
      rw [hst4, alg1StageStep_skip (by rw [hcw_w1 5]; norm_num [Δ₀])]
    have hstep6 : alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init (Fin.last 6) =
        alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 6 (w1, {5, 4, 3, 2}, none, 3) := by
      change alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init (5 : Fin 6).succ = _
      rw [alg1RunFromState_succ]; simp only [Fin.zero_le, ↓reduceIte]
      change alg1StageStep L Δ₀ Θ₀ pickup dropoff cap₀ 6
        (alg1RunFromState L Δ₀ Θ₀ pickup dropoff cap₀ 0 init 5) = _
      rw [hst5]
    rw [hstep6, alg1StageStep_of_none]
    have hshort6 : Scheduling.cumWait w1 6 < Δ₀ 6 := by rw [hcw_w1 6]; norm_num [Δ₀]
    have hcap4_6 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ w1 6 4 ≤ 0 := by
      have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ w1 6 4)
        (nodeTimeWindowCap_le_of_mem Θ₀ w1 le_rfl (by decide : (4 : Fin 7) ≤ 6))
      rw [hcw_w1 4] at h; norm_num [Θ₀] at h; exact h
    have hcap5_6 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ w1 6 5 ≤ 0 := by
      have hact : (1 : Fin 3) ∈ activeRequestsAt pickup dropoff 5 := by
        rw [mem_activeRequestsAt_iff]; norm_num [pickup, dropoff]
      have h := nodeStepCap_le_ride Δ₀ Θ₀ pickup dropoff cap₀ w1 6 5 hact
      rw [rideTimeSlack_apply] at h
      change nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ w1 6 5 ≤
        cap₀ 1 - (Scheduling.cumWait w1 5 - Scheduling.cumWait w1 2) at h
      rw [hcw_w1 5, hcw_w1 2] at h; norm_num [cap₀] at h; exact h
    have hcap2_6 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ w1 6 2 ≤ 0 := by
      have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ w1 6 2)
        (nodeTimeWindowCap_le_of_mem Θ₀ w1 (by decide : (2 : Fin 7) ≤ 4)
          (by decide : (4 : Fin 7) ≤ 6))
      rw [hcw_w1 4] at h; norm_num [Θ₀] at h; exact h
    have hcap3_6 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ w1 6 3 ≤ 0 := by
      have h := le_trans (nodeStepCap_le_tw Δ₀ Θ₀ pickup dropoff cap₀ w1 6 3)
        (nodeTimeWindowCap_le_of_mem Θ₀ w1 (by decide : (3 : Fin 7) ≤ 4)
          (by decide : (4 : Fin 7) ≤ 6))
      rw [hcw_w1 4] at h; norm_num [Θ₀] at h; exact h
    have hcap6_6 : nodeStepCap Δ₀ Θ₀ pickup dropoff cap₀ w1 6 6 = 5 := by
      refine le_antisymm ?_ ?_
      · have h := nodeStepCap_le_shortage Δ₀ Θ₀ pickup dropoff cap₀ w1 6 6
        rw [hcw_w1 6] at h; norm_num [Δ₀] at h; exact h
      · rw [nodeStepCap_def]; dsimp only
        have htw : 5 ≤ nodeTimeWindowCap Θ₀ w1 6 6 :=
          (le_nodeTimeWindowCap_iff Θ₀ w1 le_rfl 5).mpr fun r h1 h2 ↦ by
            have hr : r = 6 := le_antisymm h2 h1; subst hr; rw [hcw_w1 6]; norm_num [Θ₀]
        split_ifs with hA
        · refine le_min (le_min (by rw [hcw_w1 6]; norm_num [Δ₀]) htw)
            ((Finset.le_inf'_iff hA _).mpr fun r hr ↦ ?_)
          rw [mem_activeRequestsAt_iff] at hr; rw [rideTimeSlack_apply]
          match r with
          | 0 => exact absurd hr.2 (by decide)
          | 1 => exact absurd hr.2 (by decide)
          | 2 =>
            change 5 ≤ cap₀ 2 - (Scheduling.cumWait w1 6 - Scheduling.cumWait w1 5)
            rw [hcw_w1 6, hcw_w1 5]; norm_num [cap₀]
        · exact le_min (by rw [hcw_w1 6]; norm_num [Δ₀]) htw
    have hΩa : ({6, 5, 4, 3, 2} : Finset (Fin 7)).Nonempty := ⟨4, by decide⟩
    have hpa : alg1PickNode L hΩa = 4 :=
      alg1PickNode_eq_of_unique_min hΩa (by decide)
        (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
        (fun k hk hle ↦ by
          rw [hL] at hle
          fin_cases k <;> first | decide | exact absurd hk (by decide) | norm_num at hle)
    have hΩb : ({6, 5, 3, 2} : Finset (Fin 7)).Nonempty := ⟨5, by decide⟩
    have hpb : alg1PickNode L hΩb = 5 :=
      alg1PickNode_eq_of_unique_min hΩb (by decide)
        (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
        (fun k hk hle ↦ by
          rw [hL] at hle
          fin_cases k <;> first | decide | exact absurd hk (by decide) | norm_num at hle)
    have hΩc : ({6, 3, 2} : Finset (Fin 7)).Nonempty := ⟨2, by decide⟩
    have hpc : alg1PickNode L hΩc = 2 :=
      alg1PickNode_eq_of_unique_min hΩc (by decide)
        (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
        (fun k hk _ ↦ by fin_cases k <;> first | decide | exact absurd hk (by decide))
    have hΩd : ({6, 3} : Finset (Fin 7)).Nonempty := ⟨3, by decide⟩
    have hpd : alg1PickNode L hΩd = 3 :=
      alg1PickNode_eq_of_unique_min hΩd (by decide)
        (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
        (fun k hk _ ↦ by fin_cases k <;> first | decide | exact absurd hk (by decide))
    have hΩe : ({6} : Finset (Fin 7)).Nonempty := ⟨6, by decide⟩
    have hpe : alg1PickNode L hΩe = 6 :=
      alg1PickNode_eq_of_unique_min hΩe (by decide)
        (fun k hk ↦ by rw [hL]; fin_cases k <;> first | exact absurd hk (by decide) | norm_num)
        (fun k hk _ ↦ by fin_cases k <;> first | exact absurd hk (by decide) | decide)
    have hera : ({6, 5, 4, 3, 2} : Finset (Fin 7)).erase 4 = {6, 5, 3, 2} := by decide
    have herb : ({6, 5, 3, 2} : Finset (Fin 7)).erase 5 = {6, 3, 2} := by decide
    have herc : ({6, 3, 2} : Finset (Fin 7)).erase 2 = {6, 3} := by decide
    have herd : ({6, 3} : Finset (Fin 7)).erase 3 = {6} := by decide
    have hloop :
        alg1InnerLoop L Δ₀ Θ₀ pickup dropoff cap₀ 6 7 (w1, {6, 5, 4, 3, 2}, 3) =
          (wAlg, {6}, 8) := by
      rw [alg1InnerLoop_erase_zero L Δ₀ Θ₀ pickup dropoff cap₀ 6 6 w1 {6, 5, 4, 3, 2} 3
        hshort6 hΩa hpa hcap4_6, hera]
      rw [alg1InnerLoop_erase_zero L Δ₀ Θ₀ pickup dropoff cap₀ 6 5 w1 {6, 5, 3, 2} 4
        hshort6 hΩb hpb hcap5_6, herb]
      rw [alg1InnerLoop_erase_zero L Δ₀ Θ₀ pickup dropoff cap₀ 6 4 w1 {6, 3, 2} 5
        hshort6 hΩc hpc hcap2_6, herc]
      rw [alg1InnerLoop_erase_zero L Δ₀ Θ₀ pickup dropoff cap₀ 6 3 w1 {6, 3} 6
        hshort6 hΩd hpd hcap3_6, herd]
      rw [alg1InnerLoop_finish_step L Δ₀ Θ₀ pickup dropoff cap₀ 6 2 w1 {6} 7
        hshort6 hΩe hpe le_rfl hcap6_6 (by rw [hcw_w1 6]; norm_num [Δ₀])]
    change (let res := alg1InnerLoop L Δ₀ Θ₀ pickup dropoff cap₀ 6 7 (w1, {6, 5, 4, 3, 2}, 3);
      (if Scheduling.cumWait res.1 6 < Δ₀ 6 then (res.1, res.2.1, some 6, res.2.2)
        else (res.1, res.2.1, none, res.2.2)).1 = wAlg ∧
      (if Scheduling.cumWait res.1 6 < Δ₀ 6 then (res.1, res.2.1, some 6, res.2.2)
        else (res.1, res.2.1, none, res.2.2)).2.2.1 = none)
    rw [hloop]
    have hcw_alg6 : Scheduling.cumWait wAlg 6 = 10 := by
      dsimp only [wAlg]; rw [Scheduling.cumWait_update_add, hcw_w1 6]; norm_num
    simp [hcw_alg6, Δ₀]
  have hlp2_alg : IsLP2Feasible arr dep service travel pickup dropoff maxRide out.1 :=
    (alg1Schedule_sound (L := L) hprec hwin hcap_nn hout_eval.2).1
  have hlp2_opt : IsLP2Feasible arr dep service travel pickup dropoff maxRide wOpt := by
    rw [isLP2Feasible_iff]
    obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := cumWait_fin7 wOpt
    refine ⟨?_, fun r ↦ ?_⟩
    · rw [Scheduling.isPrefixWaitFeasible_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num [wOpt], fun i ↦ ?_⟩
      change Δ i ≤ Scheduling.cumWait wOpt i ∧ Scheduling.cumWait wOpt i ≤ Θ i
      rw [hΔ_eq, hΘ_eq]
      match i with
      | 0 => rw [c0]; norm_num [wOpt, Δ₀, Θ₀]
      | 1 => rw [c1]; norm_num [wOpt, Δ₀, Θ₀]
      | 2 => rw [c2]; norm_num [wOpt, Δ₀, Θ₀]
      | 3 => rw [c3]; norm_num [wOpt, Δ₀, Θ₀]
      | 4 => rw [c4]; norm_num [wOpt, Δ₀, Θ₀]
      | 5 => rw [c5]; norm_num [wOpt, Δ₀, Θ₀]
      | 6 => rw [c6]; norm_num [wOpt, Δ₀, Θ₀]
    · change Scheduling.cumWait wOpt (dropoff r) - Scheduling.cumWait wOpt (pickup r) ≤ cap r
      rw [hcap_eq]
      match r with
      | 0 => change Scheduling.cumWait wOpt 3 - Scheduling.cumWait wOpt 1 ≤ cap₀ 0
             rw [c3, c1]; norm_num [wOpt, cap₀]
      | 1 => change Scheduling.cumWait wOpt 5 - Scheduling.cumWait wOpt 2 ≤ cap₀ 1
             rw [c5, c2]; norm_num [wOpt, cap₀]
      | 2 => change Scheduling.cumWait wOpt 6 - Scheduling.cumWait wOpt 5 ≤ cap₀ 2
             rw [c6, c5]; norm_num [wOpt, cap₀]
  have hcost_lt : ∑ j : Fin 7, L j * wOpt j < ∑ j : Fin 7, L j * out.1 j := by
    rw [hout_eval.1, hL, Fin.sum_univ_seven, Fin.sum_univ_seven]
    dsimp only [wAlg, w1, wOpt]
    norm_num [Function.update]
  have hlp1_lt :
      weightedExcessRideTime service pickup dropoff directTravel reqLoad
          (Scheduling.scheduleOfWait (arr 0) step wOpt) <
        weightedExcessRideTime service pickup dropoff directTravel reqLoad
          (Scheduling.scheduleOfWait (arr 0) step out.1) := by
    rw [weightedExcessRideTime_scheduleOfWait (arr 0) service travel pickup dropoff directTravel
        reqLoad wOpt hprec,
      weightedExcessRideTime_scheduleOfWait (arr 0) service travel pickup dropoff directTravel
        reqLoad out.1 hprec]
    linarith [hcost_lt]
  exact ⟨hout_eval.2, hlp2_alg, hlp2_opt, hcost_lt, hlp1_lt⟩

end SuboptimalFeasibleWitness

end Papers.arxiv_2211_07347
