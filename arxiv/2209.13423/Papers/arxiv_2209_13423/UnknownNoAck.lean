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
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Unknown Contention without Acknowledgments (`SPoRD`)

This module formalizes Subsection 4.1 and Theorem 1.3 of De Marco, Kowalski, and Stachowiak
(`arXiv:2209.13423v1`) on deterministic
non-adaptive contention resolution without acknowledgments (`no-ack`) when the contention size `k`
is unknown, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_13423.spordNumPhases`, `Papers.arxiv_2209_13423.SpordCoord`,
  `Papers.arxiv_2209_13423.SpordArray`, `Papers.arxiv_2209_13423.spordSchedule`:
  Algorithm 2 schedule representation of duration
  `16 * N ^ 2 * T`.
* `Papers.arxiv_2209_13423.spordPhaseProb`, `Papers.arxiv_2209_13423.spordLocalProb`,
  `Papers.arxiv_2209_13423.spordCumProb`, `Papers.arxiv_2209_13423.spordRelativeSigma`,
  `Papers.arxiv_2209_13423.spordCoordProb`, `Papers.arxiv_2209_13423.spordProb`:
  Definition 4.1 random schedule distribution and relative load `σ(r)`.
* `Papers.arxiv_2209_13423.spord_single_round_success_prob_gt` (Lemma 4.1),
  `Papers.arxiv_2209_13423.spordCumProb_lt_two_sqrt` (Lemma 4.2),
  `Papers.arxiv_2209_13423.sum_spordRelativeSigma_le`,
  `Papers.arxiv_2209_13423.card_spord_rounds_sigma_lt_one_ge` (Lemma 4.3).
* `Papers.arxiv_2209_13423.spord_station_success_prob_ge` (Lemma 4.4): genuine product-measure
  lower bound `1 - N ^ (- b * k / 2) ≤ spordProb (...)` on station success within `16 * k ^ 2 * T`
  local rounds.
* `Papers.arxiv_2209_13423.spord_union_bound_lt_one`,
  `Papers.arxiv_2209_13423.exists_spord_schedule_unknown_contention_noAck` (Theorem 1.3),
  `Papers.arxiv_2209_13423.exists_spord_schedule_channelUtilization_ge`: deterministic `SPoRD`
  schedule existence with universal constant `b > 0` and channel utilization `Ω(1 / (k * log N))`.

## Source correspondence

* `\label{alg:non-adaptive}`, `\label{protocol}`: `spordNumPhases`, `SpordCoord`, `SpordArray`,
  `spordSchedule`, `hasDuration_spordSchedule`.
* `\label{sched}`, `\label{sum_v}`: `spordPhaseProb`, `spordLocalProb`, `spordCumProb`,
  `spordRelativeSigma`, `spordCoordProb`, `spordProb`.
* `\label{success}`, `\label{derand}`:
  `spord_single_round_success_prob_gt`, `spordCumProb_lt_two_sqrt`,
  `card_spord_rounds_sigma_lt_one_ge`, `spord_station_success_prob_ge`,
  `spord_union_bound_lt_one`, `exists_spord_schedule_unknown_contention_noAck`,
  `exists_spord_schedule_channelUtilization_ge`.

## Formalization Notes

* Algorithm 2 (`\label{alg:non-adaptive}`, line 1944) writes local round `i * T + j` for 1-indexed
  phase `i ≥ 1` and intra-phase round `j ∈ {1, ..., T}`, whereas the prose (line 1912) defines the
  `j`-th round of phase `i` as `(i - 1) * T + j`; `spordSchedule` follows `(i - 1) * T + j` so
  phase `1`, round `1` maps to local clock round `1`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Algorithm 2 (`SPoRD`) and Definition 4.1 random schedule distribution -/

/-- The total number of phases `16 * N ^ 2` in Protocol `SPoRD` (Algorithm 2). -/
def spordNumPhases (N : ℕ) : ℕ := 16 * N ^ 2

theorem spordNumPhases_def (N : ℕ) : spordNumPhases N = 16 * N ^ 2 := by rfl

@[simp, grind =]
theorem spordNumPhases_zero : spordNumPhases 0 = 0 := by simp [spordNumPhases]

/-- Positivity of `spordNumPhases N` when `0 < N`. -/
theorem spordNumPhases_pos {N : ℕ} (hN : 0 < N) : 0 < spordNumPhases N := by
  rw [spordNumPhases_def]; positivity

/-- Coordinate index `(v, i, j)` for a station `v : Fin N`, 0-indexed phase
`i : Fin (spordNumPhases N)`, and intra-phase round `j : Fin T` in Protocol `SPoRD`. -/
abbrev SpordCoord (N T : ℕ) : Type := Fin N × Fin (spordNumPhases N) × Fin T

/-- Binary schedule array `S_{v, i, j}` for Protocol `SPoRD` with `N` stations, `16 * N ^ 2`
phases, and phase length `T`. -/
abbrev SpordArray (N T : ℕ) : Type := SpordCoord N T → Bool

/-- Deterministic local-clock schedule `Schedule N` induced by `S : SpordArray N T`: for 1-indexed
phase `i ∈ {1, ..., 16 * N ^ 2}` and intra-phase round `j ∈ {1, ..., T}`, local clock round
`r = (i - 1) * T + j` transmits if and only if `S (v, ⟨i - 1, _⟩, ⟨j - 1, _⟩) = true`. -/
def spordSchedule {N T : ℕ} (S : SpordArray N T) : Schedule N :=
  fun v r ↦
    if hT : 0 < T then
      if _hr : 1 ≤ r then
        if hi : (r - 1) / T < spordNumPhases N then
          S (v, ⟨(r - 1) / T, hi⟩, ⟨(r - 1) % T, Nat.mod_lt _ hT⟩)
        else false
      else false
    else false

theorem spordSchedule_def {N T : ℕ} (S : SpordArray N T) (v : Fin N) (r : ℕ) :
    spordSchedule S v r =
      if hT : 0 < T then
        if _hr : 1 ≤ r then
          if hi : (r - 1) / T < spordNumPhases N then
            S (v, ⟨(r - 1) / T, hi⟩, ⟨(r - 1) % T, Nat.mod_lt _ hT⟩)
          else false
        else false
      else false := by rfl

@[simp, grind =]
theorem spordSchedule_zero_right {N T : ℕ} (S : SpordArray N T) (v : Fin N) :
    spordSchedule S v 0 = false := by simp [spordSchedule]

@[simp, grind =]
theorem spordSchedule_zero_T {N : ℕ} (S : SpordArray N 0) (v : Fin N) (r : ℕ) :
    spordSchedule S v r = false := by simp [spordSchedule]

@[simp, grind =]
theorem spordSchedule_phase_round {N T : ℕ} (S : SpordArray N T) (v : Fin N)
    (i : Fin (spordNumPhases N)) (j : Fin T) :
    spordSchedule S v (i.1 * T + j.1 + 1) = S (v, i, j) := by
  have hT : 0 < T := Nat.zero_lt_of_lt j.2
  have hdiv : (i.1 * T + j.1) / T = i.1 := by
    rw [Nat.mul_comm i.1 T, Nat.mul_add_div hT, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
  have hmod : (i.1 * T + j.1) % T = j.1 := by
    rw [Nat.mul_comm i.1 T, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  simp [spordSchedule, hT, hdiv, hmod, i.2]

/-- Evaluation of `spordSchedule` at 1-indexed phase `i` and intra-phase round `j`. -/
theorem spordSchedule_one_indexed {N T : ℕ} (S : SpordArray N T) (v : Fin N) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ spordNumPhases N) (hj1 : 1 ≤ j) (hj2 : j ≤ T) :
    spordSchedule S v ((i - 1) * T + j) = S (v, ⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩) := by
  rw [show (i - 1) * T + j = (i - 1) * T + (j - 1) + 1 by omega]
  exact spordSchedule_phase_round S v ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩

/-- Every schedule `spordSchedule S` has finite duration `spordNumPhases N * T`. -/
theorem hasDuration_spordSchedule {N T : ℕ} (S : SpordArray N T) :
    HasDuration (spordSchedule S) (spordNumPhases N * T) := by
  rw [HasDuration_def]
  intro v r hr
  rw [spordSchedule_def]
  split_ifs with hT hr1 hi
  · exfalso
    have hlt : r - 1 < spordNumPhases N * T := (Nat.div_lt_iff_lt_mul hT).mp hi
    omega
  · rfl
  · rfl
  · rfl

/-- Phase transmission probability in Definition 4.1: `1 / 2` for phases
`1 ≤ i ≤ 3`, `1 / √i` for phases `i ≥ 4`, and `0` at `i = 0`. -/
noncomputable def spordPhaseProb (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ 3 then 1 / 2 else 1 / Real.sqrt (i : ℝ)

theorem spordPhaseProb_def (i : ℕ) :
    spordPhaseProb i = if i = 0 then 0 else if i ≤ 3 then 1 / 2 else 1 / Real.sqrt (i : ℝ) := by
  rfl

@[simp, grind =]
theorem spordPhaseProb_zero : spordPhaseProb 0 = 0 := by simp [spordPhaseProb]

/-- In phases `1 ≤ i ≤ 3`, `spordPhaseProb i = 1 / 2`. -/
theorem spordPhaseProb_of_le_three {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    spordPhaseProb i = 1 / 2 := by
  have hi0 : i ≠ 0 := by omega
  simp [spordPhaseProb, hi0, hi3]

/-- In phases `i ≥ 4`, `spordPhaseProb i = 1 / √i`. -/
theorem spordPhaseProb_of_four_le {i : ℕ} (hi : 4 ≤ i) :
    spordPhaseProb i = 1 / Real.sqrt (i : ℝ) := by
  have hi0 : i ≠ 0 := by omega
  have hi3 : ¬ i ≤ 3 := by omega
  simp [spordPhaseProb, hi0, hi3]

/-- For every phase `i ≥ 1`, `spordPhaseProb i = min (1 / 2) (1 / √i)`. -/
theorem spordPhaseProb_eq_min {i : ℕ} (hi : 1 ≤ i) :
    spordPhaseProb i = min (1 / 2) (1 / Real.sqrt (i : ℝ)) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hi3 : i ≤ 3
  · rw [spordPhaseProb_of_le_three hi hi3, eq_comm, min_eq_left_iff]
    have hle : Real.sqrt (i : ℝ) ≤ 2 :=
      hsqrt4 ▸ Real.sqrt_le_sqrt (by exact_mod_cast (by omega : i ≤ 4))
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hle
  · have hi4 : 4 ≤ i := by omega
    rw [spordPhaseProb_of_four_le hi4, eq_comm, min_eq_right_iff]
    have hge : (2 : ℝ) ≤ Real.sqrt (i : ℝ) :=
      hsqrt4 ▸ Real.sqrt_le_sqrt (by exact_mod_cast hi4)
    exact one_div_le_one_div_of_le (by norm_num) hge

/-- Nonnegativity of `spordPhaseProb`. -/
theorem spordPhaseProb_nonneg (i : ℕ) : 0 ≤ spordPhaseProb i := by
  by_cases hi0 : i = 0
  · simp [hi0]
  · by_cases hi3 : i ≤ 3
    · simp [spordPhaseProb, hi0, hi3]
    · simp only [spordPhaseProb, hi0, hi3, ↓reduceIte]; positivity

/-- Positivity of `spordPhaseProb i` for `i ≥ 1`. -/
theorem spordPhaseProb_pos {i : ℕ} (hi : 1 ≤ i) : 0 < spordPhaseProb i := by
  by_cases hi3 : i ≤ 3
  · rw [spordPhaseProb_of_le_three hi hi3]; norm_num
  · rw [spordPhaseProb_of_four_le (by omega)]
    have hipos : (0 : ℝ) < (i : ℝ) := by positivity
    positivity

/-- Upper bound `spordPhaseProb i ≤ 1 / 2`. -/
theorem spordPhaseProb_le_half (i : ℕ) : spordPhaseProb i ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [spordPhaseProb_eq_min hi]; exact min_le_left _ _

/-- Antotonicity of `spordPhaseProb` on `[1, ∞)`. -/
theorem spordPhaseProb_antitone :
    ∀ ⦃i₁ i₂ : ℕ⦄, 1 ≤ i₁ → i₁ ≤ i₂ → spordPhaseProb i₂ ≤ spordPhaseProb i₁ := by
  intro i₁ i₂ hi₁ hle
  rw [spordPhaseProb_eq_min hi₁, spordPhaseProb_eq_min (hi₁.trans hle)]
  exact min_le_min_left (1 / 2) (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast hle)))

/-- Local-round transmission probability `p(r)` in Protocol `SPoRD` with phase length `T`. -/
noncomputable def spordLocalProb (T r : ℕ) : ℝ :=
  if r = 0 ∨ T = 0 then 0 else spordPhaseProb ((r - 1) / T + 1)

theorem spordLocalProb_def (T r : ℕ) :
    spordLocalProb T r = if r = 0 ∨ T = 0 then 0 else spordPhaseProb ((r - 1) / T + 1) := by rfl

@[simp, grind =]
theorem spordLocalProb_zero_right (T : ℕ) : spordLocalProb T 0 = 0 := by simp [spordLocalProb]

@[simp, grind =]
theorem spordLocalProb_zero_left (r : ℕ) : spordLocalProb 0 r = 0 := by simp [spordLocalProb]

/-- Value of `spordLocalProb T r` for `T ≥ 1` and `r ≥ 1`. -/
theorem spordLocalProb_of_pos {T r : ℕ} (hT : 1 ≤ T) (hr : 1 ≤ r) :
    spordLocalProb T r = spordPhaseProb ((r - 1) / T + 1) := by
  have hne : ¬ (r = 0 ∨ T = 0) := by omega
  simp [spordLocalProb, hne]

/-- Nonnegativity of `spordLocalProb`. -/
theorem spordLocalProb_nonneg (T r : ℕ) : 0 ≤ spordLocalProb T r := by
  by_cases h : r = 0 ∨ T = 0
  · simp [spordLocalProb, h]
  · simp only [spordLocalProb, h, ↓reduceIte]; exact spordPhaseProb_nonneg _

/-- Positivity of `spordLocalProb T r` for `T ≥ 1` and `r ≥ 1`. -/
theorem spordLocalProb_pos {T r : ℕ} (hT : 1 ≤ T) (hr : 1 ≤ r) : 0 < spordLocalProb T r := by
  rw [spordLocalProb_of_pos hT hr]; exact spordPhaseProb_pos (Nat.le_add_left 1 _)

/-- Upper bound `spordLocalProb T r ≤ 1 / 2`. -/
theorem spordLocalProb_le_half (T r : ℕ) : spordLocalProb T r ≤ 1 / 2 := by
  by_cases h : r = 0 ∨ T = 0
  · simp [spordLocalProb, h]
  · simp only [spordLocalProb, h, ↓reduceIte]; exact spordPhaseProb_le_half _

/-- Antotonicity of `spordLocalProb T` on `[1, ∞)` when `T ≥ 1`. -/
theorem spordLocalProb_antitone {T r₁ r₂ : ℕ} (hT : 1 ≤ T) (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) :
    spordLocalProb T r₂ ≤ spordLocalProb T r₁ := by
  rw [spordLocalProb_of_pos hT hr₁, spordLocalProb_of_pos hT (hr₁.trans hr)]
  exact spordPhaseProb_antitone (Nat.le_add_left 1 _)
    (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1)

/-- At the end of phase `16 * k ^ 2`, `spordLocalProb T (16 * k ^ 2 * T) = 1 / (4 * k)`. -/
theorem spordLocalProb_last_phase {T k : ℕ} (hT : 1 ≤ T) (hk : 1 ≤ k) :
    spordLocalProb T (16 * k ^ 2 * T) = 1 / (4 * (k : ℝ)) := by
  have hr : 1 ≤ 16 * k ^ 2 * T := by nlinarith
  have h1 : 1 ≤ 16 * k ^ 2 := by nlinarith
  rw [spordLocalProb_of_pos hT hr]
  have hsplit : 16 * k ^ 2 * T - 1 = T * (16 * k ^ 2 - 1) + (T - 1) := by zify [hT, h1, hr]; ring
  have hphase : (16 * k ^ 2 * T - 1) / T + 1 = 16 * k ^ 2 := by
    rw [hsplit, Nat.mul_add_div (by omega),
      Nat.div_eq_zero_iff.mpr (Or.inr (by omega : T - 1 < T)), add_zero, Nat.sub_add_cancel h1]
  rw [hphase, spordPhaseProb_of_four_le (by nlinarith)]
  have hsq : ((16 * k ^ 2 : ℕ) : ℝ) = (4 * (k : ℝ)) ^ 2 := by push_cast; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Cumulative transmission probability `s(r) = ∑_{u = 1}^r p(u)` up to local round `r`. -/
noncomputable def spordCumProb (T r : ℕ) : ℝ := ∑ u ∈ Finset.Icc 1 r, spordLocalProb T u

theorem spordCumProb_def (T r : ℕ) :
    spordCumProb T r = ∑ u ∈ Finset.Icc 1 r, spordLocalProb T u := by rfl

@[simp, grind =]
theorem spordCumProb_zero (T : ℕ) : spordCumProb T 0 = 0 := by simp [spordCumProb]

/-- Nonnegativity of `spordCumProb`. -/
theorem spordCumProb_nonneg (T r : ℕ) : 0 ≤ spordCumProb T r :=
  Finset.sum_nonneg fun u _ ↦ spordLocalProb_nonneg T u

/-- Relative active transmission probability sum `σ(r)` at round `r` of station `v`'s local clock
(global round `t = W.wakeTime v + r - 1`) in Protocol `SPoRD` (Equation `(\ref{sum_v})`). -/
noncomputable def spordRelativeSigma {N : ℕ} (W : WakeUpPattern N) (T : ℕ) (v : Fin N)
    (r : ℕ) : ℝ :=
  ∑ w ∈ W.active.filter (fun w ↦ W.wakeTime w ≤ W.wakeTime v + r - 1),
    spordLocalProb T ((W.wakeTime v + r - 1) - W.wakeTime w + 1)

theorem spordRelativeSigma_def {N : ℕ} (W : WakeUpPattern N) (T : ℕ) (v : Fin N) (r : ℕ) :
    spordRelativeSigma W T v r =
      ∑ w ∈ W.active.filter (fun w ↦ W.wakeTime w ≤ W.wakeTime v + r - 1),
        spordLocalProb T ((W.wakeTime v + r - 1) - W.wakeTime w + 1) := by rfl

/-- Nonnegativity of `spordRelativeSigma`. -/
theorem spordRelativeSigma_nonneg {N : ℕ} (W : WakeUpPattern N) (T : ℕ) (v : Fin N) (r : ℕ) :
    0 ≤ spordRelativeSigma W T v r :=
  Finset.sum_nonneg fun _ _ ↦ spordLocalProb_nonneg T _

/-- Identification of `spordRelativeSigma` with `roundSigma`. -/
theorem spordRelativeSigma_eq_roundSigma {N : ℕ} (W : WakeUpPattern N) (T : ℕ) (v : Fin N)
    (r : ℕ) :
    spordRelativeSigma W T v r =
      roundSigma (W.active.filter fun w ↦ W.wakeTime w ≤ W.wakeTime v + r - 1)
        (fun w ↦ spordLocalProb T (W.localRound w (W.wakeTime v + r - 1))) := by
  simp [spordRelativeSigma, roundSigma_def, WakeUpPattern.localRound_def]

/-- Coordinate Bernoulli parameter `Pr(S_{v, i, j} = 1) = spordPhaseProb (i + 1)` from
Definition 4.1. -/
noncomputable def spordCoordProb (N T : ℕ) : SpordCoord N T → ℝ :=
  fun c ↦ spordPhaseProb (c.2.1.1 + 1)

theorem spordCoordProb_def (N T : ℕ) :
    spordCoordProb N T = fun c ↦ spordPhaseProb (c.2.1.1 + 1) := by rfl

@[simp, grind =]
theorem spordCoordProb_apply {N T : ℕ} (c : SpordCoord N T) :
    spordCoordProb N T c = spordPhaseProb (c.2.1.1 + 1) := by rfl

private lemma spordCoordProb_nonneg {N T : ℕ} (c : SpordCoord N T) :
    0 ≤ spordCoordProb N T c := spordPhaseProb_nonneg _

private lemma spordCoordProb_le_one {N T : ℕ} (c : SpordCoord N T) :
    spordCoordProb N T c ≤ 1 := (spordPhaseProb_le_half _).trans (by norm_num)

/-- Probability of a decidable schedule event `E : SpordArray N T → Prop` under the product
Bernoulli distribution of Definition 4.1. -/
noncomputable def spordProb {N T : ℕ} (E : SpordArray N T → Prop) [DecidablePred E] : ℝ :=
  prodProb (spordCoordProb N T) E

theorem spordProb_def {N T : ℕ} (E : SpordArray N T → Prop) [DecidablePred E] :
    spordProb E = prodProb (spordCoordProb N T) E := by rfl

/-! ### Lemmas 4.1–4.3: single-round success, cumulative rate, and good-round density -/

/-- **Lemma 4.1**: For any active station `v ∈ W.active` and local round
`r ≥ 1` (`T ≥ 1`), the single-round success probability of `v` at global round
`t = W.wakeTime v + r - 1` under `spordLocalProb T` is strictly larger than
`p(r) * 4^{-σ(r)} = spordLocalProb T r * (1 / 4) ^ (spordRelativeSigma W T v r)`. -/
theorem spord_single_round_success_prob_gt {N : ℕ} (W : WakeUpPattern N) {T r : ℕ} {v : Fin N}
    (hv : v ∈ W.active) (hT : 1 ≤ T) (hr : 1 ≤ r) :
    spordLocalProb T r * (1 / 4 : ℝ) ^ (spordRelativeSigma W T v r) <
      stationRoundSuccessProb
        (W.active.filter fun w ↦ W.wakeTime w ≤ W.wakeTime v + r - 1)
        (fun w ↦ spordLocalProb T (W.localRound w (W.wakeTime v + r - 1))) v := by
  have hv_mem : v ∈ W.active.filter (fun w ↦ W.wakeTime w ≤ W.wakeTime v + r - 1) :=
    Finset.mem_filter.mpr ⟨hv, by omega⟩
  have hlr : W.localRound v (W.wakeTime v + r - 1) = r := by
    rw [WakeUpPattern.localRound_def]; omega
  have hprob_v :
      spordLocalProb T r = spordLocalProb T (W.localRound v (W.wakeTime v + r - 1)) := by rw [hlr]
  rw [spordRelativeSigma_eq_roundSigma, hprob_v]
  refine stationRoundSuccessProb_gt
    (p := fun w ↦ spordLocalProb T (W.localRound w (W.wakeTime v + r - 1)))
    hv_mem ?_ (fun _ _ ↦ spordLocalProb_nonneg T _) (fun _ _ ↦ spordLocalProb_le_half T _)
  rw [hlr]; exact spordLocalProb_pos hT hr

private lemma spordCumProb_eq_half_mul_of_le_three_mul {T r : ℕ} (hT : 1 ≤ T)
    (hr3 : r ≤ 3 * T) : spordCumProb T r = (r : ℝ) / 2 := by
  rw [spordCumProb_def]
  have hterm : ∀ u ∈ Finset.Icc 1 r, spordLocalProb T u = (1 / 2 : ℝ) := fun u hu ↦ by
    rw [Finset.mem_Icc] at hu
    rw [spordLocalProb_of_pos hT hu.1]
    have hdiv : (u - 1) / T ≤ 2 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    exact spordPhaseProb_of_le_three (Nat.le_add_left 1 _) (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]
  simp [div_eq_mul_inv]

private lemma spordCumProb_le_aux {T : ℕ} (hT : 1 ≤ T) :
    ∀ d : ℕ,
      spordCumProb T (3 * T + d) ≤
        (3 / 2 - 2 * Real.sqrt 3) * (T : ℝ) +
          2 * Real.sqrt (((3 * T + d : ℕ) : ℝ) * (T : ℝ))
  | 0 => by
    rw [add_zero, spordCumProb_eq_half_mul_of_le_three_mul hT le_rfl]
    have hEq : ((3 * T : ℕ) : ℝ) * (T : ℝ) = 3 * (T : ℝ) ^ 2 := by push_cast; ring
    rw [hEq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; push_cast; linarith
  | d + 1 => by
    set r := 3 * T + d
    have hr_ge : 3 * T ≤ r := Nat.le_add_right (3 * T) d
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcum : spordCumProb T (r + 1) = spordCumProb T r + spordLocalProb T (r + 1) := by
      rw [spordCumProb_def, spordCumProb_def, hsplit,
        Finset.sum_insert (by simp : r + 1 ∉ Finset.Icc 1 r), add_comm]
    rw [show 3 * T + (d + 1) = r + 1 by omega, hcum]
    set i := r / T + 1
    have hi4 : 4 ≤ i := by
      have h3 : 3 ≤ r / T := (Nat.le_div_iff_mul_le (by omega)).mpr hr_ge
      omega
    rw [spordLocalProb_of_pos hT (by omega), Nat.add_sub_cancel, spordPhaseProb_of_four_le hi4]
    set a := Real.sqrt (((r + 1 : ℕ) : ℝ) * (T : ℝ))
    set b := Real.sqrt ((r : ℝ) * (T : ℝ))
    have ha_sq : a ^ 2 = ((r + 1 : ℕ) : ℝ) * (T : ℝ) := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = (r : ℝ) * (T : ℝ) := Real.sq_sqrt (by positivity)
    have hba : b ≤ a := Real.sqrt_le_sqrt (by gcongr; exact_mod_cast Nat.le_succ r)
    have hr_lt : r + 1 ≤ i * T := by
      have hdiv_mod := Nat.div_add_mod r T
      have hmod : r % T < T := Nat.mod_lt r (by omega)
      dsimp [i]; nlinarith
    have ha_le : a ≤ Real.sqrt (i : ℝ) * (T : ℝ) := by
      have hsq_le : a ^ 2 ≤ (Real.sqrt (i : ℝ) * (T : ℝ)) ^ 2 := by
        rw [ha_sq, mul_pow, Real.sq_sqrt (by positivity)]
        have hcast : ((r + 1 : ℕ) : ℝ) ≤ (i : ℝ) * (T : ℝ) := by exact_mod_cast hr_lt
        nlinarith [show (0 : ℝ) ≤ (T : ℝ) by positivity]
      exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    have hdiff_sq : (a + b) * (a - b) = (T : ℝ) := by
      calc (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring
        _ = ((r + 1 : ℕ) : ℝ) * (T : ℝ) - (r : ℝ) * (T : ℝ) := by rw [ha_sq, hb_sq]
        _ = (T : ℝ) := by push_cast; ring
    have hstep_mul : (T : ℝ) ≤ 2 * Real.sqrt (i : ℝ) * (T : ℝ) * (a - b) := by
      calc (T : ℝ) = (a + b) * (a - b) := hdiff_sq.symm
        _ ≤ (2 * (Real.sqrt (i : ℝ) * (T : ℝ))) * (a - b) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg ((r : ℝ) * (T : ℝ))])
            (by linarith)
        _ = 2 * Real.sqrt (i : ℝ) * (T : ℝ) * (a - b) := by ring
    have hstep_i : 1 ≤ 2 * Real.sqrt (i : ℝ) * (a - b) := by
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      nlinarith
    have hstep : 1 / Real.sqrt (i : ℝ) ≤ 2 * (a - b) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
    linarith [spordCumProb_le_aux hT d]

/-- **Lemma 4.2**: For every phase length `T ≥ 1` and local round `r ≥ 1`, the
cumulative transmission probability `s(r) = spordCumProb T r` satisfies `s(r) < 2 * √(r * T)`. -/
theorem spordCumProb_lt_two_sqrt {T r : ℕ} (hT : 1 ≤ T) (hr : 1 ≤ r) :
    spordCumProb T r < 2 * Real.sqrt ((r : ℝ) * (T : ℝ)) := by
  by_cases hr3 : r ≤ 3 * T
  · rw [spordCumProb_eq_half_mul_of_le_three_mul hT hr3]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr_lt : (r : ℝ) < 16 * (T : ℝ) := by exact_mod_cast (by omega : r < 16 * T)
    nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 * T ≤ r)
    have haux := spordCumProb_le_aux hT d
    have hsqrt3 : (3 / 2 : ℝ) < 2 * Real.sqrt 3 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    nlinarith

private lemma sum_relative_localProb_le_sum_Icc {p : ℕ → ℝ} (hp_nonneg : ∀ u, 0 ≤ p u)
    (hp_anti : ∀ ⦃u₁ u₂ : ℕ⦄, 1 ≤ u₁ → u₁ ≤ u₂ → p u₂ ≤ p u₁) (tv tw L : ℕ) :
    ∑ r ∈ (Finset.Icc 1 L).filter (fun r ↦ tw ≤ tv + r - 1),
      p ((tv + r - 1) - tw + 1) ≤ ∑ u ∈ Finset.Icc 1 L, p u := by
  by_cases htw : tw ≤ tv
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ hp_nonneg _)).trans
      (Finset.sum_le_sum fun r hr ↦ hp_anti (Finset.mem_Icc.mp hr).1 (by omega))
  · let f : ℕ → ℕ := fun r ↦ (tv + r - 1) - tw + 1
    have hinj : Set.InjOn f ((Finset.Icc 1 L).filter (fun r ↦ tw ≤ tv + r - 1)) := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr₁ hr₂
      dsimp [f] at hfeq; omega
    have hsub :
        ((Finset.Icc 1 L).filter (fun r ↦ tw ≤ tv + r - 1)).image f ⊆ Finset.Icc 1 L := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr
      rw [Finset.mem_Icc]; dsimp [f]; omega
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ hp_nonneg _)

/-- In any wake-up pattern `W` with at most `k` active stations, the sum of `spordRelativeSigma`
over `r ∈ [1, L]` is at most `k * spordCumProb T L`. -/
theorem sum_spordRelativeSigma_le {N : ℕ} (W : WakeUpPattern N) (T : ℕ) (v : Fin N)
    {k L : ℕ} (hk : W.active.card ≤ k) :
    ∑ r ∈ Finset.Icc 1 L, spordRelativeSigma W T v r ≤ (k : ℝ) * spordCumProb T L := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [spordRelativeSigma, spordCumProb]
  · simp only [spordRelativeSigma_def, Finset.sum_filter]
    rw [Finset.sum_comm]
    calc
      ∑ w ∈ W.active, ∑ r ∈ Finset.Icc 1 L,
          (if W.wakeTime w ≤ W.wakeTime v + r - 1 then
            spordLocalProb T ((W.wakeTime v + r - 1) - W.wakeTime w + 1) else 0)
          = ∑ w ∈ W.active,
              ∑ r ∈ (Finset.Icc 1 L).filter (fun r ↦ W.wakeTime w ≤ W.wakeTime v + r - 1),
                spordLocalProb T ((W.wakeTime v + r - 1) - W.wakeTime w + 1) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
      _ ≤ ∑ _w ∈ W.active, spordCumProb T L :=
        Finset.sum_le_sum fun w _ ↦ by
          rw [spordCumProb_def]
          exact sum_relative_localProb_le_sum_Icc (spordLocalProb_nonneg T)
            (fun _ _ h1 h2 ↦ spordLocalProb_antitone hT h1 h2) (W.wakeTime v) (W.wakeTime w) L
      _ = (W.active.card : ℝ) * spordCumProb T L := by simp
      _ ≤ (k : ℝ) * spordCumProb T L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (spordCumProb_nonneg T L)

/-- **Lemma 4.3**: For `i = 16 * k ^ 2` (`k ≥ 1`, `T ≥ 1`) and any wake-up pattern
`W` with `W.active.card ≤ k`, at least `(i / 2) * T = 8 * k ^ 2 * T` rounds
`r ∈ [1, 16 * k ^ 2 * T]` of station `v`'s local clock satisfy `spordRelativeSigma W T v r < 1`. -/
theorem card_spord_rounds_sigma_lt_one_ge {N : ℕ} (W : WakeUpPattern N) {T k : ℕ}
    (v : Fin N) (hT : 1 ≤ T) (hk : 1 ≤ k) (hcard : W.active.card ≤ k) :
    8 * k ^ 2 * T ≤
      ((Finset.Icc 1 (16 * k ^ 2 * T)).filter
        (fun r ↦ spordRelativeSigma W T v r < 1)).card := by
  set L := 16 * k ^ 2 * T
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  set G := (Finset.Icc 1 L).filter (fun r ↦ spordRelativeSigma W T v r < 1)
  set B := (Finset.Icc 1 L).filter (fun r ↦ ¬ spordRelativeSigma W T v r < 1)
  have hpart : G.card + B.card = 8 * k ^ 2 * T + 8 * k ^ 2 * T := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.Icc 1 L) (fun r ↦ spordRelativeSigma W T v r < 1)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact h.trans (by dsimp [L]; ring)
  have hB_le_sum : (B.card : ℝ) ≤ ∑ r ∈ Finset.Icc 1 L, spordRelativeSigma W T v r := by
    calc (B.card : ℝ) = ∑ _r ∈ B, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ B, spordRelativeSigma W T v r :=
        Finset.sum_le_sum fun r hr ↦ by linarith [(Finset.mem_filter.mp hr).2]
      _ ≤ ∑ r ∈ Finset.Icc 1 L, spordRelativeSigma W T v r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ spordRelativeSigma_nonneg W T v _)
  have hsum_lt : ∑ r ∈ Finset.Icc 1 L, spordRelativeSigma W T v r < ((8 * k ^ 2 * T : ℕ) : ℝ) := by
    calc ∑ r ∈ Finset.Icc 1 L, spordRelativeSigma W T v r
          ≤ (k : ℝ) * spordCumProb T L := sum_spordRelativeSigma_le W T v hcard
      _ < (k : ℝ) * (2 * Real.sqrt ((L : ℝ) * (T : ℝ))) :=
        mul_lt_mul_of_pos_left (spordCumProb_lt_two_sqrt hT hL) (by positivity)
      _ = ((8 * k ^ 2 * T : ℕ) : ℝ) := by
        have hsq : (L : ℝ) * (T : ℝ) = (4 * (k : ℝ) * (T : ℝ)) ^ 2 := by
          dsimp [L]; push_cast; ring
        rw [hsq, Real.sqrt_sq (by positivity)]; push_cast; ring
  have hB_lt : B.card < 8 * k ^ 2 * T := by exact_mod_cast hB_le_sum.trans_lt hsum_lt
  omega

/-- In any round `r ∈ [1, 16 * k ^ 2 * T]` with `spordRelativeSigma W T v r < 1`, the single-round
success probability of active station `v` exceeds `1 / (16 * k)`. -/
theorem spord_single_round_success_prob_gt_inv_sixteen_mul {N : ℕ} (W : WakeUpPattern N)
    {T k r : ℕ} {v : Fin N} (hv : v ∈ W.active) (hT : 1 ≤ T) (hk : 1 ≤ k)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 16 * k ^ 2 * T) (hσ : spordRelativeSigma W T v r < 1) :
    1 / (16 * (k : ℝ)) <
      stationRoundSuccessProb
        (W.active.filter fun w ↦ W.wakeTime w ≤ W.wakeTime v + r - 1)
        (fun w ↦ spordLocalProb T (W.localRound w (W.wakeTime v + r - 1))) v := by
  have hrpow : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (spordRelativeSigma W T v r) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (x := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num) hσ.le
  have hmono : spordLocalProb T (16 * k ^ 2 * T) ≤ spordLocalProb T r :=
    spordLocalProb_antitone hT hr1 hr2
  rw [spordLocalProb_last_phase hT hk] at hmono
  have hle : 1 / (16 * (k : ℝ)) ≤
      spordLocalProb T r * (1 / 4 : ℝ) ^ (spordRelativeSigma W T v r) := by
    calc 1 / (16 * (k : ℝ)) = (1 / (4 * (k : ℝ))) * (1 / 4 : ℝ) := by ring
      _ ≤ spordLocalProb T r * (1 / 4 : ℝ) ^ (spordRelativeSigma W T v r) :=
        mul_le_mul hmono hrpow (by norm_num) (spordLocalProb_nonneg T r)
  exact hle.trans_lt (spord_single_round_success_prob_gt W hv hT hr1)

/-! ### Lemma 4.4: genuine `spordProb` station success bound -/

/-- Global round at which coordinate `c = (u, i, j) : SpordCoord N T` is consulted under wake-up
pattern `W`. -/
def spordCoordTime {N T : ℕ} (W : WakeUpPattern N) (c : SpordCoord N T) : ℕ :=
  W.wakeTime c.1 + c.2.1.1 * T + c.2.2.1

theorem spordCoordTime_def {N T : ℕ} (W : WakeUpPattern N) (c : SpordCoord N T) :
    spordCoordTime W c = W.wakeTime c.1 + c.2.1.1 * T + c.2.2.1 := by rfl

@[simp, grind =]
theorem spordCoordTime_apply {N T : ℕ} (W : WakeUpPattern N) (u : Fin N)
    (i : Fin (spordNumPhases N)) (j : Fin T) :
    spordCoordTime W (u, i, j) = W.wakeTime u + i.1 * T + j.1 := by rfl

private lemma dependsLe_succeedsAtNoAck_spordSchedule {N T : ℕ} (W : WakeUpPattern N)
    (v : Fin N) (t : ℕ) :
    DependsLe (spordCoordTime W) t
      (fun ω : SpordArray N T ↦ decide (succeedsAtNoAck (spordSchedule ω) W v t)) := by
  rw [dependsLe_iff]
  intro ω₁ ω₂ hle
  suffices htx : transmittingNoAck (spordSchedule ω₁) W t =
      transmittingNoAck (spordSchedule ω₂) W t by
    simp [succeedsAtNoAck_def, htx]
  ext u
  simp only [mem_transmittingNoAck_iff, transmitsNoAck_iff, spordSchedule_def]
  by_cases hwt : W.wakeTime u ≤ t
  · split_ifs with hT hr1 hi
    · have htime : spordCoordTime W
          (u, ⟨(W.localRound u t - 1) / T, hi⟩, ⟨(W.localRound u t - 1) % T, Nat.mod_lt _ hT⟩) =
          t := by
        rw [spordCoordTime_apply]
        simp only
        rw [WakeUpPattern.localRound_def, Nat.add_sub_cancel]
        have hdiv := Nat.div_add_mod (t - W.wakeTime u) T
        rw [Nat.mul_comm] at hdiv; omega
      rw [hle _ htime.le]
    · rfl
    · rfl
    · rfl
  · simp [hwt]

private lemma stationRoundSuccessProb_subset_ge {α : Type*} [DecidableEq α]
    {V₁ V₂ : Finset α} {p : α → ℝ} {v : α} (hv : v ∈ V₁) (hsub : V₁ ⊆ V₂)
    (hp0 : ∀ w ∈ V₂, 0 ≤ p w) (hp1 : ∀ w ∈ V₂, p w ≤ 1) :
    stationRoundSuccessProb V₂ p v ≤ stationRoundSuccessProb V₁ p v := by
  rw [stationRoundSuccessProb_of_mem p (hsub hv), stationRoundSuccessProb_of_mem p hv]
  refine mul_le_mul_of_nonneg_left ?_ (hp0 v (hsub hv))
  have herase : V₁.erase v ⊆ V₂.erase v := Finset.erase_subset_erase v hsub
  rw [← Finset.prod_sdiff herase]
  have hrest_le : (∏ w ∈ V₂.erase v \ V₁.erase v, (1 - p w)) ≤
      ∏ _w ∈ V₂.erase v \ V₁.erase v, (1 : ℝ) := by
    gcongr with w hw
    · intro u hu; linarith [hp1 u (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hu).1)]
    · linarith [hp0 w (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hw).1)]
  simp only [Finset.prod_const_one] at hrest_le
  have hmain_nn : 0 ≤ ∏ w ∈ V₁.erase v, (1 - p w) :=
    Finset.prod_nonneg fun w hw ↦ sub_nonneg.mpr (hp1 w (hsub (Finset.mem_of_mem_erase hw)))
  nlinarith

private lemma avgCoords_spord_succeedsAtNoAck_ge {N T : ℕ} (W : WakeUpPattern N)
    {v : Fin N} (hv : v ∈ W.active) (hT : 1 ≤ T) {r : ℕ} (hr1 : 1 ≤ r)
    (hrN : r ≤ spordNumPhases N * T) (ω : SpordArray N T) :
    stationRoundSuccessProb
        (W.active.filter fun w ↦ W.wakeTime w ≤ W.wakeTime v + r - 1)
        (fun w ↦ spordLocalProb T (W.localRound w (W.wakeTime v + r - 1))) v ≤
      avgCoords (spordCoordProb N T)
        (Finset.univ.filter fun c : SpordCoord N T ↦ spordCoordTime W c = W.wakeTime v + r - 1)
        (fun σ ↦ if succeedsAtNoAck (spordSchedule σ) W v (W.wakeTime v + r - 1) then 1 else 0)
        ω := by
  have hN_pos : 0 < N := Fin.pos v
  have hT_pos : 0 < T := hT
  set t := W.wakeTime v + r - 1
  let V_full := W.active.filter fun w ↦ W.wakeTime w ≤ t
  let V_win := W.active.filter fun w ↦
    W.wakeTime w ≤ t ∧ (W.localRound w t - 1) / T < spordNumPhases N
  have hlr_v : W.localRound v t = r := by dsimp [t]; rw [WakeUpPattern.localRound_def]; omega
  have hv_div : (W.localRound v t - 1) / T < spordNumPhases N := by
    rw [hlr_v]; exact (Nat.div_lt_iff_lt_mul hT).mpr (by omega)
  have hv_win : v ∈ V_win := Finset.mem_filter.mpr ⟨hv, by dsimp [t]; omega, hv_div⟩
  have hsub : V_win ⊆ V_full := fun w hw ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.1⟩
  let coord : Fin N → SpordCoord N T := fun u ↦
    if hi : (W.localRound u t - 1) / T < spordNumPhases N then
      (u, ⟨(W.localRound u t - 1) / T, hi⟩, ⟨(W.localRound u t - 1) % T, Nat.mod_lt _ hT⟩)
    else
      (u, ⟨0, spordNumPhases_pos hN_pos⟩, ⟨0, hT⟩)
  have hinj : Set.InjOn coord V_win := fun u₁ _ u₂ _ h ↦ by
    dsimp [coord] at h
    split_ifs at h <;> exact congrArg Prod.fst h
  have hVC : ∀ u ∈ V_win, coord u ∈
      Finset.univ.filter (fun c : SpordCoord N T ↦ spordCoordTime W c = t) := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with ⟨hwt, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, coord, hi, ↓reduceDIte,
      spordCoordTime_apply]
    rw [WakeUpPattern.localRound_def, Nat.add_sub_cancel]
    have hdiv := Nat.div_add_mod (t - W.wakeTime u) T
    rw [Nat.mul_comm] at hdiv; omega
  have hev : ∀ σ : SpordArray N T,
      succeedsAtNoAck (spordSchedule σ) W v t ↔
        (σ (coord v) = true ∧ ∀ w ∈ V_win.erase v, σ (coord w) = false) := by
    intro σ
    rw [succeedsAtNoAck_iff]
    have hsched_win : ∀ u ∈ V_win, transmitsNoAck (spordSchedule σ) W u t ↔ σ (coord u) = true := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huA, hwt, hi⟩
      have hr_u : 1 ≤ W.localRound u t := WakeUpPattern.localRound_pos W u t
      rw [transmitsNoAck_iff, spordSchedule_def]
      simp [huA, hwt, hT_pos, hr_u, hi, coord]
    have hsched_out : ∀ u ∉ V_win, ¬ transmitsNoAck (spordSchedule σ) W u t := by
      intro u hu htx
      rcases (transmitsNoAck_iff _ _ _ _).mp htx with ⟨⟨huA, hwt⟩, hS⟩
      have hnot_lt : ¬ (W.localRound u t - 1) / T < spordNumPhases N := fun hi ↦
        hu (Finset.mem_filter.mpr ⟨huA, hwt, hi⟩)
      have hr_u : 1 ≤ W.localRound u t := WakeUpPattern.localRound_pos W u t
      rw [spordSchedule_def] at hS
      simp [hT_pos, hr_u, hnot_lt] at hS
    rw [hsched_win v hv_win]
    refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h w hne ↦ ?_⟩
    · rcases Finset.mem_erase.mp hw with ⟨hne, hw_win⟩
      have hnot := (hsched_win w hw_win).not.mp (h w hne)
      exact Bool.eq_false_iff.mpr hnot
    · by_cases hw_win : w ∈ V_win
      · rw [hsched_win w hw_win, h w (Finset.mem_erase.mpr ⟨hne, hw_win⟩)]
        exact Bool.false_ne_true
      · exact hsched_out w hw_win
  have havg_eq : avgCoords (spordCoordProb N T)
      (Finset.univ.filter fun c : SpordCoord N T ↦ spordCoordTime W c = t)
      (fun σ ↦ if succeedsAtNoAck (spordSchedule σ) W v t then 1 else 0) ω =
      stationRoundSuccessProb V_win (fun u ↦ spordCoordProb N T (coord u)) v :=
    avgCoords_ite_stationSuccess_eq (spordCoordProb N T) hinj hVC hv_win (fun σ _ ↦ hev σ)
  rw [havg_eq]
  have hp_eq : stationRoundSuccessProb V_win (fun u ↦ spordCoordProb N T (coord u)) v =
      stationRoundSuccessProb V_win (fun u ↦ spordLocalProb T (W.localRound u t)) v := by
    rw [stationRoundSuccessProb_of_mem _ hv_win, stationRoundSuccessProb_of_mem _ hv_win]
    have hcoord_p : ∀ u ∈ V_win, spordCoordProb N T (coord u) =
        spordLocalProb T (W.localRound u t) := by
      intro u hu
      have hi := (Finset.mem_filter.mp hu).2.2
      simp [coord, hi, spordLocalProb_of_pos hT (WakeUpPattern.localRound_pos W u t)]
    rw [hcoord_p v hv_win]
    congr 1
    exact Finset.prod_congr rfl fun w hw ↦ by rw [hcoord_p w (Finset.mem_of_mem_erase hw)]
  rw [hp_eq]
  exact stationRoundSuccessProb_subset_ge hv_win hsub (fun _ _ ↦ spordLocalProb_nonneg T _)
    (fun _ _ ↦ (spordLocalProb_le_half T _).trans (by norm_num))

/-- Exponential decay `(1 - 1 / (16 * k)) ^ (8 * k ^ 2 * T) ≤ exp (- k * T / 2)`. -/
theorem spord_failure_prob_le_exp {k T : ℕ} (hk : 1 ≤ k) :
    (1 - 1 / (16 * (k : ℝ))) ^ (8 * k ^ 2 * T) ≤ Real.exp (-(k : ℝ) * (T : ℝ) / 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnonneg : 0 ≤ 1 - 1 / (16 * (k : ℝ)) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hbase : 1 - 1 / (16 * (k : ℝ)) ≤ Real.exp (-(1 / (16 * (k : ℝ)))) := by
    linarith [Real.add_one_le_exp (-(1 / (16 * (k : ℝ))))]
  calc (1 - 1 / (16 * (k : ℝ))) ^ (8 * k ^ 2 * T)
        ≤ (Real.exp (-(1 / (16 * (k : ℝ))))) ^ (8 * k ^ 2 * T) := pow_le_pow_left₀ hnonneg hbase _
    _ = Real.exp (-(k : ℝ) * (T : ℝ) / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [hk_pos.ne']; ring

/-- **Lemma 4.4**: For `N ≥ 2`, `1 ≤ k ≤ N`, `T ≥ 1`, `b : ℝ` with
`b * log N ≤ T`, any wake-up pattern `W` of at most `k` active stations, and `v ∈ W.active`,
Protocol `SPoRD` under the random schedule distribution `spordProb` allows `v` to transmit
successfully within `16 * k ^ 2 * T` local rounds with probability at least `1 - N ^ (- b * k / 2)`.
-/
theorem spord_station_success_prob_ge {N k T : ℕ} {b : ℝ} (hN : 2 ≤ N) (hk1 : 1 ≤ k)
    (hkN : k ≤ N) (hT1 : 1 ≤ T) (hTb : b * Real.log (N : ℝ) ≤ (T : ℝ))
    (W : WakeUpPattern N) (hcard : W.active.card ≤ k) {v : Fin N} (hv : v ∈ W.active) :
    1 - (N : ℝ) ^ (-b * (k : ℝ) / 2) ≤
      spordProb (N := N) (T := T)
        (fun ω ↦ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T)) := by
  set M := 16 * k ^ 2 * T
  set L₀ := 8 * k ^ 2 * T
  let t : ℕ → ℕ := fun s ↦ W.wakeTime v + s
  let A : ℕ → SpordArray N T → Prop := fun s _ ↦ spordRelativeSigma W T v (s + 1) < 1
  let E : ℕ → SpordArray N T → Prop := fun s ω ↦ succeedsAtNoAck (spordSchedule ω) W v (t s)
  have hM_le_D : M ≤ spordNumPhases N * T := by
    rw [spordNumPhases_def]
    exact Nat.mul_le_mul_right T (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hkN 2))
  have hcard_good :
      L₀ ≤ ((Finset.range M).filter fun s ↦ spordRelativeSigma W T v (s + 1) < 1).card := by
    have hbij : ((Finset.range M).filter fun s ↦ spordRelativeSigma W T v (s + 1) < 1).image
        (fun s ↦ s + 1) =
        (Finset.Icc 1 M).filter (fun r ↦ spordRelativeSigma W T v r < 1) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨s, ⟨hsM, hσ⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, hσ⟩
      · rintro ⟨⟨hr1, hrM⟩, hσ⟩
        exact ⟨r - 1, ⟨by omega, by simpa [Nat.sub_add_cancel hr1] using hσ⟩,
          Nat.sub_add_cancel hr1⟩
    have hinj : Set.InjOn (fun s : ℕ ↦ s + 1)
        ((Finset.range M).filter fun s ↦ spordRelativeSigma W T v (s + 1) < 1) :=
      fun _ _ _ _ h ↦ Nat.succ.inj h
    rw [← Finset.card_image_of_injOn hinj, hbij]
    exact card_spord_rounds_sigma_lt_one_ge W v hT1 hk1 hcard
  have hq₀_lt : 1 / (16 * (k : ℝ)) < 1 := by
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    exact div_lt_one (by positivity) |>.mpr (by linarith)
  have hadapt := prodProb_adapted_zero_succ_le_pow
    (p := spordCoordProb N T) (fun _ ↦ spordCoordProb_nonneg _) (fun _ ↦ spordCoordProb_le_one _)
    (spordCoordTime W) (M := M) (L₀ := L₀) (q₀ := 1 / (16 * (k : ℝ)))
    (by positivity) hq₀_lt (G₀ := fun _ ↦ True) t A E
    (fun s _ ↦ by dsimp [t]; omega)
    (fun _ ↦ dependsBefore_const _ _ _)
    (fun s _ ↦ dependsBefore_const _ _ _)
    (fun s _ ↦ dependsLe_succeedsAtNoAck_spordSchedule W v (t s))
    (fun s hsM ω hAs ↦ by
      have ht_eq : t s = W.wakeTime v + (s + 1) - 1 := by change W.wakeTime v + s = _; omega
      have hC_eq : (Finset.univ.filter fun x : SpordCoord N T ↦ spordCoordTime W x = t s) =
          (Finset.univ.filter fun x : SpordCoord N T ↦
            spordCoordTime W x = W.wakeTime v + (s + 1) - 1) := by
        rw [ht_eq]
      have havg_congr : avgCoords (spordCoordProb N T)
          (Finset.univ.filter fun x : SpordCoord N T ↦ spordCoordTime W x = t s)
          (fun σ ↦ if E s σ then 1 else 0) ω =
          avgCoords (spordCoordProb N T)
            (Finset.univ.filter fun x : SpordCoord N T ↦
              spordCoordTime W x = W.wakeTime v + (s + 1) - 1)
            (fun σ ↦ if succeedsAtNoAck (spordSchedule σ) W v (W.wakeTime v + (s + 1) - 1)
              then 1 else 0) ω := by
        rw [hC_eq]
        exact avgCoords_ite_congr (spordCoordProb N T) _
          (fun σ _ ↦ by change succeedsAtNoAck (spordSchedule σ) W v (t s) ↔ _; rw [ht_eq])
      rw [havg_congr]
      exact (spord_single_round_success_prob_gt_inv_sixteen_mul W hv hT1 hk1
        (Nat.le_add_left 1 s) (by omega) hAs).le.trans
        (avgCoords_spord_succeedsAtNoAck_ge W hv hT1 (Nat.le_add_left 1 s)
          ((by omega : s + 1 ≤ M).trans hM_le_D) ω))
  rw [prodProb_true, mul_one] at hadapt
  have himp : ∀ ω : SpordArray N T,
      ¬ succeedsWithinNoAck (spordSchedule ω) W v M →
        True ∧ L₀ ≤ ((Finset.range M).filter fun s ↦ A s ω).card ∧
          ∀ s < M, A s ω → ¬ E s ω := by
    intro ω hfail
    rw [succeedsWithinNoAck_iff_exists_lt] at hfail
    push Not at hfail
    exact ⟨trivial, hcard_good, fun s hsM _ ↦ hfail s hsM⟩
  have hfail_le :
      spordProb (N := N) (T := T) (fun ω ↦ ¬ succeedsWithinNoAck (spordSchedule ω) W v M) ≤
        (N : ℝ) ^ (-b * (k : ℝ) / 2) := by
    rw [spordProb_def]
    refine (prodProb_mono (fun _ ↦ spordCoordProb_nonneg _) (fun _ ↦ spordCoordProb_le_one _)
      himp).trans (hadapt.trans ((spord_failure_prob_le_exp hk1).trans ?_))
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (N : ℝ))]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [spordProb_def, prodProb_not] at hfail_le
  rw [spordProb_def]; linarith

/-! ### Theorem 1.3: derandomization with universal constant `b > 0` -/

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.choose_succ_succ']
      have h1 : n.choose k ≤ (n + 1) ^ k :=
        (ih k).trans (Nat.pow_le_pow_left (Nat.le_succ n) k)
      have h2 : n.choose (k + 1) ≤ n * (n + 1) ^ k := by
        calc n.choose (k + 1) ≤ n ^ (k + 1) := ih (k + 1)
          _ = n * n ^ k := by rw [pow_succ']
          _ ≤ n * (n + 1) ^ k := Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) k)
      calc n.choose k + n.choose (k + 1) ≤ (n + 1) ^ k + n * (n + 1) ^ k := Nat.add_le_add h1 h2
        _ = (n + 1) ^ (k + 1) := by ring

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact hexp_half

private lemma choose_union_bound_rpow_lt_one {N k L : ℕ} {α : ℝ} (hN : 2 ≤ N) (hk1 : 1 ≤ k)
    (hL_lt : (N : ℝ) ^ 2 * ((L : ℝ) + 1) < (N : ℝ) ^ α) :
    (N : ℝ) * (Nat.choose (N * (L + 1)) k : ℝ) * (N : ℝ) ^ (-α * (k : ℝ)) < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hchoose_le : (Nat.choose (N * (L + 1)) k : ℝ) ≤ ((N : ℝ) * ((L : ℝ) + 1)) ^ k := by
    exact_mod_cast nat_choose_le_pow (N * (L + 1)) k
  have hN_le_pow : (N : ℝ) ≤ (N : ℝ) ^ k := le_self_pow₀ hN1 (by omega)
  have hprod_lt : ((N : ℝ) ^ 2 * ((L : ℝ) + 1)) ^ k < ((N : ℝ) ^ α) ^ k :=
    pow_lt_pow_left₀ hL_lt (by positivity) (by omega)
  have hrpow_inv : ((N : ℝ) ^ α) ^ k * (N : ℝ) ^ (-α * (k : ℝ)) = 1 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ α) k, ← Real.rpow_mul hN_pos.le,
      ← Real.rpow_add hN_pos, show α * (k : ℝ) + -α * (k : ℝ) = 0 by ring, Real.rpow_zero]
  calc (N : ℝ) * (Nat.choose (N * (L + 1)) k : ℝ) * (N : ℝ) ^ (-α * (k : ℝ))
      ≤ (N : ℝ) ^ k * ((N : ℝ) * ((L : ℝ) + 1)) ^ k * (N : ℝ) ^ (-α * (k : ℝ)) := by gcongr
    _ = ((N : ℝ) ^ 2 * ((L : ℝ) + 1)) ^ k * (N : ℝ) ^ (-α * (k : ℝ)) := by rw [← mul_pow]; ring
    _ < ((N : ℝ) ^ α) ^ k * (N : ℝ) ^ (-α * (k : ℝ)) :=
      mul_lt_mul_of_pos_right hprod_lt (Real.rpow_pos_of_pos hN_pos _)
    _ = 1 := hrpow_inv

/-- **Configuration union bound in the Proof of Theorem 1.3 (`\label{derand}`, lines 2191–2207)**:
For `b ≥ 100`, `N ≥ 2`, `1 ≤ k ≤ N`, and `T = ⌈b * log N⌉₊`,
`N * binom(N * (16 * k ^ 2 * T + 1), k) * N ^ (- b * k / 2) < 1`. -/
theorem spord_union_bound_lt_one {N k : ℕ} {b : ℝ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (hb : 100 ≤ b) :
    let T := Nat.ceil (b * Real.log (N : ℝ))
    (N : ℝ) * (Nat.choose (N * (16 * k ^ 2 * T + 1)) k : ℝ) *
      (N : ℝ) ^ (-b * (k : ℝ) / 2) < 1 := by
  intro T
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) :=
    (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hN2)
  have hT_le : (T : ℝ) ≤ (b + 1) * (N : ℝ) := by
    have hceil : (T : ℝ) < b * Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ b)]
  have h16 : (16 : ℝ) ≤ (N : ℝ) ^ 4 :=
    (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hN2 4)
  have hbase_le :
      (N : ℝ) ^ 2 * (((16 * k ^ 2 * T : ℕ) : ℝ) + 1) ≤ (b + 2) * (N : ℝ) ^ 9 := by
    have hk2 : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk_real 2
    have hterm1 : 16 * (k : ℝ) ^ 2 * (T : ℝ) ≤ (b + 1) * (N : ℝ) ^ 7 := by
      calc 16 * (k : ℝ) ^ 2 * (T : ℝ)
          ≤ (N : ℝ) ^ 4 * (N : ℝ) ^ 2 * ((b + 1) * (N : ℝ)) := by gcongr
        _ = (b + 1) * (N : ℝ) ^ 7 := by ring
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ (by linarith)
    push_cast; nlinarith [pow_nonneg hN_pos.le 2]
  have hb_lt_rpow : (b + 2) * (N : ℝ) ^ 9 < (N : ℝ) ^ (b / 2) := by
    have hquad : b + 2 < (1 + (b / 4 - 9 / 2) / 2) ^ 2 := by nlinarith [sq_nonneg (b - 100)]
    have hexp_ge : (1 + (b / 4 - 9 / 2) / 2) ^ 2 ≤ Real.exp (b / 4 - 9 / 2) := by
      have h1 : 1 + (b / 4 - 9 / 2) / 2 ≤ Real.exp ((b / 4 - 9 / 2) / 2) := by
        linarith [Real.add_one_le_exp ((b / 4 - 9 / 2) / 2)]
      calc (1 + (b / 4 - 9 / 2) / 2) ^ 2 ≤ (Real.exp ((b / 4 - 9 / 2) / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
        _ = Real.exp (b / 4 - 9 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
    have hexp_le_rpow : Real.exp (b / 4 - 9 / 2) ≤ (N : ℝ) ^ (b / 2 - 9) := by
      rw [Real.rpow_def_of_pos hN_pos]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hrpow_split : (N : ℝ) ^ (b / 2) = (N : ℝ) ^ (b / 2 - 9) * (N : ℝ) ^ (9 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; ring_nf
    rw [hrpow_split, Real.rpow_ofNat]
    exact mul_lt_mul_of_pos_right (hquad.trans_le (hexp_ge.trans hexp_le_rpow)) (by positivity)
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    choose_union_bound_rpow_lt_one hN hk1 (hbase_le.trans_lt hb_lt_rpow)

private lemma exists_spordArray_of_ge_120 {b : ℝ} (hb : 120 ≤ b) {N : ℕ} (hN : 2 ≤ N) :
    let T := Nat.ceil (b * Real.log (N : ℝ))
    ∃ S : SpordArray N T, ∀ k, 1 ≤ k → k ≤ N →
      IsContentionResolutionNoAck (spordSchedule S) k (16 * k ^ 2 * T) := by
  classical
  intro T
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hN2)
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) :=
    (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
  have hT_ge1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ b * Real.log (N : ℝ) := by nlinarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hTb : b * Real.log (N : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  set D := spordNumPhases N * T
  have hD_pos : 0 < D := Nat.mul_pos (spordNumPhases_pos (by omega)) (by omega)
  let Good : SpordArray N T → Prop := fun S ↦
    ∀ k ∈ Finset.Icc 1 N, ∀ W ∈ canonicalWakeUpPatterns N k (k * D),
      ∀ v ∈ W.active, succeedsWithinNoAck (spordSchedule S) W v (16 * k ^ 2 * T)
  have hbad_lt : prodProb (spordCoordProb N T) (fun ω ↦ ¬ Good ω) < 1 := by
    have hp0 : ∀ c : SpordCoord N T, 0 ≤ spordCoordProb N T c := spordCoordProb_nonneg
    have hp1 : ∀ c : SpordCoord N T, spordCoordProb N T c ≤ 1 := spordCoordProb_le_one
    rw [prodProb_congr (spordCoordProb N T) (F := fun ω ↦
      ∃ k ∈ Finset.Icc 1 N, ∃ W ∈ canonicalWakeUpPatterns N k (k * D),
        ∃ v ∈ W.active, ¬ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T))
      (fun ω ↦ by dsimp [Good]; push Not; rfl)]
    refine (prodProb_exists_finset_le hp0 hp1 (Finset.Icc 1 N)
      (fun k ω ↦ ∃ W ∈ canonicalWakeUpPatterns N k (k * D),
        ∃ v ∈ W.active, ¬ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T))).trans_lt ?_
    have hterm_le : ∀ k ∈ Finset.Icc 1 N,
        prodProb (spordCoordProb N T) (fun ω ↦
          ∃ W ∈ canonicalWakeUpPatterns N k (k * D),
            ∃ v ∈ W.active, ¬ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T)) ≤
          1 / (N : ℝ) ^ 2 := by
      intro k hkIcc
      rcases Finset.mem_Icc.mp hkIcc with ⟨hk1, hkN⟩
      refine (prodProb_exists_finset_le hp0 hp1 (canonicalWakeUpPatterns N k (k * D))
        (fun W ω ↦ ∃ v ∈ W.active,
          ¬ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T))).trans ?_
      have hW_le : ∀ W ∈ canonicalWakeUpPatterns N k (k * D),
          prodProb (spordCoordProb N T) (fun ω ↦
            ∃ v ∈ W.active, ¬ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T)) ≤
            (N : ℝ) * (N : ℝ) ^ (-b * (k : ℝ) / 2) := by
        intro W hW
        have hWcard : W.active.card ≤ k := (mem_canonicalWakeUpPatterns_iff W).mp hW |>.1
        refine (prodProb_exists_finset_le hp0 hp1 W.active
          (fun v ω ↦ ¬ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T))).trans ?_
        calc (∑ v ∈ W.active, prodProb (spordCoordProb N T)
              (fun ω ↦ ¬ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T)))
            ≤ ∑ _v ∈ W.active, (N : ℝ) ^ (-b * (k : ℝ) / 2) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              have hge := spord_station_success_prob_ge hN hk1 hkN hT_ge1 hTb W hWcard hv
              rw [spordProb_def] at hge
              rw [prodProb_not]; linarith
          _ = (W.active.card : ℝ) * (N : ℝ) ^ (-b * (k : ℝ) / 2) := by simp
          _ ≤ (N : ℝ) * (N : ℝ) ^ (-b * (k : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hWcard.trans hkN)
                (Real.rpow_nonneg hN_pos.le _)
      have hsum_W : (∑ W ∈ canonicalWakeUpPatterns N k (k * D),
          prodProb (spordCoordProb N T) (fun ω ↦
            ∃ v ∈ W.active, ¬ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T))) ≤
          ((canonicalWakeUpPatterns N k (k * D)).card : ℝ) *
            ((N : ℝ) * (N : ℝ) ^ (-b * (k : ℝ) / 2)) := by
        calc _ ≤ ∑ _W ∈ canonicalWakeUpPatterns N k (k * D),
              (N : ℝ) * (N : ℝ) ^ (-b * (k : ℝ) / 2) := Finset.sum_le_sum hW_le
          _ = _ := by simp
      have hcard_le : ((canonicalWakeUpPatterns N k (k * D)).card : ℝ) ≤
          ((b + 2) * (N : ℝ) ^ 9) ^ k := by
        have hc1 : (canonicalWakeUpPatterns N k (k * D)).card ≤
            N.choose k * (k * D + 1) ^ k := card_canonicalWakeUpPatterns_le hkN
        have hc2 : N.choose k * (k * D + 1) ^ k ≤ (N * (k * D + 1)) ^ k := by
          rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ (nat_choose_le_pow N k)
        have hT_le : (T : ℝ) ≤ (b + 1) * (N : ℝ) := by
          have hceil : (T : ℝ) < b * Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          linarith [mul_le_mul_of_nonneg_left hlog_le (by linarith : 0 ≤ b)]
        have h16 : (16 : ℝ) ≤ (N : ℝ) ^ 4 :=
          (show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) hN2 4)
        have hk_real : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
        have hD_le : (D : ℝ) ≤ (b + 1) * (N : ℝ) ^ 7 := by
          have hDeq : (D : ℝ) = 16 * (N : ℝ) ^ 2 * (T : ℝ) := by
            dsimp [D]; rw [spordNumPhases_def]; push_cast; ring
          rw [hDeq]
          calc 16 * (N : ℝ) ^ 2 * (T : ℝ)
              ≤ (N : ℝ) ^ 4 * (N : ℝ) ^ 2 * ((b + 1) * (N : ℝ)) := by gcongr
            _ = (b + 1) * (N : ℝ) ^ 7 := by ring
        have hbase : (N : ℝ) * ((k : ℝ) * (D : ℝ) + 1) ≤ (b + 2) * (N : ℝ) ^ 9 := by
          have hkD : (k : ℝ) * (D : ℝ) ≤ (b + 1) * (N : ℝ) ^ 8 := by
            calc (k : ℝ) * (D : ℝ) ≤ (N : ℝ) * ((b + 1) * (N : ℝ) ^ 7) := by gcongr
              _ = (b + 1) * (N : ℝ) ^ 8 := by ring
          have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ 8 := one_le_pow₀ (by linarith)
          nlinarith
        exact (Nat.cast_le.mpr (hc1.trans hc2)).trans
          (by push_cast; exact pow_le_pow_left₀ (by positivity) hbase k)
      have hb_le_rpow : (b + 2) * (N : ℝ) ^ 9 ≤ (N : ℝ) ^ (b / 2 - 3) := by
        have hquad : b + 2 ≤ (1 + (b / 4 - 6) / 2) ^ 2 := by nlinarith [sq_nonneg (b - 120)]
        have hexp_ge : (1 + (b / 4 - 6) / 2) ^ 2 ≤ Real.exp (b / 4 - 6) := by
          have h1 : 1 + (b / 4 - 6) / 2 ≤ Real.exp ((b / 4 - 6) / 2) := by
            linarith [Real.add_one_le_exp ((b / 4 - 6) / 2)]
          calc (1 + (b / 4 - 6) / 2) ^ 2 ≤ (Real.exp ((b / 4 - 6) / 2)) ^ 2 :=
              pow_le_pow_left₀ (by linarith) h1 2
            _ = Real.exp (b / 4 - 6) := by rw [sq, ← Real.exp_add]; ring_nf
        have hexp_le : Real.exp (b / 4 - 6) ≤ (N : ℝ) ^ (b / 2 - 12) := by
          rw [Real.rpow_def_of_pos hN_pos]; exact Real.exp_le_exp.mpr (by nlinarith)
        have hsplit : (N : ℝ) ^ (b / 2 - 3) = (N : ℝ) ^ (b / 2 - 12) * (N : ℝ) ^ (9 : ℝ) := by
          rw [← Real.rpow_add hN_pos]; ring_nf
        rw [hsplit, Real.rpow_ofNat]
        exact mul_le_mul_of_nonneg_right (hquad.trans (hexp_ge.trans hexp_le)) (by positivity)
      have hpow_le : ((b + 2) * (N : ℝ) ^ 9) ^ k ≤ (N : ℝ) ^ ((b / 2 - 3) * (k : ℝ)) := by
        calc ((b + 2) * (N : ℝ) ^ 9) ^ k ≤ ((N : ℝ) ^ (b / 2 - 3)) ^ k :=
            pow_le_pow_left₀ (by positivity) hb_le_rpow k
          _ = (N : ℝ) ^ ((b / 2 - 3) * (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      refine hsum_W.trans ?_
      calc ((canonicalWakeUpPatterns N k (k * D)).card : ℝ) *
            ((N : ℝ) * (N : ℝ) ^ (-b * (k : ℝ) / 2))
          ≤ (N : ℝ) ^ ((b / 2 - 3) * (k : ℝ)) *
              ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-b * (k : ℝ) / 2)) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right (hcard_le.trans hpow_le) (by positivity)
        _ = (N : ℝ) ^ (1 - 3 * (k : ℝ)) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-2 : ℝ) := by
            have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = 1 / (N : ℝ) ^ 2 := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN_pos.le,
              Real.rpow_natCast, one_div]
    calc (∑ k ∈ Finset.Icc 1 N, prodProb (spordCoordProb N T) (fun ω ↦
            ∃ W ∈ canonicalWakeUpPatterns N k (k * D),
              ∃ v ∈ W.active, ¬ succeedsWithinNoAck (spordSchedule ω) W v (16 * k ^ 2 * T)))
        ≤ ∑ _k ∈ Finset.Icc 1 N, (1 / (N : ℝ) ^ 2) := Finset.sum_le_sum hterm_le
      _ = (N : ℝ) * (1 / (N : ℝ) ^ 2) := by simp [Nat.card_Icc]
      _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
      _ < 1 := div_lt_one hN_pos |>.mpr (by linarith)
  rcases exists_of_prodProb_lt_one (spordCoordProb N T) Good hbad_lt with ⟨S, hS⟩
  refine ⟨S, fun k hk1 hkN ↦ ?_⟩
  rw [isContentionResolutionNoAck_iff]
  intro W hW
  have hM : (k - 1) * D < k * D :=
    Nat.mul_lt_mul_of_pos_right (by omega) hD_pos
  rcases exists_mem_canonicalWakeUpPatterns_equiv W hW hM with ⟨W', hW'_mem, hact, heq⟩
  rw [resolvesWithinNoAck_iff]
  intro v hv
  exact (heq (spordSchedule S) (hasDuration_spordSchedule S) v hv _).1.mp
    (hS k (Finset.mem_Icc.mpr ⟨hk1, hkN⟩) W' hW'_mem v (hact ▸ hv))

/-- **Theorem 1.3**: There exists a universal constant `b > 0` such that for
every `N ≥ 2` and `T = ⌈b * log N⌉₊`, there exists a deterministic `SPoRD` schedule array
`S : SpordArray N T` whose induced schedule `spordSchedule S` resolves contention without
acknowledgments (`no-ack`) within `16 * k ^ 2 * T` rounds for every contention size `1 ≤ k ≤ N`. -/
theorem exists_spord_schedule_unknown_contention_noAck :
    ∃ b > (0 : ℝ), ∀ ⦃N : ℕ⦄, 2 ≤ N →
      let T := Nat.ceil (b * Real.log (N : ℝ))
      ∃ S : SpordArray N T, ∀ k, 1 ≤ k → k ≤ N →
        IsContentionResolutionNoAck (spordSchedule S) k (16 * k ^ 2 * T) :=
  ⟨120, by norm_num, fun _ hN ↦ exists_spordArray_of_ge_120 le_rfl hN⟩

/-- **Channel utilization corollary to Theorem 1.3**: Protocol `SPoRD` achieves
worst-case latency `16 * k ^ 2 * T` together with channel utilization
`channelUtilization k (16 * k ^ 2 * T) ≥ c_util / (k * log N)` (`Ω(1 / (k * log N))`) for all
`N ≥ 2` and `1 ≤ k ≤ N`. -/
theorem exists_spord_schedule_channelUtilization_ge :
    ∃ b > (0 : ℝ), ∃ c_util > (0 : ℝ), ∀ ⦃N : ℕ⦄, 2 ≤ N →
      let T := Nat.ceil (b * Real.log (N : ℝ))
      ∃ S : SpordArray N T, ∀ k, 1 ≤ k → k ≤ N →
        IsContentionResolutionNoAck (spordSchedule S) k (16 * k ^ 2 * T) ∧
          c_util / ((k : ℝ) * Real.log (N : ℝ)) ≤
            channelUtilization k (16 * k ^ 2 * T) := by
  refine ⟨120, by norm_num, 1 / 3840, by norm_num, fun N hN ↦ ?_⟩
  intro T
  rcases exists_spordArray_of_ge_120 (b := 120) le_rfl hN with ⟨S, hS⟩
  refine ⟨S, fun k hk1 hkN ↦ ⟨hS k hk1 hkN, ?_⟩⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) hN2)
  have hT_pos : 0 < T := Nat.ceil_pos.mpr (by linarith)
  have hL_ne : 16 * k ^ 2 * T ≠ 0 := by positivity
  rw [channelUtilization_of_ne_zero k hL_ne]
  have hT_le : (T : ℝ) ≤ 240 * Real.log (N : ℝ) := by
    have hceil : (T : ℝ) < 120 * Real.log (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hL_le : ((16 * k ^ 2 * T : ℕ) : ℝ) ≤ 3840 * (k : ℝ) ^ 2 * Real.log (N : ℝ) := by
    push_cast; nlinarith
  calc (1 / 3840 : ℝ) / ((k : ℝ) * Real.log (N : ℝ))
      = (k : ℝ) / (3840 * (k : ℝ) ^ 2 * Real.log (N : ℝ)) := by
          field_simp [hk_pos.ne', (by linarith : Real.log (N : ℝ) ≠ 0)]
    _ ≤ (k : ℝ) / ((16 * k ^ 2 * T : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hk_pos.le (by positivity) hL_le

end Papers.arxiv_2209_13423
end
