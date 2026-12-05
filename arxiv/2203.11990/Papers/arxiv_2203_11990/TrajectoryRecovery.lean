module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando H. C. Dias, David Rey, "Aircraft
   Conflict Resolution with Trajectory Recovery Using Mixed-Integer Programming",
   arXiv:2203.11990v1, https://arxiv.org/abs/2203.11990. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_11990.RecoveryGeometry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Trajectory Recovery Formulation (`arXiv:2203.11990v1`, Section 2.3, Model 2)

Formalizes the discrete-time mixed-integer trajectory recovery formulation (Model 2) of
Fernando H. C. Dias and David Rey, *Aircraft Conflict Resolution with Trajectory Recovery Using
Mixed-Integer Programming* (`arXiv:2203.11990v1`), Section 2.3:
* one-hot recovery period assignment `∑_{m ∈ T} ρ_{im} = 1` (`existsUnique_selected_period`,
  `assignedRecoveryTime_eq_gridTime`);
* binary ordering indicators `α_{ij}, β_{ij}` with repaired ordering inequalities forcing
  `α_{ij} = true` for `m_i < m_j` and `β_{ij} = true` for `m_i > m_j`, and conflict-exclusion
  constraints on `Ω_{A_i R_j}^c`, `Ω_{R_i A_j}^c`, and `Ω_{R_i R_j}^c` (`RecoveryModel2Feasible`);
* Stage 2 objective function (`recoveryObjective`, `recoveryObjective_eq_assigned`,
  `recoveryObjective_nonneg`) and full-horizon piecewise separation soundness theorem
  (`recoveryModel2_full_horizon_separated`);
* joint two-stage conflict-resolution non-vacuity witness (`witnessHeadOnTwoStageResolution`)
  resolving a genuine head-on collision via Model 1 avoidance and Model 2 recovery to exact
  target waypoints, plus `Aircraft`-level counterexamples for the Section 2.3 Model 2 compiled
  discrepancies (`counterexample_alpha_beta_sign_swap`, `counterexample_omega_complement_swap`).

## Main declarations

* `Papers.arxiv_2203_11990.RecoveryModel2Feasible`,
  `Papers.arxiv_2203_11990.existsUnique_selected_period`,
  `Papers.arxiv_2203_11990.assignedRecoveryTime_eq_gridTime`,
  `Papers.arxiv_2203_11990.ordering_indicator_forces_alpha`,
  `Papers.arxiv_2203_11990.ordering_indicator_forces_beta`: Model 2 feasibility, one-hot period
  extraction, and ordering-indicator forcing lemmas.
* `Papers.arxiv_2203_11990.recoveryObjective`,
  `Papers.arxiv_2203_11990.recoveryObjective_eq_assigned`,
  `Papers.arxiv_2203_11990.recoveryObjective_eq_selected`,
  `Papers.arxiv_2203_11990.recoveryObjective_nonneg`,
  `Papers.arxiv_2203_11990.recoveryModel2_full_horizon_separated`: Stage 2 objective properties
  and full-horizon piecewise trajectory separation soundness.
* `Papers.arxiv_2203_11990.witnessHeadOnTwoStageResolution`,
  `Papers.arxiv_2203_11990.counterexample_alpha_beta_sign_swap`,
  `Papers.arxiv_2203_11990.counterexample_omega_complement_swap`: joint intended-domain
  two-stage conflict-resolution witness and Model 2 discrepancy counterexamples.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2203.11990v1`, Section 2.3):
* Eqs. `\eqref{cons1}`, `\eqref{cons2}`, `\eqref{cons3}`, `\eqref{fobj}`,
  Model :
  `RecoveryModel2Feasible`, `existsUnique_selected_period`, `ordering_indicator_forces_alpha`,
  `ordering_indicator_forces_beta`, `recoveryObjective`, `recoveryObjective_eq_assigned`,
  `recoveryModel2_full_horizon_separated`.

## Formalization Notes

Documents and resolves two compiled discrepancies in Model  of
`arXiv:2203.11990v1` (see `README.md#formalization-notes`):
1. `\eqref{cons1}` and Model  reverse the difference signs in the
   `α_{ij}` and `β_{ij}` inequalities relative to `α_{ij} = 1` (`t_i < t_j`) and `β_{ij} = 1`
   (`t_i > t_j`), allowing colliding trajectories (`counterexample_alpha_beta_sign_swap`).
2. `\eqref{cons2}` and Model  quantify the conflict-exclusion
   constraints over the conflict-free sets `Ω` rather than their complements `T² \ Ω`, rendering
   even conflict-free parallel schedules infeasible (`counterexample_omega_complement_swap`).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2203_11990

open EuclideanGeometry

/-! ### Model 2 (Trajectory Recovery) and Full-Horizon Soundness -/

/-- Repaired feasibility predicate for Model 2 (Trajectory Recovery) over discrete period set
`T = Fin K` with step `ε > 0`, binary assignment `ρ : Fin n → Fin K → Bool`, and binary ordering
indicators `α, β : Fin n → Fin n → Bool`. -/
structure RecoveryModel2Feasible {n K : ℕ} (aircraft : Fin n → Aircraft)
    (u : Fin n → AvoidanceControl) (d eps : ℝ)
    (rho : Fin n → Fin K → Bool) (alpha beta : Fin n → Fin n → Bool) : Prop where
  /-- One-hot assignment constraint: each aircraft selects exactly one recovery period. -/
  assignOne : ∀ i : Fin n, (∑ m : Fin K, if rho i m then (1 : ℝ) else 0) = 1
  /-- Repaired ordering constraint forcing `α_{ij} = true` whenever `m_i < m_j`. -/
  orderAlpha : ∀ i j : Fin n, i < j →
    (if alpha i j then (1 : ℝ) else 0) ≥
      ((∑ m : Fin K, (m : ℝ) * (if rho j m then 1 else 0)) -
        (∑ m : Fin K, (m : ℝ) * (if rho i m then 1 else 0))) / (K : ℝ)
  /-- Repaired ordering constraint forcing `β_{ij} = true` whenever `m_i > m_j`. -/
  orderBeta : ∀ i j : Fin n, i < j →
    (if beta i j then (1 : ℝ) else 0) ≥
      ((∑ m : Fin K, (m : ℝ) * (if rho i m then 1 else 0)) -
        (∑ m : Fin K, (m : ℝ) * (if rho j m then 1 else 0))) / (K : ℝ)
  /-- Mutual exclusion `α_{ij} + β_{ij} ≤ 1`. -/
  alphaBetaExcl : ∀ i j : Fin n, i < j →
    (if alpha i j then (1 : ℝ) else 0) + (if beta i j then (1 : ℝ) else 0) ≤ 1
  /-- Repaired conflict-exclusion on `Ω_{A_i R_j}^c`: `ρ_{im} + ρ_{jn} ≤ 2 - β_{ij}`. -/
  exclAR : ∀ i j : Fin n, i < j → ∀ m k : Fin K,
    ¬ SafePairAR (aircraft i) (aircraft j) (u i) (u j) d (gridTime eps m) (gridTime eps k) →
    (if rho i m then (1 : ℝ) else 0) + (if rho j k then 1 else 0) ≤
      2 - (if beta i j then 1 else 0)
  /-- Repaired conflict-exclusion on `Ω_{R_i A_j}^c`: `ρ_{im} + ρ_{jn} ≤ 2 - α_{ij}`. -/
  exclRA : ∀ i j : Fin n, i < j → ∀ m k : Fin K,
    ¬ SafePairRA (aircraft i) (aircraft j) (u i) (u j) d (gridTime eps m) (gridTime eps k) →
    (if rho i m then (1 : ℝ) else 0) + (if rho j k then 1 else 0) ≤
      2 - (if alpha i j then 1 else 0)
  /-- Repaired conflict-exclusion on `Ω_{R_i R_j}^c`: `ρ_{im} + ρ_{jn} ≤ 1`. -/
  exclRR : ∀ i j : Fin n, i < j → ∀ m k : Fin K,
    ¬ SafePairRR (aircraft i) (aircraft j) (u i) (u j) d (gridTime eps m) (gridTime eps k) →
    (if rho i m then (1 : ℝ) else 0) + (if rho j k then 1 else 0) ≤ 1

/-- Extracting the unique selected period from a one-hot assignment `∑_m ρ_{im} = 1`. -/
theorem existsUnique_selected_period {K : ℕ} {r : Fin K → Bool}
    (hsum : (∑ m : Fin K, if r m then (1 : ℝ) else 0) = 1) :
    ∃! m : Fin K, r m = true := by
  have hcard : (Finset.univ.filter (fun m : Fin K ↦ r m = true)).card = 1 := by
    have h1 : (∑ m : Fin K, if r m then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun m : Fin K ↦ r m = true)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      cases r m <;> simp
    rw [h1] at hsum
    exact_mod_cast hsum
  rcases Finset.card_eq_one.mp hcard with ⟨m, hm⟩
  refine ⟨m, ?_, fun k hk ↦ ?_⟩
  · have : m ∈ Finset.univ.filter (fun k : Fin K ↦ r k = true) := by rw [hm]; simp
    exact (Finset.mem_filter.mp this).2
  · have : k ∈ Finset.univ.filter (fun k : Fin K ↦ r k = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hm] at this
    exact Finset.mem_singleton.mp this

/-- Under a one-hot assignment `∑_m r_m = 1` with `r m₀ = true`, `assignedRecoveryTime` equals
`gridTime eps m₀`. -/
theorem assignedRecoveryTime_eq_gridTime {K : ℕ} {eps : ℝ} {r : Fin K → Bool}
    (hsum : (∑ m : Fin K, if r m then (1 : ℝ) else 0) = 1) {m₀ : Fin K} (hm₀ : r m₀ = true) :
    assignedRecoveryTime eps r = gridTime eps m₀ := by
  rcases existsUnique_selected_period hsum with ⟨m₁, _, huniq⟩
  obtain rfl : m₀ = m₁ := huniq m₀ hm₀
  rw [assignedRecoveryTime_def, Finset.sum_eq_single m₀]
  · simp [hm₀]
  · intro m _ hne
    have hf : r m = false := by
      cases h : r m
      · rfl
      · exact False.elim (hne (huniq m h))
    simp [hf]
  · intro h; exact False.elim (h (Finset.mem_univ m₀))

private lemma weighted_sum_of_unique_true {K : ℕ} {r : Fin K → Bool} {m₀ : Fin K}
    (hm₀ : r m₀ = true) (huniq : ∀ m : Fin K, r m = true → m = m₀) :
    (∑ m : Fin K, (m : ℝ) * (if r m then (1 : ℝ) else 0)) = (m₀ : ℝ) := by
  rw [Finset.sum_eq_single m₀]
  · simp [hm₀]
  · intro m _ hne
    have hf : r m = false := by
      cases h : r m
      · rfl
      · exact False.elim (hne (huniq m h))
    simp [hf]
  · intro h; exact False.elim (h (Finset.mem_univ m₀))

/-- If `i` recovers strictly before `j` (`m_i < m_j`), the repaired ordering constraint forces
`α_{ij} = true`. -/
theorem ordering_indicator_forces_alpha {n K : ℕ} {aircraft : Fin n → Aircraft}
    {u : Fin n → AvoidanceControl} {d eps : ℝ}
    {rho : Fin n → Fin K → Bool} {alpha beta : Fin n → Fin n → Bool}
    (hfeas : RecoveryModel2Feasible aircraft u d eps rho alpha beta)
    {i j : Fin n} (hij : i < j) {mi mj : Fin K}
    (hmi : rho i mi = true) (hmj : rho j mj = true) (hlt : mi < mj) :
    alpha i j = true := by
  rcases existsUnique_selected_period (hfeas.assignOne i) with ⟨mi', _, huniqi⟩
  rcases existsUnique_selected_period (hfeas.assignOne j) with ⟨mj', _, huniqj⟩
  obtain rfl : mi = mi' := huniqi mi hmi
  obtain rfl : mj = mj' := huniqj mj hmj
  have hord := hfeas.orderAlpha i j hij
  rw [weighted_sum_of_unique_true hmi huniqi, weighted_sum_of_unique_true hmj huniqj] at hord
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le mi.val) mi.isLt)
  have hpos : (0 : ℝ) < ((mj : ℝ) - (mi : ℝ)) / (K : ℝ) :=
    div_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt)) hK
  cases h : alpha i j
  · simp [h] at hord; linarith
  · rfl

/-- If `i` recovers strictly after `j` (`m_j < m_i`), the repaired ordering constraint forces
`β_{ij} = true`. -/
theorem ordering_indicator_forces_beta {n K : ℕ} {aircraft : Fin n → Aircraft}
    {u : Fin n → AvoidanceControl} {d eps : ℝ}
    {rho : Fin n → Fin K → Bool} {alpha beta : Fin n → Fin n → Bool}
    (hfeas : RecoveryModel2Feasible aircraft u d eps rho alpha beta)
    {i j : Fin n} (hij : i < j) {mi mj : Fin K}
    (hmi : rho i mi = true) (hmj : rho j mj = true) (hlt : mj < mi) :
    beta i j = true := by
  rcases existsUnique_selected_period (hfeas.assignOne i) with ⟨mi', _, huniqi⟩
  rcases existsUnique_selected_period (hfeas.assignOne j) with ⟨mj', _, huniqj⟩
  obtain rfl : mi = mi' := huniqi mi hmi
  obtain rfl : mj = mj' := huniqj mj hmj
  have hord := hfeas.orderBeta i j hij
  rw [weighted_sum_of_unique_true hmi huniqi, weighted_sum_of_unique_true hmj huniqj] at hord
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le mj.val) mj.isLt)
  have hpos : (0 : ℝ) < ((mi : ℝ) - (mj : ℝ)) / (K : ℝ) :=
    div_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt)) hK
  cases h : beta i j
  · simp [h] at hord; linarith
  · rfl

/-- Stage 2 linear objective function `∑_{i ∈ A} ∑_{m ∈ T} a_i ρ_{im} t_m²` of Model 2. -/
def recoveryObjective {n K : ℕ} (aCost : Fin n → ℝ) (eps : ℝ)
    (rho : Fin n → Fin K → Bool) : ℝ :=
  ∑ i : Fin n, ∑ m : Fin K, aCost i * (if rho i m then 1 else 0) * (gridTime eps m) ^ 2

/-- Definitional unfolding of `recoveryObjective`. -/
theorem recoveryObjective_def {n K : ℕ} (aCost : Fin n → ℝ) (eps : ℝ)
    (rho : Fin n → Fin K → Bool) :
    recoveryObjective aCost eps rho =
      ∑ i : Fin n, ∑ m : Fin K,
        aCost i * (if rho i m then 1 else 0) * (gridTime eps m) ^ 2 := by rfl

/-- Under one-hot assignment `∑_m ρ_{im} = 1`, `recoveryObjective` equals
`∑_i a_i (assignedRecoveryTime eps (rho i))²`. -/
theorem recoveryObjective_eq_assigned {n K : ℕ} (aCost : Fin n → ℝ) (eps : ℝ)
    {rho : Fin n → Fin K → Bool}
    (hone : ∀ i : Fin n, (∑ m : Fin K, if rho i m then (1 : ℝ) else 0) = 1) :
    recoveryObjective aCost eps rho =
      ∑ i : Fin n, aCost i * (assignedRecoveryTime eps (rho i)) ^ 2 := by
  rw [recoveryObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases existsUnique_selected_period (hone i) with ⟨mi, hmi, huniq⟩
  rw [assignedRecoveryTime_eq_gridTime (hone i) hmi, Finset.sum_eq_single mi]
  · simp [hmi]
  · intro m _ hne
    have hf : rho i m = false := by
      cases h : rho i m
      · rfl
      · exact False.elim (hne (huniq m h))
    simp [hf]
  · intro h; exact False.elim (h (Finset.mem_univ mi))

/-- When each aircraft `i` selects period `sel i` uniquely, `recoveryObjective` equals
`∑_i a_i (gridTime eps (sel i))²`. -/
theorem recoveryObjective_eq_selected {n K : ℕ} (aCost : Fin n → ℝ) (eps : ℝ)
    (rho : Fin n → Fin K → Bool) (sel : Fin n → Fin K)
    (hsel : ∀ i, rho i (sel i) = true)
    (huniq : ∀ i m, rho i m = true → m = sel i) :
    recoveryObjective aCost eps rho = ∑ i : Fin n, aCost i * (gridTime eps (sel i)) ^ 2 := by
  rw [recoveryObjective_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (sel i)]
  · simp [hsel i]
  · intro m _ hne
    have hf : rho i m = false := by
      cases h : rho i m
      · rfl
      · exact False.elim (hne (huniq i m h))
    simp [hf]
  · intro h; exact False.elim (h (Finset.mem_univ (sel i)))

/-- Nonnegativity of `recoveryObjective` whenever every aircraft weight `a_i ≥ 0`. -/
theorem recoveryObjective_nonneg {n K : ℕ} {aCost : Fin n → ℝ} (ha : ∀ i, 0 ≤ aCost i)
    (eps : ℝ) (rho : Fin n → Fin K → Bool) :
    0 ≤ recoveryObjective aCost eps rho := by
  rw [recoveryObjective_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ ?_
  have h1 : 0 ≤ aCost i * (if rho i m then (1 : ℝ) else 0) := by cases rho i m <;> simp [ha i]
  exact mul_nonneg h1 (sq_nonneg _)

/-- Full-horizon soundness theorem for the two-stage avoidance-and-recovery trajectory model:
if the avoidance trajectories satisfy pairwise separation on `[0, ∞)` and `(ρ, α, β)` is feasible
for repaired Model 2, then the piecewise linear trajectories `fullTrajectory` under the assigned
recovery times `assignedRecoveryTime eps (rho i)` remain separated by at least `d` for all `t ≥ 0`
and all pairs `i < j`. -/
theorem recoveryModel2_full_horizon_separated {n K : ℕ} {aircraft : Fin n → Aircraft}
    {u : Fin n → AvoidanceControl} {d eps : ℝ}
    {rho : Fin n → Fin K → Bool} {alpha beta : Fin n → Fin n → Bool}
    (hd : 0 ≤ d) (heps : 0 < eps)
    (hAA : ∀ i j : Fin n, i < j → ∀ t : ℝ, 0 ≤ t →
      d ≤ ‖relAvoidancePosition (aircraft i) (aircraft j) (u i) (u j) t‖)
    (hfeas : RecoveryModel2Feasible aircraft u d eps rho alpha beta) :
    ∀ i j : Fin n, i < j → ∀ t : ℝ, 0 ≤ t →
      d ≤ ‖fullTrajectory (aircraft i) (u i) (assignedRecoveryTime eps (rho i)) t -
        fullTrajectory (aircraft j) (u j) (assignedRecoveryTime eps (rho j)) t‖ := by
  intro i j hij t ht
  rcases existsUnique_selected_period (hfeas.assignOne i) with ⟨mi, hmi, _⟩
  rcases existsUnique_selected_period (hfeas.assignOne j) with ⟨mj, hmj, _⟩
  rw [assignedRecoveryTime_eq_gridTime (hfeas.assignOne i) hmi,
    assignedRecoveryTime_eq_gridTime (hfeas.assignOne j) hmj]
  set ti : ℝ := gridTime eps mi
  set tj : ℝ := gridTime eps mj
  have hti0 : 0 ≤ ti := by
    change 0 ≤ gridTime eps mi; rw [gridTime_def]
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt heps)
  have htj0 : 0 ≤ tj := by
    change 0 ≤ gridTime eps mj; rw [gridTime_def]
    exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt heps)
  have hRR_safe : SafePairRR (aircraft i) (aircraft j) (u i) (u j) d ti tj := by
    by_contra hnot
    have hexcl := hfeas.exclRR i j hij mi mj hnot
    simp [hmi, hmj] at hexcl; linarith
  rcases lt_trichotomy mi mj with hlt | heq | hgt
  · have hti_le_tj : ti ≤ tj := gridTime_mono (le_of_lt heps) (le_of_lt hlt)
    have halpha : alpha i j = true := ordering_indicator_forces_alpha hfeas hij hmi hmj hlt
    have hRA_safe : SafePairRA (aircraft i) (aircraft j) (u i) (u j) d ti tj := by
      by_contra hnot
      have hexcl := hfeas.exclRA i j hij mi mj hnot
      simp [hmi, hmj, halpha] at hexcl; linarith
    have hinitRA : d ≤ ‖relPosRA (aircraft i) (aircraft j) (u i) (u j) ti‖ := by
      rw [relPosRA_def, ← relAvoidancePosition_def]; exact hAA i j hij ti hti0
    have hsepRA := (safePairRA_iff_separated hd hinitRA).mp hRA_safe
    by_cases ht1 : t ≤ ti
    · rw [fullTrajectory_of_le _ _ ht1, fullTrajectory_of_le _ _ (le_trans ht1 hti_le_tj),
        ← relAvoidancePosition_def]
      exact hAA i j hij t ht
    · by_cases ht2 : t ≤ tj
      · exact hsepRA t ⟨le_of_not_ge ht1, ht2⟩
      · have hmax : max ti tj = tj := max_eq_right hti_le_tj
        have hinitRR : d ≤ ‖relPosRR (aircraft i) (aircraft j) (u i) (u j) ti tj‖ := by
          rw [relPosRR_def, hmax]; exact hsepRA tj ⟨hti_le_tj, le_refl tj⟩
        exact (safePairRR_iff_separated hd hinitRR).mp hRR_safe t (by rw [hmax]; linarith)
  · have hteq : ti = tj := by simp [ti, tj, heq]
    by_cases ht1 : t ≤ ti
    · rw [fullTrajectory_of_le _ _ ht1, fullTrajectory_of_le _ _ (hteq ▸ ht1),
        ← relAvoidancePosition_def]
      exact hAA i j hij t ht
    · have hmax : max ti tj = ti := by rw [hteq, max_self]
      have hinitRR : d ≤ ‖relPosRR (aircraft i) (aircraft j) (u i) (u j) ti tj‖ := by
        rw [relPosRR_def, hmax, fullTrajectory_at_recovery, hteq, fullTrajectory_at_recovery,
          ← relAvoidancePosition_def]
        exact hAA i j hij tj htj0
      exact (safePairRR_iff_separated hd hinitRR).mp hRR_safe t (by rw [hmax]; linarith)
  · have htj_le_ti : tj ≤ ti := gridTime_mono (le_of_lt heps) (le_of_lt hgt)
    have hbeta : beta i j = true := ordering_indicator_forces_beta hfeas hij hmi hmj hgt
    have hAR_safe : SafePairAR (aircraft i) (aircraft j) (u i) (u j) d ti tj := by
      by_contra hnot
      have hexcl := hfeas.exclAR i j hij mi mj hnot
      simp [hmi, hmj, hbeta] at hexcl; linarith
    have hinitAR : d ≤ ‖relPosAR (aircraft i) (aircraft j) (u i) (u j) tj‖ := by
      rw [relPosAR_def, ← relAvoidancePosition_def]; exact hAA i j hij tj htj0
    have hsepAR := (safePairAR_iff_separated hd hinitAR).mp hAR_safe
    by_cases ht1 : t ≤ tj
    · rw [fullTrajectory_of_le _ _ (le_trans ht1 htj_le_ti), fullTrajectory_of_le _ _ ht1,
        ← relAvoidancePosition_def]
      exact hAA i j hij t ht
    · by_cases ht2 : t ≤ ti
      · exact hsepAR t ⟨le_of_not_ge ht1, ht2⟩
      · have hmax : max ti tj = ti := max_eq_left htj_le_ti
        have hinitRR : d ≤ ‖relPosRR (aircraft i) (aircraft j) (u i) (u j) ti tj‖ := by
          rw [relPosRR_def, hmax]; exact hsepAR ti ⟨htj_le_ti, le_refl ti⟩
        exact (safePairRR_iff_separated hd hinitRR).mp hRR_safe t (by rw [hmax]; linarith)

/-! ### Joint two-stage conflict-resolution witness and discrepancy counterexamples -/

/-- Joint intended-domain witness for both Stage 1 (Model 1) and Stage 2 (repaired Model 2):
two head-on colliding aircraft `a0` (at `(10, 0)` heading west to `(-10, 0)` at speed `1`) and
`a1` (at `(0, 0)` heading east to `(20, 0)` at speed `1`) satisfy `initiallyInConflict a0 a1 5`;
`a0` executes a `-π / 2` avoidance manoeuvre (`f_0 = true`) until `t_0 = 15` (`m_0 = 1`, `ε = 15`)
before recovering along the `(15, 20, 25)` right triangle to `(-10, 0)` at `t = 40`, while `a1`
remains nominal (`f_1 = false`, `t_1 = 0`), jointly satisfying `AvoidanceModel1Feasible` and
`RecoveryModel2Feasible`, reaching both target waypoints, and maintaining `≥ 5` separation on
`[0, ∞)`. -/
theorem witnessHeadOnTwoStageResolution :
    let a0 : Aircraft := ⟨mkVec2 10 0, mkVec2 (-10) 0, 1, Real.pi⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let aircraft : Fin 2 → Aircraft := ![a0, a1]
    let b : AvoidanceBounds := ⟨1 / 2, 3 / 2, -Real.pi, Real.pi⟩
    let bounds : Fin 2 → AvoidanceBounds := fun _ ↦ b
    let u0 : AvoidanceControl := ⟨1, -Real.pi / 2⟩
    let u : Fin 2 → AvoidanceControl := ![u0, AvoidanceControl.nominal]
    let f : Fin 2 → Bool := ![true, false]
    let z : Fin 2 → Fin 2 → Bool := fun _ _ ↦ false
    let rho : Fin 2 → Fin 2 → Bool := ![fun m ↦ m == 1, fun m ↦ m == 0]
    let alpha : Fin 2 → Fin 2 → Bool := fun _ _ ↦ false
    let beta : Fin 2 → Fin 2 → Bool := fun _ _ ↦ true
    initiallyInConflict a0 a1 5 ∧
      AvoidanceModel1Feasible aircraft bounds 5 u f z ∧
      RecoveryModel2Feasible aircraft u 5 15 rho alpha beta ∧
      fullTrajectory a0 u0 (assignedRecoveryTime 15 (rho 0)) 40 = a0.targetPos ∧
      fullTrajectory a1 AvoidanceControl.nominal (assignedRecoveryTime 15 (rho 1)) 20 =
        a1.targetPos ∧
      (∀ i j : Fin 2, i < j → ∀ t : ℝ, 0 ≤ t →
        5 ≤ ‖fullTrajectory (aircraft i) (u i) (assignedRecoveryTime 15 (rho i)) t -
          fullTrajectory (aircraft j) (u j) (assignedRecoveryTime 15 (rho j)) t‖) := by
  intro a0 a1 aircraft b bounds u0 u f z rho alpha beta
  have hp0 : relInitialPos a0 a1 = mkVec2 10 0 := by ext k; fin_cases k <;> simp [a0, a1]
  have hv_nom : relAvoidanceVelocity a0 a1 AvoidanceControl.nominal AvoidanceControl.nominal =
      mkVec2 (-2) 0 := by
    ext k; fin_cases k
    · simp [a0, a1]; norm_num
    · simp [a0, a1]
  have hv0 : a0.avoidanceVelocity u0 = mkVec2 0 1 := by
    have hangle : Real.pi + -Real.pi / 2 = Real.pi / 2 := by ring
    ext k; fin_cases k
    · simp [a0, u0, hangle]
    · simp [a0, u0, hangle]
  have hv1 : a1.avoidanceVelocity AvoidanceControl.nominal = mkVec2 1 0 := by
    ext k; fin_cases k <;> simp [a1]
  have hv_avoid : relAvoidanceVelocity a0 a1 u0 AvoidanceControl.nominal = mkVec2 (-1) 1 := by
    rw [relAvoidanceVelocity_def, hv0, hv1]; ext k; fin_cases k <;> simp
  have hconf : initiallyInConflict a0 a1 5 := by
    rw [initiallyInConflict_def, hp0, hv_nom, sepQuadForm_def, tMin_def, planarCross_mkVec2,
      inner_mkVec2, norm_sq_mkVec2]
    constructor <;> norm_num
  have hadm0 : u0 ∈ b.admissibleSet := by
    rw [AvoidanceBounds.mem_admissibleSet_iff]
    exact ⟨by norm_num [b, u0], by norm_num [b, u0], by simp [b, u0]; linarith [Real.pi_pos],
      by simp [b, u0]; linarith [Real.pi_pos]⟩
  have hadm1 : AvoidanceControl.nominal ∈ b.admissibleSet := by
    rw [AvoidanceBounds.mem_admissibleSet_iff]
    exact ⟨by norm_num [b], by norm_num [b], by simp [b]; linarith [Real.pi_pos],
      by simp [b]; linarith [Real.pi_pos]⟩
  have hfeas1 : AvoidanceModel1Feasible aircraft bounds 5 u f z := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
      change pairDisjunctiveSeparated a0 a1 5 u0 AvoidanceControl.nominal false
      rw [pairDisjunctiveSeparated_def, hp0, hv_avoid]; exact witnessLateralBypass.2.1
    · intro i j hij _; fin_cases i <;> fin_cases j <;> simp at hij; simp [f]
    · intro i; fin_cases i
      · exact hadm0
      · exact hadm1
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
      exact relAvoidanceVelocity_mem_pairVelocityBox a0 a1 hadm0 hadm1
    · intro i; fin_cases i
      · exact (manoeuvreLinking_true_iff b u0).mpr hadm0
      · change ManoeuvreLinking b AvoidanceControl.nominal false; simp
  have hpos0_15 : a0.avoidancePosition u0 15 = mkVec2 10 15 := by
    rw [Aircraft.avoidancePosition_def, hv0]; ext k; fin_cases k <;> simp [a0]
  have hdr0 : recoveryDistance a0 u0 15 = 25 := by
    have hsub : a0.avoidancePosition u0 15 - a0.targetPos = mkVec2 20 15 := by
      rw [hpos0_15]; ext k; fin_cases k
      · simp [a0]; norm_num
      · simp [a0]
    have hsq : recoveryDistance a0 u0 15 ^ 2 = 625 := by
      rw [recoveryDistance_def, hsub, norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg (a0.avoidancePosition u0 15 - a0.targetPos),
      recoveryDistance_def a0 u0 15]
  have hrec0 : recoveryVelocity a0 u0 15 = mkVec2 (-4 / 5) (-3 / 5) := by
    rw [recoveryVelocity_def, hdr0, hpos0_15]
    ext k; fin_cases k
    · simp [a0]; norm_num
    · simp [a0]; norm_num
  have hdr1 : recoveryDistance a1 AvoidanceControl.nominal 0 = 20 := by
    have hsub : a1.avoidancePosition AvoidanceControl.nominal 0 - a1.targetPos =
        mkVec2 (-20) 0 := by
      ext k; fin_cases k <;> simp [a1]
    have hsq : recoveryDistance a1 AvoidanceControl.nominal 0 ^ 2 = 400 := by
      rw [recoveryDistance_def, hsub, norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg (a1.avoidancePosition AvoidanceControl.nominal 0 - a1.targetPos),
      recoveryDistance_def a1 AvoidanceControl.nominal 0]
  have hrec1 : recoveryVelocity a1 AvoidanceControl.nominal 0 = mkVec2 1 0 := by
    rw [recoveryVelocity_def, hdr1]; ext k; fin_cases k <;> simp [a1]
  have hAR10 : SafePairAR a0 a1 u0 AvoidanceControl.nominal 5
      (gridTime 15 (1 : Fin 2)) (gridTime 15 (0 : Fin 2)) := by
    rw [safePairAR_def]; left
    simp only [Fin.val_zero, gridTime_zero]
    have hpAR : relPosAR a0 a1 u0 AvoidanceControl.nominal 0 = mkVec2 10 0 := by
      rw [relPosAR_def, Aircraft.avoidancePosition_zero, Aircraft.avoidancePosition_zero,
        ← relInitialPos_def]
      exact hp0
    have hvAR : relVelAR a0 a1 u0 AvoidanceControl.nominal 0 = mkVec2 (-1) 1 := by
      rw [relVelAR_def, hv0, hrec1]; ext k; fin_cases k <;> simp
    rw [hpAR, hvAR, sepQuadForm_def, planarCross_mkVec2, norm_sq_mkVec2]; norm_num
  have hRR10 : SafePairRR a0 a1 u0 AvoidanceControl.nominal 5
      (gridTime 15 (1 : Fin 2)) (gridTime 15 (0 : Fin 2)) := by
    rw [safePairRR_def]; left
    simp only [Fin.val_one, Fin.val_zero, gridTime_one, gridTime_zero]
    have hpRR : relPosRR a0 a1 u0 AvoidanceControl.nominal 15 0 = mkVec2 (-5) 15 := by
      rw [relPosRR_def, max_eq_left (by norm_num : (0 : ℝ) ≤ 15), fullTrajectory_at_recovery,
        hpos0_15, fullTrajectory_of_ge a1 AvoidanceControl.nominal (by norm_num : (0 : ℝ) ≤ 15),
        Aircraft.avoidancePosition_zero, hrec1]
      ext k; fin_cases k
      · simp [a1]; norm_num
      · simp [a1]
    have hvRR : relVelRR a0 a1 u0 AvoidanceControl.nominal 15 0 = mkVec2 (-9 / 5) (-3 / 5) := by
      rw [relVelRR_def, hrec0, hrec1]
      ext k; fin_cases k
      · simp; norm_num
      · simp
    rw [hpRR, hvRR, sepQuadForm_def, planarCross_mkVec2, norm_sq_mkVec2]; norm_num
  have hone : ∀ i : Fin 2, (∑ m : Fin 2, if rho i m then (1 : ℝ) else 0) = 1 := by
    intro i; fin_cases i <;> simp [rho]
  have hfeas2 : RecoveryModel2Feasible aircraft u 5 15 rho alpha beta := by
    refine ⟨hone, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | clear hij
      change (0 : ℝ) ≥ ((∑ m : Fin 2, (m : ℝ) * (if (m == 0) then (1 : ℝ) else 0)) -
        (∑ m : Fin 2, (m : ℝ) * (if (m == 1) then (1 : ℝ) else 0))) / (2 : ℝ)
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one]; norm_num
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | clear hij
      change (1 : ℝ) ≥ ((∑ m : Fin 2, (m : ℝ) * (if (m == 1) then (1 : ℝ) else 0)) -
        (∑ m : Fin 2, (m : ℝ) * (if (m == 0) then (1 : ℝ) else 0))) / (2 : ℝ)
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one]; norm_num
    · intro i j _; simp [alpha, beta]
    · intro i j hij m k hnot
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | clear hij
      fin_cases m <;> fin_cases k
      · change (0 : ℝ) + 1 ≤ 2 - 1; norm_num
      · simp [rho, beta]
      · exact False.elim (hnot hAR10)
      · change (1 : ℝ) + 0 ≤ 2 - 1; norm_num
    · intro i j hij m k _
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | clear hij
      fin_cases m <;> fin_cases k
      · simp [rho, alpha]
      · simp [rho, alpha]
      · change (1 : ℝ) + 1 ≤ 2 - 0; norm_num
      · simp [rho, alpha]
    · intro i j hij m k hnot
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | clear hij
      fin_cases m <;> fin_cases k
      · simp [rho]
      · simp [rho]
      · exact False.elim (hnot hRR10)
      · simp [rho]
  have hass0 : assignedRecoveryTime 15 (rho 0) = 15 := by
    rw [assignedRecoveryTime_eq_gridTime (hone 0) (m₀ := 1) (by decide)]
    simp
  have hass1 : assignedRecoveryTime 15 (rho 1) = 0 := by
    rw [assignedRecoveryTime_eq_gridTime (hone 1) (m₀ := 0) (by decide)]
    simp
  have hinit_lt : ∀ i j : Fin 2, i < j → 5 < ‖relInitialPos (aircraft i) (aircraft j)‖ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | clear hij
    change 5 < ‖relInitialPos a0 a1‖
    have hsq : ‖relInitialPos a0 a1‖ ^ 2 = 100 := by rw [hp0, norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg (relInitialPos a0 a1)]
  have hAA := avoidanceModel1_all_pairs_separated (by norm_num) hinit_lt hfeas1
  refine ⟨hconf, hfeas1, hfeas2, ?_, ?_,
    recoveryModel2_full_horizon_separated (by norm_num) (by norm_num) hAA hfeas2⟩
  · rw [hass0]
    have h40 : (40 : ℝ) = 15 + recoveryDistance a0 u0 15 / a0.initSpeed := by
      rw [hdr0]; norm_num [a0]
    rw [h40]
    exact fullTrajectory_reaches_target a0 u0 15 (by norm_num [a0]) (by linarith)
  · rw [hass1]
    have h20 : (20 : ℝ) = 0 + recoveryDistance a1 AvoidanceControl.nominal 0 / a1.initSpeed := by
      rw [hdr1]; norm_num [a1]
    rw [h20]
    exact fullTrajectory_reaches_target a1 AvoidanceControl.nominal 0 (by norm_num [a1])
      (by linarith)

private lemma recoveryVelocity_parallel_lane (y : ℝ) (m : Fin 2) :
    let a : Aircraft := ⟨mkVec2 0 y, mkVec2 20 y, 1, 0⟩
    recoveryVelocity a AvoidanceControl.nominal (gridTime 1 m) = mkVec2 1 0 := by
  intro a
  have hvel : a.avoidanceVelocity AvoidanceControl.nominal = mkVec2 1 0 := by
    ext k; fin_cases k <;> simp [a]
  fin_cases m
  · rw [Fin.zero_eta, Fin.val_zero, gridTime_zero]
    have hdr : recoveryDistance a AvoidanceControl.nominal 0 = 20 := by
      have hsub : a.avoidancePosition AvoidanceControl.nominal 0 - a.targetPos =
          mkVec2 (-20) 0 := by ext k; fin_cases k <;> simp [a]
      have hsq : recoveryDistance a AvoidanceControl.nominal 0 ^ 2 = 400 := by
        rw [recoveryDistance_def, hsub, norm_sq_mkVec2]; norm_num
      nlinarith [norm_nonneg (a.avoidancePosition AvoidanceControl.nominal 0 - a.targetPos),
        recoveryDistance_def a AvoidanceControl.nominal 0]
    rw [recoveryVelocity_def, hdr]
    ext k; fin_cases k <;> simp [a]
  · rw [Fin.mk_one, Fin.val_one, gridTime_one]
    have hpos1 : a.avoidancePosition AvoidanceControl.nominal 1 = mkVec2 1 y := by
      rw [Aircraft.avoidancePosition_def, hvel]
      ext k; fin_cases k <;> simp [a]
    have hdr1 : recoveryDistance a AvoidanceControl.nominal 1 = 19 := by
      have hsub : a.avoidancePosition AvoidanceControl.nominal 1 - a.targetPos =
          mkVec2 (-19) 0 := by
        rw [hpos1]; ext k; fin_cases k
        · simp [a]; norm_num
        · simp [a]
      have hsq : recoveryDistance a AvoidanceControl.nominal 1 ^ 2 = 361 := by
        rw [recoveryDistance_def, hsub, norm_sq_mkVec2]; norm_num
      nlinarith [norm_nonneg (a.avoidancePosition AvoidanceControl.nominal 1 - a.targetPos),
        recoveryDistance_def a AvoidanceControl.nominal 1]
    rw [recoveryVelocity_def, hdr1, hpos1]
    ext k; fin_cases k
    · simp [a]; norm_num
    · simp [a]

/-- `Aircraft`-level collision counterexample for the reversed ordering signs in Model 2:
with `d = 5`, `ε = 1`, `K = 2`, aircraft `a0` at `(0, 6)` (`v̂_0 = 6`, `q_0 = 1/6`, `θ̂_0 = -π/2`,
`θ_0 = π/2`, target `(0, -14)`) and `a1` at `(0, 0)` (`v̂_1 = 1`, nominal, target `(20, 0)`) have
globally conflict-free avoidance trajectories (`6 > 5`), and the schedule `(m_0 = 0, m_1 = 1)`
with `α_{01} = false, β_{01} = true` satisfies every constraint of Model 2 under the printed
sign convention `α_{ij} ≥ (m_i - m_j)/|T|`, `β_{ij} ≥ (m_j - m_i)/|T|`, yet violates separation
at `t = 1` (`‖p_0^{full}(1) - p_1^{full}(1)‖ = 1 < 5`). -/
theorem counterexample_alpha_beta_sign_swap :
    let a0 : Aircraft := ⟨mkVec2 0 6, mkVec2 0 (-14), 6, -Real.pi / 2⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let u0 : AvoidanceControl := ⟨1 / 6, Real.pi / 2⟩
    let u1 : AvoidanceControl := AvoidanceControl.nominal
    let rho : Fin 2 → Fin 2 → Bool := ![fun m ↦ m == 0, fun m ↦ m == 1]
    let alpha : Bool := false
    let beta : Bool := true
    (∀ t : ℝ, 0 ≤ t → 5 ≤ ‖relAvoidancePosition a0 a1 u0 u1 t‖) ∧
      (∀ i : Fin 2, (∑ m : Fin 2, if rho i m then (1 : ℝ) else 0) = 1) ∧
      ((if alpha then (1 : ℝ) else 0) ≥
        ((∑ m : Fin 2, (m : ℝ) * (if rho 0 m then 1 else 0)) -
          (∑ m : Fin 2, (m : ℝ) * (if rho 1 m then 1 else 0))) / (2 : ℝ)) ∧
      ((if beta then (1 : ℝ) else 0) ≥
        ((∑ m : Fin 2, (m : ℝ) * (if rho 1 m then 1 else 0)) -
          (∑ m : Fin 2, (m : ℝ) * (if rho 0 m then 1 else 0))) / (2 : ℝ)) ∧
      ((if alpha then (1 : ℝ) else 0) + (if beta then 1 else 0) ≤ 1) ∧
      (∀ m k : Fin 2, ¬ SafePairAR a0 a1 u0 u1 5 (gridTime 1 m) (gridTime 1 k) →
        (if rho 0 m then (1 : ℝ) else 0) + (if rho 1 k then 1 else 0) ≤
          2 - (if beta then 1 else 0)) ∧
      (∀ m k : Fin 2, ¬ SafePairRA a0 a1 u0 u1 5 (gridTime 1 m) (gridTime 1 k) →
        (if rho 0 m then (1 : ℝ) else 0) + (if rho 1 k then 1 else 0) ≤
          2 - (if alpha then 1 else 0)) ∧
      (∀ m k : Fin 2, ¬ SafePairRR a0 a1 u0 u1 5 (gridTime 1 m) (gridTime 1 k) →
        (if rho 0 m then (1 : ℝ) else 0) + (if rho 1 k then 1 else 0) ≤ 1) ∧
      ‖fullTrajectory a0 u0 (assignedRecoveryTime 1 (rho 0)) 1 -
          fullTrajectory a1 u1 (assignedRecoveryTime 1 (rho 1)) 1‖ < 5 := by
  intro a0 a1 u0 u1 rho alpha beta
  have hvel0 : a0.avoidanceVelocity u0 = mkVec2 1 0 := by
    have hsum : -Real.pi / 2 + Real.pi / 2 = 0 := by ring
    ext k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Aircraft.avoidanceVelocity_x, a0, u0, hsum,
        Real.cos_zero]; norm_num
    · simp only [Fin.mk_one, Fin.isValue, Aircraft.avoidanceVelocity_y, a0, u0, hsum,
        Real.sin_zero]; norm_num
  have hvel1 : a1.avoidanceVelocity u1 = mkVec2 1 0 := by ext k; fin_cases k <;> simp [a1, u1]
  have hsepAA : ∀ t : ℝ, 0 ≤ t → 5 ≤ ‖relAvoidancePosition a0 a1 u0 u1 t‖ := by
    intro t _
    have hrel : relAvoidancePosition a0 a1 u0 u1 t = mkVec2 0 6 := by
      rw [relAvoidancePosition_eq, relAvoidanceVelocity_def, hvel0, hvel1, sub_self, smul_zero,
        add_zero]
      ext k; fin_cases k <;> simp [a0, a1]
    rw [hrel]
    have hsq : ‖mkVec2 0 6‖ ^ 2 = 36 := by rw [norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg (mkVec2 0 6)]
  have hrec0 : recoveryVelocity a0 u0 0 = mkVec2 0 (-6) := by
    have hsub : a0.avoidancePosition u0 0 - a0.targetPos = mkVec2 0 20 := by
      ext k; fin_cases k
      · simp [a0]
      · simp [a0]; norm_num
    have hdr : recoveryDistance a0 u0 0 = 20 := by
      have hsq : recoveryDistance a0 u0 0 ^ 2 = 400 := by
        rw [recoveryDistance_def, hsub, norm_sq_mkVec2]; norm_num
      nlinarith [norm_nonneg (a0.avoidancePosition u0 0 - a0.targetPos),
        recoveryDistance_def a0 u0 0]
    rw [recoveryVelocity_def, hdr]
    ext k; fin_cases k
    · simp [a0]
    · simp [a0]; norm_num
  have hrec1 : recoveryVelocity a1 u1 1 = mkVec2 1 0 := by
    simpa [a1, u1] using recoveryVelocity_parallel_lane 0 1
  have hAR01 : SafePairAR a0 a1 u0 u1 5 (gridTime 1 (0 : Fin 2)) (gridTime 1 (1 : Fin 2)) := by
    rw [safePairAR_def]; left
    simp only [Fin.val_one, gridTime_one]
    have hvAR : relVelAR a0 a1 u0 u1 1 = 0 := by
      rw [relVelAR_def, hvel0, hrec1, sub_self]
    rw [hvAR, sepQuadForm_zero]
  have hp0_at1 : fullTrajectory a0 u0 0 1 = mkVec2 0 0 := by
    rw [fullTrajectory_of_ge a0 u0 (by norm_num : (0 : ℝ) ≤ 1), Aircraft.avoidancePosition_zero,
      hrec0]
    ext k; fin_cases k <;> simp [a0]
  have hp1_at1 : fullTrajectory a1 u1 1 1 = mkVec2 1 0 := by
    rw [fullTrajectory_at_recovery, Aircraft.avoidancePosition_def, hvel1]
    ext k; fin_cases k <;> simp [a1]
  have hRR01 : SafePairRR a0 a1 u0 u1 5 (gridTime 1 (0 : Fin 2)) (gridTime 1 (1 : Fin 2)) := by
    rw [safePairRR_def]; right
    simp only [Fin.val_zero, Fin.val_one, gridTime_zero, gridTime_one]
    have hpRR : relPosRR a0 a1 u0 u1 0 1 = mkVec2 (-1) 0 := by
      rw [relPosRR_def, max_eq_right (by norm_num : (0 : ℝ) ≤ 1), hp0_at1, hp1_at1]
      ext k; fin_cases k <;> simp
    have hvRR : relVelRR a0 a1 u0 u1 0 1 = mkVec2 (-1) (-6) := by
      rw [relVelRR_def, hrec0, hrec1]
      ext k; fin_cases k <;> simp
    rw [hpRR, hvRR, tMin_def, inner_mkVec2, norm_sq_mkVec2]
    norm_num
  have hone : ∀ i : Fin 2, (∑ m : Fin 2, if rho i m then (1 : ℝ) else 0) = 1 := by
    intro i; fin_cases i <;> simp [rho]
  have hass0 : assignedRecoveryTime 1 (rho 0) = 0 := by
    rw [assignedRecoveryTime_eq_gridTime (hone 0) (m₀ := 0) (by decide)]; simp
  have hass1 : assignedRecoveryTime 1 (rho 1) = 1 := by
    rw [assignedRecoveryTime_eq_gridTime (hone 1) (m₀ := 1) (by decide)]; simp
  refine ⟨hsepAA, hone, ?_, ?_, by simp [alpha, beta], ?_, ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, rho, alpha]; norm_num
  · simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, rho, beta]; norm_num
  · intro m k hnot
    fin_cases m <;> fin_cases k
    · change (1 : ℝ) + 0 ≤ 2 - 1; norm_num
    · exact False.elim (hnot hAR01)
    · simp [rho, beta]
    · change (0 : ℝ) + 1 ≤ 2 - 1; norm_num
  · intro m k _
    fin_cases m <;> fin_cases k
    · simp [rho, alpha]
    · change (1 : ℝ) + 1 ≤ 2 - 0; norm_num
    · simp [rho, alpha]
    · simp [rho, alpha]
  · intro m k hnot
    fin_cases m <;> fin_cases k
    · simp [rho]
    · exact False.elim (hnot hRR01)
    · simp [rho]
    · simp [rho]
  · rw [hass0, hass1, hp0_at1, hp1_at1]
    have hdiff : mkVec2 0 0 - mkVec2 1 0 = mkVec2 (-1) 0 := by ext k; fin_cases k <;> simp
    rw [hdiff]
    have hsq : ‖mkVec2 (-1) 0‖ ^ 2 = 1 := by rw [norm_sq_mkVec2]; norm_num
    nlinarith [norm_nonneg (mkVec2 (-1) 0)]

/-- `Aircraft`-level infeasibility counterexample for quantifying Model 2's conflict-exclusion
constraints over `Ω_{R_i R_j}` instead of its complement: on two parallel non-conflicting aircraft
separated by `10 > 5`, `SafePairRR` holds for every grid pair `(m, k) ∈ Fin 2 × Fin 2`, so imposing
`ρ_{0,m} + ρ_{1,k} ≤ 1` on `SafePairRR` eliminates every one-hot assignment `ρ`. -/
theorem counterexample_omega_complement_swap :
    let a0 : Aircraft := ⟨mkVec2 0 10, mkVec2 20 10, 1, 0⟩
    let a1 : Aircraft := ⟨mkVec2 0 0, mkVec2 20 0, 1, 0⟩
    let u := AvoidanceControl.nominal
    (∀ m k : Fin 2, SafePairRR a0 a1 u u 5 (gridTime 1 m) (gridTime 1 k)) ∧
      ¬ ∃ rho : Fin 2 → Fin 2 → Bool,
        (∀ i : Fin 2, (∑ m : Fin 2, if rho i m then (1 : ℝ) else 0) = 1) ∧
        (∀ m k : Fin 2, SafePairRR a0 a1 u u 5 (gridTime 1 m) (gridTime 1 k) →
          (if rho 0 m then (1 : ℝ) else 0) + (if rho 1 k then 1 else 0) ≤ 1) := by
  intro a0 a1 u
  have hall : ∀ m k : Fin 2, SafePairRR a0 a1 u u 5 (gridTime 1 m) (gridTime 1 k) := by
    intro m k
    rw [safePairRR_def]; left
    have hvRR : relVelRR a0 a1 u u (gridTime 1 m) (gridTime 1 k) = 0 := by
      rw [relVelRR_def, recoveryVelocity_parallel_lane 10 m, recoveryVelocity_parallel_lane 0 k,
        sub_self]
    rw [hvRR, sepQuadForm_zero]
  refine ⟨hall, ?_⟩
  rintro ⟨rho, hone, hexcl⟩
  rcases existsUnique_selected_period (hone 0) with ⟨m0, hm0, _⟩
  rcases existsUnique_selected_period (hone 1) with ⟨m1, hm1, _⟩
  have hc := hexcl m0 m1 (hall m0 m1)
  simp [hm0, hm1] at hc
  linarith

end Papers.arxiv_2203_11990
