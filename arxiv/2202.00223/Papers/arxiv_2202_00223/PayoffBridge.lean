module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Ramazi, Mohammad Hossein Roohi,
   "Characterizing Oscillations in Heterogeneous Populations of Coordinators and
   Anticoordinators", arXiv:2202.00223, https://arxiv.org/abs/2202.00223. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00223.Model
public import PaperLib.Optimization.GameTheory.Basic

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Payoff-Matrix Reductions, Individual-Agent Dynamics, and GameTheory Bridge

This module formalizes the two model-reduction bridges in Section 2 of Ramazi and Roohi
(`arXiv:2202.00223v1`, `arXiv:2202.00223`) and connects them to the canonical strategic-form game
framework in `PaperLib.Optimization.GameTheory.Basic` (`GameTheory`) under standard Lean axioms:

1. **Degenerate and out-of-range temper reduction**: analysis of the myopic best-response rule
   for arbitrary two-player payoff matrices `M : PayoffMatrix` in a population of size `n ≥ 2`
   when `M.sigma = 0` or `M.temper n ∉ [0, n - 1]`, together with canonical concrete payoff
   matrix realizations `coordMatrixOfTemper` and `antiMatrixOfTemper` for every type in a
   `Population`.
2. **Individual-agent best-response bisimulation**: explicit individual agent indexing
   `AgentId P` of cardinality `P.totalPop`, the surjective aggregate histogram projection
   `profileToState : (AgentId P → Strategy) → State P`, individual opponent `A`-counts
   `otherACount`, myopic payoff-maximizing updates `profileStep`, and exact forward/backward
   step commutation (`isStep_profileToState`, `exists_profileStep_of_isStep`).
3. **Canonical `GameTheory` bridge**: `agentUtility` lifts each agent's two-player payoff matrix
   to a strategic-form game over `AgentId P`, proving equivalence with `GameTheory.IsBestResponse`
   (under `.A`-preference tie-breaking) and connecting `IsEquilibrium (profileToState s)` to
   `GameTheory.IsNashEquilibrium`.
-/

public section

namespace Papers.arxiv_2202_00223

/-! ### Payoff-Matrix Best Responses and Degenerate / Out-of-Range Temper Reduction -/

/-- Myopic best-response strategy for a two-player payoff matrix `M` in a population of size `n`
against `numOtherA` opponents playing `A` (with tie-breaking in favor of `A`). -/
noncomputable def PayoffMatrix.bestResponse (M : PayoffMatrix) (n numOtherA : ℕ) : Strategy :=
  if M.payoffB n numOtherA ≤ M.payoffA n numOtherA then .A else .B

theorem PayoffMatrix.bestResponse_def (M : PayoffMatrix) (n numOtherA : ℕ) :
    M.bestResponse n numOtherA =
      if M.payoffB n numOtherA ≤ M.payoffA n numOtherA then .A else .B := by
  rfl

@[simp]
theorem PayoffMatrix.bestResponse_eq_A_iff (M : PayoffMatrix) (n numOtherA : ℕ) :
    M.bestResponse n numOtherA = .A ↔ M.payoffB n numOtherA ≤ M.payoffA n numOtherA := by
  by_cases h : M.payoffB n numOtherA ≤ M.payoffA n numOtherA <;> simp [bestResponse, h]

@[simp]
theorem PayoffMatrix.bestResponse_eq_B_iff (M : PayoffMatrix) (n numOtherA : ℕ) :
    M.bestResponse n numOtherA = .B ↔ M.payoffA n numOtherA < M.payoffB n numOtherA := by
  by_cases h : M.payoffB n numOtherA ≤ M.payoffA n numOtherA
  · simp [bestResponse, h, not_lt.mpr h]
  · simp [bestResponse, h, lt_of_not_ge h]

/-- Coordinator threshold update rule with temper `tau`: play `A` iff `tau ≤ numOtherA`. -/
noncomputable def coordRule (tau : ℝ) (numOtherA : ℕ) : Strategy :=
  if tau ≤ (numOtherA : ℝ) then .A else .B

theorem coordRule_def (tau : ℝ) (numOtherA : ℕ) :
    coordRule tau numOtherA = if tau ≤ (numOtherA : ℝ) then .A else .B := by
  rfl

@[simp]
theorem coordRule_eq_A_iff (tau : ℝ) (numOtherA : ℕ) :
    coordRule tau numOtherA = .A ↔ tau ≤ (numOtherA : ℝ) := by
  by_cases h : tau ≤ (numOtherA : ℝ) <;> simp [coordRule, h]

@[simp]
theorem coordRule_eq_B_iff (tau : ℝ) (numOtherA : ℕ) :
    coordRule tau numOtherA = .B ↔ (numOtherA : ℝ) < tau := by
  by_cases h : tau ≤ (numOtherA : ℝ)
  · simp [coordRule, h, not_lt.mpr h]
  · simp [coordRule, h, lt_of_not_ge h]

/-- Anticoordinator threshold update rule with temper `tau`: play `A` iff `numOtherA ≤ tau`. -/
noncomputable def antiRule (tau : ℝ) (numOtherA : ℕ) : Strategy :=
  if (numOtherA : ℝ) ≤ tau then .A else .B

theorem antiRule_def (tau : ℝ) (numOtherA : ℕ) :
    antiRule tau numOtherA = if (numOtherA : ℝ) ≤ tau then .A else .B := by
  rfl

@[simp]
theorem antiRule_eq_A_iff (tau : ℝ) (numOtherA : ℕ) :
    antiRule tau numOtherA = .A ↔ (numOtherA : ℝ) ≤ tau := by
  by_cases h : (numOtherA : ℝ) ≤ tau <;> simp [antiRule, h]

@[simp]
theorem antiRule_eq_B_iff (tau : ℝ) (numOtherA : ℕ) :
    antiRule tau numOtherA = .B ↔ tau < (numOtherA : ℝ) := by
  by_cases h : (numOtherA : ℝ) ≤ tau
  · simp [antiRule, h, not_lt.mpr h]
  · simp [antiRule, h, lt_of_not_ge h]

/-- When `0 < M.sigma`, the payoff best response coincides with `coordRule (M.temper n)`. -/
theorem PayoffMatrix.bestResponse_eq_coordRule_of_sigma_pos {M : PayoffMatrix}
    (hσ : 0 < M.sigma) (n numOtherA : ℕ) :
    M.bestResponse n numOtherA = coordRule (M.temper n) numOtherA := by
  have hiff := M.payoffB_le_payoffA_iff_of_sigma_pos hσ n numOtherA
  cases h : coordRule (M.temper n) numOtherA
  · exact (M.bestResponse_eq_A_iff n numOtherA).mpr (hiff.mpr ((coordRule_eq_A_iff _ _).mp h))
  · exact (M.bestResponse_eq_B_iff n numOtherA).mpr
      (lt_of_not_ge fun hle ↦ not_lt_of_ge (hiff.mp hle) ((coordRule_eq_B_iff _ _).mp h))

/-- When `M.sigma < 0`, the payoff best response coincides with `antiRule (M.temper n)`. -/
theorem PayoffMatrix.bestResponse_eq_antiRule_of_sigma_neg {M : PayoffMatrix}
    (hσ : M.sigma < 0) (n numOtherA : ℕ) :
    M.bestResponse n numOtherA = antiRule (M.temper n) numOtherA := by
  have hiff := M.payoffB_le_payoffA_iff_of_sigma_neg hσ n numOtherA
  cases h : antiRule (M.temper n) numOtherA
  · exact (M.bestResponse_eq_A_iff n numOtherA).mpr (hiff.mpr ((antiRule_eq_A_iff _ _).mp h))
  · exact (M.bestResponse_eq_B_iff n numOtherA).mpr
      (lt_of_not_ge fun hle ↦ not_lt_of_ge (hiff.mp hle) ((antiRule_eq_B_iff _ _).mp h))

/-- Degenerate `A`-dominant case (`M.sigma = 0` and `M.gamma ≤ 0` for `n ≥ 2`): `A` is always a
best response for every opponent count `A_j ≤ n - 1`, matching both a coordinator with in-range
temper `0 ∈ [0, n - 1]` and an anticoordinator with in-range temper `n - 1 ∈ [0, n - 1]`. -/
theorem PayoffMatrix.payoffB_le_payoffA_of_sigma_zero_of_gamma_nonpos {M : PayoffMatrix}
    {n numOtherA : ℕ} (hn : 2 ≤ n) (hσ : M.sigma = 0) (hγ : M.gamma ≤ 0)
    (hA : numOtherA ≤ n - 1) :
    M.payoffB n numOtherA ≤ M.payoffA n numOtherA ∧
      M.bestResponse n numOtherA = coordRule 0 numOtherA ∧
      M.bestResponse n numOtherA = antiRule ((n : ℝ) - 1) numOtherA ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1) ∧
      (n : ℝ) - 1 ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_nonneg : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hpay : M.payoffB n numOtherA ≤ M.payoffA n numOtherA := by
    rw [M.payoffB_le_payoffA_iff, hσ, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hγ hn1_nonneg
  have hbr : M.bestResponse n numOtherA = .A := (M.bestResponse_eq_A_iff n numOtherA).mpr hpay
  have hc0 : coordRule 0 numOtherA = .A := (coordRule_eq_A_iff 0 numOtherA).mpr (Nat.cast_nonneg _)
  have ha_le : (numOtherA : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (numOtherA : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hA
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    exact hcast
  have han : antiRule ((n : ℝ) - 1) numOtherA = .A :=
    (antiRule_eq_A_iff ((n : ℝ) - 1) numOtherA).mpr ha_le
  exact ⟨hpay, hbr.trans hc0.symm, hbr.trans han.symm, ⟨le_rfl, hn1_nonneg⟩, ⟨hn1_nonneg, le_rfl⟩⟩

/-- Degenerate `B`-dominant case (`M.sigma = 0` and `0 < M.gamma` for `n ≥ 2`): `B` is strictly
optimal for every opponent count `A_j ≤ n - 1`, matching both a coordinator with out-of-range
temper `n` and an anticoordinator with out-of-range temper `-1`. -/
theorem PayoffMatrix.not_payoffB_le_payoffA_of_sigma_zero_of_gamma_pos {M : PayoffMatrix}
    {n numOtherA : ℕ} (hn : 2 ≤ n) (hσ : M.sigma = 0) (hγ : 0 < M.gamma)
    (hA : numOtherA ≤ n - 1) :
    ¬ (M.payoffB n numOtherA ≤ M.payoffA n numOtherA) ∧
      (M.payoffB n numOtherA ≤ M.payoffA n numOtherA ↔ (n : ℝ) ≤ (numOtherA : ℝ)) ∧
      (M.payoffB n numOtherA ≤ M.payoffA n numOtherA ↔ (numOtherA : ℝ) ≤ -1) ∧
      M.bestResponse n numOtherA = coordRule (n : ℝ) numOtherA ∧
      M.bestResponse n numOtherA = antiRule (-1) numOtherA := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnot : ¬ (M.payoffB n numOtherA ≤ M.payoffA n numOtherA) := by
    rw [M.payoffB_le_payoffA_iff, hσ, zero_mul]
    exact not_le_of_gt (mul_pos hγ hn1_pos)
  have ha_lt_n : (numOtherA : ℝ) < (n : ℝ) := by
    have hcast : (numOtherA : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hA
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    linarith
  have hm1_lt : (-1 : ℝ) < (numOtherA : ℝ) := by
    have h0 : (0 : ℝ) ≤ (numOtherA : ℝ) := Nat.cast_nonneg _
    linarith
  have hbr : M.bestResponse n numOtherA = .B :=
    (M.bestResponse_eq_B_iff n numOtherA).mpr (lt_of_not_ge hnot)
  have hcn : coordRule (n : ℝ) numOtherA = .B := (coordRule_eq_B_iff (n : ℝ) numOtherA).mpr ha_lt_n
  have ham : antiRule (-1) numOtherA = .B := (antiRule_eq_B_iff (-1) numOtherA).mpr hm1_lt
  exact ⟨hnot, ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h (not_le_of_gt ha_lt_n)⟩,
    ⟨fun h ↦ absurd h hnot, fun h ↦ absurd h (not_le_of_gt hm1_lt)⟩,
    hbr.trans hcn.symm, hbr.trans ham.symm⟩

/-- No in-range temper `tau ∈ [0, n - 1]` (for `n ≥ 2`) can realize an unconditional `B`-dominant
agent on `{0, ..., n - 1}`: every coordinator with `tau ∈ [0, n - 1]` plays `A` at `A_j = n - 1`,
and every anticoordinator with `tau ∈ [0, n - 1]` plays `A` at `A_j = 0`. -/
theorem no_in_range_temper_always_B {n : ℕ} (hn : 2 ≤ n) {tau : ℝ}
    (htau : tau ∈ Set.Icc (0 : ℝ) ((n : ℝ) - 1)) :
    coordRule tau (n - 1) = .A ∧ antiRule tau 0 = .A ∧
      ¬ (∀ k ≤ n - 1, coordRule tau k = .B) ∧
      ¬ (∀ k ≤ n - 1, antiRule tau k = .B) := by
  have hcA : coordRule tau (n - 1) = .A := by
    rw [coordRule_eq_A_iff, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact htau.2
  have haA : antiRule tau 0 = .A := by
    rw [antiRule_eq_A_iff, Nat.cast_zero]
    exact htau.1
  refine ⟨hcA, haA, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hB := h (n - 1) le_rfl
    rw [hcA] at hB
    cases hB
  · have hB := h 0 (Nat.zero_le _)
    rw [haA] at hB
    cases hB

/-- Clamping a negative coordinator temper (`0 < M.sigma`, `M.temper n < 0`) to `0 ∈ [0, n - 1]`
preserves the best-response decision on `{0, ..., n - 1}`. -/
theorem PayoffMatrix.bestResponse_clamp_zero_of_sigma_pos_of_temper_neg {M : PayoffMatrix}
    {n numOtherA : ℕ} (hσ : 0 < M.sigma) (ht : M.temper n < 0) :
    M.bestResponse n numOtherA = coordRule 0 numOtherA ∧
      M.bestResponse n numOtherA = .A := by
  have h0 : (0 : ℝ) ≤ (numOtherA : ℝ) := Nat.cast_nonneg _
  have hA : M.bestResponse n numOtherA = .A := by
    rw [M.bestResponse_eq_coordRule_of_sigma_pos hσ, coordRule_eq_A_iff]
    linarith
  have hc0 : coordRule 0 numOtherA = .A := (coordRule_eq_A_iff 0 numOtherA).mpr h0
  exact ⟨hA.trans hc0.symm, hA⟩

/-- Clamping a large anticoordinator temper (`M.sigma < 0`, `n - 1 < M.temper n`) to
`n - 1 ∈ [0, n - 1]` preserves the best-response decision on `{0, ..., n - 1}`. -/
theorem PayoffMatrix.bestResponse_clamp_top_of_sigma_neg_of_temper_gt {M : PayoffMatrix}
    {n numOtherA : ℕ} (hn : 2 ≤ n) (hσ : M.sigma < 0) (ht : (n : ℝ) - 1 < M.temper n)
    (hA : numOtherA ≤ n - 1) :
    M.bestResponse n numOtherA = antiRule ((n : ℝ) - 1) numOtherA ∧
      M.bestResponse n numOtherA = .A := by
  have ha_le : (numOtherA : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (numOtherA : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hA
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    exact hcast
  have hbr : M.bestResponse n numOtherA = .A := by
    rw [M.bestResponse_eq_antiRule_of_sigma_neg hσ, antiRule_eq_A_iff]
    linarith
  have han : antiRule ((n : ℝ) - 1) numOtherA = .A :=
    (antiRule_eq_A_iff ((n : ℝ) - 1) numOtherA).mpr ha_le
  exact ⟨hbr.trans han.symm, hbr⟩

/-- A coordinator with `n - 1 < M.temper n` plays `B` unconditionally on `{0, ..., n - 1}`. -/
theorem PayoffMatrix.bestResponse_of_sigma_pos_of_temper_gt {M : PayoffMatrix}
    {n numOtherA : ℕ} (hn : 2 ≤ n) (hσ : 0 < M.sigma) (ht : (n : ℝ) - 1 < M.temper n)
    (hA : numOtherA ≤ n - 1) :
    ¬ (M.payoffB n numOtherA ≤ M.payoffA n numOtherA) ∧
      M.bestResponse n numOtherA = .B := by
  have ha_le : (numOtherA : ℝ) ≤ (n : ℝ) - 1 := by
    have hcast : (numOtherA : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hA
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    exact hcast
  have hnot : ¬ (M.payoffB n numOtherA ≤ M.payoffA n numOtherA) := by
    rw [M.payoffB_le_payoffA_iff_of_sigma_pos hσ]
    linarith
  exact ⟨hnot, (M.bestResponse_eq_B_iff n numOtherA).mpr (lt_of_not_ge hnot)⟩

/-- An anticoordinator with `M.temper n < 0` plays `B` unconditionally on `{0, ..., n - 1}`. -/
theorem PayoffMatrix.bestResponse_of_sigma_neg_of_temper_neg {M : PayoffMatrix}
    {n numOtherA : ℕ} (hσ : M.sigma < 0) (ht : M.temper n < 0) :
    ¬ (M.payoffB n numOtherA ≤ M.payoffA n numOtherA) ∧
      M.bestResponse n numOtherA = .B := by
  have h0 : (0 : ℝ) ≤ (numOtherA : ℝ) := Nat.cast_nonneg _
  have hnot : ¬ (M.payoffB n numOtherA ≤ M.payoffA n numOtherA) := by
    rw [M.payoffB_le_payoffA_iff_of_sigma_neg hσ]
    linarith
  exact ⟨hnot, (M.bestResponse_eq_B_iff n numOtherA).mpr (lt_of_not_ge hnot)⟩

/-! ### Concrete Payoff-Matrix Realizations of Any Population -/

/-- Canonical coordinator `PayoffMatrix` realizing temper `tau` at population size `n`. -/
def coordMatrixOfTemper (n : ℕ) (tau : ℝ) : PayoffMatrix where
  a := (n : ℝ) - 1 - tau
  b := -tau
  c := 0
  d := 0

/-- Canonical anticoordinator `PayoffMatrix` realizing temper `tau` at population size `n`. -/
def antiMatrixOfTemper (n : ℕ) (tau : ℝ) : PayoffMatrix where
  a := tau - ((n : ℝ) - 1)
  b := tau
  c := 0
  d := 0

@[simp]
theorem sigma_coordMatrixOfTemper (n : ℕ) (tau : ℝ) :
    (coordMatrixOfTemper n tau).sigma = (n : ℝ) - 1 := by
  change ((n : ℝ) - 1 - tau) - 0 + 0 - (-tau) = (n : ℝ) - 1
  ring

@[simp]
theorem gamma_coordMatrixOfTemper (n : ℕ) (tau : ℝ) :
    (coordMatrixOfTemper n tau).gamma = tau := by
  change (0 : ℝ) - (-tau) = tau
  ring

theorem sigma_pos_coordMatrixOfTemper {n : ℕ} (hn : 2 ≤ n) (tau : ℝ) :
    0 < (coordMatrixOfTemper n tau).sigma := by
  rw [sigma_coordMatrixOfTemper]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

@[simp]
theorem temper_coordMatrixOfTemper {n : ℕ} (hn : 2 ≤ n) (tau : ℝ) :
    (coordMatrixOfTemper n tau).temper n = tau := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  change ((coordMatrixOfTemper n tau).gamma / (coordMatrixOfTemper n tau).sigma) *
    ((n : ℝ) - 1) = tau
  rw [gamma_coordMatrixOfTemper, sigma_coordMatrixOfTemper]
  exact div_mul_cancel₀ tau hne

@[simp]
theorem sigma_antiMatrixOfTemper (n : ℕ) (tau : ℝ) :
    (antiMatrixOfTemper n tau).sigma = -((n : ℝ) - 1) := by
  change (tau - ((n : ℝ) - 1)) - 0 + 0 - tau = -((n : ℝ) - 1)
  ring

@[simp]
theorem gamma_antiMatrixOfTemper (n : ℕ) (tau : ℝ) :
    (antiMatrixOfTemper n tau).gamma = -tau := by
  change (0 : ℝ) - tau = -tau
  ring

theorem sigma_neg_antiMatrixOfTemper {n : ℕ} (hn : 2 ≤ n) (tau : ℝ) :
    (antiMatrixOfTemper n tau).sigma < 0 := by
  rw [sigma_antiMatrixOfTemper]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

@[simp]
theorem temper_antiMatrixOfTemper {n : ℕ} (hn : 2 ≤ n) (tau : ℝ) :
    (antiMatrixOfTemper n tau).temper n = tau := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  change ((antiMatrixOfTemper n tau).gamma / (antiMatrixOfTemper n tau).sigma) *
    ((n : ℝ) - 1) = tau
  rw [gamma_antiMatrixOfTemper, sigma_antiMatrixOfTemper]
  field_simp [hne]

/-- Realization of every coordinator and anticoordinator type in any `P : Population` by concrete
two-player payoff matrices with `0 < sigma` (resp. `sigma < 0`) and exact temper `P.tauCoord j`
(resp. `P.tauAnti i`) at `P.totalPop`. -/
theorem population_payoffMatrix_realization (P : Population) :
    (∀ j : Fin P.b',
      0 < (coordMatrixOfTemper P.totalPop (P.tauCoord j)).sigma ∧
      (coordMatrixOfTemper P.totalPop (P.tauCoord j)).temper P.totalPop = P.tauCoord j) ∧
    (∀ i : Fin P.b,
      (antiMatrixOfTemper P.totalPop (P.tauAnti i)).sigma < 0 ∧
      (antiMatrixOfTemper P.totalPop (P.tauAnti i)).temper P.totalPop = P.tauAnti i) :=
  ⟨fun j ↦ ⟨sigma_pos_coordMatrixOfTemper P.two_le_totalPop (P.tauCoord j),
      temper_coordMatrixOfTemper P.two_le_totalPop (P.tauCoord j)⟩,
   fun i ↦ ⟨sigma_neg_antiMatrixOfTemper P.two_le_totalPop (P.tauAnti i),
      temper_antiMatrixOfTemper P.two_le_totalPop (P.tauAnti i)⟩⟩

/-! ### Individual-Agent Best-Response Dynamics and Aggregate Projection -/

/-- Canonical finite index type of the `P.totalPop` individual agents in `P`, partitioned into
`P.nAnti i` agents of each anticoordinator type `i` and `P.nCoord j` agents of each coordinator
type `j`. -/
abbrev AgentId (P : Population) : Type :=
  (Σ i : Fin P.b, Fin (P.nAnti i)) ⊕ (Σ j : Fin P.b', Fin (P.nCoord j))

theorem card_agentId (P : Population) : Fintype.card (AgentId P) = P.totalPop := by
  simp [AgentId, Population.totalPop_def]

/-- Noncomputable bijection identifying `AgentId P` with `Fin P.totalPop`. -/
noncomputable def agentIdEquivFin (P : Population) : AgentId P ≃ Fin P.totalPop :=
  Fintype.equivFinOfCardEq (card_agentId P)

/-- Type of an individual agent `u : AgentId P`. -/
def agentKind {P : Population} (u : AgentId P) : AgentKind P :=
  match u with
  | .inl ⟨i, _⟩ => .anti i
  | .inr ⟨j, _⟩ => .coord j

/-- Concrete two-player payoff matrix assigned to an individual agent `u : AgentId P`. -/
def agentMatrix (P : Population) (u : AgentId P) : PayoffMatrix :=
  match u with
  | .inl ⟨i, _⟩ => antiMatrixOfTemper P.totalPop (P.tauAnti i)
  | .inr ⟨j, _⟩ => coordMatrixOfTemper P.totalPop (P.tauCoord j)

/-- Aggregate histogram projection mapping an individual strategy profile
`s : AgentId P → Strategy` to its population state `profileToState s : State P`. -/
def profileToState {P : Population} (s : AgentId P → Strategy) : State P where
  xAnti i := (Finset.univ.filter fun k : Fin (P.nAnti i) ↦ s (.inl ⟨i, k⟩) = .A).card
  xCoord j := (Finset.univ.filter fun l : Fin (P.nCoord j) ↦ s (.inr ⟨j, l⟩) = .A).card
  hxAnti i := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  hxCoord j := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

@[simp]
theorem profileToState_xAnti {P : Population} (s : AgentId P → Strategy) (i : Fin P.b) :
    (profileToState s).xAnti i =
      (Finset.univ.filter fun k : Fin (P.nAnti i) ↦ s (.inl ⟨i, k⟩) = .A).card := by
  rfl

@[simp]
theorem profileToState_xCoord {P : Population} (s : AgentId P → Strategy) (j : Fin P.b') :
    (profileToState s).xCoord j =
      (Finset.univ.filter fun l : Fin (P.nCoord j) ↦ s (.inr ⟨j, l⟩) = .A).card := by
  rfl

/-- Canonical right-inverse section constructing an individual profile with a prescribed aggregate
state `x : State P`. -/
def canonicalProfile {P : Population} (x : State P) : AgentId P → Strategy
  | .inl ⟨i, k⟩ => if k.val < x.xAnti i then .A else .B
  | .inr ⟨j, l⟩ => if l.val < x.xCoord j then .A else .B

private lemma card_filter_lt_eq {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun k : Fin n ↦ (if k.val < m then Strategy.A else Strategy.B) = .A).card =
      m := by
  have hflt : (Finset.univ.filter fun k : Fin n ↦
      (if k.val < m then Strategy.A else Strategy.B) = .A) =
      Finset.map ⟨fun r : Fin m ↦ ⟨r.val, lt_of_lt_of_le r.isLt hm⟩,
        fun r₁ r₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hk
      by_cases hlt : k.val < m
      · exact ⟨⟨k.val, hlt⟩, rfl⟩
      · simp [hlt] at hk
    · rintro ⟨r, rfl⟩
      change (if r.val < m then Strategy.A else Strategy.B) = Strategy.A
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd r.isLt hnot
  rw [hflt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

@[simp]
theorem profileToState_canonicalProfile {P : Population} (x : State P) :
    profileToState (canonicalProfile x) = x := by
  ext idx
  · exact card_filter_lt_eq (x.hxAnti idx)
  · exact card_filter_lt_eq (x.hxCoord idx)

/-- The aggregate histogram map `profileToState` is surjective onto `State P`. -/
theorem surjective_profileToState (P : Population) :
    Function.Surjective (profileToState (P := P)) :=
  fun x ↦ ⟨canonicalProfile x, profileToState_canonicalProfile x⟩

/-- Total `A`-player count `A(profileToState s)` equals the total number of individual agents
playing `A` in `s`. -/
theorem numA_profileToState {P : Population} (s : AgentId P → Strategy) :
    (profileToState s).numA = (Finset.univ.filter fun v : AgentId P ↦ s v = .A).card := by
  rw [State.numA_def, Finset.card_filter]
  simp only [profileToState_xAnti, profileToState_xCoord, Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]

/-- Number of other agents `v ≠ u` currently playing `A` in profile `s`. -/
def otherACount {P : Population} (s : AgentId P → Strategy) (u : AgentId P) : ℕ :=
  ((Finset.univ.erase u).filter fun v ↦ s v = .A).card

theorem otherACount_def {P : Population} (s : AgentId P → Strategy) (u : AgentId P) :
    otherACount s u = ((Finset.univ.erase u).filter fun v ↦ s v = .A).card := by
  rfl

theorem otherACount_le_pred_totalPop {P : Population} (s : AgentId P → Strategy)
    (u : AgentId P) : otherACount s u ≤ P.totalPop - 1 := by
  calc otherACount s u
      ≤ (Finset.univ.erase u).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = Fintype.card (AgentId P) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    _ = P.totalPop - 1 := by rw [card_agentId]

/-- Aggregate `Activation` induced by activating individual agent `u` at profile `s`. -/
def agentActivation {P : Population} (s : AgentId P → Strategy) (u : AgentId P) : Activation P :=
  ⟨agentKind u, s u⟩

/-- Activating any existing individual agent `u` induces a valid aggregate activation at
`profileToState s`. -/
theorem isValid_agentActivation {P : Population} (s : AgentId P → Strategy) (u : AgentId P) :
    (agentActivation s u).IsValid (profileToState s) := by
  rcases u with ⟨i, k⟩ | ⟨j, l⟩
  · cases hsu : s (.inl ⟨i, k⟩)
    · simp only [agentActivation, agentKind, hsu]
      change 0 < (profileToState s).xAnti i
      rw [profileToState_xAnti]
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsu⟩⟩
    · simp only [agentActivation, agentKind, hsu]
      change (profileToState s).xAnti i < P.nAnti i
      rw [profileToState_xAnti]
      refine (Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)).trans_eq (by simp)
      intro heq
      have hmem : k ∈ Finset.univ.filter (fun k' : Fin (P.nAnti i) ↦ s (.inl ⟨i, k'⟩) = .A) := by
        rw [heq]; exact Finset.mem_univ k
      rw [Finset.mem_filter, hsu] at hmem
      cases hmem.2
  · cases hsu : s (.inr ⟨j, l⟩)
    · simp only [agentActivation, agentKind, hsu]
      change 0 < (profileToState s).xCoord j
      rw [profileToState_xCoord]
      exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hsu⟩⟩
    · simp only [agentActivation, agentKind, hsu]
      change (profileToState s).xCoord j < P.nCoord j
      rw [profileToState_xCoord]
      refine (Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)).trans_eq (by simp)
      intro heq
      have hmem : l ∈ Finset.univ.filter (fun l' : Fin (P.nCoord j) ↦ s (.inr ⟨j, l'⟩) = .A) := by
        rw [heq]; exact Finset.mem_univ l
      rw [Finset.mem_filter, hsu] at hmem
      cases hmem.2

/-- Individual opponent `A`-count `otherACount s u` coincides with the aggregate
`Activation.numOtherA`. -/
theorem otherACount_eq_numOtherA {P : Population} (s : AgentId P → Strategy) (u : AgentId P) :
    otherACount s u = (agentActivation s u).numOtherA (profileToState s) := by
  have hsplit : (if s u = .A then 1 else 0) + otherACount s u = (profileToState s).numA := by
    rw [otherACount_def, numA_profileToState, Finset.card_filter, Finset.card_filter]
    exact Finset.add_sum_erase Finset.univ (fun v : AgentId P ↦ if s v = .A then 1 else 0)
      (Finset.mem_univ u)
  cases hsu : s u
  · simp only [agentActivation, hsu]
    change otherACount s u = (profileToState s).numA - 1
    simp only [hsu, ↓reduceIte] at hsplit
    omega
  · simp only [agentActivation, hsu]
    change otherACount s u = (profileToState s).numA
    simp only [hsu, reduceCtorEq, ↓reduceIte] at hsplit
    omega

/-- Individual myopic best-response strategy of agent `u` at profile `s`, defined directly from
the agent's two-player payoff matrix `agentMatrix P u` against `otherACount s u`. -/
noncomputable def agentBestResponse {P : Population} (s : AgentId P → Strategy)
    (u : AgentId P) : Strategy :=
  (agentMatrix P u).bestResponse P.totalPop (otherACount s u)

/-- Individual payoff maximization agrees with the aggregate temper update rule
`Activation.nextStrategy`. -/
theorem agentBestResponse_eq_nextStrategy {P : Population} (s : AgentId P → Strategy)
    (u : AgentId P) :
    agentBestResponse s u = (agentActivation s u).nextStrategy (profileToState s) := by
  rcases u with ⟨i, k⟩ | ⟨j, l⟩
  · change (antiMatrixOfTemper P.totalPop (P.tauAnti i)).bestResponse P.totalPop
        (otherACount s (.inl ⟨i, k⟩)) =
      if ((agentActivation s (.inl ⟨i, k⟩)).numOtherA (profileToState s) : ℝ) ≤ P.tauAnti i
      then .A else .B
    rw [PayoffMatrix.bestResponse_eq_antiRule_of_sigma_neg
        (sigma_neg_antiMatrixOfTemper P.two_le_totalPop (P.tauAnti i)),
      temper_antiMatrixOfTemper P.two_le_totalPop (P.tauAnti i),
      otherACount_eq_numOtherA, antiRule_def]
  · change (coordMatrixOfTemper P.totalPop (P.tauCoord j)).bestResponse P.totalPop
        (otherACount s (.inr ⟨j, l⟩)) =
      if P.tauCoord j ≤ ((agentActivation s (.inr ⟨j, l⟩)).numOtherA (profileToState s) : ℝ)
      then .A else .B
    rw [PayoffMatrix.bestResponse_eq_coordRule_of_sigma_pos
        (sigma_pos_coordMatrixOfTemper P.two_le_totalPop (P.tauCoord j)),
      temper_coordMatrixOfTemper P.two_le_totalPop (P.tauCoord j),
      otherACount_eq_numOtherA, coordRule_def]

/-- Individual-agent asynchronous best-response update of profile `s` when agent `u` activates. -/
noncomputable def profileStep {P : Population} (s : AgentId P → Strategy)
    (u : AgentId P) : AgentId P → Strategy :=
  Function.update s u (agentBestResponse s u)

theorem profileStep_def {P : Population} (s : AgentId P → Strategy) (u : AgentId P) :
    profileStep s u = Function.update s u (agentBestResponse s u) := by
  rfl

@[simp]
theorem profileStep_same {P : Population} (s : AgentId P → Strategy) (u : AgentId P) :
    profileStep s u u = agentBestResponse s u := by
  exact Function.update_self u (agentBestResponse s u) s

@[simp]
theorem profileStep_ne {P : Population} (s : AgentId P → Strategy) {u v : AgentId P}
    (h : v ≠ u) : profileStep s u v = s v := by
  exact Function.update_of_ne h (agentBestResponse s u) s

private lemma card_filter_update_eq_B {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Strategy) (k : α) (hk : f k = .A) :
    (Finset.univ.filter fun x ↦ Function.update f k Strategy.B x = .A).card =
      (Finset.univ.filter fun x ↦ f x = .A).card - 1 := by
  have hmem : k ∈ Finset.univ.filter (fun x ↦ f x = .A) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have heq : (Finset.univ.filter fun x ↦ Function.update f k Strategy.B x = .A) =
      (Finset.univ.filter fun x ↦ f x = .A).erase k := by
    ext x
    by_cases hx : x = k
    · subst hx; simp
    · simp [hx]
  rw [heq, Finset.card_erase_of_mem hmem]

private lemma card_filter_update_eq_A {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Strategy) (k : α) (hk : f k = .B) :
    (Finset.univ.filter fun x ↦ Function.update f k Strategy.A x = .A).card =
      (Finset.univ.filter fun x ↦ f x = .A).card + 1 := by
  have hnot : k ∉ Finset.univ.filter (fun x ↦ f x = .A) := by
    simp [hk]
  have heq : (Finset.univ.filter fun x ↦ Function.update f k Strategy.A x = .A) =
      insert k (Finset.univ.filter fun x ↦ f x = .A) := by
    ext x
    by_cases hx : x = k
    · subst hx; simp
    · simp [hx]
  rw [heq, Finset.card_insert_of_notMem hnot]

/-- Exact commutation between an individual myopic update `profileStep s u` and the aggregate
state transition `step`. -/
theorem profileToState_profileStep {P : Population} (s : AgentId P → Strategy) (u : AgentId P) :
    profileToState (profileStep s u) =
      step (profileToState s) (agentActivation s u) (isValid_agentActivation s u) := by
  suffices ∀ (a : Activation P) (ha : a.IsValid (profileToState s)),
      agentActivation s u = a →
      profileToState (profileStep s u) = step (profileToState s) a ha from
    this _ (isValid_agentActivation s u) rfl
  intro a ha hact
  have hbr : agentBestResponse s u = a.nextStrategy (profileToState s) := by
    rw [← hact, agentBestResponse_eq_nextStrategy]
  rcases u with ⟨i, k⟩ | ⟨j, l⟩
  · have hxCoord : (profileToState (profileStep s (.inl ⟨i, k⟩))).xCoord =
        (profileToState s).xCoord := by
      ext j'
      rw [profileToState_xCoord, profileToState_xCoord]
      refine congrArg Finset.card (Finset.filter_congr fun l' _ ↦ ?_)
      rw [profileStep_ne s (by simp)]
    have hxAnti_ne : ∀ i' : Fin P.b, i' ≠ i →
        (profileToState (profileStep s (.inl ⟨i, k⟩))).xAnti i' = (profileToState s).xAnti i' := by
      intro i' hi'
      rw [profileToState_xAnti, profileToState_xAnti]
      refine congrArg Finset.card (Finset.filter_congr fun k' _ ↦ ?_)
      have hne : (Sum.inl ⟨i', k'⟩ : AgentId P) ≠ Sum.inl ⟨i, k⟩ :=
        fun h ↦ hi' (congrArg Sigma.fst (Sum.inl.inj h))
      rw [profileStep_ne s hne]
    have hfun : (fun k' : Fin (P.nAnti i) ↦ profileStep s (.inl ⟨i, k⟩) (.inl ⟨i, k'⟩)) =
        Function.update (fun k' : Fin (P.nAnti i) ↦ s (.inl ⟨i, k'⟩)) k
          (agentBestResponse s (.inl ⟨i, k⟩)) := by
      ext k'
      by_cases hk' : k' = k
      · subst hk'; simp
      · have hne : (Sum.inl ⟨i, k'⟩ : AgentId P) ≠ Sum.inl ⟨i, k⟩ :=
          fun h ↦ hk' (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2)
        rw [Function.update_of_ne hk', profileStep_ne s hne]
    have hflt : (Finset.univ.filter fun k' : Fin (P.nAnti i) ↦
        profileStep s (.inl ⟨i, k⟩) (.inl ⟨i, k'⟩) = .A) =
        Finset.univ.filter fun k' : Fin (P.nAnti i) ↦
          Function.update (fun k' ↦ s (.inl ⟨i, k'⟩)) k
            (agentBestResponse s (.inl ⟨i, k⟩)) k' = .A :=
      Finset.filter_congr fun k' _ ↦ by rw [congrFun hfun k']
    cases hsu : s (.inl ⟨i, k⟩)
    · have ha_eq : a = ⟨.anti i, .A⟩ := by
        simpa [agentActivation, agentKind, hsu] using hact.symm
      subst ha_eq
      have ha' : 0 < (profileToState s).xAnti i := ha
      change profileToState (profileStep s (.inl ⟨i, k⟩)) =
        if Activation.nextStrategy (profileToState s) ⟨.anti i, .A⟩ = .B then
          (profileToState s).subAnti i ha'
        else profileToState s
      rw [← hbr]
      cases hnext : agentBestResponse s (.inl ⟨i, k⟩)
      · simp only [reduceCtorEq, ↓reduceIte]
        have hid : profileStep s (.inl ⟨i, k⟩) = s := by
          ext v; by_cases hv : v = .inl ⟨i, k⟩
          · subst hv; simp [hnext, hsu]
          · exact profileStep_ne s hv
        rw [hid]
      · simp only [↓reduceIte]
        ext idx
        · by_cases hidx : idx = i
          · subst hidx
            rw [State.subAnti_xAnti_same, profileToState_xAnti, profileToState_xAnti, hflt, hnext]
            exact card_filter_update_eq_B (fun k' ↦ s (.inl ⟨idx, k'⟩)) k hsu
          · rw [State.subAnti_xAnti_ne _ ha' hidx, hxAnti_ne idx hidx]
        · rw [State.subAnti_xCoord, hxCoord]
    · have ha_eq : a = ⟨.anti i, .B⟩ := by
        simpa [agentActivation, agentKind, hsu] using hact.symm
      subst ha_eq
      have ha' : (profileToState s).xAnti i < P.nAnti i := ha
      change profileToState (profileStep s (.inl ⟨i, k⟩)) =
        if Activation.nextStrategy (profileToState s) ⟨.anti i, .B⟩ = .A then
          (profileToState s).addAnti i ha'
        else profileToState s
      rw [← hbr]
      cases hnext : agentBestResponse s (.inl ⟨i, k⟩)
      · simp only [↓reduceIte]
        ext idx
        · by_cases hidx : idx = i
          · subst hidx
            rw [State.addAnti_xAnti_same, profileToState_xAnti, profileToState_xAnti, hflt, hnext]
            exact card_filter_update_eq_A (fun k' ↦ s (.inl ⟨idx, k'⟩)) k hsu
          · rw [State.addAnti_xAnti_ne _ ha' hidx, hxAnti_ne idx hidx]
        · rw [State.addAnti_xCoord, hxCoord]
      · simp only [reduceCtorEq, ↓reduceIte]
        have hid : profileStep s (.inl ⟨i, k⟩) = s := by
          ext v; by_cases hv : v = .inl ⟨i, k⟩
          · subst hv; simp [hnext, hsu]
          · exact profileStep_ne s hv
        rw [hid]
  · have hxAnti : (profileToState (profileStep s (.inr ⟨j, l⟩))).xAnti =
        (profileToState s).xAnti := by
      ext i'
      rw [profileToState_xAnti, profileToState_xAnti]
      refine congrArg Finset.card (Finset.filter_congr fun k' _ ↦ ?_)
      rw [profileStep_ne s (by simp)]
    have hxCoord_ne : ∀ j' : Fin P.b', j' ≠ j →
        (profileToState (profileStep s (.inr ⟨j, l⟩))).xCoord j' =
          (profileToState s).xCoord j' := by
      intro j' hj'
      rw [profileToState_xCoord, profileToState_xCoord]
      refine congrArg Finset.card (Finset.filter_congr fun l' _ ↦ ?_)
      have hne : (Sum.inr ⟨j', l'⟩ : AgentId P) ≠ Sum.inr ⟨j, l⟩ :=
        fun h ↦ hj' (congrArg Sigma.fst (Sum.inr.inj h))
      rw [profileStep_ne s hne]
    have hfun : (fun l' : Fin (P.nCoord j) ↦ profileStep s (.inr ⟨j, l⟩) (.inr ⟨j, l'⟩)) =
        Function.update (fun l' : Fin (P.nCoord j) ↦ s (.inr ⟨j, l'⟩)) l
          (agentBestResponse s (.inr ⟨j, l⟩)) := by
      ext l'
      by_cases hl' : l' = l
      · subst hl'; simp
      · have hne : (Sum.inr ⟨j, l'⟩ : AgentId P) ≠ Sum.inr ⟨j, l⟩ :=
          fun h ↦ hl' (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
        rw [Function.update_of_ne hl', profileStep_ne s hne]
    have hflt : (Finset.univ.filter fun l' : Fin (P.nCoord j) ↦
        profileStep s (.inr ⟨j, l⟩) (.inr ⟨j, l'⟩) = .A) =
        Finset.univ.filter fun l' : Fin (P.nCoord j) ↦
          Function.update (fun l' ↦ s (.inr ⟨j, l'⟩)) l
            (agentBestResponse s (.inr ⟨j, l⟩)) l' = .A :=
      Finset.filter_congr fun l' _ ↦ by rw [congrFun hfun l']
    cases hsu : s (.inr ⟨j, l⟩)
    · have ha_eq : a = ⟨.coord j, .A⟩ := by
        simpa [agentActivation, agentKind, hsu] using hact.symm
      subst ha_eq
      have ha' : 0 < (profileToState s).xCoord j := ha
      change profileToState (profileStep s (.inr ⟨j, l⟩)) =
        if Activation.nextStrategy (profileToState s) ⟨.coord j, .A⟩ = .B then
          (profileToState s).subCoord j ha'
        else profileToState s
      rw [← hbr]
      cases hnext : agentBestResponse s (.inr ⟨j, l⟩)
      · simp only [reduceCtorEq, ↓reduceIte]
        have hid : profileStep s (.inr ⟨j, l⟩) = s := by
          ext v; by_cases hv : v = .inr ⟨j, l⟩
          · subst hv; simp [hnext, hsu]
          · exact profileStep_ne s hv
        rw [hid]
      · simp only [↓reduceIte]
        ext idx
        · rw [State.subCoord_xAnti, hxAnti]
        · by_cases hidx : idx = j
          · subst hidx
            rw [State.subCoord_xCoord_same, profileToState_xCoord, profileToState_xCoord, hflt,
              hnext]
            exact card_filter_update_eq_B (fun l' ↦ s (.inr ⟨idx, l'⟩)) l hsu
          · rw [State.subCoord_xCoord_ne _ ha' hidx, hxCoord_ne idx hidx]
    · have ha_eq : a = ⟨.coord j, .B⟩ := by
        simpa [agentActivation, agentKind, hsu] using hact.symm
      subst ha_eq
      have ha' : (profileToState s).xCoord j < P.nCoord j := ha
      change profileToState (profileStep s (.inr ⟨j, l⟩)) =
        if Activation.nextStrategy (profileToState s) ⟨.coord j, .B⟩ = .A then
          (profileToState s).addCoord j ha'
        else profileToState s
      rw [← hbr]
      cases hnext : agentBestResponse s (.inr ⟨j, l⟩)
      · simp only [↓reduceIte]
        ext idx
        · rw [State.addCoord_xAnti, hxAnti]
        · by_cases hidx : idx = j
          · subst hidx
            rw [State.addCoord_xCoord_same, profileToState_xCoord, profileToState_xCoord, hflt,
              hnext]
            exact card_filter_update_eq_A (fun l' ↦ s (.inr ⟨idx, l'⟩)) l hsu
          · rw [State.addCoord_xCoord_ne _ ha' hidx, hxCoord_ne idx hidx]
      · simp only [reduceCtorEq, ↓reduceIte]
        have hid : profileStep s (.inr ⟨j, l⟩) = s := by
          ext v; by_cases hv : v = .inr ⟨j, l⟩
          · subst hv; simp [hnext, hsu]
          · exact profileStep_ne s hv
        rw [hid]

/-- Forward simulation: every individual-agent myopic best-response step projects to a valid
aggregate population step `IsStep`. -/
theorem isStep_profileToState {P : Population} (s : AgentId P → Strategy) (u : AgentId P) :
    IsStep (profileToState s) (profileToState (profileStep s u)) :=
  ⟨agentActivation s u, isValid_agentActivation s u, (profileToState_profileStep s u).symm⟩

private lemma exists_eq_B_of_card_filter_lt {α : Type*} [Fintype α]
    (f : α → Strategy) (hlt : (Finset.univ.filter fun x ↦ f x = .A).card < Fintype.card α) :
    ∃ x : α, f x = .B := by
  by_contra hnone
  push Not at hnone
  have hall : (Finset.univ.filter fun x ↦ f x = .A) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hx : f x
    · simp
    · exact absurd hx (hnone x)
  rw [hall, Finset.card_univ] at hlt
  exact lt_irrefl _ hlt

/-- Backward simulation: every aggregate transition `IsStep (profileToState s) y` is realized by
activating a concrete individual agent `u : AgentId P` at profile `s`. -/
theorem exists_profileStep_of_isStep {P : Population} (s : AgentId P → Strategy) {y : State P}
    (hy : IsStep (profileToState s) y) :
    ∃ u : AgentId P, profileToState (profileStep s u) = y := by
  rcases hy with ⟨⟨knd, cur⟩, ha, rfl⟩
  have hex : ∃ u : AgentId P, agentActivation s u = ⟨knd, cur⟩ := by
    cases knd with
    | anti i =>
      cases cur with
      | A =>
        have hpos : 0 < (profileToState s).xAnti i := ha
        rw [profileToState_xAnti] at hpos
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
        have hsk : s (.inl ⟨i, k⟩) = .A := (Finset.mem_filter.mp hk).2
        exact ⟨.inl ⟨i, k⟩, by simp [agentActivation, agentKind, hsk]⟩
      | B =>
        have hlt : (Finset.univ.filter fun k' : Fin (P.nAnti i) ↦ s (.inl ⟨i, k'⟩) = .A).card <
            Fintype.card (Fin (P.nAnti i)) := by
          rw [Fintype.card_fin, ← profileToState_xAnti]
          exact ha
        obtain ⟨k, hk⟩ := exists_eq_B_of_card_filter_lt (fun k' ↦ s (.inl ⟨i, k'⟩)) hlt
        exact ⟨.inl ⟨i, k⟩, by simp [agentActivation, agentKind, hk]⟩
    | coord j =>
      cases cur with
      | A =>
        have hpos : 0 < (profileToState s).xCoord j := ha
        rw [profileToState_xCoord] at hpos
        obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
        have hsl : s (.inr ⟨j, l⟩) = .A := (Finset.mem_filter.mp hl).2
        exact ⟨.inr ⟨j, l⟩, by simp [agentActivation, agentKind, hsl]⟩
      | B =>
        have hlt : (Finset.univ.filter fun l' : Fin (P.nCoord j) ↦ s (.inr ⟨j, l'⟩) = .A).card <
            Fintype.card (Fin (P.nCoord j)) := by
          rw [Fintype.card_fin, ← profileToState_xCoord]
          exact ha
        obtain ⟨l, hl⟩ := exists_eq_B_of_card_filter_lt (fun l' ↦ s (.inr ⟨j, l'⟩)) hlt
        exact ⟨.inr ⟨j, l⟩, by simp [agentActivation, agentKind, hl]⟩
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, ?_⟩
  rw [profileToState_profileStep]
  congr 1

/-- An asynchronous individual-agent trajectory `ptraj : ℕ → AgentId P → Strategy` where at each
time `t`, one active agent `u` updates via `profileStep`. -/
def IsProfileTrajectory {P : Population} (ptraj : ℕ → AgentId P → Strategy) : Prop :=
  ∀ t, ∃ u : AgentId P, ptraj (t + 1) = profileStep (ptraj t) u

theorem isProfileTrajectory_def {P : Population} (ptraj : ℕ → AgentId P → Strategy) :
    IsProfileTrajectory ptraj ↔ ∀ t, ∃ u : AgentId P, ptraj (t + 1) = profileStep (ptraj t) u := by
  rfl

/-- Every individual-agent trajectory projects to an aggregate `IsTrajectory` on `State P`. -/
theorem isTrajectory_profileToState {P : Population} {ptraj : ℕ → AgentId P → Strategy}
    (h : IsProfileTrajectory ptraj) :
    IsTrajectory (fun t ↦ profileToState (ptraj t)) := by
  intro t
  dsimp only
  obtain ⟨u, hu⟩ := h t
  rw [hu]
  exact isStep_profileToState (ptraj t) u

/-- Every aggregate `IsTrajectory` on `State P` lifts to an individual-agent trajectory
`IsProfileTrajectory` projecting step-for-step onto `traj`. -/
theorem exists_isProfileTrajectory_of_isTrajectory {P : Population} {traj : ℕ → State P}
    (htraj : IsTrajectory traj) :
    ∃ ptraj : ℕ → AgentId P → Strategy,
      IsProfileTrajectory ptraj ∧ ∀ t, profileToState (ptraj t) = traj t := by
  classical
  let stepChoice : ∀ (t : ℕ) (s : AgentId P → Strategy),
      profileToState s = traj t →
        { s' : AgentId P → Strategy //
          (∃ u, s' = profileStep s u) ∧ profileToState s' = traj (t + 1) } :=
    fun t s hs ↦ by
      have hst : IsStep (profileToState s) (traj (t + 1)) := hs ▸ htraj t
      let u := Classical.choose (exists_profileStep_of_isStep s hst)
      have hu : profileToState (profileStep s u) = traj (t + 1) :=
        Classical.choose_spec (exists_profileStep_of_isStep s hst)
      exact ⟨profileStep s u, ⟨u, rfl⟩, hu⟩
  let bundled : ∀ t : ℕ, { s : AgentId P → Strategy // profileToState s = traj t } :=
    Nat.rec ⟨canonicalProfile (traj 0), profileToState_canonicalProfile (traj 0)⟩
      fun t cur ↦ ⟨(stepChoice t cur.1 cur.2).1, (stepChoice t cur.1 cur.2).2.2⟩
  refine ⟨fun t ↦ (bundled t).1, fun t ↦ ?_, fun t ↦ (bundled t).2⟩
  exact (stepChoice t (bundled t).1 (bundled t).2).2.1

/-! ### Canonical `GameTheory` Strategic-Form Bridge -/

/-- Accumulated strategic-form payoff of individual agent `u : AgentId P` at joint profile `s`
against the `otherACount s u` opponents playing `A`. -/
noncomputable def agentUtility (P : Population) (u : AgentId P)
    (s : AgentId P → Strategy) : ℝ :=
  match s u with
  | .A => (agentMatrix P u).payoffA P.totalPop (otherACount s u)
  | .B => (agentMatrix P u).payoffB P.totalPop (otherACount s u)

theorem agentUtility_def (P : Population) (u : AgentId P) (s : AgentId P → Strategy) :
    agentUtility P u s =
      match s u with
      | .A => (agentMatrix P u).payoffA P.totalPop (otherACount s u)
      | .B => (agentMatrix P u).payoffB P.totalPop (otherACount s u) := by
  cases h : s u <;> simp [agentUtility, h]

@[simp]
theorem otherACount_update_self {P : Population} (s : AgentId P → Strategy) (u : AgentId P)
    (z : Strategy) : otherACount (Function.update s u z) u = otherACount s u := by
  simp only [otherACount_def]
  refine congrArg Finset.card (Finset.filter_congr fun v hv ↦ ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]

@[simp]
theorem agentUtility_update_A {P : Population} (s : AgentId P → Strategy) (u : AgentId P) :
    agentUtility P u (Function.update s u .A) =
      (agentMatrix P u).payoffA P.totalPop (otherACount s u) := by
  simp [agentUtility]

@[simp]
theorem agentUtility_update_B {P : Population} (s : AgentId P → Strategy) (u : AgentId P) :
    agentUtility P u (Function.update s u .B) =
      (agentMatrix P u).payoffB P.totalPop (otherACount s u) := by
  simp [agentUtility]

/-- The myopic best response `agentBestResponse s u` is always a `GameTheory.IsBestResponse`
for the strategic-form utility `agentUtility P`. -/
theorem isBestResponse_agentBestResponse {P : Population} (s : AgentId P → Strategy)
    (u : AgentId P) :
    GameTheory.IsBestResponse (agentUtility P) u s (agentBestResponse s u) := by
  rw [GameTheory.isBestResponse_iff]
  intro z
  cases hbr : agentBestResponse s u
  · have hle : (agentMatrix P u).payoffB P.totalPop (otherACount s u) ≤
        (agentMatrix P u).payoffA P.totalPop (otherACount s u) :=
      ((agentMatrix P u).bestResponse_eq_A_iff P.totalPop (otherACount s u)).mp hbr
    cases z <;> simp [hle]
  · have hlt : (agentMatrix P u).payoffA P.totalPop (otherACount s u) <
        (agentMatrix P u).payoffB P.totalPop (otherACount s u) :=
      ((agentMatrix P u).bestResponse_eq_B_iff P.totalPop (otherACount s u)).mp hbr
    cases z <;> simp [hlt.le]

/-- Exact characterization of `agentBestResponse s u = y` via `GameTheory.IsBestResponse` and
strict `.B`-preference when `y = .B` (matching the paper's `.A`-tie-breaking rule). -/
theorem agentBestResponse_eq_iff {P : Population} (s : AgentId P → Strategy) (u : AgentId P)
    (y : Strategy) :
    agentBestResponse s u = y ↔
      GameTheory.IsBestResponse (agentUtility P) u s y ∧
        (y = .B → agentUtility P u (Function.update s u .A) <
          agentUtility P u (Function.update s u .B)) := by
  rw [GameTheory.isBestResponse_iff]
  cases y
  · simp only [agentBestResponse, PayoffMatrix.bestResponse_eq_A_iff, reduceCtorEq, false_implies,
      and_true]
    constructor
    · intro hle z
      cases z <;> simp [hle]
    · intro h
      simpa using h .B
  · simp only [agentBestResponse, PayoffMatrix.bestResponse_eq_B_iff, forall_const]
    constructor
    · intro hlt
      exact ⟨fun z ↦ by cases z <;> simp [hlt.le], by simpa using hlt⟩
    · rintro ⟨_, hlt⟩
      simpa using hlt

/-- Aggregate equilibrium of `profileToState s` is equivalent to every individual agent `u`
being fixed under `profileStep s u`. -/
theorem isEquilibrium_profileToState_iff_forall_profileStep {P : Population}
    (s : AgentId P → Strategy) :
    IsEquilibrium (profileToState s) ↔ ∀ u : AgentId P, profileStep s u = s := by
  constructor
  · intro heq u
    have hst : profileToState (profileStep s u) = profileToState s :=
      heq _ (isStep_profileToState s u)
    have hnum := congrArg State.numA hst
    rw [numA_profileToState, numA_profileToState, profileStep_def] at hnum
    by_cases hbr : agentBestResponse s u = s u
    · rw [profileStep_def, hbr, Function.update_eq_self]
    · cases hsu : s u
      · have hbrB : agentBestResponse s u = .B := by
          cases hb : agentBestResponse s u
          · exact absurd (hb.trans hsu.symm) hbr
          · rfl
        rw [hbrB, card_filter_update_eq_B s u hsu] at hnum
        have hpos : 0 < (Finset.univ.filter fun v : AgentId P ↦ s v = .A).card :=
          Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsu⟩⟩
        omega
      · have hbrA : agentBestResponse s u = .A := by
          cases hb : agentBestResponse s u
          · rfl
          · exact absurd (hb.trans hsu.symm) hbr
        rw [hbrA, card_filter_update_eq_A s u hsu] at hnum
        omega
  · intro hall y hy
    obtain ⟨u, rfl⟩ := exists_profileStep_of_isStep s hy
    rw [hall u]

/-- Every individual profile whose aggregate state `profileToState s` is an asynchronous
equilibrium is a pure Nash equilibrium of the strategic-form game `(agentUtility P)`. -/
theorem isEquilibrium_profileToState_implies_isNashEquilibrium {P : Population}
    {s : AgentId P → Strategy} (h : IsEquilibrium (profileToState s)) :
    GameTheory.IsNashEquilibrium (agentUtility P) s := by
  rw [GameTheory.isNashEquilibrium_iff_forall_isBestResponse]
  intro u
  have hs := (isEquilibrium_profileToState_iff_forall_profileStep s).mp h u
  have hbr : agentBestResponse s u = s u := by
    calc
      agentBestResponse s u = profileStep s u u := (profileStep_same s u).symm
      _ = s u := congrFun hs u
  rw [← hbr]
  exact isBestResponse_agentBestResponse s u

/-- Exact strategic-form characterization of aggregate equilibria:
`IsEquilibrium (profileToState s)` holds iff `s` is a `GameTheory.IsNashEquilibrium` for
`agentUtility P` and no `.B`-playing agent is indifferent (reflecting `.A`-preference on ties). -/
theorem isEquilibrium_profileToState_iff_isNashEquilibrium {P : Population}
    (s : AgentId P → Strategy) :
    IsEquilibrium (profileToState s) ↔
      GameTheory.IsNashEquilibrium (agentUtility P) s ∧
        ∀ u : AgentId P, s u = .B →
          agentUtility P u (Function.update s u .A) < agentUtility P u s := by
  rw [isEquilibrium_profileToState_iff_forall_profileStep,
    GameTheory.isNashEquilibrium_iff_forall_isBestResponse]
  constructor
  · intro hall
    refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
    · have hbr : agentBestResponse s u = s u :=
        (profileStep_same s u).symm.trans (congrFun (hall u) u)
      exact ((agentBestResponse_eq_iff s u (s u)).mp hbr).1
    · have hbr : agentBestResponse s u = .B :=
        ((profileStep_same s u).symm.trans (congrFun (hall u) u)).trans hu
      have hlt := ((agentBestResponse_eq_iff s u .B).mp hbr).2 rfl
      simpa [← hu, Function.update_eq_self] using hlt
  · rintro ⟨hnash, hstrict⟩ u
    have hbr : agentBestResponse s u = s u := by
      refine (agentBestResponse_eq_iff s u (s u)).mpr ⟨hnash u, fun hu ↦ ?_⟩
      simpa [← hu, Function.update_eq_self] using hstrict u hu
    rw [profileStep_def, hbr, Function.update_eq_self]

end Papers.arxiv_2202_00223
