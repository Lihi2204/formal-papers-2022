module

/- Source paper attribution (adapted work):
   Adapted from: Alexander Fradkov, "Dynamics and Stability under Iterated Sanctions and
   Counter-sanctions", arXiv:2207.07855 (2022-07-16), https://arxiv.org/abs/2207.07855.
   Copyright (c) 2022 Alexander Fradkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2207_07855.Deterministic

/-!
# Stochastic Increment System, Averaged Gain, and Noise Families

Core definitions and algebraic properties for Sections 3 and 4 of Alexander Fradkov, *Dynamics
and Stability under Iterated Sanctions and Counter-sanctions*, `arXiv:2207.07855`
(`main.tex`, lines 172–231).

## Main declarations

- **Stochastic increment system (Eq. (7))**:
  - `Papers.arxiv_2207_07855.IsStochasticIncrementSystem`,
    `Papers.arxiv_2207_07855.isStochasticIncrementSystem_def`,
    `Papers.arxiv_2207_07855.isStochasticIncrementSystem_iff`,
    `Papers.arxiv_2207_07855.IsStochasticIncrementSystem.symm`,
    `Papers.arxiv_2207_07855.IsStochasticIncrementSystem.v_step`,
    `Papers.arxiv_2207_07855.IsStochasticIncrementSystem.w_step`.
  - `Papers.arxiv_2207_07855.stochasticIncV`, `Papers.arxiv_2207_07855.stochasticIncW`,
    `Papers.arxiv_2207_07855.stochasticIncV_zero`,
    `Papers.arxiv_2207_07855.stochasticIncV_one`,
    `Papers.arxiv_2207_07855.stochasticIncV_add_two`,
    `Papers.arxiv_2207_07855.stochasticIncV_def`,
    `Papers.arxiv_2207_07855.stochasticIncV_symm`,
    `Papers.arxiv_2207_07855.stochasticIncW_zero`,
    `Papers.arxiv_2207_07855.stochasticIncW_one`,
    `Papers.arxiv_2207_07855.stochasticIncW_add_two`,
    `Papers.arxiv_2207_07855.stochasticIncW_def`,
    `Papers.arxiv_2207_07855.stochasticIncW_symm`,
    `Papers.arxiv_2207_07855.isStochasticIncrementSystem_stochasticInc`,
    `Papers.arxiv_2207_07855.eq_stochasticInc_of_isStochasticIncrementSystem`,
    `Papers.arxiv_2207_07855.measurable_stochasticInc`.
  - `Papers.arxiv_2207_07855.isStochasticIncrementSystem_twoStep`,
    `Papers.arxiv_2207_07855.isStochasticIncrementSystem_two_mul_add_one`,
    `Papers.arxiv_2207_07855.isStochasticIncrementSystem_two_mul_add_two`.
- **Averaged gain (Eq. (8)), gain comparison, and stabilizability**:
  - `Papers.arxiv_2207_07855.averagedGain`, `Papers.arxiv_2207_07855.averagedGain_def`,
    `Papers.arxiv_2207_07855.averagedGain_symm`, `Papers.arxiv_2207_07855.averagedGain_nonneg`,
    `Papers.arxiv_2207_07855.averagedGain_pos`,
    `Papers.arxiv_2207_07855.averagedGain_strictMono_left`,
    `Papers.arxiv_2207_07855.averagedGain_strictMono_right`,
    `Papers.arxiv_2207_07855.totalGain_sq_le_averagedGain`,
    `Papers.arxiv_2207_07855.totalGain_sq_lt_averagedGain`,
    `Papers.arxiv_2207_07855.totalGain_lt_one_of_averagedGain_lt_one`,
    `Papers.arxiv_2207_07855.exists_deterministic_stable_stochastic_unstable`,
    `Papers.arxiv_2207_07855.exists_alpha_beta_averagedGain_lt_one_iff`,
    `Papers.arxiv_2207_07855.averagedGain_lt_one_of_sum_lt_one`,
    `Papers.arxiv_2207_07855.exists_alpha_averagedGain_lt_one_iff`,
    `Papers.arxiv_2207_07855.exists_beta_averagedGain_lt_one_iff`,
    `Papers.arxiv_2207_07855.exists_alpha_one_lt_averagedGain`,
    `Papers.arxiv_2207_07855.exists_beta_one_lt_averagedGain`.
- **Joint noise families and independence**:
  - `Papers.arxiv_2207_07855.stochasticNoiseFamily`,
    `Papers.arxiv_2207_07855.stochasticNoiseFamily_def`,
    `Papers.arxiv_2207_07855.stochasticNoiseFamily_apply`,
    `Papers.arxiv_2207_07855.stochasticStateNoiseFamily`,
    `Papers.arxiv_2207_07855.stochasticStateNoiseFamily_def`,
    `Papers.arxiv_2207_07855.stochasticStateNoiseFamily_none`,
    `Papers.arxiv_2207_07855.stochasticStateNoiseFamily_some`,
    `Papers.arxiv_2207_07855.iIndepFun_stochasticStateNoiseFamily_of_indepFun`,
    `Papers.arxiv_2207_07855.iIndepFun_stochasticStateNoiseFamily_const`.
-/

public section

namespace Papers.arxiv_2207_07855

open MeasureTheory ProbabilityTheory Filter Finset

section StochasticIncrement

/-- Increment-form stochastic sanctions system: for all `n ≥ 1` and `ω : Ω`,
`v (n + 1) ω = (α + ξ n ω) * w n ω` and `w (n + 1) ω = (β + η n ω) * v n ω`. -/
def IsStochasticIncrementSystem {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ)
    (v w : ℕ → Ω → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ ω : Ω,
    v (n + 1) ω = (α + ξ n ω) * w n ω ∧ w (n + 1) ω = (β + η n ω) * v n ω

/-- Definitional unfolding of `Papers.arxiv_2207_07855.IsStochasticIncrementSystem`. -/
theorem isStochasticIncrementSystem_def {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ)
    (v w : ℕ → Ω → ℝ) :
    IsStochasticIncrementSystem α β ξ η v w =
      ∀ n : ℕ, 1 ≤ n → ∀ ω : Ω,
        v (n + 1) ω = (α + ξ n ω) * w n ω ∧ w (n + 1) ω = (β + η n ω) * v n ω := by rfl

/-- Equational characterization of `Papers.arxiv_2207_07855.IsStochasticIncrementSystem`. -/
@[simp, grind =]
theorem isStochasticIncrementSystem_iff {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ)
    (v w : ℕ → Ω → ℝ) :
    IsStochasticIncrementSystem α β ξ η v w ↔
      ∀ n : ℕ, 1 ≤ n → ∀ ω : Ω,
        v (n + 1) ω = (α + ξ n ω) * w n ω ∧ w (n + 1) ω = (β + η n ω) * v n ω := by rfl

/-- Swapping `(α, ξ, v)` and `(β, η, w)` preserves
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem`. -/
theorem IsStochasticIncrementSystem.symm {Ω : Type*} {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (h : IsStochasticIncrementSystem α β ξ η v w) :
    IsStochasticIncrementSystem β α η ξ w v :=
  fun n hn ω ↦ ⟨(h n hn ω).2, (h n hn ω).1⟩

/-- The `v`-recurrence step of `Papers.arxiv_2207_07855.IsStochasticIncrementSystem`
for `1 ≤ n`. -/
theorem IsStochasticIncrementSystem.v_step {Ω : Type*} {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (h : IsStochasticIncrementSystem α β ξ η v w) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    v (n + 1) ω = (α + ξ n ω) * w n ω := (h n hn ω).1

/-- The `w`-recurrence step of `Papers.arxiv_2207_07855.IsStochasticIncrementSystem`
for `1 ≤ n`. -/
theorem IsStochasticIncrementSystem.w_step {Ω : Type*} {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (h : IsStochasticIncrementSystem α β ξ η v w) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    w (n + 1) ω = (β + η n ω) * v n ω := (h n hn ω).2

private noncomputable def stochasticIncPair {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ)
    (v₁ w₁ : Ω → ℝ) : ℕ → Ω → ℝ × ℝ
  | 0, _ => (0, 0)
  | n + 1, ω => Nat.rec (v₁ ω, w₁ ω)
      (fun k p ↦ ((α + ξ (k + 1) ω) * p.2, (β + η (k + 1) ω) * p.1)) n

private lemma stochasticIncPair_symm {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ)
    (v₁ w₁ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    stochasticIncPair α β ξ η v₁ w₁ n ω = (stochasticIncPair β α η ξ w₁ v₁ n ω).swap := by
  cases n with
  | zero => rfl
  | succ k =>
    induction k with
    | zero => rfl
    | succ m ih => simp only [stochasticIncPair] at ih ⊢; rw [ih]; rfl

/-- Constructive first increment sequence solving
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem` from initial random variables `(v₁, w₁)`
at `n = 1` (and `0` at `n = 0`). -/
noncomputable def stochasticIncV {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (stochasticIncPair α β ξ η v₁ w₁ n ω).1

/-- Constructive second increment sequence solving
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem` from initial random variables `(v₁, w₁)`
at `n = 1` (and `0` at `n = 0`). -/
noncomputable def stochasticIncW {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (stochasticIncPair α β ξ η v₁ w₁ n ω).2

/-- Symmetry between `Papers.arxiv_2207_07855.stochasticIncV` and
`Papers.arxiv_2207_07855.stochasticIncW`. -/
theorem stochasticIncV_symm {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    stochasticIncV α β ξ η v₁ w₁ n ω = stochasticIncW β α η ξ w₁ v₁ n ω := by
  simp only [stochasticIncV, stochasticIncW]; rw [stochasticIncPair_symm]; rfl

/-- Symmetry between `Papers.arxiv_2207_07855.stochasticIncW` and
`Papers.arxiv_2207_07855.stochasticIncV`. -/
theorem stochasticIncW_symm {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    stochasticIncW α β ξ η v₁ w₁ n ω = stochasticIncV β α η ξ w₁ v₁ n ω :=
  (stochasticIncV_symm β α η ξ w₁ v₁ n ω).symm

/-- Value of `Papers.arxiv_2207_07855.stochasticIncV` at `0`. -/
@[simp, grind =]
theorem stochasticIncV_zero {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (ω : Ω) : stochasticIncV α β ξ η v₁ w₁ 0 ω = 0 := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.stochasticIncV` at `1`. -/
@[simp, grind =]
theorem stochasticIncV_one {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (ω : Ω) : stochasticIncV α β ξ η v₁ w₁ 1 ω = v₁ ω := by rfl

/-- Value of `Papers.arxiv_2207_07855.stochasticIncW` at `0`. -/
@[simp, grind =]
theorem stochasticIncW_zero {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (ω : Ω) : stochasticIncW α β ξ η v₁ w₁ 0 ω = 0 := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.stochasticIncW` at `1`. -/
@[simp, grind =]
theorem stochasticIncW_one {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (ω : Ω) : stochasticIncW α β ξ η v₁ w₁ 1 ω = w₁ ω := by rfl

/-- Step recurrence for `Papers.arxiv_2207_07855.stochasticIncV` at `n + 2`. -/
theorem stochasticIncV_add_two {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    stochasticIncV α β ξ η v₁ w₁ (n + 2) ω =
      (α + ξ (n + 1) ω) * stochasticIncW α β ξ η v₁ w₁ (n + 1) ω := by rfl

/-- Step recurrence for `Papers.arxiv_2207_07855.stochasticIncW` at `n + 2`. -/
theorem stochasticIncW_add_two {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    stochasticIncW α β ξ η v₁ w₁ (n + 2) ω =
      (β + η (n + 1) ω) * stochasticIncV α β ξ η v₁ w₁ (n + 1) ω := by rfl

/-- Full piecewise characterization of `Papers.arxiv_2207_07855.stochasticIncV`. -/
theorem stochasticIncV_def {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    stochasticIncV α β ξ η v₁ w₁ n ω =
      match n with
      | 0 => 0
      | 1 => v₁ ω
      | k + 2 => (α + ξ (k + 1) ω) * stochasticIncW α β ξ η v₁ w₁ (k + 1) ω := by
  rcases n with _ | _ | _ <;> rfl

/-- Full piecewise characterization of `Papers.arxiv_2207_07855.stochasticIncW`. -/
theorem stochasticIncW_def {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    stochasticIncW α β ξ η v₁ w₁ n ω =
      match n with
      | 0 => 0
      | 1 => w₁ ω
      | k + 2 => (β + η (k + 1) ω) * stochasticIncV α β ξ η v₁ w₁ (k + 1) ω := by
  rcases n with _ | _ | _ <;> rfl

/-- The constructive pair `(stochasticIncV, stochasticIncW)` satisfies
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem`. -/
theorem isStochasticIncrementSystem_stochasticInc {Ω : Type*} (α β : ℝ) (ξ η : ℕ → Ω → ℝ)
    (v₁ w₁ : Ω → ℝ) :
    IsStochasticIncrementSystem α β ξ η
      (stochasticIncV α β ξ η v₁ w₁) (stochasticIncW α β ξ η v₁ w₁) := by
  intro n hn ω
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨stochasticIncV_add_two α β ξ η v₁ w₁ k ω, stochasticIncW_add_two α β ξ η v₁ w₁ k ω⟩

/-- Uniqueness for `Papers.arxiv_2207_07855.IsStochasticIncrementSystem` on indices `1 ≤ n`. -/
theorem eq_stochasticInc_of_isStochasticIncrementSystem {Ω : Type*} {α β : ℝ}
    {ξ η v w : ℕ → Ω → ℝ} (h : IsStochasticIncrementSystem α β ξ η v w)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    v n ω = stochasticIncV α β ξ η (v 1) (w 1) n ω ∧
    w n ω = stochasticIncW α β ξ η (v 1) (w 1) n ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact ⟨by rw [stochasticIncV_one], by rw [stochasticIncW_one]⟩
  | succ k ih =>
    have hstep := h (k + 1) (by omega) ω
    rw [stochasticIncV_add_two, stochasticIncW_add_two, ← ih.1, ← ih.2]
    exact hstep

/-- Measurability of the constructive trajectories `Papers.arxiv_2207_07855.stochasticIncV`
and `Papers.arxiv_2207_07855.stochasticIncW` at every time `n : ℕ`. -/
theorem measurable_stochasticInc {Ω : Type*} [MeasurableSpace Ω] (α β : ℝ)
    {ξ η : ℕ → Ω → ℝ} {v₁ w₁ : Ω → ℝ} (hv₁ : Measurable v₁) (hw₁ : Measurable w₁)
    (hξ : ∀ n ≥ 1, Measurable (ξ n)) (hη : ∀ n ≥ 1, Measurable (η n)) (n : ℕ) :
    Measurable (stochasticIncV α β ξ η v₁ w₁ n) ∧
    Measurable (stochasticIncW α β ξ η v₁ w₁ n) := by
  induction n with
  | zero =>
    rw [show stochasticIncV α β ξ η v₁ w₁ 0 = fun _ ↦ 0 from rfl,
      show stochasticIncW α β ξ η v₁ w₁ 0 = fun _ ↦ 0 from rfl]
    exact ⟨measurable_const, measurable_const⟩
  | succ m ih =>
    cases m with
    | zero =>
      rw [show stochasticIncV α β ξ η v₁ w₁ 1 = v₁ from rfl,
        show stochasticIncW α β ξ η v₁ w₁ 1 = w₁ from rfl]
      exact ⟨hv₁, hw₁⟩
    | succ k =>
      have hv_eq : stochasticIncV α β ξ η v₁ w₁ (k + 2) =
          fun ω ↦ (α + ξ (k + 1) ω) * stochasticIncW α β ξ η v₁ w₁ (k + 1) ω :=
        funext fun ω ↦ stochasticIncV_add_two α β ξ η v₁ w₁ k ω
      have hw_eq : stochasticIncW α β ξ η v₁ w₁ (k + 2) =
          fun ω ↦ (β + η (k + 1) ω) * stochasticIncV α β ξ η v₁ w₁ (k + 1) ω :=
        funext fun ω ↦ stochasticIncW_add_two α β ξ η v₁ w₁ k ω
      rw [hv_eq, hw_eq]
      exact ⟨(measurable_const.add (hξ (k + 1) (by omega))).mul ih.2,
        (measurable_const.add (hη (k + 1) (by omega))).mul ih.1⟩

/-- Two-step stochastic recurrence for
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem` at any `n ≥ 2`. -/
theorem isStochasticIncrementSystem_twoStep {Ω : Type*} {α β : ℝ} {ξ η v w : ℕ → Ω → ℝ}
    (h : IsStochasticIncrementSystem α β ξ η v w) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    v (n + 1) ω = (α + ξ n ω) * (β + η (n - 1) ω) * v (n - 1) ω ∧
    w (n + 1) ω = (β + η n ω) * (α + ξ (n - 1) ω) * w (n - 1) ω := by
  have hv1 := (h n (by omega) ω).1; have hw1 := (h (n - 1) (by omega) ω).2
  have hv2 := (h n (by omega) ω).2; have hw2 := (h (n - 1) (by omega) ω).1
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at hw1 hw2
  rw [hv1, hw1, hv2, hw2]
  exact ⟨by ring, by ring⟩

/-- Explicit odd-index finite-product formula for
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem`. -/
theorem isStochasticIncrementSystem_two_mul_add_one {Ω : Type*} {α β : ℝ}
    {ξ η v w : ℕ → Ω → ℝ} (h : IsStochasticIncrementSystem α β ξ η v w) (k : ℕ) (ω : Ω) :
    v (2 * k + 1) ω =
      (∏ j ∈ Finset.range k, (α + ξ (2 * j + 2) ω) * (β + η (2 * j + 1) ω)) * v 1 ω ∧
    w (2 * k + 1) ω =
      (∏ j ∈ Finset.range k, (β + η (2 * j + 2) ω) * (α + ξ (2 * j + 1) ω)) * w 1 ω := by
  have hhalf : ∀ {α' β' : ℝ} {ξ' η' v' w' : ℕ → Ω → ℝ},
      IsStochasticIncrementSystem α' β' ξ' η' v' w' →
      v' (2 * k + 1) ω =
        (∏ j ∈ Finset.range k, (α' + ξ' (2 * j + 2) ω) * (β' + η' (2 * j + 1) ω)) * v' 1 ω := by
    intro α' β' ξ' η' v' w' h'
    induction k with
    | zero => simp only [mul_zero, zero_add, Finset.range_zero, Finset.prod_empty, one_mul]
    | succ k ih =>
      have hstep := (isStochasticIncrementSystem_twoStep h' (n := 2 * k + 2) (by omega) ω).1
      have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
      have hadd : 2 * (k + 1) + 1 = 2 * k + 2 + 1 := by omega
      rw [hadd, hstep, hsub, ih, Finset.prod_range_succ]; ring
  exact ⟨hhalf h, hhalf h.symm⟩

/-- Explicit even-index finite-product formula for
`Papers.arxiv_2207_07855.IsStochasticIncrementSystem`. -/
theorem isStochasticIncrementSystem_two_mul_add_two {Ω : Type*} {α β : ℝ}
    {ξ η v w : ℕ → Ω → ℝ} (h : IsStochasticIncrementSystem α β ξ η v w) (k : ℕ) (ω : Ω) :
    v (2 * k + 2) ω =
      (α + ξ 1 ω) *
        (∏ j ∈ Finset.range k, (α + ξ (2 * j + 3) ω) * (β + η (2 * j + 2) ω)) * w 1 ω ∧
    w (2 * k + 2) ω =
      (β + η 1 ω) *
        (∏ j ∈ Finset.range k, (β + η (2 * j + 3) ω) * (α + ξ (2 * j + 2) ω)) * v 1 ω := by
  have hhalf : ∀ {α' β' : ℝ} {ξ' η' v' w' : ℕ → Ω → ℝ},
      IsStochasticIncrementSystem α' β' ξ' η' v' w' →
      v' (2 * k + 2) ω =
        (α' + ξ' 1 ω) *
          (∏ j ∈ Finset.range k, (α' + ξ' (2 * j + 3) ω) * (β' + η' (2 * j + 2) ω)) * w' 1 ω := by
    intro α' β' ξ' η' v' w' h'
    induction k with
    | zero =>
      simp only [mul_zero, zero_add, Finset.range_zero, Finset.prod_empty, mul_one]
      exact (h' 1 le_rfl ω).1
    | succ k ih =>
      have hstep := (isStochasticIncrementSystem_twoStep h' (n := 2 * k + 3) (by omega) ω).1
      have hsub : 2 * k + 3 - 1 = 2 * k + 2 := by omega
      have hadd : 2 * (k + 1) + 2 = 2 * k + 3 + 1 := by omega
      rw [hadd, hstep, hsub, ih, Finset.prod_range_succ]; ring
  exact ⟨hhalf h, hhalf h.symm⟩

end StochasticIncrement

section AveragedGain

/-- Averaged gain $\bar q = (\alpha^2 + \sigma_x^2)(\beta^2 + \sigma_y^2)$ governing
mean-square stability of the stochastic sanctions increment system. -/
noncomputable def averagedGain (α β σxSq σySq : ℝ) : ℝ :=
  (α ^ 2 + σxSq) * (β ^ 2 + σySq)

/-- Definitional unfolding of `Papers.arxiv_2207_07855.averagedGain`. -/
theorem averagedGain_def (α β σxSq σySq : ℝ) :
    averagedGain α β σxSq σySq = (α ^ 2 + σxSq) * (β ^ 2 + σySq) := by rfl

/-- Symmetry of `Papers.arxiv_2207_07855.averagedGain` under swapping `(α, σxSq)`
and `(β, σySq)`. -/
theorem averagedGain_symm (α β σxSq σySq : ℝ) :
    averagedGain α β σxSq σySq = averagedGain β α σySq σxSq := by
  simp only [averagedGain_def, mul_comm]

/-- Nonnegativity of `Papers.arxiv_2207_07855.averagedGain` for nonnegative error variances. -/
theorem averagedGain_nonneg (α β : ℝ) {σxSq σySq : ℝ} (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq) :
    0 ≤ averagedGain α β σxSq σySq := by
  rw [averagedGain_def]
  exact mul_nonneg (add_nonneg (sq_nonneg α) hσx) (add_nonneg (sq_nonneg β) hσy)

/-- Strict positivity of `Papers.arxiv_2207_07855.averagedGain` when each factor has a nonzero
cross-gain or positive noise variance. -/
theorem averagedGain_pos {α β σxSq σySq : ℝ} (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq)
    (hα : α ≠ 0 ∨ 0 < σxSq) (hβ : β ≠ 0 ∨ 0 < σySq) :
    0 < averagedGain α β σxSq σySq := by
  rw [averagedGain_def]
  have hx : 0 < α ^ 2 + σxSq := by
    rcases hα with hα0 | hσx0
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hα0) hσx
    · exact add_pos_of_nonneg_of_pos (sq_nonneg α) hσx0
  have hy : 0 < β ^ 2 + σySq := by
    rcases hβ with hβ0 | hσy0
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hβ0) hσy
    · exact add_pos_of_nonneg_of_pos (sq_nonneg β) hσy0
  exact mul_pos hx hy

/-- Strict monotonicity of `Papers.arxiv_2207_07855.averagedGain` on `Set.Ici 0` in the first
cross-gain `α` whenever `0 < β ^ 2 + σySq`. -/
theorem averagedGain_strictMono_left {β σxSq σySq : ℝ} (hβy : 0 < β ^ 2 + σySq) :
    StrictMonoOn (fun α ↦ averagedGain α β σxSq σySq) (Set.Ici 0) := by
  intro a₁ ha₁ a₂ _ hlt
  simp only [averagedGain_def]
  have hsq : a₁ ^ 2 < a₂ ^ 2 := sq_lt_sq' (by linarith [Set.mem_Ici.mp ha₁]) hlt
  exact mul_lt_mul_of_pos_right (by linarith) hβy

/-- Strict monotonicity of `Papers.arxiv_2207_07855.averagedGain` on `Set.Ici 0` in the second
cross-gain `β` whenever `0 < α ^ 2 + σxSq`. -/
theorem averagedGain_strictMono_right {α σxSq σySq : ℝ} (hαx : 0 < α ^ 2 + σxSq) :
    StrictMonoOn (fun β ↦ averagedGain α β σxSq σySq) (Set.Ici 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  simpa only [averagedGain_symm] using averagedGain_strictMono_left hαx hb₁ hb₂ hlt

/-- Comparison between `Papers.arxiv_2207_07855.totalGain` and
`Papers.arxiv_2207_07855.averagedGain`: `totalGain α β ^ 2 ≤ averagedGain α β σxSq σySq`
for nonnegative variances. -/
theorem totalGain_sq_le_averagedGain (α β : ℝ) {σxSq σySq : ℝ}
    (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq) :
    totalGain α β ^ 2 ≤ averagedGain α β σxSq σySq := by
  rw [totalGain_def, averagedGain_def]
  nlinarith [sq_nonneg α, sq_nonneg β, mul_nonneg hσx hσy]

/-- Strict gain comparison: when `α ≠ 0`, `β ≠ 0`, and `0 < σxSq + σySq`,
`totalGain α β ^ 2 < averagedGain α β σxSq σySq`. -/
theorem totalGain_sq_lt_averagedGain {α β σxSq σySq : ℝ} (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hσ : 0 < σxSq + σySq) :
    totalGain α β ^ 2 < averagedGain α β σxSq σySq := by
  rw [totalGain_def, averagedGain_def]
  have hdiff : (α ^ 2 + σxSq) * (β ^ 2 + σySq) - (α * β) ^ 2 =
      α ^ 2 * σySq + β ^ 2 * σxSq + σxSq * σySq := by ring
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  have hxy : 0 ≤ σxSq * σySq := mul_nonneg hσx hσy
  by_cases hx : 0 < σxSq
  · linarith [mul_nonneg hα2.le hσy, mul_pos hβ2 hx]
  · have hy : 0 < σySq := by linarith
    linarith [mul_pos hα2 hy, mul_nonneg hβ2.le hσx]

/-- Mean-square stability implies deterministic stability (`totalGain α β < 1`) whenever
`0 ≤ σxSq` and `0 ≤ σySq`. -/
theorem totalGain_lt_one_of_averagedGain_lt_one {α β σxSq σySq : ℝ}
    (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq) (hq : averagedGain α β σxSq σySq < 1) :
    totalGain α β < 1 := by
  nlinarith [totalGain_sq_le_averagedGain α β hσx hσy]

/-- Whenever `0 < σxSq + σySq`, there exist positive gains `(α, β)` that are deterministically
stable (`totalGain α β < 1`) yet mean-square unstable (`1 < averagedGain α β σxSq σySq`). -/
theorem exists_deterministic_stable_stochastic_unstable {σxSq σySq : ℝ}
    (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq) (hσ : 0 < σxSq + σySq) :
    ∃ α > 0, ∃ β > 0, totalGain α β < 1 ∧ 1 < averagedGain α β σxSq σySq := by
  have hleft : ∀ {s t : ℝ}, 0 < s → 0 ≤ t →
      ∃ a > 0, ∃ b > 0, totalGain a b < 1 ∧ 1 < averagedGain a b s t := by
    intro s t hs ht
    refine ⟨1 / (2 * (1 / s + 1)), by positivity, 1 / s + 1, by positivity, ?_, ?_⟩
    · rw [totalGain_def]
      have hden : 1 / s + 1 ≠ 0 := by positivity
      calc 1 / (2 * (1 / s + 1)) * (1 / s + 1) = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    · rw [averagedGain_def]
      have hs0 : s ≠ 0 := hs.ne'
      have hmul : s * (1 / s + 1) ^ 2 = 1 / s + 2 + s := by field_simp; ring
      have hge1 : s * (1 / s + 1) ^ 2 ≤
          (s + (1 / (2 * (1 / s + 1))) ^ 2) * ((1 / s + 1) ^ 2 + t) := by
        nlinarith [sq_nonneg (1 / (2 * (1 / s + 1))), sq_nonneg (1 / s + 1)]
      linarith [div_pos one_pos hs]
  by_cases hx : 0 < σxSq
  · exact hleft hx hσy
  · have hy : 0 < σySq := by linarith
    obtain ⟨β, hβ, α, hα, hq, hqbar⟩ := hleft hy hσx
    exact ⟨α, hα, β, hβ, by rwa [totalGain_symm], by rwa [averagedGain_symm]⟩

/-- Necessary and sufficient noise threshold for mean-square stabilizability: positive cross-gains
`(α, β)` achieving `averagedGain α β σxSq σySq < 1` exist if and only if `σxSq * σySq < 1`. -/
theorem exists_alpha_beta_averagedGain_lt_one_iff {σxSq σySq : ℝ}
    (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq) :
    (∃ α > 0, ∃ β > 0, averagedGain α β σxSq σySq < 1) ↔ σxSq * σySq < 1 := by
  constructor
  · rintro ⟨α, _, β, _, hq⟩; rw [averagedGain_def] at hq; nlinarith [sq_nonneg α, sq_nonneg β]
  · intro hprod
    set δ : ℝ := 1 - σxSq * σySq
    have hδ : 0 < δ := sub_pos.mpr hprod
    set t : ℝ := min 1 (δ / (2 * (σxSq + σySq + 1)))
    have htpos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ δ / (2 * (σxSq + σySq + 1)) := min_le_right _ _
    refine ⟨Real.sqrt t, Real.sqrt_pos.mpr htpos, Real.sqrt t, Real.sqrt_pos.mpr htpos, ?_⟩
    rw [averagedGain_def, Real.sq_sqrt htpos.le]
    have hne : σxSq + σySq + 1 ≠ 0 := by positivity
    have hle1 : t * (σxSq + σySq + t) ≤ t * (σxSq + σySq + 1) := by gcongr
    have hle2 : t * (σxSq + σySq + 1) ≤ (δ / (2 * (σxSq + σySq + 1))) * (σxSq + σySq + 1) :=
      mul_le_mul_of_nonneg_right ht2 (by positivity)
    have heq : δ / (2 * (σxSq + σySq + 1)) * (σxSq + σySq + 1) = δ / 2 := by field_simp
    have hexp : (t + σxSq) * (t + σySq) = σxSq * σySq + t * (σxSq + σySq + t) := by ring
    linarith

/-- Sufficiency of the source condition `σxSq + σySq < 1` for mean-square stabilizability. -/
theorem averagedGain_lt_one_of_sum_lt_one {σxSq σySq : ℝ} (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq)
    (hsum : σxSq + σySq < 1) :
    ∃ α > 0, ∃ β > 0, averagedGain α β σxSq σySq < 1 := by
  refine (exists_alpha_beta_averagedGain_lt_one_iff hσx hσy).mpr ?_; nlinarith

/-- Unilateral mean-square stabilizability criterion: for fixed `β > 0` and `0 ≤ σySq`, the first
opponent can choose `α > 0` with `averagedGain α β σxSq σySq < 1` if and only if
`σxSq * (β ^ 2 + σySq) < 1`. -/
theorem exists_alpha_averagedGain_lt_one_iff {β σxSq σySq : ℝ} (hβ : 0 < β) (hσy : 0 ≤ σySq) :
    (∃ α > 0, averagedGain α β σxSq σySq < 1) ↔ σxSq * (β ^ 2 + σySq) < 1 := by
  have hc : 0 < β ^ 2 + σySq := add_pos_of_pos_of_nonneg (sq_pos_of_pos hβ) hσy
  constructor
  · rintro ⟨α, hα, hq⟩; rw [averagedGain_def] at hq; nlinarith [sq_pos_of_pos hα]
  · intro hlt
    set δ : ℝ := 1 - σxSq * (β ^ 2 + σySq)
    have hδ : 0 < δ := sub_pos.mpr hlt
    set t : ℝ := δ / (2 * (β ^ 2 + σySq))
    have htpos : 0 < t := div_pos hδ (by positivity)
    refine ⟨Real.sqrt t, Real.sqrt_pos.mpr htpos, ?_⟩
    rw [averagedGain_def, Real.sq_sqrt htpos.le]
    have hc0 : β ^ 2 + σySq ≠ 0 := hc.ne'
    have heq : (t + σxSq) * (β ^ 2 + σySq) = σxSq * (β ^ 2 + σySq) + δ / 2 := by
      dsimp only [t]; field_simp; ring
    linarith

/-- Symmetric unilateral mean-square stabilizability criterion for the second opponent. -/
theorem exists_beta_averagedGain_lt_one_iff {α σxSq σySq : ℝ} (hα : 0 < α) (hσx : 0 ≤ σxSq) :
    (∃ β > 0, averagedGain α β σxSq σySq < 1) ↔ σySq * (α ^ 2 + σxSq) < 1 := by
  simpa only [averagedGain_symm] using exists_alpha_averagedGain_lt_one_iff hα hσx

/-- Unilateral gain escalation for the first opponent: for fixed `β > 0`, sufficiently large `α`
forces `1 < averagedGain α β σxSq σySq`. -/
theorem exists_alpha_one_lt_averagedGain {β σxSq σySq : ℝ} (hβ : 0 < β)
    (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq) :
    ∃ α₀ > 0, ∀ α > α₀, 1 < averagedGain α β σxSq σySq := by
  have hc : 0 < β ^ 2 + σySq := add_pos_of_pos_of_nonneg (sq_pos_of_pos hβ) hσy
  refine ⟨max 1 (1 / (β ^ 2 + σySq) + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro α hα
  have h1 : 1 < α := lt_of_le_of_lt (le_max_left _ _) hα
  have h2 : 1 / (β ^ 2 + σySq) < α :=
    (lt_add_one _).trans (lt_of_le_of_lt (le_max_right _ _) hα)
  have hsq : α < α ^ 2 := by nlinarith
  have hc0 : β ^ 2 + σySq ≠ 0 := hc.ne'
  have hmul : 1 < α ^ 2 * (β ^ 2 + σySq) := by
    calc (1 : ℝ) = (1 / (β ^ 2 + σySq)) * (β ^ 2 + σySq) := by field_simp
      _ < α ^ 2 * (β ^ 2 + σySq) := mul_lt_mul_of_pos_right (h2.trans hsq) hc
  rw [averagedGain_def]
  nlinarith [mul_nonneg hσx hc.le]

/-- Unilateral gain escalation for the second opponent: for fixed `α > 0`, sufficiently large `β`
forces `1 < averagedGain α β σxSq σySq`. -/
theorem exists_beta_one_lt_averagedGain {α σxSq σySq : ℝ} (hα : 0 < α)
    (hσx : 0 ≤ σxSq) (hσy : 0 ≤ σySq) :
    ∃ β₀ > 0, ∀ β > β₀, 1 < averagedGain α β σxSq σySq := by
  obtain ⟨β₀, hβ₀, h⟩ := exists_alpha_one_lt_averagedGain hα hσy hσx
  exact ⟨β₀, hβ₀, fun β hβ ↦ by simpa only [averagedGain_symm] using h β hβ⟩

end AveragedGain

section NoiseFamilies

/-- Noise family indexed by `Bool × ℕ` packaging `ξ (k + 1)` at `(true, k)` and `η (k + 1)`
at `(false, k)`. -/
noncomputable def stochasticNoiseFamily {Ω : Type*} (ξ η : ℕ → Ω → ℝ) (p : Bool × ℕ) (ω : Ω) :
    ℝ :=
  if p.1 then ξ (p.2 + 1) ω else η (p.2 + 1) ω

/-- Definitional unfolding of `Papers.arxiv_2207_07855.stochasticNoiseFamily`. -/
theorem stochasticNoiseFamily_def {Ω : Type*} (ξ η : ℕ → Ω → ℝ) (p : Bool × ℕ) (ω : Ω) :
    stochasticNoiseFamily ξ η p ω = if p.1 then ξ (p.2 + 1) ω else η (p.2 + 1) ω := by rfl

/-- Evaluation of `Papers.arxiv_2207_07855.stochasticNoiseFamily`. -/
@[simp, grind =]
theorem stochasticNoiseFamily_apply {Ω : Type*} (ξ η : ℕ → Ω → ℝ) (b : Bool) (k : ℕ) (ω : Ω) :
    stochasticNoiseFamily ξ η (b, k) ω = if b then ξ (k + 1) ω else η (k + 1) ω := by rfl

/-- Joint initial-state and noise family indexed by `Option (Bool × ℕ)`, sending `none` to
`Sum.inl (v₁ ω, w₁ ω)` and `some p` to `Sum.inr (stochasticNoiseFamily ξ η p ω)`. -/
noncomputable def stochasticStateNoiseFamily {Ω : Type*} (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ) :
    Option (Bool × ℕ) → Ω → (ℝ × ℝ) ⊕ ℝ
  | none, ω => Sum.inl (v₁ ω, w₁ ω)
  | some p, ω => Sum.inr (stochasticNoiseFamily ξ η p ω)

/-- Definitional unfolding of `Papers.arxiv_2207_07855.stochasticStateNoiseFamily`. -/
theorem stochasticStateNoiseFamily_def {Ω : Type*} (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (i : Option (Bool × ℕ)) (ω : Ω) :
    stochasticStateNoiseFamily ξ η v₁ w₁ i ω =
      match i with
      | none => Sum.inl (v₁ ω, w₁ ω)
      | some p => Sum.inr (stochasticNoiseFamily ξ η p ω) := by cases i <;> rfl

/-- Evaluation of `Papers.arxiv_2207_07855.stochasticStateNoiseFamily` at `none`. -/
@[simp, grind =]
theorem stochasticStateNoiseFamily_none {Ω : Type*} (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (ω : Ω) :
    stochasticStateNoiseFamily ξ η v₁ w₁ none ω = Sum.inl (v₁ ω, w₁ ω) := by rfl

/-- Evaluation of `Papers.arxiv_2207_07855.stochasticStateNoiseFamily` at `some p`. -/
@[simp, grind =]
theorem stochasticStateNoiseFamily_some {Ω : Type*} (ξ η : ℕ → Ω → ℝ) (v₁ w₁ : Ω → ℝ)
    (p : Bool × ℕ) (ω : Ω) :
    stochasticStateNoiseFamily ξ η v₁ w₁ (some p) ω =
      Sum.inr (stochasticNoiseFamily ξ η p ω) := by rfl

/-- Mutual independence of `Papers.arxiv_2207_07855.stochasticStateNoiseFamily` deduced from
independence of `(v₁, w₁)` from the noise sequence together with mutual independence of the noise
sequence. -/
theorem iIndepFun_stochasticStateNoiseFamily_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ η : ℕ → Ω → ℝ} {v₁ w₁ : Ω → ℝ}
    (hinit : IndepFun (fun ω ↦ (v₁ ω, w₁ ω)) (fun ω p ↦ stochasticNoiseFamily ξ η p ω) μ)
    (hnoise : iIndepFun (stochasticNoiseFamily ξ η) μ) :
    iIndepFun (stochasticStateNoiseFamily ξ η v₁ w₁) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let toFinset : Finset (Option (Bool × ℕ)) → Finset (Bool × ℕ) :=
    fun S' ↦ S'.preimage Option.some (fun _ _ _ _ h ↦ Option.some.inj h)
  have hsub_eq : ∀ S' : Finset (Option (Bool × ℕ)), none ∉ S' →
      (⋂ i ∈ S', stochasticStateNoiseFamily ξ η v₁ w₁ i ⁻¹' sets i) =
        ⋂ p ∈ toFinset S', stochasticNoiseFamily ξ η p ⁻¹' (Sum.inr ⁻¹' sets (some p)) := by
    intro S' hnone; ext ω; simp only [Set.mem_iInter, Set.mem_preimage, toFinset]
    exact ⟨fun hω p hp ↦ by
      simpa only [stochasticStateNoiseFamily_some] using hω (some p) (Finset.mem_preimage.mp hp),
      fun hω i hi ↦ match i with
      | none => absurd hi hnone
      | some p => by
        simpa only [stochasticStateNoiseFamily_some] using hω p (Finset.mem_preimage.mpr hi)⟩
  have hprod_eq : ∀ S' : Finset (Option (Bool × ℕ)), none ∉ S' →
      (∏ i ∈ S', μ (stochasticStateNoiseFamily ξ η v₁ w₁ i ⁻¹' sets i)) =
        ∏ p ∈ toFinset S', μ (stochasticNoiseFamily ξ η p ⁻¹' (Sum.inr ⁻¹' sets (some p))) := by
    intro S' hnone
    refine (Finset.prod_preimage Option.some S' (fun _ _ _ _ h ↦ Option.some.inj h) _ ?_).symm
    intro i hi hnot; cases i with
    | none => exact absurd hi hnone
    | some p => exact absurd ⟨p, rfl⟩ hnot
  have hto_meas : ∀ S' : Finset (Option (Bool × ℕ)), (∀ i ∈ S', MeasurableSet (sets i)) →
      ∀ p ∈ toFinset S',
        MeasurableSet[MeasurableSpace.comap (stochasticNoiseFamily ξ η p) inferInstance]
          (stochasticNoiseFamily ξ η p ⁻¹' (Sum.inr ⁻¹' sets (some p))) :=
    fun _ hsets' p hp ↦ ⟨Sum.inr ⁻¹' sets (some p),
      measurable_inr (hsets' (some p) (Finset.mem_preimage.mp hp)), rfl⟩
  by_cases hnone : none ∈ S
  · let S' := S.erase none
    have hnone' : none ∉ S' := Finset.notMem_erase none S
    have hS' : ∀ i ∈ S', MeasurableSet (sets i) :=
      fun i hi ↦ hsets i (Finset.erase_subset none S hi)
    have hset_split : (⋂ i ∈ S, stochasticStateNoiseFamily ξ η v₁ w₁ i ⁻¹' sets i) =
        (stochasticStateNoiseFamily ξ η v₁ w₁ none ⁻¹' sets none) ∩
          (⋂ i ∈ S', stochasticStateNoiseFamily ξ η v₁ w₁ i ⁻¹' sets i) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, S', Finset.mem_erase]
      exact ⟨fun hω ↦ ⟨hω none hnone, fun i hi ↦ hω i hi.2⟩, fun ⟨h0, h1⟩ i hi ↦ by
        by_cases heq : i = none
        · subst heq; exact h0
        · exact h1 i ⟨heq, hi⟩⟩
    have hprod_split : (∏ i ∈ S, μ (stochasticStateNoiseFamily ξ η v₁ w₁ i ⁻¹' sets i)) =
        μ (stochasticStateNoiseFamily ξ η v₁ w₁ none ⁻¹' sets none) *
          ∏ i ∈ S', μ (stochasticStateNoiseFamily ξ η v₁ w₁ i ⁻¹' sets i) :=
      (Finset.mul_prod_erase S _ hnone).symm
    have hA : stochasticStateNoiseFamily ξ η v₁ w₁ none ⁻¹' sets none =
        (fun ω ↦ (v₁ ω, w₁ ω)) ⁻¹' (Sum.inl ⁻¹' sets none) := by
      ext ω; simp only [Set.mem_preimage, stochasticStateNoiseFamily_none]
    have hB : (⋂ i ∈ S', stochasticStateNoiseFamily ξ η v₁ w₁ i ⁻¹' sets i) =
        (fun ω p ↦ stochasticNoiseFamily ξ η p ω) ⁻¹'
          (⋂ p ∈ toFinset S', (fun f : Bool × ℕ → ℝ ↦ f p) ⁻¹' (Sum.inr ⁻¹' sets (some p))) := by
      rw [hsub_eq S' hnone']; ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
    have hAm : MeasurableSet (Sum.inl ⁻¹' sets none) := measurable_inl (hsets none hnone)
    have hBm : MeasurableSet (⋂ p ∈ toFinset S',
        (fun f : Bool × ℕ → ℝ ↦ f p) ⁻¹' (Sum.inr ⁻¹' sets (some p))) :=
      Finset.measurableSet_biInter (toFinset S') fun p hp ↦
        (measurable_pi_apply p) (measurable_inr (hS' (some p) (Finset.mem_preimage.mp hp)))
    rw [hset_split, hA, hB, hinit.measure_inter_preimage_eq_mul _ _ hAm hBm, ← hA, ← hB,
      hsub_eq S' hnone', hnoise.meas_biInter (hto_meas S' hS'), ← hprod_eq S' hnone', ← hprod_split]
  · rw [hsub_eq S hnone, hnoise.meas_biInter (hto_meas S hsets), hprod_eq S hnone]

/-- Mutual independence of `Papers.arxiv_2207_07855.stochasticStateNoiseFamily` for
deterministic initial values `(c₁, c₂)` given only mutual independence of
`Papers.arxiv_2207_07855.stochasticNoiseFamily`. -/
theorem iIndepFun_stochasticStateNoiseFamily_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ η : ℕ → Ω → ℝ} (c₁ c₂ : ℝ)
    (hnoise : iIndepFun (stochasticNoiseFamily ξ η) μ) :
    iIndepFun (stochasticStateNoiseFamily ξ η (fun _ ↦ c₁) (fun _ ↦ c₂)) μ := by
  have hprob : IsProbabilityMeasure μ := hnoise.isProbabilityMeasure
  exact iIndepFun_stochasticStateNoiseFamily_of_indepFun (indepFun_const_left (c₁, c₂) _) hnoise

end NoiseFamilies

end Papers.arxiv_2207_07855

end
