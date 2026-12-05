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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Deterministic Dynamics of Iterated Sanctions and Counter-sanctions

Formalization of Section 2 of Alexander Fradkov, *Dynamics and Stability under Iterated Sanctions
and Counter-sanctions*, `arXiv:2207.07855` (`main.tex`,
lines 96–171).

## Main declarations

- **Total gain and strategic monotonicity**:
  - `Papers.arxiv_2207_07855.totalGain`, `Papers.arxiv_2207_07855.totalGain_def`,
    `Papers.arxiv_2207_07855.totalGain_symm`, `Papers.arxiv_2207_07855.totalGain_pos`,
    `Papers.arxiv_2207_07855.totalGain_strictMono_left`,
    `Papers.arxiv_2207_07855.totalGain_strictMono_right`,
    `Papers.arxiv_2207_07855.exists_alpha_totalGain_lt_one`,
    `Papers.arxiv_2207_07855.exists_alpha_one_lt_totalGain`,
    `Papers.arxiv_2207_07855.exists_beta_totalGain_lt_one`,
    `Papers.arxiv_2207_07855.exists_beta_one_lt_totalGain`,
    `Papers.arxiv_2207_07855.exists_alpha_lt_totalGain_lt_one`,
    `Papers.arxiv_2207_07855.exists_beta_lt_totalGain_lt_one`.
- **Discrete-time sanctions system and constructive trajectories**:
  - `Papers.arxiv_2207_07855.IsSanctionsSystem`,
    `Papers.arxiv_2207_07855.isSanctionsSystem_iff`, `Papers.arxiv_2207_07855.sanctionsX`,
    `Papers.arxiv_2207_07855.sanctionsY`,
    `Papers.arxiv_2207_07855.isSanctionsSystem_sanctions`,
    `Papers.arxiv_2207_07855.eq_sanctions_of_isSanctionsSystem`.
- **Increment system and reconstruction**:
  - `Papers.arxiv_2207_07855.sanctionsIncrement`,
    `Papers.arxiv_2207_07855.sanctionsIncrement_succ`,
    `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`,
    `Papers.arxiv_2207_07855.isSanctionsIncrementSystem_iff`,
    `Papers.arxiv_2207_07855.sanctionsIncV`, `Papers.arxiv_2207_07855.sanctionsIncW`,
    `Papers.arxiv_2207_07855.isSanctionsIncrementSystem_sanctionsInc`,
    `Papers.arxiv_2207_07855.eq_sanctionsInc_of_isSanctionsIncrementSystem`,
    `Papers.arxiv_2207_07855.isSanctionsIncrementSystem_of_isSanctionsSystem`,
    `Papers.arxiv_2207_07855.isSanctionsSystem_iff_isSanctionsIncrementSystem`,
    `Papers.arxiv_2207_07855.isSanctionsSystem_of_isSanctionsIncrementSystem`,
    `Papers.arxiv_2207_07855.eq_add_sum_Icc_sanctionsIncrement`,
    `Papers.arxiv_2207_07855.eq_add_sum_Icc_of_isSanctionsIncrementSystem`.
- **Decoupled two-step system and explicit power formulas**:
  - `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem`,
    `Papers.arxiv_2207_07855.isDecoupledSanctionsSystem_iff`,
    `Papers.arxiv_2207_07855.isDecoupledSanctionsSystem_of_isSanctionsIncrementSystem`,
    `Papers.arxiv_2207_07855.isDecoupledSanctionsSystem_two_mul_add_one`,
    `Papers.arxiv_2207_07855.isDecoupledSanctionsSystem_two_mul_add_two`,
    `Papers.arxiv_2207_07855.isSanctionsIncrementSystem_two_mul_add_one`,
    `Papers.arxiv_2207_07855.isSanctionsIncrementSystem_two_mul_add_two`.
- **Stability dichotomy, divergence, and measure-zero boundary $q = 1$**:
  - `Papers.arxiv_2207_07855.tendsto_zero_of_lt_one_decoupled`,
    `Papers.arxiv_2207_07855.tendsto_zero_of_totalGain_lt_one`,
    `Papers.arxiv_2207_07855.tendsto_zero_sanctionsIncrement_of_totalGain_lt_one`,
    `Papers.arxiv_2207_07855.deterministic_asymptotic_stability_decoupled_iff`,
    `Papers.arxiv_2207_07855.deterministic_asymptotic_stability_iff`,
    `Papers.arxiv_2207_07855.deterministic_asymptotic_stability_sanctionsSystem_iff`.
  - `Papers.arxiv_2207_07855.tendsto_atTop_of_one_lt_totalGain`,
    `Papers.arxiv_2207_07855.tendsto_norm_atTop_of_one_lt_totalGain`,
    `Papers.arxiv_2207_07855.tendsto_abs_atTop_of_one_lt_totalGain`,
    `Papers.arxiv_2207_07855.tendsto_max_abs_atTop_of_one_lt_decoupled`,
    `Papers.arxiv_2207_07855.frequently_lt_max_abs_of_one_lt_decoupled`,
    `Papers.arxiv_2207_07855.tendsto_abs_atTop_of_one_lt_decoupled`,
    `Papers.arxiv_2207_07855.exists_isDecoupledSanctionsSystem_not_tendsto_max_abs`.
  - `Papers.arxiv_2207_07855.periodic_two_of_totalGain_eq_one`,
    `Papers.arxiv_2207_07855.lyapunovStable_of_totalGain_eq_one`,
    `Papers.arxiv_2207_07855.volume_totalGain_eq_one_hyperbola`,
    `Papers.arxiv_2207_07855.volume_totalGain_eq_one`.
- **Closed-form cumulative trajectories and asymptotic limits**:
  - `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_even`,
    `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_odd`,
    `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_ne_one`,
    `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_eq_one`,
    `Papers.arxiv_2207_07855.sanctionsSystem_tendsto_of_totalGain_lt_one`.

## Source correspondence

- Eq. (3) (lines 99–113): `Papers.arxiv_2207_07855.IsSanctionsSystem`,
  `Papers.arxiv_2207_07855.sanctionsX`, `Papers.arxiv_2207_07855.sanctionsY`,
  `Papers.arxiv_2207_07855.isSanctionsSystem_sanctions`,
  `Papers.arxiv_2207_07855.eq_sanctions_of_isSanctionsSystem`.
- Eq. (4) (lines 114–127): `Papers.arxiv_2207_07855.sanctionsIncrement`,
  `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`,
  `Papers.arxiv_2207_07855.sanctionsIncV`, `Papers.arxiv_2207_07855.sanctionsIncW`,
  `Papers.arxiv_2207_07855.isSanctionsIncrementSystem_of_isSanctionsSystem`,
  `Papers.arxiv_2207_07855.eq_add_sum_Icc_of_isSanctionsIncrementSystem`.
- Eq. (5) (lines 131–147): `Papers.arxiv_2207_07855.totalGain`,
  `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem`,
  `Papers.arxiv_2207_07855.isDecoupledSanctionsSystem_of_isSanctionsIncrementSystem`,
  `Papers.arxiv_2207_07855.isDecoupledSanctionsSystem_two_mul_add_one`,
  `Papers.arxiv_2207_07855.isDecoupledSanctionsSystem_two_mul_add_two`,
  `Papers.arxiv_2207_07855.isSanctionsIncrementSystem_two_mul_add_one`,
  `Papers.arxiv_2207_07855.isSanctionsIncrementSystem_two_mul_add_two`.
- Stability analysis, boundary $q = 1$, and strategic observations (lines 149–153):
  `Papers.arxiv_2207_07855.deterministic_asymptotic_stability_iff`,
  `Papers.arxiv_2207_07855.deterministic_asymptotic_stability_decoupled_iff`,
  `Papers.arxiv_2207_07855.tendsto_atTop_of_one_lt_totalGain`,
  `Papers.arxiv_2207_07855.periodic_two_of_totalGain_eq_one`,
  `Papers.arxiv_2207_07855.lyapunovStable_of_totalGain_eq_one`,
  `Papers.arxiv_2207_07855.volume_totalGain_eq_one`, `Papers.arxiv_2207_07855.totalGain_symm`,
  `Papers.arxiv_2207_07855.totalGain_strictMono_left`,
  `Papers.arxiv_2207_07855.totalGain_strictMono_right`,
  `Papers.arxiv_2207_07855.exists_alpha_totalGain_lt_one`,
  `Papers.arxiv_2207_07855.exists_beta_totalGain_lt_one`.
- Eq. (6) and long-term cumulative behavior (lines 154–170):
  `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_even`,
  `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_odd`,
  `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_ne_one`,
  `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_eq_one`,
  `Papers.arxiv_2207_07855.sanctionsSystem_tendsto_of_totalGain_lt_one`.

## Formalization Notes

- Statement discrepancy in Eq. (6) (lines 157–166): the source preprint omits the initial
  offset $x_0$, omits the $(x_1 - x_0)$ geometric sum in $x_{2n}$ and the $\alpha(y_1 - y_0)$
  term in $x_{2n+1}$, divides by $\beta$ rather than multiplying by $\alpha$, uses exponent
  $q^n$ rather than $q^{n+1}$ for $x_{2n+1}$, and assumes $q \neq 1$. The exact repaired
  formulas are formalized in `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_even`,
  `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_odd`,
  `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_ne_one`, and
  `Papers.arxiv_2207_07855.sanctionsSystem_closedForm_of_eq_one`.
-/

public section

namespace Papers.arxiv_2207_07855

open Filter
open scoped Topology

section TotalGain

/-- Total gain $q = \alpha \beta$ of the deterministic sanctions and counter-sanctions
system. -/
noncomputable def totalGain (α β : ℝ) : ℝ := α * β

/-- Definitional unfolding of `Papers.arxiv_2207_07855.totalGain`. -/
theorem totalGain_def (α β : ℝ) : totalGain α β = α * β := by rfl

/-- Symmetry of the total gain in the two opponents' cross-gain parameters $\alpha$ and
$\beta$. -/
theorem totalGain_symm (α β : ℝ) : totalGain α β = totalGain β α := by
  simp only [totalGain_def, mul_comm]

/-- Positivity of `Papers.arxiv_2207_07855.totalGain` when both cross-gains $\alpha$ and $\beta$
are positive. -/
theorem totalGain_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < totalGain α β := by
  rw [totalGain_def]
  exact mul_pos hα hβ

/-- Nonnegativity of `Papers.arxiv_2207_07855.totalGain` when both cross-gains $\alpha$ and
$\beta$ are nonnegative. -/
theorem totalGain_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : 0 ≤ totalGain α β := by
  rw [totalGain_def]
  exact mul_nonneg hα hβ

/-- Strict monotonicity of `Papers.arxiv_2207_07855.totalGain` in the first opponent's
cross-gain $\alpha$ for fixed positive $\beta$. -/
theorem totalGain_strictMono_left {β : ℝ} (hβ : 0 < β) :
    StrictMono fun α ↦ totalGain α β := by
  intro a₁ a₂ ha
  simp only [totalGain_def]
  exact mul_lt_mul_of_pos_right ha hβ

/-- Strict monotonicity of `Papers.arxiv_2207_07855.totalGain` in the second opponent's
cross-gain $\beta$ for fixed positive $\alpha$. -/
theorem totalGain_strictMono_right {α : ℝ} (hα : 0 < α) :
    StrictMono fun β ↦ totalGain α β := by
  intro b₁ b₂ hb
  simp only [totalGain_def]
  exact mul_lt_mul_of_pos_left hb hα

/-- For any positive $\beta$, the first opponent can choose a positive cross-gain $\alpha$ so
that the total gain satisfies $\alpha \beta < 1$. -/
theorem exists_alpha_totalGain_lt_one {β : ℝ} (hβ : 0 < β) :
    ∃ α > 0, totalGain α β < 1 := by
  refine ⟨1 / (2 * β), by positivity, ?_⟩
  rw [totalGain_def]
  have hβ0 : β ≠ 0 := hβ.ne'
  calc
    1 / (2 * β) * β = 1 / 2 := by field_simp
    _ < 1 := by norm_num

/-- For any positive $\beta$, the first opponent can choose a positive cross-gain $\alpha$ so
that the total gain satisfies $1 < \alpha \beta$. -/
theorem exists_alpha_one_lt_totalGain {β : ℝ} (hβ : 0 < β) :
    ∃ α > 0, 1 < totalGain α β := by
  refine ⟨2 / β, by positivity, ?_⟩
  rw [totalGain_def]
  have hβ0 : β ≠ 0 := hβ.ne'
  calc
    (1 : ℝ) < 2 := by norm_num
    _ = 2 / β * β := by field_simp

/-- For any positive $\alpha$, the second opponent can choose a positive cross-gain $\beta$ so
that the total gain satisfies $\alpha \beta < 1$. -/
theorem exists_beta_totalGain_lt_one {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, totalGain α β < 1 := by
  obtain ⟨β, hβ, hlt⟩ := exists_alpha_totalGain_lt_one hα
  exact ⟨β, hβ, by rwa [totalGain_symm]⟩

/-- For any positive $\alpha$, the second opponent can choose a positive cross-gain $\beta$ so
that the total gain satisfies $1 < \alpha \beta$. -/
theorem exists_beta_one_lt_totalGain {α : ℝ} (hα : 0 < α) :
    ∃ β > 0, 1 < totalGain α β := by
  obtain ⟨β, hβ, hgt⟩ := exists_alpha_one_lt_totalGain hα
  exact ⟨β, hβ, by rwa [totalGain_symm]⟩

/-- Starting from any positive cross-gains $\alpha_0, \beta$, the first opponent can strictly
decrease its cross-gain to $0 < \alpha < \alpha_0$ so that $\alpha \beta < 1$. -/
theorem exists_alpha_lt_totalGain_lt_one {α₀ β : ℝ} (hα₀ : 0 < α₀) (hβ : 0 < β) :
    ∃ α, 0 < α ∧ α < α₀ ∧ totalGain α β < 1 := by
  refine ⟨min (α₀ / 2) (1 / (2 * β)), lt_min (by positivity) (by positivity), ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (half_lt_self hα₀)
  · rw [totalGain_def]
    have hle : min (α₀ / 2) (1 / (2 * β)) * β ≤ 1 / (2 * β) * β :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hβ.le
    have hβ0 : β ≠ 0 := hβ.ne'
    have heq : 1 / (2 * β) * β = 1 / 2 := by field_simp
    linarith

/-- Starting from any positive cross-gains $\alpha, \beta_0$, the second opponent can strictly
decrease its cross-gain to $0 < \beta < \beta_0$ so that $\alpha \beta < 1$. -/
theorem exists_beta_lt_totalGain_lt_one {α β₀ : ℝ} (hα : 0 < α) (hβ₀ : 0 < β₀) :
    ∃ β, 0 < β ∧ β < β₀ ∧ totalGain α β < 1 := by
  obtain ⟨β, hβpos, hβlt, hq⟩ := exists_alpha_lt_totalGain_lt_one hβ₀ hα
  exact ⟨β, hβpos, hβlt, by rwa [totalGain_symm]⟩

end TotalGain

section SanctionsSystem

/-- Discrete-time linear dynamics of sanction pressure `x` and counter-sanction pressure `y`
with cross-gains `α` and `β`: for all `n ≥ 1`,
`x (n + 1) = x n + α * (y n - y (n - 1))` and `y (n + 1) = y n + β * (x n - x (n - 1))`. -/
def IsSanctionsSystem (α β : ℝ) (x y : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    x (n + 1) = x n + α * (y n - y (n - 1)) ∧
    y (n + 1) = y n + β * (x n - x (n - 1))

/-- Equational characterization of `Papers.arxiv_2207_07855.IsSanctionsSystem`. -/
@[simp, grind =]
theorem isSanctionsSystem_iff (α β : ℝ) (x y : ℕ → ℝ) :
    IsSanctionsSystem α β x y ↔
      ∀ n : ℕ, 1 ≤ n →
        x (n + 1) = x n + α * (y n - y (n - 1)) ∧
        y (n + 1) = y n + β * (x n - x (n - 1)) := by
  rfl

/-- Swapping `(α, x)` and `(β, y)` preserves `Papers.arxiv_2207_07855.IsSanctionsSystem`. -/
theorem IsSanctionsSystem.symm {α β : ℝ} {x y : ℕ → ℝ} (h : IsSanctionsSystem α β x y) :
    IsSanctionsSystem β α y x :=
  fun n hn ↦ ⟨(h n hn).2, (h n hn).1⟩

/-- The `x`-recurrence step of `Papers.arxiv_2207_07855.IsSanctionsSystem` for `1 ≤ n`. -/
theorem IsSanctionsSystem.x_step {α β : ℝ} {x y : ℕ → ℝ} (h : IsSanctionsSystem α β x y)
    {n : ℕ} (hn : 1 ≤ n) : x (n + 1) = x n + α * (y n - y (n - 1)) :=
  (h n hn).1

/-- The `y`-recurrence step of `Papers.arxiv_2207_07855.IsSanctionsSystem` for `1 ≤ n`. -/
theorem IsSanctionsSystem.y_step {α β : ℝ} {x y : ℕ → ℝ} (h : IsSanctionsSystem α β x y)
    {n : ℕ} (hn : 1 ≤ n) : y (n + 1) = y n + β * (x n - x (n - 1)) :=
  (h n hn).2

private noncomputable def sanctionsState (α β x₀ x₁ y₀ y₁ : ℝ) : ℕ → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 => ((x₀, y₀), (x₁, y₁))
  | n + 1 =>
    let s := sanctionsState α β x₀ x₁ y₀ y₁ n
    (s.2, (s.2.1 + α * (s.2.2 - s.1.2), s.2.2 + β * (s.2.1 - s.1.1)))

/-- Constructive `x`-trajectory of the deterministic sanctions system starting from
`(x₀, x₁, y₀, y₁)`. -/
noncomputable def sanctionsX (α β x₀ x₁ y₀ y₁ : ℝ) (n : ℕ) : ℝ :=
  (sanctionsState α β x₀ x₁ y₀ y₁ n).1.1

/-- Constructive `y`-trajectory of the deterministic sanctions system starting from
`(x₀, x₁, y₀, y₁)`. -/
noncomputable def sanctionsY (α β x₀ x₁ y₀ y₁ : ℝ) (n : ℕ) : ℝ :=
  (sanctionsState α β x₀ x₁ y₀ y₁ n).1.2

private lemma sanctionsState_symm (α β x₀ x₁ y₀ y₁ : ℝ) (n : ℕ) :
    sanctionsState α β x₀ x₁ y₀ y₁ n =
      ((sanctionsState β α y₀ y₁ x₀ x₁ n).1.swap, (sanctionsState β α y₀ y₁ x₀ x₁ n).2.swap) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sanctionsState, ih, Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap]

/-- Symmetry between `Papers.arxiv_2207_07855.sanctionsX` and
`Papers.arxiv_2207_07855.sanctionsY` under swapping `(α, x₀, x₁)` and `(β, y₀, y₁)`. -/
theorem sanctionsX_symm (α β x₀ x₁ y₀ y₁ : ℝ) (n : ℕ) :
    sanctionsX α β x₀ x₁ y₀ y₁ n = sanctionsY β α y₀ y₁ x₀ x₁ n := by
  simp only [sanctionsX, sanctionsY]
  rw [sanctionsState_symm]
  rfl

/-- Symmetry between `Papers.arxiv_2207_07855.sanctionsY` and
`Papers.arxiv_2207_07855.sanctionsX` under swapping `(α, x₀, x₁)` and `(β, y₀, y₁)`. -/
theorem sanctionsY_symm (α β x₀ x₁ y₀ y₁ : ℝ) (n : ℕ) :
    sanctionsY α β x₀ x₁ y₀ y₁ n = sanctionsX β α y₀ y₁ x₀ x₁ n :=
  (sanctionsX_symm β α y₀ y₁ x₀ x₁ n).symm

/-- Initial value of `Papers.arxiv_2207_07855.sanctionsX` at time `0`. -/
@[simp, grind =]
theorem sanctionsX_zero (α β x₀ x₁ y₀ y₁ : ℝ) : sanctionsX α β x₀ x₁ y₀ y₁ 0 = x₀ := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.sanctionsX` at time `1`. -/
@[simp, grind =]
theorem sanctionsX_one (α β x₀ x₁ y₀ y₁ : ℝ) : sanctionsX α β x₀ x₁ y₀ y₁ 1 = x₁ := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.sanctionsY` at time `0`. -/
@[simp, grind =]
theorem sanctionsY_zero (α β x₀ x₁ y₀ y₁ : ℝ) : sanctionsY α β x₀ x₁ y₀ y₁ 0 = y₀ := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.sanctionsY` at time `1`. -/
@[simp, grind =]
theorem sanctionsY_one (α β x₀ x₁ y₀ y₁ : ℝ) : sanctionsY α β x₀ x₁ y₀ y₁ 1 = y₁ := by rfl

/-- Two-step recurrence equation for `Papers.arxiv_2207_07855.sanctionsX` at `n + 2`. -/
theorem sanctionsX_add_two (α β x₀ x₁ y₀ y₁ : ℝ) (n : ℕ) :
    sanctionsX α β x₀ x₁ y₀ y₁ (n + 2) =
      sanctionsX α β x₀ x₁ y₀ y₁ (n + 1) +
        α * (sanctionsY α β x₀ x₁ y₀ y₁ (n + 1) - sanctionsY α β x₀ x₁ y₀ y₁ n) := by
  rfl

/-- Two-step recurrence equation for `Papers.arxiv_2207_07855.sanctionsY` at `n + 2`. -/
theorem sanctionsY_add_two (α β x₀ x₁ y₀ y₁ : ℝ) (n : ℕ) :
    sanctionsY α β x₀ x₁ y₀ y₁ (n + 2) =
      sanctionsY α β x₀ x₁ y₀ y₁ (n + 1) +
        β * (sanctionsX α β x₀ x₁ y₀ y₁ (n + 1) - sanctionsX α β x₀ x₁ y₀ y₁ n) := by
  rfl

/-- Full piecewise characterization of `Papers.arxiv_2207_07855.sanctionsX`. -/
theorem sanctionsX_def (α β x₀ x₁ y₀ y₁ : ℝ) (n : ℕ) :
    sanctionsX α β x₀ x₁ y₀ y₁ n =
      match n with
      | 0 => x₀
      | 1 => x₁
      | k + 2 =>
        sanctionsX α β x₀ x₁ y₀ y₁ (k + 1) +
          α * (sanctionsY α β x₀ x₁ y₀ y₁ (k + 1) - sanctionsY α β x₀ x₁ y₀ y₁ k) := by
  cases n with
  | zero => exact sanctionsX_zero α β x₀ x₁ y₀ y₁
  | succ k =>
    cases k with
    | zero => exact sanctionsX_one α β x₀ x₁ y₀ y₁
    | succ m => exact sanctionsX_add_two α β x₀ x₁ y₀ y₁ m

/-- Full piecewise characterization of `Papers.arxiv_2207_07855.sanctionsY`. -/
theorem sanctionsY_def (α β x₀ x₁ y₀ y₁ : ℝ) (n : ℕ) :
    sanctionsY α β x₀ x₁ y₀ y₁ n =
      match n with
      | 0 => y₀
      | 1 => y₁
      | k + 2 =>
        sanctionsY α β x₀ x₁ y₀ y₁ (k + 1) +
          β * (sanctionsX α β x₀ x₁ y₀ y₁ (k + 1) - sanctionsX α β x₀ x₁ y₀ y₁ k) := by
  cases n with
  | zero => exact sanctionsY_zero α β x₀ x₁ y₀ y₁
  | succ k =>
    cases k with
    | zero => exact sanctionsY_one α β x₀ x₁ y₀ y₁
    | succ m => exact sanctionsY_add_two α β x₀ x₁ y₀ y₁ m

/-- The constructive pair `(sanctionsX, sanctionsY)` satisfies
`Papers.arxiv_2207_07855.IsSanctionsSystem`. -/
theorem isSanctionsSystem_sanctions (α β x₀ x₁ y₀ y₁ : ℝ) :
    IsSanctionsSystem α β (sanctionsX α β x₀ x₁ y₀ y₁) (sanctionsY α β x₀ x₁ y₀ y₁) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨sanctionsX_add_two α β x₀ x₁ y₀ y₁ k, sanctionsY_add_two α β x₀ x₁ y₀ y₁ k⟩

/-- Step formula for `Papers.arxiv_2207_07855.sanctionsX` at `n + 1` when `1 ≤ n`. -/
theorem sanctionsX_step (α β x₀ x₁ y₀ y₁ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sanctionsX α β x₀ x₁ y₀ y₁ (n + 1) =
      sanctionsX α β x₀ x₁ y₀ y₁ n +
        α * (sanctionsY α β x₀ x₁ y₀ y₁ n - sanctionsY α β x₀ x₁ y₀ y₁ (n - 1)) :=
  (isSanctionsSystem_sanctions α β x₀ x₁ y₀ y₁).x_step hn

/-- Step formula for `Papers.arxiv_2207_07855.sanctionsY` at `n + 1` when `1 ≤ n`. -/
theorem sanctionsY_step (α β x₀ x₁ y₀ y₁ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sanctionsY α β x₀ x₁ y₀ y₁ (n + 1) =
      sanctionsY α β x₀ x₁ y₀ y₁ n +
        β * (sanctionsX α β x₀ x₁ y₀ y₁ n - sanctionsX α β x₀ x₁ y₀ y₁ (n - 1)) :=
  (isSanctionsSystem_sanctions α β x₀ x₁ y₀ y₁).y_step hn

/-- Uniqueness of trajectories satisfying `Papers.arxiv_2207_07855.IsSanctionsSystem`: any
solution `(x, y)` coincides everywhere with `(sanctionsX, sanctionsY)` determined by `x 0, x 1, y
0, y 1`. -/
theorem eq_sanctions_of_isSanctionsSystem {α β : ℝ} {x y : ℕ → ℝ}
    (h : IsSanctionsSystem α β x y) :
    x = sanctionsX α β (x 0) (x 1) (y 0) (y 1) ∧
    y = sanctionsY α β (x 0) (x 1) (y 0) (y 1) := by
  have hpt : ∀ n : ℕ,
      x n = sanctionsX α β (x 0) (x 1) (y 0) (y 1) n ∧
      y n = sanctionsY α β (x 0) (x 1) (y 0) (y 1) n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => exact ⟨by rw [sanctionsX_zero], by rw [sanctionsY_zero]⟩
      | 1 => exact ⟨by rw [sanctionsX_one], by rw [sanctionsY_one]⟩
      | k + 2 =>
        have hk1 := ih (k + 1) (by omega)
        have hk0 := ih k (by omega)
        have hstep := h (k + 1) (by omega)
        rw [sanctionsX_add_two, sanctionsY_add_two, ← hk1.1, ← hk1.2, ← hk0.1, ← hk0.2]
        simpa only [Nat.add_sub_cancel] using hstep
  exact ⟨funext fun n ↦ (hpt n).1, funext fun n ↦ (hpt n).2⟩

end SanctionsSystem

section SanctionsIncrement

/-- First backward difference `x n - x (n - 1)` of a sequence `x : ℕ → ℝ`. -/
noncomputable def sanctionsIncrement (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  x n - x (n - 1)

/-- Definitional unfolding of `Papers.arxiv_2207_07855.sanctionsIncrement`. -/
theorem sanctionsIncrement_def (x : ℕ → ℝ) (n : ℕ) :
    sanctionsIncrement x n = x n - x (n - 1) := by rfl

/-- At `n = 0`, `Papers.arxiv_2207_07855.sanctionsIncrement` vanishes due to truncated natural
subtraction. -/
@[simp, grind =]
theorem sanctionsIncrement_zero (x : ℕ → ℝ) : sanctionsIncrement x 0 = 0 := by
  simp only [sanctionsIncrement_def, Nat.zero_sub, sub_self]

/-- At `n + 1`, `Papers.arxiv_2207_07855.sanctionsIncrement` equals `x (n + 1) - x n`. -/
@[simp, grind =]
theorem sanctionsIncrement_succ (x : ℕ → ℝ) (n : ℕ) :
    sanctionsIncrement x (n + 1) = x (n + 1) - x n := by
  simp only [sanctionsIncrement_def, Nat.add_sub_cancel]

/-- Telescoping sum of `Papers.arxiv_2207_07855.sanctionsIncrement` from `1` to `n`. -/
theorem sum_Icc_one_sanctionsIncrement (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, sanctionsIncrement x k = x n - x 0 := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty, sub_self]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, sanctionsIncrement_succ]
    ring

/-- Reconstruction of `x n` from `x 0` and the increments `sanctionsIncrement x k` for
`1 ≤ k ≤ n`. -/
theorem eq_add_sum_Icc_sanctionsIncrement (x : ℕ → ℝ) (n : ℕ) :
    x n = x 0 + ∑ k ∈ Finset.Icc 1 n, sanctionsIncrement x k := by
  rw [sum_Icc_one_sanctionsIncrement]
  ring

/-- Increment-form deterministic sanctions system: for all `n ≥ 1`,
`v (n + 1) = α * w n` and `w (n + 1) = β * v n`. -/
def IsSanctionsIncrementSystem (α β : ℝ) (v w : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → v (n + 1) = α * w n ∧ w (n + 1) = β * v n

/-- Equational characterization of `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`. -/
@[simp, grind =]
theorem isSanctionsIncrementSystem_iff (α β : ℝ) (v w : ℕ → ℝ) :
    IsSanctionsIncrementSystem α β v w ↔
      ∀ n : ℕ, 1 ≤ n → v (n + 1) = α * w n ∧ w (n + 1) = β * v n := by
  rfl

/-- Swapping `(α, v)` and `(β, w)` preserves
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`. -/
theorem IsSanctionsIncrementSystem.symm {α β : ℝ} {v w : ℕ → ℝ}
    (h : IsSanctionsIncrementSystem α β v w) :
    IsSanctionsIncrementSystem β α w v :=
  fun n hn ↦ ⟨(h n hn).2, (h n hn).1⟩

private noncomputable def sanctionsIncPair (α β v₁ w₁ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 => Nat.rec (v₁, w₁) (fun _ p ↦ (α * p.2, β * p.1)) n

private lemma sanctionsIncPair_symm (α β v₁ w₁ : ℝ) (n : ℕ) :
    sanctionsIncPair α β v₁ w₁ n = (sanctionsIncPair β α w₁ v₁ n).swap := by
  cases n with
  | zero => rfl
  | succ k =>
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [sanctionsIncPair] at ih ⊢
      rw [ih]
      rfl

/-- Constructive first increment sequence solving
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` from initial values `(v₁, w₁)` at `n = 1`
(and `0` at `n = 0`). -/
noncomputable def sanctionsIncV (α β v₁ w₁ : ℝ) (n : ℕ) : ℝ :=
  (sanctionsIncPair α β v₁ w₁ n).1

/-- Constructive second increment sequence solving
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` from initial values `(v₁, w₁)` at `n = 1`
(and `0` at `n = 0`). -/
noncomputable def sanctionsIncW (α β v₁ w₁ : ℝ) (n : ℕ) : ℝ :=
  (sanctionsIncPair α β v₁ w₁ n).2

/-- Symmetry between `Papers.arxiv_2207_07855.sanctionsIncV` and
`Papers.arxiv_2207_07855.sanctionsIncW`. -/
theorem sanctionsIncV_symm (α β v₁ w₁ : ℝ) (n : ℕ) :
    sanctionsIncV α β v₁ w₁ n = sanctionsIncW β α w₁ v₁ n := by
  simp only [sanctionsIncV, sanctionsIncW]
  rw [sanctionsIncPair_symm]
  rfl

/-- Symmetry between `Papers.arxiv_2207_07855.sanctionsIncW` and
`Papers.arxiv_2207_07855.sanctionsIncV`. -/
theorem sanctionsIncW_symm (α β v₁ w₁ : ℝ) (n : ℕ) :
    sanctionsIncW α β v₁ w₁ n = sanctionsIncV β α w₁ v₁ n :=
  (sanctionsIncV_symm β α w₁ v₁ n).symm

/-- Value of `Papers.arxiv_2207_07855.sanctionsIncV` at `0`. -/
@[simp, grind =]
theorem sanctionsIncV_zero (α β v₁ w₁ : ℝ) : sanctionsIncV α β v₁ w₁ 0 = 0 := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.sanctionsIncV` at `1`. -/
@[simp, grind =]
theorem sanctionsIncV_one (α β v₁ w₁ : ℝ) : sanctionsIncV α β v₁ w₁ 1 = v₁ := by rfl

/-- Value of `Papers.arxiv_2207_07855.sanctionsIncW` at `0`. -/
@[simp, grind =]
theorem sanctionsIncW_zero (α β v₁ w₁ : ℝ) : sanctionsIncW α β v₁ w₁ 0 = 0 := by rfl

/-- Initial value of `Papers.arxiv_2207_07855.sanctionsIncW` at `1`. -/
@[simp, grind =]
theorem sanctionsIncW_one (α β v₁ w₁ : ℝ) : sanctionsIncW α β v₁ w₁ 1 = w₁ := by rfl

/-- Step recurrence for `Papers.arxiv_2207_07855.sanctionsIncV` at `n + 2`. -/
theorem sanctionsIncV_add_two (α β v₁ w₁ : ℝ) (n : ℕ) :
    sanctionsIncV α β v₁ w₁ (n + 2) = α * sanctionsIncW α β v₁ w₁ (n + 1) := by
  rfl

/-- Step recurrence for `Papers.arxiv_2207_07855.sanctionsIncW` at `n + 2`. -/
theorem sanctionsIncW_add_two (α β v₁ w₁ : ℝ) (n : ℕ) :
    sanctionsIncW α β v₁ w₁ (n + 2) = β * sanctionsIncV α β v₁ w₁ (n + 1) := by
  rfl

/-- Full piecewise characterization of `Papers.arxiv_2207_07855.sanctionsIncV`. -/
theorem sanctionsIncV_def (α β v₁ w₁ : ℝ) (n : ℕ) :
    sanctionsIncV α β v₁ w₁ n =
      match n with
      | 0 => 0
      | 1 => v₁
      | k + 2 => α * sanctionsIncW α β v₁ w₁ (k + 1) := by
  cases n with
  | zero => exact sanctionsIncV_zero α β v₁ w₁
  | succ k =>
    cases k with
    | zero => exact sanctionsIncV_one α β v₁ w₁
    | succ m => exact sanctionsIncV_add_two α β v₁ w₁ m

/-- Full piecewise characterization of `Papers.arxiv_2207_07855.sanctionsIncW`. -/
theorem sanctionsIncW_def (α β v₁ w₁ : ℝ) (n : ℕ) :
    sanctionsIncW α β v₁ w₁ n =
      match n with
      | 0 => 0
      | 1 => w₁
      | k + 2 => β * sanctionsIncV α β v₁ w₁ (k + 1) := by
  cases n with
  | zero => exact sanctionsIncW_zero α β v₁ w₁
  | succ k =>
    cases k with
    | zero => exact sanctionsIncW_one α β v₁ w₁
    | succ m => exact sanctionsIncW_add_two α β v₁ w₁ m

/-- The constructive pair `(sanctionsIncV, sanctionsIncW)` satisfies
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`. -/
theorem isSanctionsIncrementSystem_sanctionsInc (α β v₁ w₁ : ℝ) :
    IsSanctionsIncrementSystem α β (sanctionsIncV α β v₁ w₁) (sanctionsIncW α β v₁ w₁) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨sanctionsIncV_add_two α β v₁ w₁ k, sanctionsIncW_add_two α β v₁ w₁ k⟩

/-- Uniqueness for `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` on indices `1 ≤ n`. -/
theorem eq_sanctionsInc_of_isSanctionsIncrementSystem {α β : ℝ} {v w : ℕ → ℝ}
    (h : IsSanctionsIncrementSystem α β v w) {n : ℕ} (hn : 1 ≤ n) :
    v n = sanctionsIncV α β (v 1) (w 1) n ∧
    w n = sanctionsIncW α β (v 1) (w 1) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact ⟨by rw [sanctionsIncV_one], by rw [sanctionsIncW_one]⟩
  | succ k ih =>
    have hstep := h (k + 1) (by omega)
    rw [sanctionsIncV_add_two, sanctionsIncW_add_two, ← ih.1, ← ih.2]
    exact hstep

/-- Passing to increments `sanctionsIncrement x` and `sanctionsIncrement y` transforms a
solution of `Papers.arxiv_2207_07855.IsSanctionsSystem` into a solution of
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`. -/
theorem isSanctionsIncrementSystem_of_isSanctionsSystem {α β : ℝ} {x y : ℕ → ℝ}
    (h : IsSanctionsSystem α β x y) :
    IsSanctionsIncrementSystem α β (sanctionsIncrement x) (sanctionsIncrement y) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hstep := h (k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hstep
  simp only [sanctionsIncrement_succ]
  constructor <;> linarith [hstep.1, hstep.2]

/-- A pair `(x, y)` satisfies `Papers.arxiv_2207_07855.IsSanctionsSystem` if and only if its
increments `(sanctionsIncrement x, sanctionsIncrement y)` satisfy
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`. -/
theorem isSanctionsSystem_iff_isSanctionsIncrementSystem (α β : ℝ) (x y : ℕ → ℝ) :
    IsSanctionsSystem α β x y ↔
      IsSanctionsIncrementSystem α β (sanctionsIncrement x) (sanctionsIncrement y) := by
  refine ⟨isSanctionsIncrementSystem_of_isSanctionsSystem, fun h n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hstep := h (k + 1) (by omega)
  simp only [sanctionsIncrement_succ] at hstep
  simp only [Nat.add_sub_cancel]
  constructor <;> linarith [hstep.1, hstep.2]

/-- Evaluating `Papers.arxiv_2207_07855.sanctionsIncrement` on a prefix-sum sequence `x₀ + ∑ k ∈
Icc 1 n, v k` recovers `v n` for every `n ≥ 1`. -/
theorem sanctionsIncrement_add_sum_Icc {v : ℕ → ℝ} (x₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sanctionsIncrement (fun m ↦ x₀ + ∑ k ∈ Finset.Icc 1 m, v k) n = v n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sanctionsIncrement_succ, Finset.sum_Icc_succ_top (Nat.succ_pos k)]
  ring

/-- Reconstructing `x n = x₀ + ∑ k ∈ Icc 1 n, v k` and `y n = y₀ + ∑ k ∈ Icc 1 n, w k` from any
solution `(v, w)` of `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` yields a solution of
`Papers.arxiv_2207_07855.IsSanctionsSystem`. -/
theorem isSanctionsSystem_of_isSanctionsIncrementSystem {α β : ℝ} {v w : ℕ → ℝ}
    (h : IsSanctionsIncrementSystem α β v w) (x₀ y₀ : ℝ) :
    IsSanctionsSystem α β
      (fun n ↦ x₀ + ∑ k ∈ Finset.Icc 1 n, v k)
      (fun n ↦ y₀ + ∑ k ∈ Finset.Icc 1 n, w k) := by
  rw [isSanctionsSystem_iff_isSanctionsIncrementSystem]
  intro n hn
  rw [sanctionsIncrement_add_sum_Icc x₀ (by omega), sanctionsIncrement_add_sum_Icc y₀ hn,
    sanctionsIncrement_add_sum_Icc y₀ (by omega), sanctionsIncrement_add_sum_Icc x₀ hn]
  exact h n hn

/-- Any solution `(x, y)` of `Papers.arxiv_2207_07855.IsSanctionsSystem` is reconstructed from
any solution `(v, w)` of `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` matching `v 1 = x
1 - x 0` and `w 1 = y 1 - y 0`. -/
theorem eq_add_sum_Icc_of_isSanctionsIncrementSystem {α β : ℝ} {x y v w : ℕ → ℝ}
    (hxy : IsSanctionsSystem α β x y) (hvw : IsSanctionsIncrementSystem α β v w)
    (hv₁ : v 1 = x 1 - x 0) (hw₁ : w 1 = y 1 - y 0) (n : ℕ) :
    x n = x 0 + ∑ k ∈ Finset.Icc 1 n, v k ∧
    y n = y 0 + ∑ k ∈ Finset.Icc 1 n, w k := by
  have hinc := isSanctionsIncrementSystem_of_isSanctionsSystem hxy
  have hsum_eq : ∀ (f g : ℕ → ℝ), (∀ k, 1 ≤ k → f k = g k) →
      ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.Icc 1 n, g k := by
    intro f g hfg
    exact Finset.sum_congr rfl fun k hk ↦ hfg k (Finset.mem_Icc.mp hk).1
  have hmatch : ∀ k, 1 ≤ k →
      sanctionsIncrement x k = v k ∧ sanctionsIncrement y k = w k := by
    intro k hk
    have h1 := eq_sanctionsInc_of_isSanctionsIncrementSystem hinc hk
    have h2 := eq_sanctionsInc_of_isSanctionsIncrementSystem hvw hk
    have hix : sanctionsIncrement x 1 = v 1 := by
      simp only [sanctionsIncrement_def, Nat.sub_self, hv₁]
    have hiy : sanctionsIncrement y 1 = w 1 := by
      simp only [sanctionsIncrement_def, Nat.sub_self, hw₁]
    rw [hix, hiy] at h1
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  refine ⟨?_, ?_⟩
  · rw [eq_add_sum_Icc_sanctionsIncrement x n]
    congr 1
    exact hsum_eq _ _ fun k hk ↦ (hmatch k hk).1
  · rw [eq_add_sum_Icc_sanctionsIncrement y n]
    congr 1
    exact hsum_eq _ _ fun k hk ↦ (hmatch k hk).2

end SanctionsIncrement

section DecoupledSystem

/-- Decoupled two-step geometric recurrence with total gain `q`: for all `n ≥ 2`,
`v (n + 1) = q * v (n - 1)` and `w (n + 1) = q * w (n - 1)`. -/
def IsDecoupledSanctionsSystem (q : ℝ) (v w : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → v (n + 1) = q * v (n - 1) ∧ w (n + 1) = q * w (n - 1)

/-- Equational characterization of `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem`. -/
@[simp, grind =]
theorem isDecoupledSanctionsSystem_iff (q : ℝ) (v w : ℕ → ℝ) :
    IsDecoupledSanctionsSystem q v w ↔
      ∀ n : ℕ, 2 ≤ n → v (n + 1) = q * v (n - 1) ∧ w (n + 1) = q * w (n - 1) := by
  rfl

/-- Swapping `v` and `w` preserves `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem`. -/
theorem IsDecoupledSanctionsSystem.symm {q : ℝ} {v w : ℕ → ℝ}
    (h : IsDecoupledSanctionsSystem q v w) :
    IsDecoupledSanctionsSystem q w v :=
  fun n hn ↦ ⟨(h n hn).2, (h n hn).1⟩

/-- Every solution `(v, w)` of `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` solves the
decoupled two-step system `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem` with parameter
`totalGain α β`. -/
theorem isDecoupledSanctionsSystem_of_isSanctionsIncrementSystem {α β : ℝ} {v w : ℕ → ℝ}
    (h : IsSanctionsIncrementSystem α β v w) :
    IsDecoupledSanctionsSystem (totalGain α β) v w := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 := h (k + 1) (by omega)
  have h2 := h (k + 2) (by omega)
  have hsub : k + 2 - 1 = k + 1 := by omega
  simp only [totalGain_def]
  rw [hsub, h2.1, h2.2, h1.1, h1.2]
  exact ⟨by ring, by ring⟩

/-- Explicit odd-index power formula for `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem`. -/
theorem isDecoupledSanctionsSystem_two_mul_add_one {q : ℝ} {v w : ℕ → ℝ}
    (h : IsDecoupledSanctionsSystem q v w) (k : ℕ) :
    v (2 * k + 1) = q ^ k * v 1 ∧ w (2 * k + 1) = q ^ k * w 1 := by
  induction k with
  | zero => simp only [mul_zero, zero_add, pow_zero, one_mul, and_self]
  | succ k ih =>
    have hstep := h (2 * k + 2) (by omega)
    have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    have hadd : 2 * (k + 1) + 1 = 2 * k + 2 + 1 := by omega
    rw [hadd, hstep.1, hstep.2, hsub, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

/-- Explicit even-index power formula for `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem`. -/
theorem isDecoupledSanctionsSystem_two_mul_add_two {q : ℝ} {v w : ℕ → ℝ}
    (h : IsDecoupledSanctionsSystem q v w) (k : ℕ) :
    v (2 * k + 2) = q ^ k * v 2 ∧ w (2 * k + 2) = q ^ k * w 2 := by
  induction k with
  | zero => simp only [mul_zero, zero_add, pow_zero, one_mul, and_self]
  | succ k ih =>
    have hstep := h (2 * k + 3) (by omega)
    have hsub : 2 * k + 3 - 1 = 2 * k + 2 := by omega
    have hadd : 2 * (k + 1) + 2 = 2 * k + 3 + 1 := by omega
    rw [hadd, hstep.1, hstep.2, hsub, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

/-- Explicit odd-index power formula for `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`. -/
theorem isSanctionsIncrementSystem_two_mul_add_one {α β : ℝ} {v w : ℕ → ℝ}
    (h : IsSanctionsIncrementSystem α β v w) (k : ℕ) :
    v (2 * k + 1) = totalGain α β ^ k * v 1 ∧ w (2 * k + 1) = totalGain α β ^ k * w 1 :=
  isDecoupledSanctionsSystem_two_mul_add_one
    (isDecoupledSanctionsSystem_of_isSanctionsIncrementSystem h) k

/-- Explicit even-index power formula for `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem`. -/
theorem isSanctionsIncrementSystem_two_mul_add_two {α β : ℝ} {v w : ℕ → ℝ}
    (h : IsSanctionsIncrementSystem α β v w) (k : ℕ) :
    v (2 * k + 2) = α * totalGain α β ^ k * w 1 ∧
    w (2 * k + 2) = β * totalGain α β ^ k * v 1 := by
  have hdec := isDecoupledSanctionsSystem_two_mul_add_two
    (isDecoupledSanctionsSystem_of_isSanctionsIncrementSystem h) k
  have h1 := h 1 le_rfl
  rw [hdec.1, hdec.2, h1.1, h1.2]
  exact ⟨by ring, by ring⟩

end DecoupledSystem

section StabilityAndBoundary

private lemma tendsto_atTop_of_even_odd {α : Type*} {f : ℕ → α} {l : Filter α}
    (heven : Tendsto (fun k ↦ f (2 * k)) atTop l)
    (hodd : Tendsto (fun k ↦ f (2 * k + 1)) atTop l) :
    Tendsto f atTop l := by
  rw [Filter.tendsto_def] at heven hodd ⊢
  intro s hs
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (heven s hs)
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hodd s hs)
  refine Filter.eventually_atTop.mpr ⟨2 * max K₁ K₂, fun n hn ↦ ?_⟩
  have hdiv : max K₁ K₂ ≤ n / 2 := by omega
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · have hk1 : K₁ ≤ k := by omega
    simpa only [← hk] using hK₁ k hk1
  · have hk2 : K₂ ≤ k := by omega
    simpa only [← hk] using hK₂ k hk2

private lemma tendsto_atTop_of_odd_even_succ {α : Type*} {f : ℕ → α} {l : Filter α}
    (hodd : Tendsto (fun k ↦ f (2 * k + 1)) atTop l)
    (heven : Tendsto (fun k ↦ f (2 * k + 2)) atTop l) :
    Tendsto f atTop l := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_atTop_of_even_odd ?_ ?_
  · simpa only [Nat.add_comm] using hodd
  · simpa only [Nat.add_assoc] using heven

/-- When `0 ≤ q < 1`, every solution of `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem`
converges to `(0, 0)`. -/
theorem tendsto_zero_of_lt_one_decoupled {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {v w : ℕ → ℝ}
    (h : IsDecoupledSanctionsSystem q v w) :
    Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim : ∀ (f : ℕ → ℝ),
      (∀ k, f (2 * k + 1) = q ^ k * f 1) → (∀ k, f (2 * k + 2) = q ^ k * f 2) →
      Tendsto f atTop (𝓝 0) := by
    intro f h1 h2
    refine tendsto_atTop_of_odd_even_succ ?_ ?_
    · simpa only [h1, zero_mul] using hpow.mul_const (f 1)
    · simpa only [h2, zero_mul] using hpow.mul_const (f 2)
  exact ⟨
    hlim v (fun k ↦ (isDecoupledSanctionsSystem_two_mul_add_one h k).1)
      (fun k ↦ (isDecoupledSanctionsSystem_two_mul_add_two h k).1),
    hlim w (fun k ↦ (isDecoupledSanctionsSystem_two_mul_add_one h k).2)
      (fun k ↦ (isDecoupledSanctionsSystem_two_mul_add_two h k).2)⟩

/-- When `0 < α`, `0 < β`, and `totalGain α β < 1`, every solution of
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` converges to `(0, 0)`. -/
theorem tendsto_zero_of_totalGain_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq : totalGain α β < 1) {v w : ℕ → ℝ} (h : IsSanctionsIncrementSystem α β v w) :
    Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0) :=
  tendsto_zero_of_lt_one_decoupled (totalGain_nonneg hα.le hβ.le) hq
    (isDecoupledSanctionsSystem_of_isSanctionsIncrementSystem h)

/-- When `0 < α`, `0 < β`, and `totalGain α β < 1`, the increments of every solution of
`Papers.arxiv_2207_07855.IsSanctionsSystem` converge to `(0, 0)`. -/
theorem tendsto_zero_sanctionsIncrement_of_totalGain_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq : totalGain α β < 1) {x y : ℕ → ℝ} (h : IsSanctionsSystem α β x y) :
    Tendsto (sanctionsIncrement x) atTop (𝓝 0) ∧ Tendsto (sanctionsIncrement y) atTop (𝓝 0) :=
  tendsto_zero_of_totalGain_lt_one hα hβ hq (isSanctionsIncrementSystem_of_isSanctionsSystem h)

private lemma lt_one_of_pow_tendsto_zero {q : ℝ}
    (hlim : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0)) : q < 1 := by
  by_contra hge
  push Not at hge
  have h1 : ∀ᶠ k : ℕ in atTop, q ^ k < (1 / 2 : ℝ) :=
    hlim.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp h1
  have hle : (1 : ℝ) ≤ q ^ K := one_le_pow₀ hge
  linarith [hK K le_rfl]

private lemma oddPow_isDecoupledSanctionsSystem (q : ℝ) :
    IsDecoupledSanctionsSystem q (fun n ↦ if n % 2 = 1 then q ^ ((n - 1) / 2) else 0)
      (fun _ ↦ 0) := by
  intro n hn
  refine ⟨?_, by simp only [mul_zero]⟩
  have hm : (n + 1) % 2 = (n - 1) % 2 := by omega
  by_cases hmod : (n - 1) % 2 = 1
  · have hmod1 : (n + 1) % 2 = 1 := by omega
    have hdiv : (n + 1 - 1) / 2 = (n - 1 - 1) / 2 + 1 := by omega
    simp only [hmod1, hmod, hdiv, pow_succ', ↓reduceIte]
  · have hmod1 : (n + 1) % 2 ≠ 1 := by omega
    simp only [hmod1, hmod, ↓reduceIte, mul_zero]

/-- Stability criterion for `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem` with `0 ≤ q`:
every solution converges to `(0, 0)` if and only if `q < 1`. -/
theorem deterministic_asymptotic_stability_decoupled_iff {q : ℝ} (hq0 : 0 ≤ q) :
    (∀ v w : ℕ → ℝ, IsDecoupledSanctionsSystem q v w →
      Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0)) ↔ q < 1 := by
  refine ⟨fun h ↦ lt_one_of_pow_tendsto_zero ?_, fun hq1 _ _ h ↦
    tendsto_zero_of_lt_one_decoupled hq0 hq1 h⟩
  have hv_lim := (h _ _ (oddPow_isDecoupledSanctionsSystem q)).1
  have hcomp : Tendsto (fun k : ℕ ↦ (fun n ↦ if n % 2 = 1 then q ^ ((n - 1) / 2) else 0)
      (2 * k + 1)) atTop (𝓝 0) :=
    hv_lim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  simpa only [Nat.mul_add_mod, Nat.add_sub_cancel, Nat.mul_div_right _ (by decide : 0 < 2),
    ↓reduceIte] using hcomp

/-- Stability criterion for `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` with `0 < α`
and `0 < β`: every solution converges to `(0, 0)` if and only if `totalGain α β < 1`. -/
theorem deterministic_asymptotic_stability_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ v w : ℕ → ℝ, IsSanctionsIncrementSystem α β v w →
      Tendsto v atTop (𝓝 0) ∧ Tendsto w atTop (𝓝 0)) ↔ totalGain α β < 1 := by
  refine ⟨fun h ↦ lt_one_of_pow_tendsto_zero ?_, fun hq _ _ h ↦
    tendsto_zero_of_totalGain_lt_one hα hβ hq h⟩
  have hv_lim := (h (sanctionsIncV α β 1 0) (sanctionsIncW α β 1 0)
    (isSanctionsIncrementSystem_sanctionsInc α β 1 0)).1
  have hcomp : Tendsto (fun k : ℕ ↦ sanctionsIncV α β 1 0 (2 * k + 1)) atTop (𝓝 0) :=
    hv_lim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hpow : (fun k : ℕ ↦ totalGain α β ^ k) = fun k ↦ sanctionsIncV α β 1 0 (2 * k + 1) := by
    ext k
    rw [(isSanctionsIncrementSystem_two_mul_add_one
      (isSanctionsIncrementSystem_sanctionsInc α β 1 0) k).1, sanctionsIncV_one, mul_one]
  rwa [hpow]

/-- Stability criterion for `Papers.arxiv_2207_07855.IsSanctionsSystem` with `0 < α` and `0 <
β`: the increments of every solution converge to `(0, 0)` if and only if `totalGain α β < 1`. -/
theorem deterministic_asymptotic_stability_sanctionsSystem_iff {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    (∀ x y : ℕ → ℝ, IsSanctionsSystem α β x y →
      Tendsto (sanctionsIncrement x) atTop (𝓝 0) ∧
      Tendsto (sanctionsIncrement y) atTop (𝓝 0)) ↔ totalGain α β < 1 := by
  refine ⟨fun h ↦ (deterministic_asymptotic_stability_iff hα hβ).mp fun v w hvw ↦ ?_,
    fun hq _ _ h ↦ tendsto_zero_sanctionsIncrement_of_totalGain_lt_one hα hβ hq h⟩
  have hxy := h _ _ (isSanctionsSystem_of_isSanctionsIncrementSystem hvw 0 0)
  have hvx : ∀ᶠ n in atTop, sanctionsIncrement (fun m ↦ 0 + ∑ k ∈ Finset.Icc 1 m, v k) n = v n :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ sanctionsIncrement_add_sum_Icc 0 hn⟩
  have hwy : ∀ᶠ n in atTop, sanctionsIncrement (fun m ↦ 0 + ∑ k ∈ Finset.Icc 1 m, w k) n = w n :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ sanctionsIncrement_add_sum_Icc 0 hn⟩
  exact ⟨hxy.1.congr' hvx, hxy.2.congr' hwy⟩

private lemma tendsto_abs_pow_mul_atTop {q c : ℝ} (hq : 1 < q) (hc : c ≠ 0) :
    Tendsto (fun k : ℕ ↦ |q ^ k * c|) atTop atTop := by
  have hq0 : 0 ≤ q := by linarith
  have hqpow : Tendsto (fun k : ℕ ↦ q ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have heq : (fun k : ℕ ↦ |q ^ k * c|) = fun k : ℕ ↦ q ^ k * |c| := by
    ext k
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 k)]
  rw [heq]
  exact hqpow.atTop_mul_const hcpos

/-- In `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem` with `1 < q`, if both odd and even
initial pairs `(v 1, w 1)` and `(v 2, w 2)` are nonzero, then `max |v n| |w n| → ∞`. -/
theorem tendsto_max_abs_atTop_of_one_lt_decoupled {q : ℝ} (hq : 1 < q) {v w : ℕ → ℝ}
    (h : IsDecoupledSanctionsSystem q v w)
    (hodd : v 1 ≠ 0 ∨ w 1 ≠ 0) (heven : v 2 ≠ 0 ∨ w 2 ≠ 0) :
    Tendsto (fun n ↦ max |v n| |w n|) atTop atTop := by
  refine tendsto_atTop_of_odd_even_succ ?_ ?_
  · rcases hodd with hv1 | hw1
    · refine tendsto_atTop_mono (fun k ↦ le_max_left _ _) ?_
      simpa only [(isDecoupledSanctionsSystem_two_mul_add_one h _).1] using
        tendsto_abs_pow_mul_atTop hq hv1
    · refine tendsto_atTop_mono (fun k ↦ le_max_right _ _) ?_
      simpa only [(isDecoupledSanctionsSystem_two_mul_add_one h _).2] using
        tendsto_abs_pow_mul_atTop hq hw1
  · rcases heven with hv2 | hw2
    · refine tendsto_atTop_mono (fun k ↦ le_max_left _ _) ?_
      simpa only [(isDecoupledSanctionsSystem_two_mul_add_two h _).1] using
        tendsto_abs_pow_mul_atTop hq hv2
    · refine tendsto_atTop_mono (fun k ↦ le_max_right _ _) ?_
      simpa only [(isDecoupledSanctionsSystem_two_mul_add_two h _).2] using
        tendsto_abs_pow_mul_atTop hq hw2

private lemma frequently_lt_max_abs_of_subseq {v w : ℕ → ℝ} {g : ℕ → ℕ → ℕ} {f : ℕ → ℝ}
    (hg : ∀ N k, N ≤ g N k) (hf : ∀ N, Tendsto (fun k ↦ |f (g N k)|) atTop atTop)
    (hle : ∀ N k, |f (g N k)| ≤ max |v (g N k)| |w (g N k)|) (C : ℝ) :
    ∃ᶠ n in atTop, C < max |v n| |w n| := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((hf N).eventually_gt_atTop C)
  exact ⟨g N K, hg N K, (hK K le_rfl).trans_le (hle N K)⟩

private lemma frequently_lt_max_of_odd {q : ℝ} (hq : 1 < q) {v w : ℕ → ℝ}
    (h : IsDecoupledSanctionsSystem q v w) (hv1 : v 1 ≠ 0) (C : ℝ) :
    ∃ᶠ n in atTop, C < max |v n| |w n| :=
  frequently_lt_max_abs_of_subseq (g := fun N k ↦ 2 * (k + N) + 1) (f := v)
    (fun _ _ ↦ by omega)
    (fun N ↦ by
      have hodd : Tendsto (fun k : ℕ ↦ |v (2 * k + 1)|) atTop atTop := by
        simpa only [(isDecoupledSanctionsSystem_two_mul_add_one h _).1] using
          tendsto_abs_pow_mul_atTop hq hv1
      exact hodd.comp (tendsto_add_atTop_nat N))
    (fun _ _ ↦ le_max_left _ _) C

private lemma frequently_lt_max_of_even {q : ℝ} (hq : 1 < q) {v w : ℕ → ℝ}
    (h : IsDecoupledSanctionsSystem q v w) (hv2 : v 2 ≠ 0) (C : ℝ) :
    ∃ᶠ n in atTop, C < max |v n| |w n| :=
  frequently_lt_max_abs_of_subseq (g := fun N k ↦ 2 * (k + N) + 2) (f := v)
    (fun _ _ ↦ by omega)
    (fun N ↦ by
      have heven : Tendsto (fun k : ℕ ↦ |v (2 * k + 2)|) atTop atTop := by
        simpa only [(isDecoupledSanctionsSystem_two_mul_add_two h _).1] using
          tendsto_abs_pow_mul_atTop hq hv2
      exact heven.comp (tendsto_add_atTop_nat N))
    (fun _ _ ↦ le_max_left _ _) C

/-- In `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem` with `1 < q`, any nonzero initial
quadruple `(v 1, v 2, w 1, w 2)` makes `max |v n| |w n|` arbitrarily large infinitely often. -/
theorem frequently_lt_max_abs_of_one_lt_decoupled {q : ℝ} (hq : 1 < q) {v w : ℕ → ℝ}
    (h : IsDecoupledSanctionsSystem q v w)
    (hne : v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0) (C : ℝ) :
    ∃ᶠ n in atTop, C < max |v n| |w n| := by
  rcases hne with hv1 | hv2 | hw1 | hw2
  · exact frequently_lt_max_of_odd hq h hv1 C
  · exact frequently_lt_max_of_even hq h hv2 C
  · exact (frequently_lt_max_of_odd hq h.symm hw1 C).mono fun _ hn ↦
      by simpa only [max_comm] using hn
  · exact (frequently_lt_max_of_even hq h.symm hw2 C).mono fun _ hn ↦
      by simpa only [max_comm] using hn

/-- In `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem` with `1 < q`, if both `v 1 ≠ 0` and
`v 2 ≠ 0`, then `|v n| → ∞`. -/
theorem tendsto_abs_atTop_of_one_lt_decoupled {q : ℝ} (hq : 1 < q) {v w : ℕ → ℝ}
    (h : IsDecoupledSanctionsSystem q v w) (hv1 : v 1 ≠ 0) (hv2 : v 2 ≠ 0) :
    Tendsto (fun n ↦ |v n|) atTop atTop := by
  refine tendsto_atTop_of_odd_even_succ ?_ ?_
  · simpa only [(isDecoupledSanctionsSystem_two_mul_add_one h _).1] using
      tendsto_abs_pow_mul_atTop hq hv1
  · simpa only [(isDecoupledSanctionsSystem_two_mul_add_two h _).1] using
      tendsto_abs_pow_mul_atTop hq hv2

/-- Sharpness witness for `Papers.arxiv_2207_07855.IsDecoupledSanctionsSystem`: having only one
nonzero initial coordinate among `(v 1, v 2, w 1, w 2)` does not force the full sequence `max |v
n| |w n|` to diverge to `∞`. -/
theorem exists_isDecoupledSanctionsSystem_not_tendsto_max_abs (q : ℝ) :
    ∃ v w : ℕ → ℝ, IsDecoupledSanctionsSystem q v w ∧
      (v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0) ∧
      ¬ Tendsto (fun n ↦ max |v n| |w n|) atTop atTop := by
  refine ⟨fun n ↦ if n % 2 = 1 then q ^ ((n - 1) / 2) else 0, fun _ ↦ 0,
    oddPow_isDecoupledSanctionsSystem q, Or.inl (by simp), fun ht ↦ ?_⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop 1)
  have hev :
      max |(if (2 * K + 2) % 2 = 1 then q ^ ((2 * K + 2 - 1) / 2) else 0)| |(0 : ℝ)| = 0 := by
    have hmod : (2 * K + 2) % 2 ≠ 1 := by omega
    simp only [hmod, ↓reduceIte, abs_zero, max_self]
  linarith [hK (2 * K + 2) (by omega)]

/-- In `Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` with `0 < α`, `0 < β`, and `1 <
totalGain α β`, any nonzero initial increment `(v 1, w 1)` forces `max |v n| |w n| → ∞`. -/
theorem tendsto_atTop_of_one_lt_totalGain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq : 1 < totalGain α β) {v w : ℕ → ℝ} (h : IsSanctionsIncrementSystem α β v w)
    (hne : v 1 ≠ 0 ∨ w 1 ≠ 0) :
    Tendsto (fun n ↦ max |v n| |w n|) atTop atTop := by
  have heven : v 2 ≠ 0 ∨ w 2 ≠ 0 := by
    have h1 := h 1 le_rfl
    rcases hne with hv1 | hw1
    · exact Or.inr (by rw [h1.2]; exact mul_ne_zero hβ.ne' hv1)
    · exact Or.inl (by rw [h1.1]; exact mul_ne_zero hα.ne' hw1)
  exact tendsto_max_abs_atTop_of_one_lt_decoupled hq
    (isDecoupledSanctionsSystem_of_isSanctionsIncrementSystem h) hne heven

/-- Norm divergence version of `Papers.arxiv_2207_07855.tendsto_atTop_of_one_lt_totalGain` in `ℝ
× ℝ`. -/
theorem tendsto_norm_atTop_of_one_lt_totalGain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq : 1 < totalGain α β) {v w : ℕ → ℝ} (h : IsSanctionsIncrementSystem α β v w)
    (hne : v 1 ≠ 0 ∨ w 1 ≠ 0) :
    Tendsto (fun n ↦ ‖(v n, w n)‖) atTop atTop := by
  simpa only [Prod.norm_def, Real.norm_eq_abs] using
    tendsto_atTop_of_one_lt_totalGain hα hβ hq h hne

/-- Coordinatewise absolute-value divergence for
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` when `0 < α`, `0 < β`, `1 < totalGain α β`,
and both `v 1 ≠ 0` and `w 1 ≠ 0`. -/
theorem tendsto_abs_atTop_of_one_lt_totalGain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq : 1 < totalGain α β) {v w : ℕ → ℝ} (h : IsSanctionsIncrementSystem α β v w)
    (hv1 : v 1 ≠ 0) (hw1 : w 1 ≠ 0) :
    Tendsto (fun n ↦ |v n|) atTop atTop ∧ Tendsto (fun n ↦ |w n|) atTop atTop := by
  have h1 := h 1 le_rfl
  have hv2 : v 2 ≠ 0 := by rw [h1.1]; exact mul_ne_zero hα.ne' hw1
  have hw2 : w 2 ≠ 0 := by rw [h1.2]; exact mul_ne_zero hβ.ne' hv1
  have hdec := isDecoupledSanctionsSystem_of_isSanctionsIncrementSystem h
  exact ⟨tendsto_abs_atTop_of_one_lt_decoupled hq hdec hv1 hv2,
    tendsto_abs_atTop_of_one_lt_decoupled hq hdec.symm hw1 hw2⟩

/-- On the boundary `totalGain α β = 1`, every solution of
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` is `2`-periodic for `n ≥ 1`. -/
theorem periodic_two_of_totalGain_eq_one {α β : ℝ} (hq : totalGain α β = 1) {v w : ℕ → ℝ}
    (h : IsSanctionsIncrementSystem α β v w) {n : ℕ} (hn : 1 ≤ n) :
    v (n + 2) = v n ∧ w (n + 2) = w n := by
  have hdec := isDecoupledSanctionsSystem_of_isSanctionsIncrementSystem h (n + 1) (by omega)
  have hsub : n + 1 - 1 = n := by omega
  rw [hq, hsub, one_mul, one_mul] at hdec
  exact hdec

/-- On the boundary `totalGain α β = 1`, the zero equilibrium of
`Papers.arxiv_2207_07855.IsSanctionsIncrementSystem` is Lyapunov stable. -/
theorem lyapunovStable_of_totalGain_eq_one {α β : ℝ} (hq : totalGain α β = 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ v w : ℕ → ℝ, IsSanctionsIncrementSystem α β v w →
      max |v 1| |w 1| < δ → ∀ n ≥ 1, max |v n| |w n| < ε := by
  intro ε hε
  let M : ℝ := max 1 (max |α| |β|)
  have hM : 1 ≤ M := le_max_left 1 _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨ε / M, div_pos hε hMpos, fun v w hvw hinit n hn ↦ ?_⟩
  have hbound : max |v n| |w n| ≤ M * max |v 1| |w 1| := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rcases Nat.even_or_odd' m with ⟨k, hk | hk⟩
    · have hm : m + 1 = 2 * k + 1 := by omega
      have hpow := isSanctionsIncrementSystem_two_mul_add_one hvw k
      rw [hm, hpow.1, hpow.2, hq, one_pow, one_mul, one_mul]
      exact le_mul_of_one_le_left (le_max_of_le_left (abs_nonneg _)) hM
    · have hm : m + 1 = 2 * k + 2 := by omega
      have hpow := isSanctionsIncrementSystem_two_mul_add_two hvw k
      rw [hm, hpow.1, hpow.2, hq, one_pow, mul_one, mul_one, abs_mul, abs_mul]
      have hαM : |α| ≤ M := (le_max_left _ _).trans (le_max_right 1 _)
      have hβM : |β| ≤ M := (le_max_right _ _).trans (le_max_right 1 _)
      exact max_le
        ((mul_le_mul hαM (le_max_right _ _) (abs_nonneg _) hMpos.le))
        ((mul_le_mul hβM (le_max_left _ _) (abs_nonneg _) hMpos.le))
  calc
    max |v n| |w n| ≤ M * max |v 1| |w 1| := hbound
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hinit hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

/-- The full hyperbola `{p : ℝ × ℝ | totalGain p.1 p.2 = 1}` has zero two-dimensional Lebesgue
measure. -/
theorem volume_totalGain_eq_one_hyperbola :
    MeasureTheory.volume {p : ℝ × ℝ | totalGain p.1 p.2 = 1} = 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | totalGain p.1 p.2 = 1} := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ totalGain p.1 p.2 := by
      simp only [totalGain_def]
      exact continuous_fst.mul continuous_snd
    exact (isClosed_eq hcont continuous_const).measurableSet
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.measure_prod_null hs]
  refine Filter.Eventually.of_forall fun a ↦ ?_
  dsimp only [Pi.zero_apply]
  by_cases ha : a = 0
  · subst ha
    have hemp : Prod.mk (0 : ℝ) ⁻¹' {p : ℝ × ℝ | totalGain p.1 p.2 = 1} = ∅ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, totalGain_def, zero_mul, zero_ne_one,
        Set.mem_empty_iff_false]
    rw [hemp, MeasureTheory.measure_empty]
  · have hsing : Prod.mk a ⁻¹' {p : ℝ × ℝ | totalGain p.1 p.2 = 1} = {a⁻¹} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, totalGain_def, Set.mem_singleton_iff]
      constructor
      · intro hab
        calc
          b = a⁻¹ * (a * b) := by field_simp
          _ = a⁻¹ * 1 := by rw [hab]
          _ = a⁻¹ := mul_one _
      · intro hb
        rw [hb]
        exact mul_inv_cancel₀ ha
    rw [hsing, Real.volume_singleton]

/-- The stability boundary `{p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ totalGain p.1 p.2 = 1}` in the
positive parameter quadrant has zero two-dimensional Lebesgue measure. -/
theorem volume_totalGain_eq_one :
    MeasureTheory.volume {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ totalGain p.1 p.2 = 1} = 0 :=
  MeasureTheory.measure_mono_null (fun _ hp ↦ hp.2.2) volume_totalGain_eq_one_hyperbola

end StabilityAndBoundary

section ClosedFormAndLimit

private lemma sanctionsSystem_closedForm_x {α β : ℝ} {x y : ℕ → ℝ}
    (h : IsSanctionsSystem α β x y) (n : ℕ) :
    x (2 * n) = x 0 + (∑ k ∈ Finset.range n, totalGain α β ^ k) * (x 1 - x 0) +
      α * (∑ k ∈ Finset.range n, totalGain α β ^ k) * (y 1 - y 0) ∧
    x (2 * n + 1) = x 0 + (∑ k ∈ Finset.range (n + 1), totalGain α β ^ k) * (x 1 - x 0) +
      α * (∑ k ∈ Finset.range n, totalGain α β ^ k) * (y 1 - y 0) := by
  have hinc := isSanctionsIncrementSystem_of_isSanctionsSystem h
  have hv1 : sanctionsIncrement x 1 = x 1 - x 0 := by
    simp only [sanctionsIncrement_def, Nat.sub_self]
  have hw1 : sanctionsIncrement y 1 = y 1 - y 0 := by
    simp only [sanctionsIncrement_def, Nat.sub_self]
  induction n with
  | zero =>
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero,
      zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, true_and]
    ring
  | succ n ih =>
    have heven_step : x (2 * (n + 1)) =
        x (2 * n + 1) + α * totalGain α β ^ n * (y 1 - y 0) := by
      have hpow_x := (isSanctionsIncrementSystem_two_mul_add_two hinc n).1
      rw [hw1] at hpow_x
      have hadd : 2 * (n + 1) = 2 * n + 2 := by omega
      have hinc_eq : sanctionsIncrement x (2 * n + 2) = x (2 * n + 2) - x (2 * n + 1) := by
        simpa only [Nat.add_assoc] using sanctionsIncrement_succ x (2 * n + 1)
      rw [hadd]
      linarith [hpow_x, hinc_eq]
    have hodd_step : x (2 * (n + 1) + 1) =
        x (2 * (n + 1)) + totalGain α β ^ (n + 1) * (x 1 - x 0) := by
      have hpow := (isSanctionsIncrementSystem_two_mul_add_one hinc (n + 1)).1
      rw [hv1] at hpow
      have hinc_eq : sanctionsIncrement x (2 * (n + 1) + 1) =
          x (2 * (n + 1) + 1) - x (2 * (n + 1)) :=
        sanctionsIncrement_succ x (2 * (n + 1))
      linarith [hpow, hinc_eq]
    have heven_eq : x (2 * (n + 1)) =
        x 0 + (∑ k ∈ Finset.range (n + 1), totalGain α β ^ k) * (x 1 - x 0) +
          α * (∑ k ∈ Finset.range (n + 1), totalGain α β ^ k) * (y 1 - y 0) := by
      rw [heven_step, ih.2, Finset.sum_range_succ]
      ring
    refine ⟨heven_eq, ?_⟩
    rw [hodd_step, heven_eq, Finset.sum_range_succ (n := n + 1)]
    ring

/-- Closed-form solution at even times `2 * n` for any solution `(x, y)` of
`Papers.arxiv_2207_07855.IsSanctionsSystem`. -/
theorem sanctionsSystem_closedForm_even {α β : ℝ} {x y : ℕ → ℝ}
    (h : IsSanctionsSystem α β x y) (n : ℕ) :
    x (2 * n) = x 0 + (∑ k ∈ Finset.range n, totalGain α β ^ k) * (x 1 - x 0) +
      α * (∑ k ∈ Finset.range n, totalGain α β ^ k) * (y 1 - y 0) ∧
    y (2 * n) = y 0 + (∑ k ∈ Finset.range n, totalGain α β ^ k) * (y 1 - y 0) +
      β * (∑ k ∈ Finset.range n, totalGain α β ^ k) * (x 1 - x 0) := by
  refine ⟨(sanctionsSystem_closedForm_x h n).1, ?_⟩
  simpa only [totalGain_symm] using (sanctionsSystem_closedForm_x h.symm n).1

/-- Closed-form solution at odd times `2 * n + 1` for any solution `(x, y)` of
`Papers.arxiv_2207_07855.IsSanctionsSystem`. -/
theorem sanctionsSystem_closedForm_odd {α β : ℝ} {x y : ℕ → ℝ}
    (h : IsSanctionsSystem α β x y) (n : ℕ) :
    x (2 * n + 1) = x 0 + (∑ k ∈ Finset.range (n + 1), totalGain α β ^ k) * (x 1 - x 0) +
      α * (∑ k ∈ Finset.range n, totalGain α β ^ k) * (y 1 - y 0) ∧
    y (2 * n + 1) = y 0 + (∑ k ∈ Finset.range (n + 1), totalGain α β ^ k) * (y 1 - y 0) +
      β * (∑ k ∈ Finset.range n, totalGain α β ^ k) * (x 1 - x 0) := by
  refine ⟨(sanctionsSystem_closedForm_x h n).2, ?_⟩
  simpa only [totalGain_symm] using (sanctionsSystem_closedForm_x h.symm n).2

/-- Closed-form solution for `Papers.arxiv_2207_07855.IsSanctionsSystem` when `totalGain α β ≠
1`, expressing all geometric sums in closed rational form `(q ^ m - 1) / (q - 1)`. -/
theorem sanctionsSystem_closedForm_of_ne_one {α β : ℝ} (hq : totalGain α β ≠ 1)
    {x y : ℕ → ℝ} (h : IsSanctionsSystem α β x y) (n : ℕ) :
    x (2 * n) = x 0 + ((totalGain α β ^ n - 1) / (totalGain α β - 1)) * (x 1 - x 0) +
      α * ((totalGain α β ^ n - 1) / (totalGain α β - 1)) * (y 1 - y 0) ∧
    x (2 * n + 1) = x 0 + ((totalGain α β ^ (n + 1) - 1) / (totalGain α β - 1)) * (x 1 - x 0) +
      α * ((totalGain α β ^ n - 1) / (totalGain α β - 1)) * (y 1 - y 0) ∧
    y (2 * n) = y 0 + ((totalGain α β ^ n - 1) / (totalGain α β - 1)) * (y 1 - y 0) +
      β * ((totalGain α β ^ n - 1) / (totalGain α β - 1)) * (x 1 - x 0) ∧
    y (2 * n + 1) = y 0 + ((totalGain α β ^ (n + 1) - 1) / (totalGain α β - 1)) * (y 1 - y 0) +
      β * ((totalGain α β ^ n - 1) / (totalGain α β - 1)) * (x 1 - x 0) := by
  have heven := sanctionsSystem_closedForm_even h n
  have hodd := sanctionsSystem_closedForm_odd h n
  simp only [geom_sum_eq hq] at heven hodd
  exact ⟨heven.1, hodd.1, heven.2, hodd.2⟩

/-- Closed-form solution for `Papers.arxiv_2207_07855.IsSanctionsSystem` on the linear-growth
boundary `totalGain α β = 1`. -/
theorem sanctionsSystem_closedForm_of_eq_one {α β : ℝ} (hq : totalGain α β = 1)
    {x y : ℕ → ℝ} (h : IsSanctionsSystem α β x y) (n : ℕ) :
    x (2 * n) = x 0 + (n : ℝ) * (x 1 - x 0) + α * (n : ℝ) * (y 1 - y 0) ∧
    x (2 * n + 1) = x 0 + ((n + 1 : ℕ) : ℝ) * (x 1 - x 0) + α * (n : ℝ) * (y 1 - y 0) ∧
    y (2 * n) = y 0 + (n : ℝ) * (y 1 - y 0) + β * (n : ℝ) * (x 1 - x 0) ∧
    y (2 * n + 1) = y 0 + ((n + 1 : ℕ) : ℝ) * (y 1 - y 0) + β * (n : ℝ) * (x 1 - x 0) := by
  have heven := sanctionsSystem_closedForm_even h n
  have hodd := sanctionsSystem_closedForm_odd h n
  simp only [hq, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at heven hodd
  exact ⟨heven.1, hodd.1, heven.2, hodd.2⟩

private lemma sanctionsSystem_tendsto_x_of_totalGain_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq : totalGain α β < 1) {x y : ℕ → ℝ} (h : IsSanctionsSystem α β x y) :
    Tendsto x atTop (𝓝 (x 0 + ((x 1 - x 0) + α * (y 1 - y 0)) / (1 - totalGain α β))) := by
  have hq0 : 0 ≤ totalGain α β := totalGain_nonneg hα.le hβ.le
  have hqne : totalGain α β ≠ 1 := hq.ne
  have hpow : Tendsto (fun n : ℕ ↦ totalGain α β ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
  have hgeom : Tendsto (fun n : ℕ ↦ (totalGain α β ^ n - 1) / (totalGain α β - 1)) atTop
      (𝓝 (1 / (1 - totalGain α β))) := by
    have hlim : Tendsto (fun n : ℕ ↦ (totalGain α β ^ n - 1) / (totalGain α β - 1)) atTop
        (𝓝 ((0 - 1) / (totalGain α β - 1))) :=
      (hpow.sub_const 1).div_const (totalGain α β - 1)
    have heq : (0 - 1) / (totalGain α β - 1) = 1 / (1 - totalGain α β) := by
      have h1 : 1 - totalGain α β ≠ 0 := sub_ne_zero.mpr hqne.symm
      have h2 : totalGain α β - 1 ≠ 0 := sub_ne_zero.mpr hqne
      field_simp
      ring
    rwa [heq] at hlim
  have hgeom1 : Tendsto (fun n : ℕ ↦ (totalGain α β ^ (n + 1) - 1) / (totalGain α β - 1)) atTop
      (𝓝 (1 / (1 - totalGain α β))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hgeom
  have hlim_eq :
      x 0 + 1 / (1 - totalGain α β) * (x 1 - x 0) + α * (1 / (1 - totalGain α β)) * (y 1 - y 0) =
        x 0 + ((x 1 - x 0) + α * (y 1 - y 0)) / (1 - totalGain α β) := by
    ring
  refine tendsto_atTop_of_even_odd ?_ ?_
  · have heq : (fun n ↦ x (2 * n)) = fun n ↦
        x 0 + ((totalGain α β ^ n - 1) / (totalGain α β - 1)) * (x 1 - x 0) +
          α * ((totalGain α β ^ n - 1) / (totalGain α β - 1)) * (y 1 - y 0) :=
      funext fun n ↦ (sanctionsSystem_closedForm_of_ne_one hqne h n).1
    rw [heq, ← hlim_eq]
    exact (tendsto_const_nhds.add (hgeom.mul_const (x 1 - x 0))).add
      ((tendsto_const_nhds.mul hgeom).mul_const (y 1 - y 0))
  · have heq : (fun n ↦ x (2 * n + 1)) = fun n ↦
        x 0 + ((totalGain α β ^ (n + 1) - 1) / (totalGain α β - 1)) * (x 1 - x 0) +
          α * ((totalGain α β ^ n - 1) / (totalGain α β - 1)) * (y 1 - y 0) :=
      funext fun n ↦ (sanctionsSystem_closedForm_of_ne_one hqne h n).2.1
    rw [heq, ← hlim_eq]
    exact (tendsto_const_nhds.add (hgeom1.mul_const (x 1 - x 0))).add
      ((tendsto_const_nhds.mul hgeom).mul_const (y 1 - y 0))

/-- Long-term cumulative limits of sanction and counter-sanction pressures for any solution of
`Papers.arxiv_2207_07855.IsSanctionsSystem` with `0 < α`, `0 < β`, and `totalGain α β < 1`. -/
theorem sanctionsSystem_tendsto_of_totalGain_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq : totalGain α β < 1) {x y : ℕ → ℝ} (h : IsSanctionsSystem α β x y) :
    Tendsto x atTop (𝓝 (x 0 + ((x 1 - x 0) + α * (y 1 - y 0)) / (1 - totalGain α β))) ∧
    Tendsto y atTop (𝓝 (y 0 + ((y 1 - y 0) + β * (x 1 - x 0)) / (1 - totalGain α β))) := by
  refine ⟨sanctionsSystem_tendsto_x_of_totalGain_lt_one hα hβ hq h, ?_⟩
  simpa only [totalGain_symm] using
    sanctionsSystem_tendsto_x_of_totalGain_lt_one hβ hα (by rwa [totalGain_symm]) h.symm

end ClosedFormAndLimit

end Papers.arxiv_2207_07855

end
