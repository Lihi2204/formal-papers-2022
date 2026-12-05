module

/- Source paper attribution (adapted work):
Filippo Dell'Oro and Vittorino Pata, "A hierarchy of heat conduction laws",
arXiv:2207.01428 (2022-07-04), https://arxiv.org/abs/2207.01428.
Copyright © 2022 Filippo Dell'Oro and Vittorino Pata.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.IntervalCases

/-!
# Hierarchy Coefficients $\alpha_n^i$ and $\beta_n^i$ (`arXiv:2207.01428`)

Recursive definitions, recurrence APIs, polynomial generating functions, elementary symmetric /
generalized Kronecker-delta formulas, vanishing-count estimates, and positivity/vanishing criteria
for the coefficients $\alpha_n^i$ and $\beta_n^i$ of the hierarchy of heat conduction laws of
order $n$.

## Main declarations

* **Coefficient definitions and recurrence API**:
  * `HeatConduction.alphaCoeff`, `HeatConduction.alphaCoeff_def`,
    `HeatConduction.alphaCoeff_nonneg`, `HeatConduction.alphaCoeff_one_one`,
    `HeatConduction.alphaCoeff_succ_one`, `HeatConduction.alphaCoeff_succ_inner`,
    `HeatConduction.alphaCoeff_succ_top`, `HeatConduction.alphaCoeff_two_one`,
    `HeatConduction.alphaCoeff_two_two`, `HeatConduction.alphaCoeff_eq_zero_of_zero`,
    `HeatConduction.alphaCoeff_eq_zero_of_lt`.
  * `HeatConduction.betaCoeff`, `HeatConduction.betaCoeff_def`, `HeatConduction.betaCoeff_nonneg`,
    `HeatConduction.betaCoeff_one_one`, `HeatConduction.betaCoeff_one_two`,
    `HeatConduction.betaCoeff_succ_one`, `HeatConduction.betaCoeff_succ_two`,
    `HeatConduction.betaCoeff_succ_inner`, `HeatConduction.betaCoeff_succ_top`,
    `HeatConduction.betaCoeff_two_one`, `HeatConduction.betaCoeff_two_two`,
    `HeatConduction.betaCoeff_two_three`, `HeatConduction.betaCoeff_two_four`,
    `HeatConduction.betaCoeff_eq_zero_of_zero`, `HeatConduction.betaCoeff_eq_zero_of_two_mul_lt`.
* **Generating polynomials and explicit $\alpha_n^i$ formulas**:
  * `HeatConduction.alphaCoeff_generating_poly`, `HeatConduction.alphaCoeff_eq_sum_powersetCard`,
    `HeatConduction.alphaCoeff_eq_kronecker_sum`,
    `HeatConduction.vanishing_count_of_alphaCoeff_eq_zero`,
    `HeatConduction.alphaCoeff_eq_zero_of_le`.
* **Generating polynomial and structural properties of $\beta_n^i$**:
  * `HeatConduction.betaPoly`, `HeatConduction.betaPoly_def`, `HeatConduction.betaPoly_coeff`,
    `HeatConduction.betaPoly_eq_sum`, `HeatConduction.betaCoeff_pos_of_le`,
    `HeatConduction.betaCoeff_top_eq`, `HeatConduction.betaCoeff_top_pos_iff`,
    `HeatConduction.betaCoeff_eq_zero_of_alphaCoeff_eq_zero`.
* **Concrete non-degenerate and sharpness witnesses**:
  * `HeatConduction.witness_order_three_pos`, `HeatConduction.witness_sharp_omega_one_zero`,
    `HeatConduction.witness_sharp_eps_two_zero`,
    `HeatConduction.witness_sharp_alpha_three_two_zero`.

## Source correspondence

Formalizes Section 4 of Filippo Dell'Oro and Vittorino Pata, *A hierarchy of heat conduction laws*
(`arXiv:2207.01428v1`, `main.tex`, lines 570–640):
* Equation `\eqref{alfa}`: `HeatConduction.alphaCoeff`, `HeatConduction.alphaCoeff_def`,
  `HeatConduction.alphaCoeff_one_one`, `HeatConduction.alphaCoeff_succ_one`,
  `HeatConduction.alphaCoeff_succ_inner`, `HeatConduction.alphaCoeff_succ_top`.
* Equation `\eqref{beta}`: `HeatConduction.betaCoeff`, `HeatConduction.betaCoeff_def`,
  `HeatConduction.betaCoeff_one_one`, `HeatConduction.betaCoeff_one_two`,
  `HeatConduction.betaCoeff_succ_one`, `HeatConduction.betaCoeff_succ_two`,
  `HeatConduction.betaCoeff_succ_inner`, `HeatConduction.betaCoeff_succ_top`.
* Remark : `HeatConduction.alphaCoeff_generating_poly`,
  `HeatConduction.alphaCoeff_eq_sum_powersetCard`, `HeatConduction.alphaCoeff_eq_kronecker_sum`,
  `HeatConduction.vanishing_count_of_alphaCoeff_eq_zero`, `HeatConduction.alphaCoeff_eq_zero_of_le`.
* Remark on $\beta_n^i$ (parts (i), (ii), (iii)): `HeatConduction.betaPoly`,
  `HeatConduction.betaPoly_eq_sum`, `HeatConduction.betaCoeff_pos_of_le`,
  `HeatConduction.betaCoeff_top_eq`, `HeatConduction.betaCoeff_top_pos_iff`,
  `HeatConduction.betaCoeff_eq_zero_of_alphaCoeff_eq_zero`.

## Formalization Notes

* `main.tex:637` (`arXiv:2207.01428v1`): the displayed chain of
  equalities in Remark 4.2(iii) omits the second `=` (`β_n^{2n} = ... β_n^{2n-k} = 0`);
  `betaCoeff_eq_zero_of_alphaCoeff_eq_zero` proves the intended vanishing for all
  `2 * n - k ≤ j ≤ 2 * n`.
-/

@[expose] public section

namespace Papers.arxiv_2207_01428

namespace HeatConduction

open scoped BigOperators

/-! ### 1. Definitions and Recurrence API for `alphaCoeff` and `betaCoeff` -/

/-- Relaxation-order coefficients `α_n^i` in the heat conduction law of order `n`,
defined for `n ≥ 1` and `1 ≤ i ≤ n` by the relaxation-order recurrence and extended by `0`
for `n = 0`, `i = 0`, or `n < i`. -/
noncomputable def alphaCoeff (ε : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, 1 => ε 1
  | 1, _ => 0
  | _ + 2, 0 => 0
  | n + 2, 1 => ε (n + 2) + alphaCoeff ε (n + 1) 1
  | n + 2, i + 2 =>
      ε (n + 2) * alphaCoeff ε (n + 1) (i + 1) + alphaCoeff ε (n + 1) (i + 2)

/-- Thermal-gradient coefficients `β_n^i` in the heat conduction law of order `n`,
defined for `n ≥ 1` and `1 ≤ i ≤ 2n` by the thermal-gradient recurrence and extended by `0`
for `n = 0`, `i = 0`, or `2 * n < i`. -/
noncomputable def betaCoeff (ε ω κ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | _, 0 => 0
  | n + 1, 1 => ε (n + 1) * κ (n + 1) + κ n
  | n + 1, 2 => ε (n + 1) * ω (n + 1) * κ n + betaCoeff ε ω κ n 1
  | n + 1, i + 3 =>
      ε (n + 1) * betaCoeff ε ω κ n (i + 1) + betaCoeff ε ω κ n (i + 2)

/-- Left-zero evaluation `alphaCoeff ε 0 i = 0`. -/
@[simp, grind =]
theorem alphaCoeff_zero_left (ε : ℕ → ℝ) (i : ℕ) : alphaCoeff ε 0 i = 0 := rfl

/-- Right-zero evaluation `alphaCoeff ε n 0 = 0`. -/
@[simp, grind =]
theorem alphaCoeff_zero_right (ε : ℕ → ℝ) (n : ℕ) : alphaCoeff ε n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Vanishing of `alphaCoeff ε n i` whenever `n = 0` or `i = 0`. -/
theorem alphaCoeff_eq_zero_of_zero (ε : ℕ → ℝ) {n i : ℕ} (h : n = 0 ∨ i = 0) :
    alphaCoeff ε n i = 0 := by
  rcases h with rfl | rfl <;> simp

/-- Vanishing of `alphaCoeff ε n i` outside the triangle `i ≤ n`. -/
theorem alphaCoeff_eq_zero_of_lt (ε : ℕ → ℝ) {n i : ℕ} (h : n < i) :
    alphaCoeff ε n i = 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      rcases i with _ | _ | i
      · omega
      · omega
      · rfl
    | succ n =>
      rcases i with _ | _ | i
      · omega
      · omega
      · simp only [alphaCoeff]
        rw [ih (by omega), ih (by omega), mul_zero, add_zero]

/-- Base value `α_1^1 = ε_1`. -/
@[simp, grind =]
theorem alphaCoeff_one_one (ε : ℕ → ℝ) : alphaCoeff ε 1 1 = ε 1 := rfl

/-- Recurrence at `i = 1`: `α_{n+1}^1 = ε_{n+1} + α_n^1` for all `n ≥ 1`. -/
theorem alphaCoeff_succ_one (ε : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    alphaCoeff ε (n + 1) 1 = ε (n + 1) + alphaCoeff ε n 1 := by
  cases n with
  | zero => omega
  | succ n => rfl

/-- Interior recurrence for `2 ≤ i ≤ n`: `α_{n+1}^i = ε_{n+1} α_n^{i-1} + α_n^i`. -/
theorem alphaCoeff_succ_inner (ε : ℕ → ℝ) {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    alphaCoeff ε (n + 1) i = ε (n + 1) * alphaCoeff ε n (i - 1) + alphaCoeff ε n i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rfl

/-- Top-index recurrence `α_{n+1}^{n+1} = ε_{n+1} α_n^n` for `n ≥ 1`. -/
theorem alphaCoeff_succ_top (ε : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    alphaCoeff ε (n + 1) (n + 1) = ε (n + 1) * alphaCoeff ε n n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [alphaCoeff]
  rw [alphaCoeff_eq_zero_of_lt ε (Nat.lt_succ_self (m + 1)), add_zero]

/-- Explicit case-split defining equation for `alphaCoeff`. -/
theorem alphaCoeff_def (ε : ℕ → ℝ) (n i : ℕ) :
    alphaCoeff ε n i =
      if n = 0 ∨ i = 0 ∨ n < i then 0
      else if n = 1 then ε 1
      else if i = 1 then ε n + alphaCoeff ε (n - 1) 1
      else if i < n then ε n * alphaCoeff ε (n - 1) (i - 1) + alphaCoeff ε (n - 1) i
      else ε n * alphaCoeff ε (n - 1) (n - 1) := by
  by_cases hz : n = 0 ∨ i = 0 ∨ n < i
  · simp only [hz, ↓reduceIte]
    rcases hz with rfl | rfl | hlt
    · simp
    · simp
    · exact alphaCoeff_eq_zero_of_lt ε hlt
  · simp only [hz, ↓reduceIte]
    push Not at hz
    rcases hz with ⟨hn0, hi0, hin⟩
    by_cases hn1 : n = 1
    · subst hn1
      have hi1 : i = 1 := by omega
      subst hi1
      simp
    · simp only [hn1, ↓reduceIte]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      by_cases hi1 : i = 1
      · subst hi1
        simp [alphaCoeff_succ_one ε hm]
      · simp only [hi1, ↓reduceIte]
        by_cases hilt : i < m + 1
        · simp only [hilt, ↓reduceIte]
          exact alphaCoeff_succ_inner ε (by omega) (by omega)
        · simp only [hilt, ↓reduceIte]
          have hieq : i = m + 1 := by omega
          subst hieq
          simpa using alphaCoeff_succ_top ε hm

/-- Explicit `n = 2, i = 1` evaluation: `α_2^1 = ε_2 + ε_1`. -/
theorem alphaCoeff_two_one (ε : ℕ → ℝ) : alphaCoeff ε 2 1 = ε 2 + ε 1 := by
  rw [alphaCoeff_succ_one ε (by omega), alphaCoeff_one_one]

/-- Explicit `n = 2, i = 2` evaluation: `α_2^2 = ε_2 * ε_1`. -/
theorem alphaCoeff_two_two (ε : ℕ → ℝ) : alphaCoeff ε 2 2 = ε 2 * ε 1 := by
  rw [alphaCoeff_succ_top ε (by omega), alphaCoeff_one_one]

/-- Nonnegativity of `alphaCoeff ε n i` when `ε_j ≥ 0` for `1 ≤ j ≤ n`. -/
theorem alphaCoeff_nonneg (ε : ℕ → ℝ) {n : ℕ}
    (hε : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j) (i : ℕ) : 0 ≤ alphaCoeff ε n i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hε' : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j :=
      fun j hj ↦ hε j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩)
    have hεn : 0 ≤ ε (n + 1) := hε (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    cases n with
    | zero =>
      rcases i with _ | _ | i
      · simp
      · simpa using hεn
      · simp [alphaCoeff]
    | succ n =>
      rcases i with _ | _ | i
      · simp
      · rw [alphaCoeff_succ_one ε (by omega)]
        exact add_nonneg hεn (ih hε' 1)
      · simp only [alphaCoeff]
        exact add_nonneg (mul_nonneg hεn (ih hε' (i + 1))) (ih hε' (i + 2))

/-- Left-zero evaluation `betaCoeff ε ω κ 0 i = 0`. -/
@[simp, grind =]
theorem betaCoeff_zero_left (ε ω κ : ℕ → ℝ) (i : ℕ) : betaCoeff ε ω κ 0 i = 0 := rfl

/-- Right-zero evaluation `betaCoeff ε ω κ n 0 = 0`. -/
@[simp, grind =]
theorem betaCoeff_zero_right (ε ω κ : ℕ → ℝ) (n : ℕ) : betaCoeff ε ω κ n 0 = 0 := by
  cases n <;> rfl

/-- Vanishing of `betaCoeff ε ω κ n i` whenever `n = 0` or `i = 0`. -/
theorem betaCoeff_eq_zero_of_zero (ε ω κ : ℕ → ℝ) {n i : ℕ} (h : n = 0 ∨ i = 0) :
    betaCoeff ε ω κ n i = 0 := by
  rcases h with rfl | rfl <;> simp

/-- Vanishing of `betaCoeff ε ω κ n i` for indices `i > 2 * n`. -/
theorem betaCoeff_eq_zero_of_two_mul_lt (ε ω κ : ℕ → ℝ) {n i : ℕ} (h : 2 * n < i) :
    betaCoeff ε ω κ n i = 0 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rcases i with _ | _ | _ | i
    · omega
    · omega
    · omega
    · simp only [betaCoeff]
      rw [ih (by omega), ih (by omega), mul_zero, add_zero]

/-- Base value `β_1^1 = ε_1 κ_1 + κ_0`. -/
@[simp, grind =]
theorem betaCoeff_one_one (ε ω κ : ℕ → ℝ) :
    betaCoeff ε ω κ 1 1 = ε 1 * κ 1 + κ 0 := rfl

/-- Base value `β_1^2 = ε_1 ω_1 κ_0`. -/
@[simp, grind =]
theorem betaCoeff_one_two (ε ω κ : ℕ → ℝ) :
    betaCoeff ε ω κ 1 2 = ε 1 * ω 1 * κ 0 := by
  simp [betaCoeff]

/-- Recurrence at `i = 1`: `β_{n+1}^1 = ε_{n+1} κ_{n+1} + κ_n`. -/
theorem betaCoeff_succ_one (ε ω κ : ℕ → ℝ) (n : ℕ) :
    betaCoeff ε ω κ (n + 1) 1 = ε (n + 1) * κ (n + 1) + κ n := rfl

/-- Recurrence at `i = 2`: `β_{n+1}^2 = ε_{n+1} ω_{n+1} κ_n + β_n^1`. -/
theorem betaCoeff_succ_two (ε ω κ : ℕ → ℝ) (n : ℕ) :
    betaCoeff ε ω κ (n + 1) 2 = ε (n + 1) * ω (n + 1) * κ n + betaCoeff ε ω κ n 1 := rfl

/-- Interior recurrence for `3 ≤ i ≤ 2n + 1`: `β_{n+1}^i = ε_{n+1} β_n^{i-2} + β_n^{i-1}`. -/
theorem betaCoeff_succ_inner (ε ω κ : ℕ → ℝ) {n i : ℕ} (hi : 3 ≤ i) (hin : i ≤ 2 * n + 1) :
    betaCoeff ε ω κ (n + 1) i =
      ε (n + 1) * betaCoeff ε ω κ n (i - 2) + betaCoeff ε ω κ n (i - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
  rfl

/-- Top-index recurrence `β_{n+1}^{2n+2} = ε_{n+1} β_n^{2n}` for `n ≥ 1`. -/
theorem betaCoeff_succ_top (ε ω κ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    betaCoeff ε ω κ (n + 1) (2 * (n + 1)) = ε (n + 1) * betaCoeff ε ω κ n (2 * n) := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * (n + 1) = j + 3 := ⟨2 * n - 1, by omega⟩
  rw [hj]
  simp only [betaCoeff]
  have hj1 : j + 1 = 2 * n := by omega
  have hj2 : j + 2 = 2 * n + 1 := by omega
  rw [hj1, hj2, betaCoeff_eq_zero_of_two_mul_lt ε ω κ (Nat.lt_succ_self (2 * n)), add_zero]

/-- Explicit case-split defining equation for `betaCoeff`. -/
theorem betaCoeff_def (ε ω κ : ℕ → ℝ) (n i : ℕ) :
    betaCoeff ε ω κ n i =
      if n = 0 ∨ i = 0 ∨ 2 * n < i then 0
      else if n = 1 then
        if i = 1 then ε 1 * κ 1 + κ 0 else ε 1 * ω 1 * κ 0
      else if i = 1 then ε n * κ n + κ (n - 1)
      else if i = 2 then ε n * ω n * κ (n - 1) + betaCoeff ε ω κ (n - 1) 1
      else if i < 2 * n then
        ε n * betaCoeff ε ω κ (n - 1) (i - 2) + betaCoeff ε ω κ (n - 1) (i - 1)
      else ε n * betaCoeff ε ω κ (n - 1) (2 * (n - 1)) := by
  by_cases hz : n = 0 ∨ i = 0 ∨ 2 * n < i
  · simp only [hz, ↓reduceIte]
    rcases hz with rfl | rfl | hlt
    · simp
    · simp
    · exact betaCoeff_eq_zero_of_two_mul_lt ε ω κ hlt
  · simp only [hz, ↓reduceIte]
    push Not at hz
    rcases hz with ⟨hn0, hi0, hin⟩
    by_cases hn1 : n = 1
    · subst hn1
      have hi12 : i = 1 ∨ i = 2 := by omega
      rcases hi12 with rfl | rfl <;> simp
    · simp only [hn1, ↓reduceIte]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 1 ≤ m := by omega
      by_cases hi1 : i = 1
      · subst hi1
        simp [betaCoeff_succ_one]
      · simp only [hi1, ↓reduceIte]
        by_cases hi2 : i = 2
        · subst hi2
          simp [betaCoeff_succ_two]
        · simp only [hi2, ↓reduceIte]
          by_cases hilt : i < 2 * (m + 1)
          · simp only [hilt, ↓reduceIte]
            exact betaCoeff_succ_inner ε ω κ (by omega) (by omega)
          · simp only [hilt, ↓reduceIte]
            have hieq : i = 2 * (m + 1) := by omega
            subst hieq
            simpa using betaCoeff_succ_top ε ω κ hm

/-- Explicit `n = 2, i = 1` evaluation: `β_2^1 = ε_2 κ_2 + κ_1`. -/
theorem betaCoeff_two_one (ε ω κ : ℕ → ℝ) :
    betaCoeff ε ω κ 2 1 = ε 2 * κ 2 + κ 1 := rfl

/-- Explicit `n = 2, i = 2` evaluation: `β_2^2 = ε_2 ω_2 κ_1 + (ε_1 κ_1 + κ_0)`. -/
theorem betaCoeff_two_two (ε ω κ : ℕ → ℝ) :
    betaCoeff ε ω κ 2 2 = ε 2 * ω 2 * κ 1 + (ε 1 * κ 1 + κ 0) := rfl

/-- Explicit `n = 2, i = 3` evaluation: `β_2^3 = ε_2 (ε_1 κ_1 + κ_0) + ε_1 ω_1 κ_0`. -/
theorem betaCoeff_two_three (ε ω κ : ℕ → ℝ) :
    betaCoeff ε ω κ 2 3 = ε 2 * (ε 1 * κ 1 + κ 0) + ε 1 * ω 1 * κ 0 := by
  rw [betaCoeff_succ_inner ε ω κ (by omega) (by omega), betaCoeff_one_one, betaCoeff_one_two]

/-- Explicit `n = 2, i = 4` evaluation: `β_2^4 = ε_2 (ε_1 ω_1 κ_0)`. -/
theorem betaCoeff_two_four (ε ω κ : ℕ → ℝ) :
    betaCoeff ε ω κ 2 4 = ε 2 * (ε 1 * ω 1 * κ 0) := by
  simpa using betaCoeff_succ_top ε ω κ (n := 1) le_rfl |>.trans (by simp)

/-- Nonnegativity of `betaCoeff ε ω κ n i` when `ε_j, ω_j ≥ 0` (`1 ≤ j ≤ n`) and `κ_m ≥ 0`
(`m ≤ n`). -/
theorem betaCoeff_nonneg (ε ω κ : ℕ → ℝ) {n : ℕ}
    (hε : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j)
    (hω : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ω j)
    (hκ : ∀ m ≤ n, 0 ≤ κ m) (i : ℕ) : 0 ≤ betaCoeff ε ω κ n i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hε' : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j :=
      fun j hj ↦ hε j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩)
    have hω' : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ω j :=
      fun j hj ↦ hω j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩)
    have hκ' : ∀ m ≤ n, 0 ≤ κ m := fun m hm ↦ hκ m (hm.trans (Nat.le_succ n))
    have hεn : 0 ≤ ε (n + 1) := hε (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hωn : 0 ≤ ω (n + 1) := hω (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hκn1 : 0 ≤ κ (n + 1) := hκ (n + 1) le_rfl
    have hκn0 : 0 ≤ κ n := hκ n (Nat.le_succ n)
    rcases i with _ | _ | _ | i
    · simp
    · exact add_nonneg (mul_nonneg hεn hκn1) hκn0
    · exact add_nonneg (mul_nonneg (mul_nonneg hεn hωn) hκn0) (ih hε' hω' hκ' 1)
    · exact add_nonneg (mul_nonneg hεn (ih hε' hω' hκ' (i + 1))) (ih hε' hω' hκ' (i + 2))

/-! ### 2. Generating Polynomial, Kronecker Formula, and Vanishing Estimates for `alphaCoeff` -/

private lemma alphaCoeff_succ_add_one (ε : ℕ → ℝ) (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    alphaCoeff ε (n + 1) (j + 1) = ε (n + 1) * alphaCoeff ε n j + alphaCoeff ε n (j + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rfl

private lemma alphaPoly_coeff (ε : ℕ → ℝ) (n k : ℕ) :
    (1 + ∑ i ∈ Finset.Icc 1 n, Polynomial.C (alphaCoeff ε n i) * Polynomial.X ^ i).coeff k =
      if k = 0 then 1 else alphaCoeff ε n k := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · by_cases hk : k ∈ Finset.Icc 1 n
    · simp [hk0, hk]
    · simp only [hk0, ↓reduceIte, Finset.sum_ite_eq, hk, zero_add]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hk1 | hnk
      · omega
      · exact (alphaCoeff_eq_zero_of_lt ε hnk).symm

private lemma alphaCoeff_generating_poly_aux (ε : ℕ → ℝ) (n : ℕ) :
    1 + ∑ i ∈ Finset.Icc 1 n, Polynomial.C (alphaCoeff ε n i) * Polynomial.X ^ i =
      ∏ k ∈ Finset.Icc 1 n, (1 + Polynomial.C (ε k) * Polynomial.X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hn1 : 1 ≤ m + 1 := by omega
      have hprod : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
      conv_rhs => rw [hprod, Finset.prod_insert hnot, mul_comm, ← ih]
      ext j
      set p : Polynomial ℝ :=
        1 + ∑ i ∈ Finset.Icc 1 (m + 1), Polynomial.C (alphaCoeff ε (m + 1) i) * Polynomial.X ^ i
      have hp_mul :
          p * (1 + Polynomial.C (ε (m + 2)) * Polynomial.X) =
            p + Polynomial.C (ε (m + 2)) * (Polynomial.X * p) := by ring
      rw [hp_mul, alphaPoly_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rcases j with _ | _ | j
      · simp [p]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Polynomial.coeff_X_mul, p, alphaPoly_coeff, mul_one]
        rw [alphaCoeff_succ_one ε hn1, add_comm]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Polynomial.coeff_X_mul, p, alphaPoly_coeff]
        rw [alphaCoeff_succ_add_one ε (m + 1) (j + 1) hn1 (by omega), add_comm]

/-- Generating polynomial identity for `alphaCoeff`:
`1 + ∑_{i=1}^n α_n^i X^i = ∏_{k=1}^n (1 + ε_k X)` for `n ≥ 1`. -/
theorem alphaCoeff_generating_poly (ε : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 + ∑ i ∈ Finset.Icc 1 n, Polynomial.C (alphaCoeff ε n i) * Polynomial.X ^ i =
      ∏ k ∈ Finset.Icc 1 n, (1 + Polynomial.C (ε k) * Polynomial.X) := by
  cases n with
  | zero => omega
  | succ n => exact alphaCoeff_generating_poly_aux ε (n + 1)

/-- Elementary symmetric polynomial formula for `alphaCoeff`:
`α_n^i = ∑_{|s| = i, s ⊆ {1,…,n}} ∏_{k ∈ s} ε_k`. -/
theorem alphaCoeff_eq_sum_powersetCard (ε : ℕ → ℝ) {n i : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hin : i ≤ n) :
    alphaCoeff ε n i = ∑ s ∈ (Finset.Icc 1 n).powersetCard i, ∏ k ∈ s, ε k := by
  have hpoly := congr_arg (fun p : Polynomial ℝ ↦ p.coeff i) (alphaCoeff_generating_poly ε hn)
  have hlhs :
      (1 + ∑ j ∈ Finset.Icc 1 n, Polynomial.C (alphaCoeff ε n j) * Polynomial.X ^ j).coeff i =
        alphaCoeff ε n i := by
    have hi0 : i ≠ 0 := by omega
    have himem : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi, hin⟩
    simp [hi0, himem, Polynomial.coeff_one]
  have hrhs :
      (∏ k ∈ Finset.Icc 1 n, (1 + Polynomial.C (ε k) * Polynomial.X)).coeff i =
        ∑ s ∈ (Finset.Icc 1 n).powersetCard i, ∏ k ∈ s, ε k := by
    rw [Finset.prod_one_add]
    have hterm :
        ∀ s : Finset ℕ,
          ∏ k ∈ s, (Polynomial.C (ε k) * Polynomial.X) =
            Polynomial.C (∏ k ∈ s, ε k) * Polynomial.X ^ s.card := by
      intro s
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_eq_sum_ones]
    simp_rw [hterm, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : i = s.card <;> simp [hs, eq_comm]
  exact hlhs.symm.trans (hpoly.trans hrhs)

/-- Generalized Kronecker-delta formula for `alphaCoeff`:
`α_n^i = (1 / i!) ∑_{f : Fin i → {1,…,n}} δ_f ∏_{j} ε_{f(j)}`. -/
theorem alphaCoeff_eq_kronecker_sum (ε : ℕ → ℝ) {n i : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hin : i ≤ n) :
    alphaCoeff ε n i = (i.factorial : ℝ)⁻¹ * ∑ f : Fin i → Set.Icc 1 n,
      (if Function.Injective f then (1 : ℝ) else 0) * ∏ j : Fin i, ε (f j).1 := by
  classical
  rw [alphaCoeff_eq_sum_powersetCard ε hn hi hin]
  let injFuns : Finset (Fin i → Set.Icc 1 n) :=
    Finset.univ.filter (fun f : Fin i → Set.Icc 1 n ↦ Function.Injective f)
  let imgMap : (Fin i → Set.Icc 1 n) → Finset ℕ :=
    fun f ↦ Finset.univ.image (fun j ↦ (f j).1)
  have hsum_filter :
      ∑ f : Fin i → Set.Icc 1 n,
          (if Function.Injective f then (1 : ℝ) else 0) * ∏ j : Fin i, ε (f j).1 =
        ∑ f ∈ injFuns, ∏ j : Fin i, ε (f j).1 := by
    simp only [injFuns, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have hmaps :
      ∀ f ∈ injFuns, imgMap f ∈ (Finset.Icc 1 n).powersetCard i := by
    intro f hf
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_Icc.mpr (f j).2
    · have hval_inj : Function.Injective (fun j ↦ (f j).1) :=
        Subtype.val_injective.comp hinj
      dsimp only [imgMap]
      rw [Finset.card_image_of_injective _ hval_inj, Finset.card_univ, Fintype.card_fin]
  have hfib :=
    Finset.sum_fiberwise_of_maps_to (g := imgMap) (f := fun f ↦ ∏ j : Fin i, ε (f j).1) hmaps
  have hterm_eq :
      ∀ s ∈ (Finset.Icc 1 n).powersetCard i,
        ∑ f ∈ injFuns with imgMap f = s, ∏ j : Fin i, ε (f j).1 =
          (i.factorial : ℝ) * ∏ k ∈ s, ε k := by
    intro s hs
    have hs_sub : s ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp hs).1
    have hs_card : s.card = i := (Finset.mem_powersetCard.mp hs).2
    have hprod_eq :
        ∀ f ∈ injFuns.filter (fun f ↦ imgMap f = s),
          ∏ j : Fin i, ε (f j).1 = ∏ k ∈ s, ε k := by
      intro f hf
      have hf_mem := Finset.mem_filter.mp hf
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf_mem.1).2
      have himg : imgMap f = s := hf_mem.2
      have hval_inj : Function.Injective (fun j ↦ (f j).1) :=
        Subtype.val_injective.comp hinj
      rw [← himg]
      dsimp only [imgMap]
      rw [Finset.prod_image (fun a _ b _ hab ↦ hval_inj hab)]
    rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
    congr 1
    norm_cast
    have hcard_bij : (injFuns.filter (fun f ↦ imgMap f = s)).card = Fintype.card (Fin i ≃ s) := by
      refine Finset.card_bij
        (fun f hf ↦
          let hf_mem := Finset.mem_filter.mp hf
          let hinj : Function.Injective f := (Finset.mem_filter.mp hf_mem.1).2
          let himg : imgMap f = s := hf_mem.2
          let toSub : Fin i → s := fun j ↦
            ⟨(f j).1, by rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
          have htoSub_inj : Function.Injective toSub := by
            intro a b hab
            have hval : (toSub a).1 = (toSub b).1 := congr_arg Subtype.val hab
            exact hinj (Subtype.ext hval)
          have htoSub_bij : Function.Bijective toSub :=
            (Fintype.bijective_iff_injective_and_card toSub).mpr
              ⟨htoSub_inj, by simp [hs_card]⟩
          Equiv.ofBijective toSub htoSub_bij)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun f₁ hf₁ f₂ hf₂ heq ↦ by
          ext j
          exact congr_arg (Subtype.val : s → ℕ) (Equiv.ext_iff.mp heq j))
        (fun e _ ↦ by
          refine ⟨fun j ↦ ⟨(e j).1, Finset.mem_Icc.mp (hs_sub (e j).2)⟩, ?_, ?_⟩
          · simp only [injFuns, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro a b hab
              have hval : (e a).1 = (e b).1 :=
                congr_arg (Subtype.val : Set.Icc 1 n → ℕ) hab
              exact e.injective (Subtype.ext hval)
            · ext x
              simp only [imgMap, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, rfl⟩
                exact (e j).2
              · intro hx
                refine ⟨e.symm ⟨x, hx⟩, ?_⟩
                simp
          · ext j
            rfl)
    rw [hcard_bij]
    obtain ⟨e₀⟩ := Fintype.card_eq.mp (by simp [hs_card] : Fintype.card (Fin i) = Fintype.card s)
    rw [Fintype.card_equiv e₀, Fintype.card_fin]
  rw [hsum_filter, ← hfib, Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum, ← mul_assoc]
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [inv_mul_cancel₀ hfac, one_mul]

/-- If `ε_j ≥ 0` on `{1,…,n}` and `α_n^i = 0`, at least `n - i + 1` values among `ε_1,…,ε_n`
vanish. -/
theorem vanishing_count_of_alphaCoeff_eq_zero (ε : ℕ → ℝ) {n i : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hin : i ≤ n)
    (hε : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j) (hα : alphaCoeff ε n i = 0) :
    n - i + 1 ≤ ((Finset.Icc 1 n).filter (fun j ↦ ε j = 0)).card := by
  rw [alphaCoeff_eq_sum_powersetCard ε hn hi hin] at hα
  have hnonneg :
      ∀ s ∈ (Finset.Icc 1 n).powersetCard i, 0 ≤ ∏ k ∈ s, ε k := by
    intro s hs
    exact Finset.prod_nonneg fun k hk ↦ hε k ((Finset.mem_powersetCard.mp hs).1 hk)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hα
  by_contra hlt
  push Not at hlt
  let Z : Finset ℕ := (Finset.Icc 1 n).filter (fun j ↦ ε j = 0)
  let P : Finset ℕ := Finset.Icc 1 n \ Z
  have hZ_sub : Z ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have hZ_lt : Z.card < n - i + 1 := hlt
  have hP_card : i ≤ P.card := by
    have hcard_sdiff : P.card = (Finset.Icc 1 n).card - Z.card := Finset.card_sdiff_of_subset hZ_sub
    have hIcc_card : (Finset.Icc 1 n).card = n := by simp
    omega
  obtain ⟨s, hsP, hs_card⟩ := Finset.exists_subset_card_eq hP_card
  have hs_mem : s ∈ (Finset.Icc 1 n).powersetCard i :=
    Finset.mem_powersetCard.mpr ⟨hsP.trans Finset.sdiff_subset, hs_card⟩
  have hprod0 : ∏ k ∈ s, ε k = 0 := hzero s hs_mem
  obtain ⟨k, hks, hk0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hkP := Finset.mem_sdiff.mp (hsP hks)
  apply hkP.2
  exact Finset.mem_filter.mpr ⟨hkP.1, hk0⟩

/-- Monotonicity of vanishing for `alphaCoeff`: if `ε_j ≥ 0` on `{1,…,n}` and `α_n^i = 0`, then
`α_n^k = 0` for all `i ≤ k ≤ n`. -/
theorem alphaCoeff_eq_zero_of_le (ε : ℕ → ℝ) {n i k : ℕ}
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hik : i ≤ k) (hkn : k ≤ n)
    (hε : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j) (hα : alphaCoeff ε n i = 0) :
    alphaCoeff ε n k = 0 := by
  have hα' := hα
  rw [alphaCoeff_eq_sum_powersetCard ε hn hi (hik.trans hkn)] at hα'
  have hnonneg :
      ∀ s ∈ (Finset.Icc 1 n).powersetCard i, 0 ≤ ∏ j ∈ s, ε j := by
    intro s hs
    exact Finset.prod_nonneg fun j hj ↦ hε j ((Finset.mem_powersetCard.mp hs).1 hj)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hα'
  rw [alphaCoeff_eq_sum_powersetCard ε hn (hi.trans hik) hkn]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have ht_sub : t ⊆ Finset.Icc 1 n := (Finset.mem_powersetCard.mp ht).1
  have ht_card : t.card = k := (Finset.mem_powersetCard.mp ht).2
  obtain ⟨s, hst, hs_card⟩ := Finset.exists_subset_card_eq (by omega : i ≤ t.card)
  have hs_mem : s ∈ (Finset.Icc 1 n).powersetCard i :=
    Finset.mem_powersetCard.mpr ⟨hst.trans ht_sub, hs_card⟩
  obtain ⟨j, hjs, hj0⟩ := Finset.prod_eq_zero_iff.mp (hzero s hs_mem)
  exact Finset.prod_eq_zero (hst hjs) hj0

/-! ### 3. Generating Polynomial and Structural Properties of `betaCoeff` -/

/-- Generating polynomial `∑_{i=1}^{2n} β_n^i X^i` of the thermal-gradient coefficients
`β_n^i`. -/
noncomputable def betaPoly (ε ω κ : ℕ → ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.Icc 1 (2 * n), Polynomial.C (betaCoeff ε ω κ n i) * Polynomial.X ^ i

/-- Defining formula for `betaPoly`. -/
theorem betaPoly_def (ε ω κ : ℕ → ℝ) (n : ℕ) :
    betaPoly ε ω κ n =
      ∑ i ∈ Finset.Icc 1 (2 * n), Polynomial.C (betaCoeff ε ω κ n i) * Polynomial.X ^ i := rfl

/-- Coefficient extraction for `betaPoly`: `(betaPoly ε ω κ n).coeff j = β_n^j` for every `j`. -/
@[simp, grind =]
theorem betaPoly_coeff (ε ω κ : ℕ → ℝ) (n j : ℕ) :
    (betaPoly ε ω κ n).coeff j = betaCoeff ε ω κ n j := by
  rw [betaPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ∈ Finset.Icc 1 (2 * n)
  · simp [hj]
  · simp only [Finset.sum_ite_eq, hj, ↓reduceIte]
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rcases hj with hj0 | hjlt
    · have hj0' : j = 0 := by omega
      subst hj0'
      simp
    · exact (betaCoeff_eq_zero_of_two_mul_lt ε ω κ hjlt).symm

/-- Polynomial recurrence relating `betaPoly ε ω κ (n + 1)` to `betaPoly ε ω κ n`. -/
theorem betaPoly_succ (ε ω κ : ℕ → ℝ) (n : ℕ) :
    betaPoly ε ω κ (n + 1) =
      Polynomial.C (ε (n + 1) * κ (n + 1)) * Polynomial.X +
        Polynomial.C (κ n) * Polynomial.X *
          (1 + Polynomial.C (ε (n + 1) * ω (n + 1)) * Polynomial.X) +
        Polynomial.X * (1 + Polynomial.C (ε (n + 1)) * Polynomial.X) * betaPoly ε ω κ n := by
  have hrhs :
      Polynomial.C (ε (n + 1) * κ (n + 1)) * Polynomial.X +
          Polynomial.C (κ n) * Polynomial.X *
            (1 + Polynomial.C (ε (n + 1) * ω (n + 1)) * Polynomial.X) +
          Polynomial.X * (1 + Polynomial.C (ε (n + 1)) * Polynomial.X) * betaPoly ε ω κ n =
        Polynomial.C (ε (n + 1) * κ (n + 1) + κ n) * Polynomial.X +
          Polynomial.C (ε (n + 1) * ω (n + 1) * κ n) * Polynomial.X ^ 2 +
          Polynomial.X * betaPoly ε ω κ n +
          Polynomial.C (ε (n + 1)) * (Polynomial.X * (Polynomial.X * betaPoly ε ω κ n)) := by
    simp only [map_add, map_mul]
    ring
  rw [hrhs]
  ext j
  rw [betaPoly_coeff]
  rcases j with _ | _ | _ | j
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_mul_zero, betaCoeff_zero_right]
    norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul,
      betaPoly_coeff, betaCoeff_zero_right]
    norm_num
    rw [betaCoeff_succ_one]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_mul, betaPoly_coeff, betaCoeff_zero_right]
    norm_num
    rw [betaCoeff_succ_two]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow, Polynomial.coeff_X_mul, betaPoly_coeff, betaCoeff]
    norm_num
    ring

/-- Closed-form decomposition of `betaPoly ε ω κ n` in terms of `κ_m` (`0 ≤ m ≤ n`) and
factors `(1 + ε_j X)`. -/
theorem betaPoly_eq_sum (ε ω κ : ℕ → ℝ) (n : ℕ) :
    betaPoly ε ω κ n =
      (∑ m ∈ Finset.range n,
        Polynomial.C (κ m) * Polynomial.X ^ (n - m) *
          (1 + Polynomial.C (ε (m + 1) * ω (m + 1)) * Polynomial.X) *
          ∏ j ∈ Finset.Icc (m + 2) n, (1 + Polynomial.C (ε j) * Polynomial.X)) +
      (∑ m ∈ Finset.Icc 1 n,
        Polynomial.C (κ m * ε m) * Polynomial.X ^ (n - m + 1) *
          ∏ j ∈ Finset.Icc (m + 1) n, (1 + Polynomial.C (ε j) * Polynomial.X)) := by
  induction n with
  | zero =>
    simp [betaPoly]
  | succ n ih =>
    rw [betaPoly_succ, ih]
    rw [mul_add (Polynomial.X * (1 + Polynomial.C (ε (n + 1)) * Polynomial.X)),
      Finset.mul_sum, Finset.mul_sum]
    have hsum1 :
        Polynomial.C (κ n) * Polynomial.X *
            (1 + Polynomial.C (ε (n + 1) * ω (n + 1)) * Polynomial.X) +
          ∑ m ∈ Finset.range n,
            Polynomial.X * (1 + Polynomial.C (ε (n + 1)) * Polynomial.X) *
              (Polynomial.C (κ m) * Polynomial.X ^ (n - m) *
                (1 + Polynomial.C (ε (m + 1) * ω (m + 1)) * Polynomial.X) *
                ∏ j ∈ Finset.Icc (m + 2) n, (1 + Polynomial.C (ε j) * Polynomial.X)) =
          ∑ m ∈ Finset.range (n + 1),
            Polynomial.C (κ m) * Polynomial.X ^ (n + 1 - m) *
              (1 + Polynomial.C (ε (m + 1) * ω (m + 1)) * Polynomial.X) *
              ∏ j ∈ Finset.Icc (m + 2) (n + 1), (1 + Polynomial.C (ε j) * Polynomial.X) := by
      rw [Finset.sum_range_succ, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m < n := Finset.mem_range.mp hm
        have hpow :
            (Polynomial.X : Polynomial ℝ) * Polynomial.X ^ (n - m) =
              Polynomial.X ^ (n + 1 - m) := by
          rw [← pow_succ' (Polynomial.X : Polynomial ℝ) (n - m)]
          congr 1
          omega
        have hIcc : Finset.Icc (m + 2) (n + 1) = insert (n + 1) (Finset.Icc (m + 2) n) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : n + 1 ∉ Finset.Icc (m + 2) n := by simp
        rw [hIcc, Finset.prod_insert hnot, ← hpow]
        ring
      · have hIcc_empty : Finset.Icc (n + 2) (n + 1) = ∅ :=
          Finset.Icc_eq_empty_of_lt (by omega)
        rw [hIcc_empty]
        simp
    have hsum2 :
        Polynomial.C (ε (n + 1) * κ (n + 1)) * Polynomial.X +
          ∑ m ∈ Finset.Icc 1 n,
            Polynomial.X * (1 + Polynomial.C (ε (n + 1)) * Polynomial.X) *
              (Polynomial.C (κ m * ε m) * Polynomial.X ^ (n - m + 1) *
                ∏ j ∈ Finset.Icc (m + 1) n, (1 + Polynomial.C (ε j) * Polynomial.X)) =
          ∑ m ∈ Finset.Icc 1 (n + 1),
            Polynomial.C (κ m * ε m) * Polynomial.X ^ (n + 1 - m + 1) *
              ∏ j ∈ Finset.Icc (m + 1) (n + 1), (1 + Polynomial.C (ε j) * Polynomial.X) := by
      have hIcc_top : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot_top : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc_top, Finset.sum_insert hnot_top]
      congr 1
      · have hIcc_empty : Finset.Icc (n + 1 + 1) (n + 1) = ∅ :=
          Finset.Icc_eq_empty_of_lt (by omega)
        rw [hIcc_empty]
        simp only [Finset.prod_empty, mul_one, Nat.sub_self, zero_add, pow_one, map_mul]
        ring
      · refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
        have hpow :
            (Polynomial.X : Polynomial ℝ) * Polynomial.X ^ (n - m + 1) =
              Polynomial.X ^ (n + 1 - m + 1) := by
          rw [← pow_succ' (Polynomial.X : Polynomial ℝ) (n - m + 1)]
          congr 1
          omega
        have hIcc : Finset.Icc (m + 1) (n + 1) = insert (n + 1) (Finset.Icc (m + 1) n) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : n + 1 ∉ Finset.Icc (m + 1) n := by simp
        rw [hIcc, Finset.prod_insert hnot, ← hpow]
        ring
    rw [← hsum1, ← hsum2]
    ring

/-- Lower-range strict positivity of `betaCoeff`: under `ε_j, ω_j ≥ 0` (`1 ≤ j ≤ n`), `κ_m > 0`
(`m < n`), and `κ_n ≥ 0`, we have `β_n^i > 0` for all `1 ≤ i ≤ n`. -/
theorem betaCoeff_pos_of_le (ε ω κ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hε : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j)
    (hω : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ω j)
    (hκ : ∀ m < n, 0 < κ m) (hκn : 0 ≤ κ n) :
    ∀ i ∈ Finset.Icc 1 n, 0 < betaCoeff ε ω κ n i := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro i hi
    have hi1 : i = 1 := by
      have := Finset.mem_Icc.mp hi
      omega
    subst hi1
    rw [betaCoeff_one_one]
    have hε1 : 0 ≤ ε 1 := hε 1 (by simp)
    have hκ0 : 0 < κ 0 := hκ 0 (by omega)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hε1 hκn) hκ0
  | succ n hn ih =>
    intro i hi
    have hi_bounds := Finset.mem_Icc.mp hi
    have hε' : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j :=
      fun j hj ↦ hε j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩)
    have hω' : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ω j :=
      fun j hj ↦ hω j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ n)⟩)
    have hκ' : ∀ m < n, 0 < κ m := fun m hm ↦ hκ m (hm.trans (Nat.lt_succ_self n))
    have hκn_pos : 0 < κ n := hκ n (Nat.lt_succ_self n)
    have hε_next : 0 ≤ ε (n + 1) := hε (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hω_next : 0 ≤ ω (n + 1) := hω (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rcases eq_or_lt_of_le hi_bounds.1 with rfl | hi2
    · rw [betaCoeff_succ_one]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hε_next hκn) hκn_pos
    · have hi2' : 2 ≤ i := hi2
      rcases eq_or_lt_of_le hi2' with rfl | hi3
      · rw [betaCoeff_succ_two]
        have hprev := ih hε' hω' hκ' hκn_pos.le 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
        exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hε_next hω_next) hκn_pos.le) hprev
      · rw [betaCoeff_succ_inner ε ω κ hi3 (by omega)]
        have hprev1 := ih hε' hω' hκ' hκn_pos.le (i - 1)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hnonneg2 := betaCoeff_nonneg ε ω κ hε' hω'
          (fun m hm ↦ (hκ m (Nat.lt_of_le_of_lt hm (Nat.lt_succ_self n))).le) (i - 2)
        exact add_pos_of_nonneg_of_pos (mul_nonneg hε_next hnonneg2) hprev1

/-- Explicit product formula for the top coefficient `β_n^{2n}`:
`β_n^{2n} = κ_0 ω_1 ∏_{j=1}^n ε_j` for `n ≥ 1`. -/
theorem betaCoeff_top_eq (ε ω κ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    betaCoeff ε ω κ n (2 * n) = κ 0 * ω 1 * ∏ j ∈ Finset.Icc 1 n, ε j := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [betaCoeff_one_two]
    ring
  | succ n hn ih =>
    rw [betaCoeff_succ_top ε ω κ hn, ih]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.prod_insert hnot]
    ring

/-- Positivity characterization for the top coefficient `β_n^{2n}`: under `κ_0 > 0`, `ω_1 ≥ 0`,
and `ε_j ≥ 0` (`1 ≤ j ≤ n`), `β_n^{2n} > 0 ↔ ω_1 > 0 ∧ ∀ j ∈ {1,…,n}, ε_j > 0`. -/
theorem betaCoeff_top_pos_iff (ε ω κ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hκ0 : 0 < κ 0) (hω1 : 0 ≤ ω 1) (hε : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j) :
    0 < betaCoeff ε ω κ n (2 * n) ↔ 0 < ω 1 ∧ ∀ j ∈ Finset.Icc 1 n, 0 < ε j := by
  rw [betaCoeff_top_eq ε ω κ hn]
  constructor
  · intro hpos
    refine ⟨?_, ?_⟩
    · by_contra hle
      have hω0 : ω 1 = 0 := le_antisymm (not_lt.mp hle) hω1
      simp [hω0] at hpos
    · intro j hj
      by_contra hle
      have hj0 : ε j = 0 := le_antisymm (not_lt.mp hle) (hε j hj)
      have hprod0 : ∏ k ∈ Finset.Icc 1 n, ε k = 0 := Finset.prod_eq_zero hj hj0
      simp [hprod0] at hpos
  · rintro ⟨hωpos, hεpos⟩
    exact mul_pos (mul_pos hκ0 hωpos) (Finset.prod_pos fun j hj ↦ hεpos j hj)

private lemma natDegree_prod_one_add_mul_X_le (ε : ℕ → ℝ) (s : Finset ℕ) :
    (∏ j ∈ s, (1 + Polynomial.C (ε j) * Polynomial.X)).natDegree ≤
      (s.filter (fun j ↦ ε j ≠ 0)).card := by
  classical
  have hprod_eq :
      ∏ j ∈ s, (1 + Polynomial.C (ε j) * Polynomial.X) =
        ∏ j ∈ s.filter (fun j ↦ ε j ≠ 0), (1 + Polynomial.C (ε j) * Polynomial.X) := by
    refine (Finset.prod_filter_of_ne (s := s) (p := fun j ↦ ε j ≠ 0)
      (f := fun j ↦ 1 + Polynomial.C (ε j) * Polynomial.X) ?_).symm
    intro j _ hne
    by_contra hj
    apply hne
    simp [hj]
  rw [hprod_eq]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∀ j ∈ s.filter (fun j ↦ ε j ≠ 0),
      (1 + Polynomial.C (ε j) * Polynomial.X).natDegree ≤ 1 := by
    intro j _
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp only [Polynomial.natDegree_one, Nat.zero_le, max_eq_right]
    simpa using Polynomial.natDegree_C_mul_X_pow_le (ε j) 1
  exact (Finset.sum_le_sum hterm).trans (by simp)

private lemma card_filter_icc_le_of_le (ε : ℕ → ℝ) {a n : ℕ} (ha : 1 ≤ a) :
    ((Finset.Icc a n).filter (fun j ↦ ε j ≠ 0)).card ≤
      ((Finset.Icc 1 n).filter (fun j ↦ ε j ≠ 0)).card := by
  refine Finset.card_le_card fun r hr ↦ ?_
  have hr' := Finset.mem_filter.mp hr
  have hr_icc := Finset.mem_Icc.mp hr'.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hr_icc.2⟩, hr'.2⟩

private lemma card_filter_icc_erase_le (ε : ℕ → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hεm : ε m ≠ 0) :
    ((Finset.Icc (m + 1) n).filter (fun j ↦ ε j ≠ 0)).card ≤
      ((Finset.Icc 1 n).filter (fun j ↦ ε j ≠ 0)).card - 1 := by
  let N := (Finset.Icc 1 n).filter (fun j ↦ ε j ≠ 0)
  have hmN : m ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmn⟩, hεm⟩
  have hsub : (Finset.Icc (m + 1) n).filter (fun j ↦ ε j ≠ 0) ⊆ N.erase m := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    have hr_icc := Finset.mem_Icc.mp hr'.1
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hr_icc.2⟩, hr'.2⟩⟩
  simpa [N, Finset.card_erase_of_mem hmN] using Finset.card_le_card hsub

/-- Upper-tail vanishing of `betaCoeff` induced by vanishing `alphaCoeff`: for `0 ≤ k ≤ n - 1`
and `ε_j ≥ 0` on `{1,…,n}`, if `α_n^{n-k} = 0` then `β_n^j = 0` for all `2n - k ≤ j ≤ 2n`. -/
theorem betaCoeff_eq_zero_of_alphaCoeff_eq_zero (ε ω κ : ℕ → ℝ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n - 1) (hε : ∀ j ∈ Finset.Icc 1 n, 0 ≤ ε j)
    (hα : alphaCoeff ε n (n - k) = 0) :
    ∀ j ∈ Finset.Icc (2 * n - k) (2 * n), betaCoeff ε ω κ n j = 0 := by
  classical
  have hvan := vanishing_count_of_alphaCoeff_eq_zero ε hn (by omega) (by omega) hε hα
  let Z : Finset ℕ := (Finset.Icc 1 n).filter (fun j ↦ ε j = 0)
  let N : Finset ℕ := (Finset.Icc 1 n).filter (fun j ↦ ε j ≠ 0)
  have hpart : Z.card + N.card = n := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n)
      (p := fun j ↦ ε j = 0)
    simpa [Z, N] using hsum
  have hZ_eq : Z.card = ((Finset.Icc 1 n).filter (fun j ↦ ε j = 0)).card := rfl
  have hN_card : N.card + k + 1 ≤ n := by
    have : n - (n - k) + 1 = k + 1 := by omega
    rw [this, ← hZ_eq] at hvan
    omega
  have hdeg_poly : (betaPoly ε ω κ n).natDegree ≤ 2 * n - k - 1 := by
    rw [betaPoly_eq_sum]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
      have hmn : m < n := Finset.mem_range.mp hm
      have hmul3 := Polynomial.natDegree_mul_le
          (p := Polynomial.C (κ m) * Polynomial.X ^ (n - m) *
            (1 + Polynomial.C (ε (m + 1) * ω (m + 1)) * Polynomial.X))
          (q := ∏ j ∈ Finset.Icc (m + 2) n, (1 + Polynomial.C (ε j) * Polynomial.X))
      have hmul2 := Polynomial.natDegree_mul_le
          (p := Polynomial.C (κ m) * Polynomial.X ^ (n - m))
          (q := 1 + Polynomial.C (ε (m + 1) * ω (m + 1)) * Polynomial.X)
      have hpow_le : (Polynomial.C (κ m) * Polynomial.X ^ (n - m)).natDegree ≤ n - m :=
        Polynomial.natDegree_C_mul_X_pow_le (κ m) (n - m)
      have hprod_le :
          (∏ j ∈ Finset.Icc (m + 2) n, (1 + Polynomial.C (ε j) * Polynomial.X)).natDegree ≤
            ((Finset.Icc (m + 2) n).filter (fun j ↦ ε j ≠ 0)).card :=
        natDegree_prod_one_add_mul_X_le ε _
      rcases eq_or_ne m 0 with rfl | hmpos
      · simp only [Nat.sub_zero, Nat.zero_add] at hmul3 hmul2 hpow_le hprod_le ⊢
        by_cases hε1 : ε 1 = 0
        · have hlin : (1 + Polynomial.C (ε 1 * ω 1) * Polynomial.X).natDegree = 0 := by
            simp [hε1]
          have hcard_le : ((Finset.Icc 2 n).filter (fun j ↦ ε j ≠ 0)).card ≤ N.card :=
            card_filter_icc_le_of_le ε (by omega)
          omega
        · have hcard_le : ((Finset.Icc 2 n).filter (fun j ↦ ε j ≠ 0)).card ≤ N.card - 1 :=
            card_filter_icc_erase_le ε le_rfl hn hε1
          have hN_pos : 1 ≤ N.card :=
            Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, hε1⟩⟩
          have hlin_le : (1 + Polynomial.C (ε 1 * ω 1) * Polynomial.X).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_add_le _ _).trans ?_
            simpa using Polynomial.natDegree_C_mul_X_pow_le (ε 1 * ω 1) 1
          omega
      · have hlin_le :
            (1 + Polynomial.C (ε (m + 1) * ω (m + 1)) * Polynomial.X).natDegree ≤ 1 := by
          refine (Polynomial.natDegree_add_le _ _).trans ?_
          simpa using Polynomial.natDegree_C_mul_X_pow_le (ε (m + 1) * ω (m + 1)) 1
        have hcard_le : ((Finset.Icc (m + 2) n).filter (fun j ↦ ε j ≠ 0)).card ≤ N.card :=
          card_filter_icc_le_of_le ε (by omega)
        omega
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
      have hm_icc := Finset.mem_Icc.mp hm
      by_cases hεm : ε m = 0
      · simp [hεm]
      · have hcard_le :
            ((Finset.Icc (m + 1) n).filter (fun j ↦ ε j ≠ 0)).card ≤ N.card - 1 :=
          card_filter_icc_erase_le ε hm_icc.1 hm_icc.2 hεm
        have hN_pos : 1 ≤ N.card :=
          Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hεm⟩⟩
        have hmul := Polynomial.natDegree_mul_le
            (p := Polynomial.C (κ m * ε m) * Polynomial.X ^ (n - m + 1))
            (q := ∏ j ∈ Finset.Icc (m + 1) n, (1 + Polynomial.C (ε j) * Polynomial.X))
        have hpow_le : (Polynomial.C (κ m * ε m) * Polynomial.X ^ (n - m + 1)).natDegree ≤
            n - m + 1 :=
          Polynomial.natDegree_C_mul_X_pow_le (κ m * ε m) (n - m + 1)
        have hprod_le :
            (∏ j ∈ Finset.Icc (m + 1) n, (1 + Polynomial.C (ε j) * Polynomial.X)).natDegree ≤
              ((Finset.Icc (m + 1) n).filter (fun j ↦ ε j ≠ 0)).card :=
          natDegree_prod_one_add_mul_X_le ε _
        omega
  intro j hj
  have hj_icc := Finset.mem_Icc.mp hj
  rw [← betaPoly_coeff]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-! ### 4. Concrete Positive and Sharpness Witnesses -/

private lemma fin4_icc13_pos (v : Fin 4 → ℝ) (h1 : 0 < v 1) (h2 : 0 < v 2) (h3 : 0 < v 3) :
    ∀ j ∈ Finset.Icc 1 3, 0 < if h : j < 4 then v ⟨j, h⟩ else 0 := by
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj3⟩
  interval_cases j <;> simpa using ‹_›

private lemma fin4_icc13_nonneg (v : Fin 4 → ℝ) (h1 : 0 ≤ v 1) (h2 : 0 ≤ v 2) (h3 : 0 ≤ v 3) :
    ∀ j ∈ Finset.Icc 1 3, 0 ≤ if h : j < 4 then v ⟨j, h⟩ else 0 := by
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj3⟩
  interval_cases j <;> simpa using ‹_›

private lemma fin4_icc13_unit (v : Fin 4 → ℝ) (h1 : 0 ≤ v 1 ∧ v 1 < 1)
    (h2 : 0 ≤ v 2 ∧ v 2 < 1) (h3 : 0 ≤ v 3 ∧ v 3 < 1) :
    ∀ j ∈ Finset.Icc 1 3,
      (0 ≤ if h : j < 4 then v ⟨j, h⟩ else 0) ∧ (if h : j < 4 then v ⟨j, h⟩ else 0) < 1 := by
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj3⟩
  interval_cases j <;> simpa using ‹_›

private lemma fin4_le3_pos (v : Fin 4 → ℝ) (h0 : 0 < v 0) (h1 : 0 < v 1)
    (h2 : 0 < v 2) (h3 : 0 < v 3) :
    ∀ m ≤ 3, 0 < if h : m < 4 then v ⟨m, h⟩ else 0 := by
  intro m hm
  interval_cases m <;> simpa using ‹_›

/-- Non-degenerate order-3 witness: for `ε = ![0, 1, 2, 3]`, `ω = ![0, 1/2, 1/3, 1/4]`, and
`κ = ![1, 1/2, 1/3, 1/4]`, all parameters lie in the positive regime and every `α_3^i`
(`1 ≤ i ≤ 3`) and `β_3^j` (`1 ≤ j ≤ 6`) is strictly positive. -/
theorem witness_order_three_pos :
    let ε : ℕ → ℝ := fun j ↦ if h : j < 4 then (![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j, h⟩ else 0
    let ω : ℕ → ℝ :=
      fun j ↦ if h : j < 4 then (![0, 1 / 2, 1 / 3, 1 / 4] : Fin 4 → ℝ) ⟨j, h⟩ else 0
    let κ : ℕ → ℝ :=
      fun m ↦ if h : m < 4 then (![1, 1 / 2, 1 / 3, 1 / 4] : Fin 4 → ℝ) ⟨m, h⟩ else 0
    (∀ j ∈ Finset.Icc 1 3, 0 < ε j) ∧
    (∀ j ∈ Finset.Icc 1 3, 0 ≤ ω j ∧ ω j < 1) ∧
    (∀ m ≤ 3, 0 < κ m) ∧
    alphaCoeff ε 3 1 = 6 ∧ alphaCoeff ε 3 2 = 11 ∧ alphaCoeff ε 3 3 = 6 ∧
    betaCoeff ε ω κ 3 1 = 13 / 12 ∧ betaCoeff ε ω κ 3 2 = 17 / 12 ∧
    betaCoeff ε ω κ 3 3 = 16 / 3 ∧ betaCoeff ε ω κ 3 4 = 9 ∧
    betaCoeff ε ω κ 3 5 = 23 / 2 ∧ betaCoeff ε ω κ 3 6 = 3 ∧
    (∀ i ∈ Finset.Icc 1 3, 0 < alphaCoeff ε 3 i) ∧
    (∀ i ∈ Finset.Icc 1 6, 0 < betaCoeff ε ω κ 3 i) := by
  intro ε ω κ
  have hε : ∀ j ∈ Finset.Icc 1 3, 0 < ε j :=
    fin4_icc13_pos _ (by simp) (by simp) (by simp)
  have hω : ∀ j ∈ Finset.Icc 1 3, 0 ≤ ω j ∧ ω j < 1 :=
    fin4_icc13_unit _ (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  have hκ : ∀ m ≤ 3, 0 < κ m :=
    fin4_le3_pos _ (by simp) (by simp) (by simp) (by simp)
  have ha1 : alphaCoeff ε 3 1 = 6 := by
    rw [alphaCoeff_succ_one ε (by omega), alphaCoeff_two_one]
    simp [ε]; norm_num
  have ha2 : alphaCoeff ε 3 2 = 11 := by
    rw [alphaCoeff_succ_inner ε (by omega) (by omega), alphaCoeff_two_one, alphaCoeff_two_two]
    simp [ε]; norm_num
  have ha3 : alphaCoeff ε 3 3 = 6 := by
    rw [alphaCoeff_succ_top ε (by omega), alphaCoeff_two_two]
    simp [ε]; norm_num
  have hb1 : betaCoeff ε ω κ 3 1 = 13 / 12 := by
    rw [betaCoeff_succ_one]
    simp [ε, κ]; norm_num
  have hb2 : betaCoeff ε ω κ 3 2 = 17 / 12 := by
    rw [betaCoeff_succ_two, betaCoeff_two_one]
    simp [ε, ω, κ]; norm_num
  have hb3 : betaCoeff ε ω κ 3 3 = 16 / 3 := by
    rw [betaCoeff_succ_inner ε ω κ (by omega) (by omega), betaCoeff_two_one, betaCoeff_two_two]
    simp [ε, ω, κ]; norm_num
  have hb4 : betaCoeff ε ω κ 3 4 = 9 := by
    rw [betaCoeff_succ_inner ε ω κ (by omega) (by omega), betaCoeff_two_two, betaCoeff_two_three]
    simp [ε, ω, κ]; norm_num
  have hb5 : betaCoeff ε ω κ 3 5 = 23 / 2 := by
    rw [betaCoeff_succ_inner ε ω κ (by omega) (by omega), betaCoeff_two_three, betaCoeff_two_four]
    simp [ε, ω, κ]; norm_num
  have hb6 : betaCoeff ε ω κ 3 6 = 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, betaCoeff_succ_top ε ω κ (n := 2) (by omega),
      show (2 * 2 : ℕ) = 4 from rfl, betaCoeff_two_four]
    simp [ε, ω, κ]
  refine ⟨hε, hω, hκ, ha1, ha2, ha3, hb1, hb2, hb3, hb4, hb5, hb6, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi3⟩
    interval_cases i <;> linarith
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi6⟩
    interval_cases i <;> linarith

/-- Sharpness witness for `ω_1 = 0`: when `ω_1 = 0`, `ω_j ∈ [0, 1)`, `ε_j > 0`, and `κ_m > 0`,
we still have `β_3^i > 0` for `1 ≤ i ≤ 5`, while `β_3^6 = 0`. -/
theorem witness_sharp_omega_one_zero :
    let ε : ℕ → ℝ := fun j ↦ if h : j < 4 then (![0, 1, 2, 3] : Fin 4 → ℝ) ⟨j, h⟩ else 0
    let ω : ℕ → ℝ := fun j ↦ if h : j < 4 then (![0, 0, 1 / 3, 1 / 4] : Fin 4 → ℝ) ⟨j, h⟩ else 0
    let κ : ℕ → ℝ :=
      fun m ↦ if h : m < 4 then (![1, 1 / 2, 1 / 3, 1 / 4] : Fin 4 → ℝ) ⟨m, h⟩ else 0
    (∀ j ∈ Finset.Icc 1 3, 0 < ε j) ∧
    (∀ j ∈ Finset.Icc 1 3, 0 ≤ ω j ∧ ω j < 1) ∧
    (∀ m ≤ 3, 0 < κ m) ∧
    (∀ i ∈ Finset.Icc 1 5, 0 < betaCoeff ε ω κ 3 i) ∧
    betaCoeff ε ω κ 3 6 = 0 := by
  intro ε ω κ
  have hε : ∀ j ∈ Finset.Icc 1 3, 0 < ε j :=
    fin4_icc13_pos _ (by simp) (by simp) (by simp)
  have hω : ∀ j ∈ Finset.Icc 1 3, 0 ≤ ω j ∧ ω j < 1 :=
    fin4_icc13_unit _ (by simp) (by simp; norm_num) (by simp; norm_num)
  have hκ : ∀ m ≤ 3, 0 < κ m :=
    fin4_le3_pos _ (by simp) (by simp) (by simp) (by simp)
  have hb4 : betaCoeff ε ω κ 3 4 = 17 / 2 := by
    rw [betaCoeff_succ_inner ε ω κ (by omega) (by omega), betaCoeff_two_two, betaCoeff_two_three]
    simp [ε, ω, κ]; norm_num
  have hb5 : betaCoeff ε ω κ 3 5 = 9 := by
    rw [betaCoeff_succ_inner ε ω κ (by omega) (by omega), betaCoeff_two_three, betaCoeff_two_four]
    simp [ε, ω, κ]; norm_num
  have hb6 : betaCoeff ε ω κ 3 6 = 0 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, betaCoeff_top_eq ε ω κ (n := 3) (by omega)]
    simp [ω]
  refine ⟨hε, hω, hκ, ?_, hb6⟩
  intro i hi
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hi5⟩
  have hle3 := betaCoeff_pos_of_le ε ω κ (by omega) (fun j hj ↦ (hε j hj).le)
    (fun j hj ↦ (hω j hj).1) (fun m hm ↦ hκ m (by omega)) (hκ 3 le_rfl).le
  interval_cases i
  · exact hle3 1 (by simp)
  · exact hle3 2 (by simp)
  · exact hle3 3 (by simp)
  · linarith
  · linarith

/-- Sharpness witness for `ε_2 = 0`: when `ε_2 = 0` with `ε_1, ε_3 > 0`, `ω_j ∈ [0, 1)`, `ω_1 > 0`,
and `κ_m > 0`, we have `α_3^2 = 3 > 0`, `α_3^3 = 0`, `β_3^5 = 3 / 2 > 0`, and `β_3^6 = 0`. -/
theorem witness_sharp_eps_two_zero :
    let ε : ℕ → ℝ := fun j ↦ if h : j < 4 then (![0, 1, 0, 3] : Fin 4 → ℝ) ⟨j, h⟩ else 0
    let ω : ℕ → ℝ :=
      fun j ↦ if h : j < 4 then (![0, 1 / 2, 1 / 3, 1 / 4] : Fin 4 → ℝ) ⟨j, h⟩ else 0
    let κ : ℕ → ℝ :=
      fun m ↦ if h : m < 4 then (![1, 1 / 2, 1 / 3, 1 / 4] : Fin 4 → ℝ) ⟨m, h⟩ else 0
    (∀ j ∈ Finset.Icc 1 3, 0 ≤ ε j) ∧
    (∀ j ∈ Finset.Icc 1 3, 0 ≤ ω j ∧ ω j < 1) ∧
    0 < ω 1 ∧ (∀ m ≤ 3, 0 < κ m) ∧
    alphaCoeff ε 3 2 = 3 ∧ alphaCoeff ε 3 3 = 0 ∧
    betaCoeff ε ω κ 3 5 = 3 / 2 ∧ betaCoeff ε ω κ 3 6 = 0 := by
  intro ε ω κ
  have hε : ∀ j ∈ Finset.Icc 1 3, 0 ≤ ε j :=
    fin4_icc13_nonneg _ (by simp) (by simp) (by simp)
  have hω : ∀ j ∈ Finset.Icc 1 3, 0 ≤ ω j ∧ ω j < 1 :=
    fin4_icc13_unit _ (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  have hω1 : 0 < ω 1 := by simp [ω]
  have hκ : ∀ m ≤ 3, 0 < κ m :=
    fin4_le3_pos _ (by simp) (by simp) (by simp) (by simp)
  have ha2 : alphaCoeff ε 3 2 = 3 := by
    rw [alphaCoeff_succ_inner ε (by omega) (by omega), alphaCoeff_two_one, alphaCoeff_two_two]
    simp [ε]
  have ha3 : alphaCoeff ε 3 3 = 0 := by
    rw [alphaCoeff_succ_top ε (by omega), alphaCoeff_two_two]
    simp [ε]
  have hb5 : betaCoeff ε ω κ 3 5 = 3 / 2 := by
    rw [betaCoeff_succ_inner ε ω κ (by omega) (by omega), betaCoeff_two_three, betaCoeff_two_four]
    simp [ε, ω, κ]; norm_num
  have hb6 : betaCoeff ε ω κ 3 6 = 0 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, betaCoeff_top_eq ε ω κ (n := 3) (by omega)]
    have hprod : ∏ j ∈ Finset.Icc 1 3, ε j = 0 :=
      Finset.prod_eq_zero (i := 2) (by simp) (by simp [ε])
    rw [hprod, mul_zero]
  exact ⟨hε, hω, hω1, hκ, ha2, ha3, hb5, hb6⟩

/-- Sharpness witness for `n = 3, k = 1`: when `ε = ![0, 1, 0, 0]`, `ω ∈ [0, 1)`, and `κ > 0`,
`α_3^2 = 0` forces `β_3^5 = β_3^6 = 0` while `β_3^4 = 1 / 2 > 0`. -/
theorem witness_sharp_alpha_three_two_zero :
    let ε : ℕ → ℝ := fun j ↦ if h : j < 4 then (![0, 1, 0, 0] : Fin 4 → ℝ) ⟨j, h⟩ else 0
    let ω : ℕ → ℝ :=
      fun j ↦ if h : j < 4 then (![0, 1 / 2, 1 / 3, 1 / 4] : Fin 4 → ℝ) ⟨j, h⟩ else 0
    let κ : ℕ → ℝ :=
      fun m ↦ if h : m < 4 then (![1, 1 / 2, 1 / 3, 1 / 4] : Fin 4 → ℝ) ⟨m, h⟩ else 0
    (∀ j ∈ Finset.Icc 1 3, 0 ≤ ε j) ∧
    (∀ j ∈ Finset.Icc 1 3, 0 ≤ ω j ∧ ω j < 1) ∧
    (∀ m ≤ 3, 0 < κ m) ∧
    alphaCoeff ε 3 2 = 0 ∧
    betaCoeff ε ω κ 3 4 = 1 / 2 ∧
    betaCoeff ε ω κ 3 5 = 0 ∧
    betaCoeff ε ω κ 3 6 = 0 := by
  intro ε ω κ
  have hε : ∀ j ∈ Finset.Icc 1 3, 0 ≤ ε j :=
    fin4_icc13_nonneg _ (by simp) (by simp) (by simp)
  have hω : ∀ j ∈ Finset.Icc 1 3, 0 ≤ ω j ∧ ω j < 1 :=
    fin4_icc13_unit _ (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  have hκ : ∀ m ≤ 3, 0 < κ m :=
    fin4_le3_pos _ (by simp) (by simp) (by simp) (by simp)
  have ha2 : alphaCoeff ε 3 2 = 0 := by
    rw [alphaCoeff_succ_inner ε (by omega) (by omega), alphaCoeff_two_one, alphaCoeff_two_two]
    simp [ε]
  have hvan := betaCoeff_eq_zero_of_alphaCoeff_eq_zero ε ω κ (n := 3) (k := 1)
    (by omega) (by omega) hε ha2
  have hb4 : betaCoeff ε ω κ 3 4 = 1 / 2 := by
    rw [betaCoeff_succ_inner ε ω κ (by omega) (by omega), betaCoeff_two_two, betaCoeff_two_three]
    simp [ε, ω, κ]
  exact ⟨hε, hω, hκ, ha2, hb4, hvan 5 (by simp), hvan 6 (by simp)⟩

end HeatConduction

end Papers.arxiv_2207_01428
