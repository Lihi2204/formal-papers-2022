module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Nohrouzian, Anatoliy Malyarenko,
   Ying Ni, "Constructing Trinomial Models Based on Cubature Method on Wiener Space:
   Applications to Pricing Financial Derivatives", arXiv:2204.10692 (v1),
   https://arxiv.org/abs/2204.10692. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cubature Recombining Trinomial Tree and Lattice Combinatorics

This module formalizes the recombining trinomial tree construction and path-lattice combinatorics
from Sections 3, 4, and 6 of Hossein Nohrouzian, Anatoliy Malyarenko, and Ying Ni,
"Constructing Trinomial Models Based on Cubature Method on Wiener Space: Applications to Pricing
Financial Derivatives" (`arXiv:2204.10692v1`):

1. **Log-increments, multiplicative factors, step probabilities, and Proposition 1**:
   general `c`-parameterized log-increments (`trinomialUpLog`, `trinomialMidLog`,
   `trinomialDownLog`), multiplicative factors (`trinomialUpFactor`, `trinomialMidFactor`,
   `trinomialDownFactor`), step weights (`trinomialUpProb`, `trinomialMidProb`,
   `trinomialDownProb`), probability normalization (`trinomialUpProb_add_mid_add_down`), strict
   ordering (`0 < d₀ < m₀ < u₀` for `σ, h, c > 0`), the recombination identities
   `u₀ * d₀ = m₀ ^ 2`, `m₀ = Real.sqrt (u₀ * d₀)`, and `m = (u + d) / 2`
   (`trinomial_recombining`), and exact single-step log-return mean and variance matching.
2. **Recombining node lattice, path counts, and multinomial combinatorics**:
   step tags `stepDown`, `stepMid`, `stepUp` on `Fin 3`, path step counts `wordDownCount`,
   `wordMidCount`, `wordUpCount` on `Fin n → Fin 3`, recombining node prices
   `trinomialNodePrice`, one-step upward/middle/downward transitions, path-to-node recombination
   (`pow_wordCount_eq_trinomialNodePrice`, `trinomialPathPrice_eq_trinomialNodePrice`), closed-form
   exponential lattice prices (`trinomialNodePrice_eq_exp`), strict monotonicity across the
   `2 * n + 1` terminal nodes (`strictMonoOn_trinomialNodePrice`,
   `injective_trinomialNodePrice_fin`), multinomial path-weight expansion (`sum_wordProb_eq_one`,
   `card_words_with_counts`, `sum_trinomialCoeff_eq_three_pow`, `card_trinomialTriples`), and the
   explicit three-step recombination identities at nodes `(3, 4)` and `(3, 3)`.

## Main declarations

* `Papers.arxiv_2204_10692.trinomialUpLog`, `Papers.arxiv_2204_10692.trinomialMidLog`,
  `Papers.arxiv_2204_10692.trinomialDownLog`, `Papers.arxiv_2204_10692.trinomialUpFactor`,
  `Papers.arxiv_2204_10692.trinomialMidFactor`,
  `Papers.arxiv_2204_10692.trinomialDownFactor`,
  `Papers.arxiv_2204_10692.trinomialUpProb`, `Papers.arxiv_2204_10692.trinomialMidProb`,
  `Papers.arxiv_2204_10692.trinomialDownProb`: cubature trinomial parameters.
* `Papers.arxiv_2204_10692.trinomialUpFactor_mul_trinomialDownFactor`,
  `Papers.arxiv_2204_10692.trinomialMidFactor_eq_sqrt`,
  `Papers.arxiv_2204_10692.trinomialMidLog_eq_avg`,
  `Papers.arxiv_2204_10692.trinomial_recombining`: Proposition 1 recombination identities.
* `Papers.arxiv_2204_10692.wordDownCount`, `Papers.arxiv_2204_10692.wordMidCount`,
  `Papers.arxiv_2204_10692.wordUpCount`, `Papers.arxiv_2204_10692.trinomialNodePrice`,
  `Papers.arxiv_2204_10692.trinomialNodePrice_step_up`,
  `Papers.arxiv_2204_10692.trinomialNodePrice_step_mid`,
  `Papers.arxiv_2204_10692.trinomialNodePrice_step_down`,
  `Papers.arxiv_2204_10692.pow_wordCount_eq_trinomialNodePrice`,
  `Papers.arxiv_2204_10692.trinomialNodePrice_eq_exp`,
  `Papers.arxiv_2204_10692.strictMonoOn_trinomialNodePrice`,
  `Papers.arxiv_2204_10692.injective_trinomialNodePrice_fin`: recombining lattice geometry.
* `Papers.arxiv_2204_10692.wordProb`, `Papers.arxiv_2204_10692.sum_wordProb_eq_one`,
  `Papers.arxiv_2204_10692.trinomialTriples`,
  `Papers.arxiv_2204_10692.card_words_with_counts`,
  `Papers.arxiv_2204_10692.sum_trinomialCoeff_eq_three_pow`,
  `Papers.arxiv_2204_10692.card_trinomialTriples`: trinomial expansion and path counts.

## Source correspondence

* Section 3, Figure 1, `\eqref{eq:umd}`, and Proposition 1 in
  `Nohrouzianetal.tex`:
  `trinomialUpLog`, `trinomialMidLog`, `trinomialDownLog`, `trinomialUpFactor`,
  `trinomialMidFactor`, `trinomialDownFactor`, `trinomialUpFactor_mul_trinomialDownFactor`,
  `trinomialMidFactor_eq_sqrt`, `trinomialMidLog_eq_avg`, `trinomial_recombining`,
  `trinomialNodePrice`, `trinomialNodePrice_step_up`, `trinomialNodePrice_step_mid`,
  `trinomialNodePrice_step_down`, `pow_wordCount_eq_trinomialNodePrice`,
  `sum_trinomialCoeff_eq_three_pow`, `card_trinomialTriples`,
  `fig1_node_3_4_recombine`, `fig1_node_3_3_recombine`.
* Section 4 (`\eqref{mu}`, `\eqref{sigma}`, `\eqref{eq:iterated}`):
  `trinomialStepLogMean_eq`, `trinomialStepLogVar_eq`, `trinomialNodePrice_eq_exp`.
* Section 6 (`c`-parameterized extension):
  `trinomialUpProb`, `trinomialMidProb`, `trinomialDownProb`,
  `trinomialUpProb_add_mid_add_down`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10692

open Finset
open scoped BigOperators

/-! ### Log-increments, multiplicative factors, step probabilities, and Proposition 1 -/

section ParametersAndRecombination

/-- Upward logarithmic step increment `(r - σ ^ 2 / 2) * h + σ * Real.sqrt (c * h)`. -/
noncomputable def trinomialUpLog (r σ h c : ℝ) : ℝ :=
  (r - σ ^ 2 / 2) * h + σ * Real.sqrt (c * h)

/-- Definitional formula for `trinomialUpLog`. -/
@[grind =]
theorem trinomialUpLog_def (r σ h c : ℝ) :
    trinomialUpLog r σ h c = (r - σ ^ 2 / 2) * h + σ * Real.sqrt (c * h) := by rfl

/-- Middle logarithmic step increment `(r - σ ^ 2 / 2) * h`. -/
noncomputable def trinomialMidLog (r σ h : ℝ) : ℝ := (r - σ ^ 2 / 2) * h

/-- Definitional formula for `trinomialMidLog`. -/
@[grind =]
theorem trinomialMidLog_def (r σ h : ℝ) : trinomialMidLog r σ h = (r - σ ^ 2 / 2) * h := by rfl

/-- Downward logarithmic step increment `(r - σ ^ 2 / 2) * h - σ * Real.sqrt (c * h)`. -/
noncomputable def trinomialDownLog (r σ h c : ℝ) : ℝ :=
  (r - σ ^ 2 / 2) * h - σ * Real.sqrt (c * h)

/-- Definitional formula for `trinomialDownLog`. -/
@[grind =]
theorem trinomialDownLog_def (r σ h c : ℝ) :
    trinomialDownLog r σ h c = (r - σ ^ 2 / 2) * h - σ * Real.sqrt (c * h) := by rfl

/-- Upward multiplicative step factor `Real.exp (trinomialUpLog r σ h c)`. -/
noncomputable def trinomialUpFactor (r σ h c : ℝ) : ℝ := Real.exp (trinomialUpLog r σ h c)

/-- Definitional formula for `trinomialUpFactor`. -/
@[grind =]
theorem trinomialUpFactor_def (r σ h c : ℝ) :
    trinomialUpFactor r σ h c = Real.exp (trinomialUpLog r σ h c) := by rfl

/-- Middle multiplicative step factor `Real.exp (trinomialMidLog r σ h)`. -/
noncomputable def trinomialMidFactor (r σ h : ℝ) : ℝ := Real.exp (trinomialMidLog r σ h)

/-- Definitional formula for `trinomialMidFactor`. -/
@[grind =]
theorem trinomialMidFactor_def (r σ h : ℝ) :
    trinomialMidFactor r σ h = Real.exp (trinomialMidLog r σ h) := by rfl

/-- Downward multiplicative step factor `Real.exp (trinomialDownLog r σ h c)`. -/
noncomputable def trinomialDownFactor (r σ h c : ℝ) : ℝ := Real.exp (trinomialDownLog r σ h c)

/-- Definitional formula for `trinomialDownFactor`. -/
@[grind =]
theorem trinomialDownFactor_def (r σ h c : ℝ) :
    trinomialDownFactor r σ h c = Real.exp (trinomialDownLog r σ h c) := by rfl

/-- Single-step upward transition probability `1 / (2 * c)`. -/
noncomputable def trinomialUpProb (c : ℝ) : ℝ := 1 / (2 * c)

/-- Definitional formula for `trinomialUpProb`. -/
@[grind =]
theorem trinomialUpProb_def (c : ℝ) : trinomialUpProb c = 1 / (2 * c) := by rfl

/-- Single-step middle transition probability `1 - 1 / c`. -/
noncomputable def trinomialMidProb (c : ℝ) : ℝ := 1 - 1 / c

/-- Definitional formula for `trinomialMidProb`. -/
@[grind =]
theorem trinomialMidProb_def (c : ℝ) : trinomialMidProb c = 1 - 1 / c := by rfl

/-- Single-step downward transition probability `1 / (2 * c)`. -/
noncomputable def trinomialDownProb (c : ℝ) : ℝ := 1 / (2 * c)

/-- Definitional formula for `trinomialDownProb`. -/
@[grind =]
theorem trinomialDownProb_def (c : ℝ) : trinomialDownProb c = 1 / (2 * c) := by rfl

/-- For `1 ≤ c`, `trinomialUpProb c` is strictly positive. -/
theorem trinomialUpProb_pos {c : ℝ} (hc : 1 ≤ c) : 0 < trinomialUpProb c := by
  rw [trinomialUpProb_def]; positivity

/-- For `0 ≤ c`, `trinomialUpProb c` is nonnegative. -/
theorem trinomialUpProb_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ trinomialUpProb c := by
  rw [trinomialUpProb_def]; positivity

/-- For `1 ≤ c`, `trinomialMidProb c` is nonnegative. -/
theorem trinomialMidProb_nonneg {c : ℝ} (hc : 1 ≤ c) : 0 ≤ trinomialMidProb c := by
  rw [trinomialMidProb_def, sub_nonneg]; exact div_le_self zero_le_one hc

/-- For `1 < c`, `trinomialMidProb c` is strictly positive. -/
theorem trinomialMidProb_pos {c : ℝ} (hc : 1 < c) : 0 < trinomialMidProb c := by
  rw [trinomialMidProb_def, sub_pos]; exact (div_lt_one (zero_lt_one.trans hc)).mpr hc

/-- For `1 ≤ c`, `trinomialDownProb c` is strictly positive. -/
theorem trinomialDownProb_pos {c : ℝ} (hc : 1 ≤ c) : 0 < trinomialDownProb c := by
  rw [trinomialDownProb_def]; positivity

/-- For `0 ≤ c`, `trinomialDownProb c` is nonnegative. -/
theorem trinomialDownProb_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ trinomialDownProb c := by
  rw [trinomialDownProb_def]; positivity

/-- For `1 ≤ c`, `trinomialUpProb c ≤ 1`. -/
theorem trinomialUpProb_le_one {c : ℝ} (hc : 1 ≤ c) : trinomialUpProb c ≤ 1 := by
  rw [trinomialUpProb_def, div_le_one (by linarith)]; linarith

/-- For `0 ≤ c`, `trinomialMidProb c ≤ 1`. -/
theorem trinomialMidProb_le_one {c : ℝ} (hc : 0 ≤ c) : trinomialMidProb c ≤ 1 := by
  rw [trinomialMidProb_def, sub_le_self_iff]; positivity

/-- For `1 ≤ c`, `trinomialDownProb c ≤ 1`. -/
theorem trinomialDownProb_le_one {c : ℝ} (hc : 1 ≤ c) : trinomialDownProb c ≤ 1 :=
  trinomialUpProb_le_one hc

/-- For every nonzero `c : ℝ`, the three step probabilities sum to `1`. -/
theorem trinomialUpProb_add_mid_add_down {c : ℝ} (hc : c ≠ 0) :
    trinomialUpProb c + trinomialMidProb c + trinomialDownProb c = 1 := by
  simp only [trinomialUpProb_def, trinomialMidProb_def, trinomialDownProb_def]
  field_simp [hc]; ring

/-- For every `c ≥ 1`, the three step probabilities sum to `1`. -/
theorem trinomialUpProb_add_mid_add_down_of_one_le {c : ℝ} (hc : 1 ≤ c) :
    trinomialUpProb c + trinomialMidProb c + trinomialDownProb c = 1 :=
  trinomialUpProb_add_mid_add_down (by linarith)

/-- At `c = 3`, `trinomialUpProb 3 = 1 / 6`. -/
theorem trinomialUpProb_three : trinomialUpProb 3 = 1 / 6 := by norm_num [trinomialUpProb_def]

/-- At `c = 3`, `trinomialMidProb 3 = 2 / 3`. -/
theorem trinomialMidProb_three : trinomialMidProb 3 = 2 / 3 := by norm_num [trinomialMidProb_def]

/-- At `c = 3`, `trinomialDownProb 3 = 1 / 6`. -/
theorem trinomialDownProb_three : trinomialDownProb 3 = 1 / 6 := by norm_num [trinomialDownProb_def]

/-- Positivity of `trinomialDownFactor r σ h c`. -/
theorem trinomialDownFactor_pos (r σ h c : ℝ) : 0 < trinomialDownFactor r σ h c := Real.exp_pos _

/-- Positivity of `trinomialMidFactor r σ h`. -/
theorem trinomialMidFactor_pos (r σ h : ℝ) : 0 < trinomialMidFactor r σ h := Real.exp_pos _

/-- Positivity of `trinomialUpFactor r σ h c`. -/
theorem trinomialUpFactor_pos (r σ h c : ℝ) : 0 < trinomialUpFactor r σ h c := Real.exp_pos _

/-- When `0 < σ`, `0 < h`, and `0 < c`, `trinomialDownLog r σ h c < trinomialMidLog r σ h`. -/
theorem trinomialDownLog_lt_trinomialMidLog (r : ℝ) {σ h c : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hc : 0 < c) :
    trinomialDownLog r σ h c < trinomialMidLog r σ h := by
  simp only [trinomialDownLog_def, trinomialMidLog_def, sub_lt_self_iff]
  exact mul_pos hσ (Real.sqrt_pos.mpr (mul_pos hc hh))

/-- When `0 < σ`, `0 < h`, and `0 < c`, `trinomialMidLog r σ h < trinomialUpLog r σ h c`. -/
theorem trinomialMidLog_lt_trinomialUpLog (r : ℝ) {σ h c : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hc : 0 < c) :
    trinomialMidLog r σ h < trinomialUpLog r σ h c := by
  simp only [trinomialMidLog_def, trinomialUpLog_def, lt_add_iff_pos_right]
  exact mul_pos hσ (Real.sqrt_pos.mpr (mul_pos hc hh))

/-- When `0 < σ`, `0 < h`, and `0 < c`, `trinomialDownFactor r σ h c < trinomialMidFactor r σ h`. -/
theorem trinomialDownFactor_lt_trinomialMidFactor (r : ℝ) {σ h c : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hc : 0 < c) :
    trinomialDownFactor r σ h c < trinomialMidFactor r σ h :=
  Real.exp_strictMono (trinomialDownLog_lt_trinomialMidLog r hσ hh hc)

/-- When `0 < σ`, `0 < h`, and `0 < c`, `trinomialMidFactor r σ h < trinomialUpFactor r σ h c`. -/
theorem trinomialMidFactor_lt_trinomialUpFactor (r : ℝ) {σ h c : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hc : 0 < c) :
    trinomialMidFactor r σ h < trinomialUpFactor r σ h c :=
  Real.exp_strictMono (trinomialMidLog_lt_trinomialUpLog r hσ hh hc)

/-- Multiplicative recombination identity `u₀ * d₀ = m₀ ^ 2` for all `r, σ, h, c : ℝ`. -/
theorem trinomialUpFactor_mul_trinomialDownFactor (r σ h c : ℝ) :
    trinomialUpFactor r σ h c * trinomialDownFactor r σ h c =
      trinomialMidFactor r σ h ^ 2 := by
  rw [trinomialUpFactor_def, trinomialDownFactor_def, trinomialMidFactor_def,
    ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  simp only [trinomialUpLog_def, trinomialMidLog_def, trinomialDownLog_def, Nat.cast_ofNat]
  ring

/-- Geometric-mean recombination identity `m₀ = Real.sqrt (u₀ * d₀)` for all `r, σ, h, c : ℝ`. -/
theorem trinomialMidFactor_eq_sqrt (r σ h c : ℝ) :
    trinomialMidFactor r σ h =
      Real.sqrt (trinomialUpFactor r σ h c * trinomialDownFactor r σ h c) := by
  rw [trinomialUpFactor_mul_trinomialDownFactor, Real.sqrt_sq (trinomialMidFactor_pos r σ h).le]

/-- Arithmetic-mean log-recombination identity `m = (u + d) / 2` for all `r, σ, h, c : ℝ`. -/
theorem trinomialMidLog_eq_avg (r σ h c : ℝ) :
    trinomialMidLog r σ h =
      (trinomialUpLog r σ h c + trinomialDownLog r σ h c) / 2 := by
  simp only [trinomialUpLog_def, trinomialMidLog_def, trinomialDownLog_def]; ring

/-- Combined recombination identities for the `c`-parameterized cubature trinomial tree. -/
theorem trinomial_recombining (r σ h c : ℝ) :
    trinomialUpFactor r σ h c * trinomialDownFactor r σ h c = trinomialMidFactor r σ h ^ 2 ∧
      trinomialMidFactor r σ h =
        Real.sqrt (trinomialUpFactor r σ h c * trinomialDownFactor r σ h c) ∧
      trinomialMidLog r σ h =
        (trinomialUpLog r σ h c + trinomialDownLog r σ h c) / 2 :=
  ⟨trinomialUpFactor_mul_trinomialDownFactor r σ h c,
    trinomialMidFactor_eq_sqrt r σ h c,
    trinomialMidLog_eq_avg r σ h c⟩

/-- Single-step log-return expectation equals `(r - σ ^ 2 / 2) * h`. -/
theorem trinomialStepLogMean_eq (r σ h c : ℝ) :
    (trinomialUpLog r σ h c + trinomialDownLog r σ h c) / 2 +
        (trinomialUpLog r σ h c - trinomialDownLog r σ h c) *
          (trinomialUpProb c - trinomialDownProb c) / 2 =
      (r - σ ^ 2 / 2) * h := by
  simp only [trinomialUpLog_def, trinomialDownLog_def, trinomialUpProb_def,
    trinomialDownProb_def]
  ring

/-- Single-step log-return variance equals `σ ^ 2 * h` whenever `0 ≤ h` and `0 < c`. -/
theorem trinomialStepLogVar_eq (r σ : ℝ) {h c : ℝ} (hh : 0 ≤ h) (hc : 0 < c) :
    (trinomialUpProb c + trinomialDownProb c -
        (trinomialUpProb c - trinomialDownProb c) ^ 2) *
        (trinomialUpLog r σ h c - trinomialDownLog r σ h c) ^ 2 / 4 =
      σ ^ 2 * h := by
  simp only [trinomialUpLog_def, trinomialDownLog_def, trinomialUpProb_def,
    trinomialDownProb_def]
  have hsq : (Real.sqrt (c * h)) ^ 2 = c * h := Real.sq_sqrt (mul_nonneg hc.le hh)
  have hne : c ≠ 0 := hc.ne'
  calc
    (1 / (2 * c) + 1 / (2 * c) - (1 / (2 * c) - 1 / (2 * c)) ^ 2) *
        ((r - σ ^ 2 / 2) * h + σ * Real.sqrt (c * h) -
          ((r - σ ^ 2 / 2) * h - σ * Real.sqrt (c * h))) ^ 2 / 4
      = (1 / c) * (σ ^ 2 * (Real.sqrt (c * h)) ^ 2) := by field_simp [hne]; ring
    _ = (1 / c) * (σ ^ 2 * (c * h)) := by rw [hsq]
    _ = σ ^ 2 * h := by field_simp [hne]

end ParametersAndRecombination

/-! ### Recombining node lattice, path counts, and combinatorics -/

section LatticeAndCombinatorics

/-- Downward step tag `0 : Fin 3` on a trinomial path word. -/
@[expose] def stepDown : Fin 3 := 0

/-- Definitional formula for `stepDown`. -/
theorem stepDown_def : stepDown = 0 := by rfl

/-- Middle step tag `1 : Fin 3` on a trinomial path word. -/
@[expose] def stepMid : Fin 3 := 1

/-- Definitional formula for `stepMid`. -/
theorem stepMid_def : stepMid = 1 := by rfl

/-- Upward step tag `2 : Fin 3` on a trinomial path word. -/
@[expose] def stepUp : Fin 3 := 2

/-- Definitional formula for `stepUp`. -/
theorem stepUp_def : stepUp = 2 := by rfl

/-- Every element of `Fin 3` is `stepDown`, `stepMid`, or `stepUp`. -/
theorem fin3_eq_step (s : Fin 3) : s = stepDown ∨ s = stepMid ∨ s = stepUp := by
  fin_cases s <;> simp [stepDown_def, stepMid_def, stepUp_def]

/-- Number of steps in `w : Fin n → Fin 3` equal to `s : Fin 3`. -/
def wordStepCount {n : ℕ} (w : Fin n → Fin 3) (s : Fin 3) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ w i = s).card

/-- Definitional formula for `wordStepCount`. -/
@[grind =]
theorem wordStepCount_def {n : ℕ} (w : Fin n → Fin 3) (s : Fin 3) :
    wordStepCount w s = (Finset.univ.filter fun i : Fin n ↦ w i = s).card := by rfl

/-- Number of downward steps (`stepDown`) in a trinomial word `w : Fin n → Fin 3`. -/
def wordDownCount {n : ℕ} (w : Fin n → Fin 3) : ℕ := wordStepCount w stepDown

/-- Definitional formula for `wordDownCount`. -/
@[grind =]
theorem wordDownCount_def {n : ℕ} (w : Fin n → Fin 3) :
    wordDownCount w = wordStepCount w stepDown := by rfl

/-- Number of middle steps (`stepMid`) in a trinomial word `w : Fin n → Fin 3`. -/
def wordMidCount {n : ℕ} (w : Fin n → Fin 3) : ℕ := wordStepCount w stepMid

/-- Definitional formula for `wordMidCount`. -/
@[grind =]
theorem wordMidCount_def {n : ℕ} (w : Fin n → Fin 3) :
    wordMidCount w = wordStepCount w stepMid := by rfl

/-- Number of upward steps (`stepUp`) in a trinomial word `w : Fin n → Fin 3`. -/
def wordUpCount {n : ℕ} (w : Fin n → Fin 3) : ℕ := wordStepCount w stepUp

/-- Definitional formula for `wordUpCount`. -/
@[grind =]
theorem wordUpCount_def {n : ℕ} (w : Fin n → Fin 3) :
    wordUpCount w = wordStepCount w stepUp := by rfl

/-- The three step counts of any word `w : Fin n → Fin 3` sum to `n`. -/
theorem sum_wordStepCount {n : ℕ} (w : Fin n → Fin 3) :
    ∑ s : Fin 3, wordStepCount w s = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := w) (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin 3))) (fun i _ ↦ Finset.mem_univ (w i))
  simpa [wordStepCount_def] using h.symm

/-- For every trinomial word `w : Fin n → Fin 3`,
`wordUpCount w + wordMidCount w + wordDownCount w = n`. -/
theorem wordUpCount_add_mid_add_down {n : ℕ} (w : Fin n → Fin 3) :
    wordUpCount w + wordMidCount w + wordDownCount w = n := by
  have h := sum_wordStepCount w
  rw [Fin.sum_univ_three] at h
  simp only [wordUpCount_def, wordMidCount_def, wordDownCount_def, stepUp_def, stepMid_def,
    stepDown_def]
  omega

/-- Upper bound `wordDownCount w ≤ n`. -/
theorem wordDownCount_le {n : ℕ} (w : Fin n → Fin 3) : wordDownCount w ≤ n := by
  have h := wordUpCount_add_mid_add_down w; omega

/-- Upper bound `wordMidCount w ≤ n`. -/
theorem wordMidCount_le {n : ℕ} (w : Fin n → Fin 3) : wordMidCount w ≤ n := by
  have h := wordUpCount_add_mid_add_down w; omega

/-- Upper bound `wordUpCount w ≤ n`. -/
theorem wordUpCount_le {n : ℕ} (w : Fin n → Fin 3) : wordUpCount w ≤ n := by
  have h := wordUpCount_add_mid_add_down w; omega

/-- Single-step multiplicative return factor for a step tag `s : Fin 3`. -/
noncomputable def trinomialStepFactor (u₀ m₀ d₀ : ℝ) (s : Fin 3) : ℝ :=
  if s = stepUp then u₀ else if s = stepMid then m₀ else d₀

/-- Definitional formula for `trinomialStepFactor`. -/
theorem trinomialStepFactor_def (u₀ m₀ d₀ : ℝ) (s : Fin 3) :
    trinomialStepFactor u₀ m₀ d₀ s =
      if s = stepUp then u₀ else if s = stepMid then m₀ else d₀ := by rfl

/-- Evaluation of `trinomialStepFactor` on `stepDown`. -/
@[simp, grind =]
theorem trinomialStepFactor_down (u₀ m₀ d₀ : ℝ) : trinomialStepFactor u₀ m₀ d₀ stepDown = d₀ := by
  rfl

/-- Evaluation of `trinomialStepFactor` on `stepMid`. -/
@[simp, grind =]
theorem trinomialStepFactor_mid (u₀ m₀ d₀ : ℝ) : trinomialStepFactor u₀ m₀ d₀ stepMid = m₀ := by rfl

/-- Evaluation of `trinomialStepFactor` on `stepUp`. -/
@[simp, grind =]
theorem trinomialStepFactor_up (u₀ m₀ d₀ : ℝ) : trinomialStepFactor u₀ m₀ d₀ stepUp = u₀ := by rfl

/-- Pathwise terminal asset price `S₀ * ∏ i, trinomialStepFactor u₀ m₀ d₀ (w i)` along a word
`w : Fin n → Fin 3`. -/
noncomputable def trinomialPathPrice (S₀ u₀ m₀ d₀ : ℝ) {n : ℕ} (w : Fin n → Fin 3) : ℝ :=
  S₀ * ∏ i : Fin n, trinomialStepFactor u₀ m₀ d₀ (w i)

/-- Definitional formula for `trinomialPathPrice`. -/
@[grind =]
theorem trinomialPathPrice_def (S₀ u₀ m₀ d₀ : ℝ) {n : ℕ} (w : Fin n → Fin 3) :
    trinomialPathPrice S₀ u₀ m₀ d₀ w =
      S₀ * ∏ i : Fin n, trinomialStepFactor u₀ m₀ d₀ (w i) := by
  rfl

/-- Product over a trinomial word `w : Fin n → Fin 3` factors by the three step counts. -/
theorem prod_word_eq_pow {R : Type*} [CommMonoid R] (f : Fin 3 → R) {n : ℕ}
    (w : Fin n → Fin 3) :
    ∏ i : Fin n, f (w i) =
      f stepUp ^ wordUpCount w * f stepMid ^ wordMidCount w * f stepDown ^ wordDownCount w := by
  have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin 3))) (g := w) (f := fun i ↦ f (w i))
    (fun i _ ↦ Finset.mem_univ (w i))
  have hcongr : (∏ s ∈ (Finset.univ : Finset (Fin 3)),
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ w i = s), f (w i)) =
      ∏ s : Fin 3, f s ^ wordStepCount w s := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    have hconst : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ w i = s), f (w i)) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ w i = s), f s :=
      Finset.prod_congr rfl fun i hi ↦ congrArg f (Finset.mem_filter.mp hi).2
    rw [hconst, Finset.prod_const, ← wordStepCount_def w s]
  rw [← hfib, hcongr, Fin.prod_univ_three]
  simp only [wordUpCount_def, wordMidCount_def, wordDownCount_def, stepUp_def, stepMid_def,
    stepDown_def]
  ac_rfl

/-- Pathwise terminal asset price along `w : Fin n → Fin 3` equals
`S₀ * u₀ ^ wordUpCount w * m₀ ^ wordMidCount w * d₀ ^ wordDownCount w`. -/
theorem trinomialPathPrice_eq_pow (S₀ u₀ m₀ d₀ : ℝ) {n : ℕ} (w : Fin n → Fin 3) :
    trinomialPathPrice S₀ u₀ m₀ d₀ w =
      S₀ * u₀ ^ wordUpCount w * m₀ ^ wordMidCount w * d₀ ^ wordDownCount w := by
  rw [trinomialPathPrice_def, prod_word_eq_pow (trinomialStepFactor u₀ m₀ d₀) w,
    trinomialStepFactor_up, trinomialStepFactor_mid, trinomialStepFactor_down]
  ring

/-- Recombining trinomial lattice node price at step `i` and state index `j` (`0 ≤ j ≤ 2 * i`). -/
noncomputable def trinomialNodePrice (S₀ u₀ m₀ d₀ : ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then S₀ * u₀ ^ (j - i) * m₀ ^ (2 * i - j) else S₀ * m₀ ^ j * d₀ ^ (i - j)

/-- Definitional formula for `trinomialNodePrice`. -/
@[grind =]
theorem trinomialNodePrice_def (S₀ u₀ m₀ d₀ : ℝ) (i j : ℕ) :
    trinomialNodePrice S₀ u₀ m₀ d₀ i j =
      if i ≤ j then S₀ * u₀ ^ (j - i) * m₀ ^ (2 * i - j) else S₀ * m₀ ^ j * d₀ ^ (i - j) := by
  rfl

/-- At step `0` and node `0`, `trinomialNodePrice` equals `S₀`. -/
@[simp]
theorem trinomialNodePrice_zero (S₀ u₀ m₀ d₀ : ℝ) :
    trinomialNodePrice S₀ u₀ m₀ d₀ 0 0 = S₀ := by
  simp [trinomialNodePrice_def]

/-- One-step upward transition in the recombining trinomial lattice: from `(i, j)` (`j ≤ 2 * i`),
moving up by `u₀` reaches `(i + 1, j + 2)`. -/
theorem trinomialNodePrice_step_up (S₀ : ℝ) {u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2)
    {i j : ℕ} (hj : j ≤ 2 * i) :
    trinomialNodePrice S₀ u₀ m₀ d₀ (i + 1) (j + 2) =
      trinomialNodePrice S₀ u₀ m₀ d₀ i j * u₀ := by
  by_cases hij : i ≤ j
  · have hij' : i + 1 ≤ j + 2 := by omega
    simp only [trinomialNodePrice_def, hij, hij', ↓reduceIte]
    rw [show j + 2 - (i + 1) = (j - i) + 1 by omega,
      show 2 * (i + 1) - (j + 2) = 2 * i - j by omega, pow_succ]
    ring
  · by_cases hij' : i + 1 ≤ j + 2
    · have hieq : i = j + 1 := by omega
      subst hieq
      simp only [trinomialNodePrice_def, hij, hij', ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
        show 2 * (j + 2) - (j + 2) = j + 2 by omega, show j + 1 - j = 1 by omega, pow_one,
        pow_add m₀ j 2, ← hrec]
      ring
    · simp only [trinomialNodePrice_def, hij, hij', ↓reduceIte]
      rw [show i - j = (i + 1 - (j + 2)) + 1 by omega, pow_add m₀ j 2, pow_succ d₀, ← hrec]
      ring

/-- One-step middle transition in the recombining trinomial lattice: from `(i, j)` (`j ≤ 2 * i`),
moving middle by `m₀` reaches `(i + 1, j + 1)`. -/
theorem trinomialNodePrice_step_mid (S₀ u₀ m₀ d₀ : ℝ) {i j : ℕ} (hj : j ≤ 2 * i) :
    trinomialNodePrice S₀ u₀ m₀ d₀ (i + 1) (j + 1) =
      trinomialNodePrice S₀ u₀ m₀ d₀ i j * m₀ := by
  by_cases hij : i ≤ j
  · have hij' : i + 1 ≤ j + 1 := by omega
    simp only [trinomialNodePrice_def, hij, hij', ↓reduceIte]
    rw [show j + 1 - (i + 1) = j - i by omega,
      show 2 * (i + 1) - (j + 1) = (2 * i - j) + 1 by omega, pow_succ]
    ring
  · have hij' : ¬ (i + 1 ≤ j + 1) := by omega
    simp only [trinomialNodePrice_def, hij, hij', ↓reduceIte]
    rw [show i + 1 - (j + 1) = i - j by omega, pow_succ]
    ring

/-- One-step downward transition in the recombining trinomial lattice: from `(i, j)`
(`j ≤ 2 * i`), moving down by `d₀` reaches `(i + 1, j)`. -/
theorem trinomialNodePrice_step_down (S₀ : ℝ) {u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2)
    {i j : ℕ} (hj : j ≤ 2 * i) :
    trinomialNodePrice S₀ u₀ m₀ d₀ (i + 1) j =
      trinomialNodePrice S₀ u₀ m₀ d₀ i j * d₀ := by
  by_cases hij : i + 1 ≤ j
  · have hij0 : i ≤ j := by omega
    simp only [trinomialNodePrice_def, hij, hij0, ↓reduceIte]
    rw [show j - i = (j - (i + 1)) + 1 by omega,
      show 2 * (i + 1) - j = (2 * i - j) + 2 by omega, pow_add m₀, pow_succ u₀, ← hrec]
    ring
  · by_cases hij0 : i ≤ j
    · have hjeq : j = i := by omega
      subst hjeq
      simp only [trinomialNodePrice_def, hij, hij0, ↓reduceIte, Nat.sub_self, pow_zero, mul_one,
        show 2 * j - j = j by omega, show j + 1 - j = 1 by omega, pow_one]
    · simp only [trinomialNodePrice_def, hij, hij0, ↓reduceIte]
      rw [show i + 1 - j = (i - j) + 1 by omega, pow_succ]
      ring

/-- Path-to-node recombination identity: whenever `u₀ * d₀ = m₀ ^ 2`, any path with `a` upward,
`b` middle, and `d` downward steps (`a + b + d = n`) lands at lattice node `(n, n + a - d)`. -/
theorem pow_counts_eq_trinomialNodePrice (S₀ : ℝ) {u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2)
    {n a b d : ℕ} (habd : a + b + d = n) :
    S₀ * u₀ ^ a * m₀ ^ b * d₀ ^ d =
      trinomialNodePrice S₀ u₀ m₀ d₀ n (n + a - d) := by
  rw [trinomialNodePrice_def]
  split_ifs with hnj
  · have hda : d ≤ a := by omega
    have h1 : n + a - d - n = a - d := by omega
    have h2 : 2 * n - (n + a - d) = b + 2 * d := by omega
    rw [h1, h2, pow_add, pow_mul, ← hrec, mul_pow]
    have ha : a = (a - d) + d := (Nat.sub_add_cancel hda).symm
    conv_lhs => rw [ha, pow_add]
    ring
  · have had : a ≤ d := by omega
    have h1 : n + a - d = 2 * a + b := by omega
    have h2 : n - (n + a - d) = d - a := by omega
    rw [h2, h1, pow_add, pow_mul, ← hrec, mul_pow]
    have hd : d = a + (d - a) := (Nat.add_sub_cancel' had).symm
    conv_lhs => rw [hd, pow_add]
    ring

/-- Pathwise power product along `w : Fin n → Fin 3` equals `trinomialNodePrice` at
`(n, n + wordUpCount w - wordDownCount w)` when `u₀ * d₀ = m₀ ^ 2`. -/
theorem pow_wordCount_eq_trinomialNodePrice (S₀ : ℝ) {u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2)
    {n : ℕ} (w : Fin n → Fin 3) :
    S₀ * u₀ ^ wordUpCount w * m₀ ^ wordMidCount w * d₀ ^ wordDownCount w =
      trinomialNodePrice S₀ u₀ m₀ d₀ n (n + wordUpCount w - wordDownCount w) :=
  pow_counts_eq_trinomialNodePrice S₀ hrec (wordUpCount_add_mid_add_down w)

/-- Pathwise terminal price `trinomialPathPrice S₀ u₀ m₀ d₀ w` equals `trinomialNodePrice` at
`(n, n + wordUpCount w - wordDownCount w)` when `u₀ * d₀ = m₀ ^ 2`. -/
theorem trinomialPathPrice_eq_trinomialNodePrice (S₀ : ℝ) {u₀ m₀ d₀ : ℝ}
    (hrec : u₀ * d₀ = m₀ ^ 2) {n : ℕ} (w : Fin n → Fin 3) :
    trinomialPathPrice S₀ u₀ m₀ d₀ w =
      trinomialNodePrice S₀ u₀ m₀ d₀ n (n + wordUpCount w - wordDownCount w) := by
  rw [trinomialPathPrice_eq_pow, pow_wordCount_eq_trinomialNodePrice S₀ hrec w]

/-- Closed-form exponential formula for `trinomialNodePrice` at node `(n, j)` (`j ≤ 2 * n`) when
`m = (u + d) / 2`. -/
theorem trinomialNodePrice_eq_exp (S₀ u m d : ℝ) (hm : m = (u + d) / 2)
    {n j : ℕ} (hj : j ≤ 2 * n) :
    trinomialNodePrice S₀ (Real.exp u) (Real.exp m) (Real.exp d) n j =
      S₀ * Real.exp (((j : ℝ) - n) * (u - d) / 2 + n * (u + d) / 2) := by
  rw [trinomialNodePrice_def]
  split_ifs with hnj
  · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    rw [Nat.cast_sub hnj, Nat.cast_sub hj, Nat.cast_mul, Nat.cast_ofNat, hm]
    ring
  · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    rw [Nat.cast_sub (le_of_not_ge hnj), hm]
    ring

/-- Strict monotonicity of the `2 * n + 1` terminal lattice prices in node index `j ≤ 2 * n` when
`0 < S₀`, `d < m`, and `m = (u + d) / 2`. -/
theorem strictMonoOn_trinomialNodePrice {S₀ u m d : ℝ} (hS₀ : 0 < S₀) (hdm : d < m)
    (hm : m = (u + d) / 2) (n : ℕ) :
    StrictMonoOn
      (fun j ↦ trinomialNodePrice S₀ (Real.exp u) (Real.exp m) (Real.exp d) n j)
      {j : ℕ | j ≤ 2 * n} := by
  intro j₁ hj₁ j₂ hj₂ hlt
  dsimp only
  rw [trinomialNodePrice_eq_exp S₀ u m d hm hj₁, trinomialNodePrice_eq_exp S₀ u m d hm hj₂]
  refine mul_lt_mul_of_pos_left (Real.exp_strictMono ?_) hS₀
  have hud : 0 < (u - d) / 2 := by linarith
  have hjlt : (j₁ : ℝ) < (j₂ : ℝ) := Nat.cast_lt.mpr hlt
  linarith [mul_lt_mul_of_pos_right (sub_lt_sub_right hjlt (n : ℝ)) hud]

/-- Strict monotonicity of `Fin (2 * n + 1) → ℝ` terminal node prices. -/
theorem strictMono_trinomialNodePrice_fin {S₀ u m d : ℝ} (hS₀ : 0 < S₀) (hdm : d < m)
    (hm : m = (u + d) / 2) (n : ℕ) :
    StrictMono
      (fun j : Fin (2 * n + 1) ↦
        trinomialNodePrice S₀ (Real.exp u) (Real.exp m) (Real.exp d) n j.val) := by
  intro j₁ j₂ hlt
  exact strictMonoOn_trinomialNodePrice hS₀ hdm hm n
    (Nat.lt_succ_iff.mp j₁.isLt) (Nat.lt_succ_iff.mp j₂.isLt) hlt

/-- Injectivity of `Fin (2 * n + 1) → ℝ` terminal node prices: all `2 * n + 1` terminal nodes
carry distinct asset prices. -/
theorem injective_trinomialNodePrice_fin {S₀ u m d : ℝ} (hS₀ : 0 < S₀) (hdm : d < m)
    (hm : m = (u + d) / 2) (n : ℕ) :
    Function.Injective
      (fun j : Fin (2 * n + 1) ↦
        trinomialNodePrice S₀ (Real.exp u) (Real.exp m) (Real.exp d) n j.val) :=
  (strictMono_trinomialNodePrice_fin hS₀ hdm hm n).injective

/-- Strict monotonicity of terminal lattice prices for positive multiplicative factors satisfying
`0 < d₀ < u₀`, `0 < m₀`, and `u₀ * d₀ = m₀ ^ 2`. -/
theorem strictMonoOn_trinomialNodePrice_of_pos {S₀ u₀ m₀ d₀ : ℝ}
    (hS₀ : 0 < S₀) (hd₀ : 0 < d₀) (hdu : d₀ < u₀) (hm₀ : 0 < m₀)
    (hrec : u₀ * d₀ = m₀ ^ 2) (n : ℕ) :
    StrictMonoOn (fun j ↦ trinomialNodePrice S₀ u₀ m₀ d₀ n j) {j : ℕ | j ≤ 2 * n} := by
  have hu₀ : 0 < u₀ := hd₀.trans hdu
  have hm : Real.log m₀ = (Real.log u₀ + Real.log d₀) / 2 := by
    have hlog : Real.log (u₀ * d₀) = Real.log (m₀ ^ 2) := congrArg Real.log hrec
    rw [Real.log_mul hu₀.ne' hd₀.ne', Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have hdm : Real.log d₀ < Real.log m₀ := by
    rw [hm]
    linarith [Real.log_lt_log hd₀ hdu]
  have hmono := strictMonoOn_trinomialNodePrice hS₀ hdm hm n
  simpa only [Real.exp_log hu₀, Real.exp_log hm₀, Real.exp_log hd₀] using hmono

/-- Path probability weight `p_u ^ wordUpCount w * p_m ^ wordMidCount w * p_d ^ wordDownCount w`
of a trinomial word `w : Fin n → Fin 3`. -/
noncomputable def wordProb (p_u p_m p_d : ℝ) {n : ℕ} (w : Fin n → Fin 3) : ℝ :=
  p_u ^ wordUpCount w * p_m ^ wordMidCount w * p_d ^ wordDownCount w

/-- Definitional formula for `wordProb`. -/
@[grind =]
theorem wordProb_def (p_u p_m p_d : ℝ) {n : ℕ} (w : Fin n → Fin 3) :
    wordProb p_u p_m p_d w =
      p_u ^ wordUpCount w * p_m ^ wordMidCount w * p_d ^ wordDownCount w := by
  rfl

/-- Product factorization of `wordProb` over coordinates `i : Fin n`. -/
theorem wordProb_eq_prod (p_u p_m p_d : ℝ) {n : ℕ} (w : Fin n → Fin 3) :
    wordProb p_u p_m p_d w = ∏ i : Fin n, trinomialStepFactor p_u p_m p_d (w i) := by
  rw [wordProb_def, prod_word_eq_pow (trinomialStepFactor p_u p_m p_d) w,
    trinomialStepFactor_up, trinomialStepFactor_mid, trinomialStepFactor_down]

/-- Multinomial expansion over all `3 ^ n` trinomial paths:
`∑ w : Fin n → Fin 3, wordProb p_u p_m p_d w = (p_u + p_m + p_d) ^ n`. -/
theorem sum_wordProb_eq_one (p_u p_m p_d : ℝ) (n : ℕ) :
    ∑ w : Fin n → Fin 3, wordProb p_u p_m p_d w = (p_u + p_m + p_d) ^ n := by
  simp_rw [wordProb_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (s : Fin 3) ↦ trinomialStepFactor p_u p_m p_d s)]
  simp only [Fin.sum_univ_three, ← stepDown_def, ← stepMid_def, ← stepUp_def,
    trinomialStepFactor_down, trinomialStepFactor_mid, trinomialStepFactor_up,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- Finset of all nonnegative integer triples `(a, b, d) : ℕ × ℕ × ℕ` satisfying `a + b + d = n`. -/
def trinomialTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Iic n ×ˢ Finset.Iic n ×ˢ Finset.Iic n).filter fun t ↦ t.1 + t.2.1 + t.2.2 = n

/-- Definitional formula for `trinomialTriples`. -/
theorem trinomialTriples_def (n : ℕ) :
    trinomialTriples n =
      (Finset.Iic n ×ˢ Finset.Iic n ×ˢ Finset.Iic n).filter fun t ↦ t.1 + t.2.1 + t.2.2 = n := by
  rfl

/-- Membership characterization for `trinomialTriples n`: `(a, b, d) ∈ trinomialTriples n` if and
only if `a + b + d = n`. -/
@[simp, grind =]
theorem mem_trinomialTriples {n a b d : ℕ} :
    (a, b, d) ∈ trinomialTriples n ↔ a + b + d = n := by
  simp only [trinomialTriples_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic]
  omega

/-- Number of words `w : Fin n → Fin 3` with `wordUpCount w = a`, `wordMidCount w = b`, and
`wordDownCount w = d` (for `a + b + d = n`) equals `Nat.multinomial Finset.univ ![a, b, d]`. -/
theorem card_words_with_counts (n a b d : ℕ) (habd : a + b + d = n) :
    (Finset.univ.filter fun w : Fin n → Fin 3 ↦
      wordUpCount w = a ∧ wordMidCount w = b ∧ wordDownCount w = d).card =
      Nat.multinomial Finset.univ ![a, b, d] := by
  classical
  let P : Finset (Σ _ : Finset (Fin n), Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard a).sigma fun S_u ↦
      (Finset.univ \ S_u).powersetCard b
  have hbij :
      (Finset.univ.filter fun w : Fin n → Fin 3 ↦
        wordUpCount w = a ∧ wordMidCount w = b ∧ wordDownCount w = d).card = P.card := by
    refine Finset.card_bij
      (fun w _ ↦ ⟨Finset.univ.filter (fun i ↦ w i = stepUp),
        Finset.univ.filter (fun i ↦ w i = stepMid)⟩) ?_ ?_ ?_
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨ha, hb, _⟩
      rw [wordUpCount_def, wordStepCount_def] at ha
      rw [wordMidCount_def, wordStepCount_def] at hb
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ha⟩,
        Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, hb⟩⟩
      have him : w i = stepMid := (Finset.mem_filter.mp hi).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hiu ↦ ?_⟩
      have hiu' : w i = stepUp := (Finset.mem_filter.mp hiu).2
      rw [him] at hiu'
      exact absurd hiu' (by decide)
    · intro w₁ _ w₂ _ heq
      have hfst : Finset.univ.filter (fun i : Fin n ↦ w₁ i = stepUp) =
          Finset.univ.filter (fun i : Fin n ↦ w₂ i = stepUp) := congrArg Sigma.fst heq
      have hsnd : Finset.univ.filter (fun i : Fin n ↦ w₁ i = stepMid) =
          Finset.univ.filter (fun i : Fin n ↦ w₂ i = stepMid) := by
        simpa using (Sigma.ext_iff.mp heq).2
      ext i
      have hu12 : w₁ i = stepUp ↔ w₂ i = stepUp := by
        simpa using Finset.ext_iff.mp hfst i
      have hm12 : w₁ i = stepMid ↔ w₂ i = stepMid := by
        simpa using Finset.ext_iff.mp hsnd i
      rcases fin3_eq_step (w₁ i) with h1 | h1 | h1 <;>
        rcases fin3_eq_step (w₂ i) with h2 | h2 | h2 <;>
        simp_all [stepDown_def, stepMid_def, stepUp_def]
    · rintro ⟨S_u, S_m⟩ hP
      rcases Finset.mem_sigma.mp hP with ⟨hSu, hSm⟩
      rcases Finset.mem_powersetCard.mp hSu with ⟨_, hSu_card⟩
      rcases Finset.mem_powersetCard.mp hSm with ⟨hSm_sub, hSm_card⟩
      let w : Fin n → Fin 3 := fun i ↦
        if i ∈ S_u then stepUp else if i ∈ S_m then stepMid else stepDown
      have hfilt_u : Finset.univ.filter (fun i : Fin n ↦ w i = stepUp) = S_u := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
        split_ifs with h1 h2
        · simp only [h1]
        · simp only [h1, iff_false]; decide
        · simp only [h1, iff_false]; decide
      have hfilt_m : Finset.univ.filter (fun i : Fin n ↦ w i = stepMid) = S_m := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
        split_ifs with h1 h2
        · have hnot : i ∉ S_m := fun hm ↦ (Finset.mem_sdiff.mp (hSm_sub hm)).2 h1
          simp only [hnot, iff_false]; decide
        · simp only [h2]
        · simp only [h2, iff_false]; decide
      have hw_up : wordUpCount w = a := by
        rw [wordUpCount_def, wordStepCount_def, hfilt_u, hSu_card]
      have hw_mid : wordMidCount w = b := by
        rw [wordMidCount_def, wordStepCount_def, hfilt_m, hSm_card]
      have hw_down : wordDownCount w = d := by
        have htot := wordUpCount_add_mid_add_down w
        omega
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_up, hw_mid, hw_down⟩,
        Sigma.ext hfilt_u (heq_of_eq hfilt_m)⟩
  have hPcard : P.card = n.choose a * (b + d).choose b := by
    rw [Finset.card_sigma]
    have hcongr : ∀ S_u ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        ((Finset.univ \ S_u).powersetCard b).card = (b + d).choose b := by
      intro S_u hSu
      rcases Finset.mem_powersetCard.mp hSu with ⟨_, hcard⟩
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S_u),
        Finset.card_univ, Fintype.card_fin, hcard]
      congr 1
      omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmult : n.choose a * (b + d).choose b = Nat.multinomial Finset.univ ![a, b, d] := by
    rw [Nat.multinomial_univ_three, habd]
    have hpos : 0 < Nat.factorial a * Nat.factorial b * Nat.factorial d := by positivity
    refine Nat.eq_div_of_mul_eq_right hpos.ne' ?_
    have h1 : n.choose a * Nat.factorial a * Nat.factorial (b + d) = Nat.factorial n := by
      have ha_le : a ≤ n := by omega
      simpa [show n - a = b + d by omega] using Nat.choose_mul_factorial_mul_factorial ha_le
    have h2 : (b + d).choose b * Nat.factorial b * Nat.factorial d = Nat.factorial (b + d) := by
      simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b d)
    calc
      Nat.factorial a * Nat.factorial b * Nat.factorial d * (n.choose a * (b + d).choose b)
        = n.choose a * Nat.factorial a *
            ((b + d).choose b * Nat.factorial b * Nat.factorial d) := by ring
      _ = n.choose a * Nat.factorial a * Nat.factorial (b + d) := by rw [h2]
      _ = Nat.factorial n := h1
  rw [hbij, hPcard, hmult]

/-- Sum of all trinomial coefficients `Nat.multinomial Finset.univ ![a, b, d]` over
`a + b + d = n` equals `3 ^ n`. -/
theorem sum_trinomialCoeff_eq_three_pow (n : ℕ) :
    ∑ t ∈ trinomialTriples n, Nat.multinomial Finset.univ ![t.1, t.2.1, t.2.2] = 3 ^ n := by
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin 3))
    (fun _ : Fin 3 ↦ (1 : ℕ)) n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    one_pow, Finset.prod_const_one] at hpow
  rw [hpow]
  refine Finset.sum_bij (fun t _ ↦ ![t.1, t.2.1, t.2.2]) ?_ ?_ ?_ ?_
  · intro ⟨a, b, d⟩ ht
    rw [mem_trinomialTriples] at ht
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ ↦ Finset.mem_univ i⟩
    simp [Fin.sum_univ_three, ht]
  · intro ⟨a₁, b₁, d₁⟩ _ ⟨a₂, b₂, d₂⟩ _ heq
    have h0 : a₁ = a₂ := congrFun heq 0
    have h1 : b₁ = b₂ := congrFun heq 1
    have h2 : d₁ = d₂ := congrFun heq 2
    subst h0 h1 h2
    rfl
  · intro f hf
    rw [Finset.mem_piAntidiag] at hf
    have hsum : f 0 + f 1 + f 2 = n := by
      simpa [Fin.sum_univ_three] using hf.1
    refine ⟨(f 0, f 1, f 2), mem_trinomialTriples.mpr hsum, ?_⟩
    ext i
    fin_cases i <;> rfl
  · intro t _
    rfl

/-- Number of trinomial exponent triples `(a, b, d)` with `a + b + d = n` equals
`(n + 1) * (n + 2) / 2`. -/
theorem card_trinomialTriples (n : ℕ) :
    (trinomialTriples n).card = (n + 1) * (n + 2) / 2 := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Finset.range (n + 1)).sigma fun a ↦ Finset.range (n - a + 1)
  have hbij : (trinomialTriples n).card = S.card := by
    refine Finset.card_bij (fun t _ ↦ ⟨t.1, t.2.1⟩) ?_ ?_ ?_
    · intro ⟨a, b, d⟩ ht
      rw [mem_trinomialTriples] at ht
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      omega
    · rintro ⟨a₁, b₁, d₁⟩ ht₁ ⟨a₂, b₂, d₂⟩ ht₂ heq
      rw [mem_trinomialTriples] at ht₁ ht₂
      have ha : a₁ = a₂ := congrArg Sigma.fst heq
      have hb : b₁ = b₂ := by simpa using (Sigma.ext_iff.mp heq).2
      have hd : d₁ = d₂ := by omega
      subst ha hb hd
      rfl
    · rintro ⟨a, b⟩ hS
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hS
      dsimp only at hS
      refine ⟨(a, b, n - a - b), mem_trinomialTriples.mpr (by omega), rfl⟩
  rw [hbij, Finset.card_sigma]
  simp only [Finset.card_range]
  have hrefl : (∑ x ∈ Finset.range (n + 1), (n - x + 1)) =
      ∑ k ∈ Finset.range (n + 1), (k + 1) := by
    simpa [Nat.succ_sub_succ_eq_sub] using
      Finset.sum_range_reflect (fun k ↦ k + 1) (n + 1)
  rw [hrefl, Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one, Nat.add_sub_cancel, ← Nat.add_mul_div_left _ _ (by decide)]
  congr 1
  ring

/-- Grouping any sum over `w : Fin n → Fin 3` that depends only on `(wordUpCount w, wordMidCount w,
wordDownCount w)` by `trinomialTriples n` with multinomial weights. -/
theorem sum_words_eq_sum_trinomialTriples {R : Type*} [AddCommMonoid R]
    (n : ℕ) (g : ℕ → ℕ → ℕ → R) :
    ∑ w : Fin n → Fin 3, g (wordUpCount w) (wordMidCount w) (wordDownCount w) =
      ∑ t ∈ trinomialTriples n,
        Nat.multinomial Finset.univ ![t.1, t.2.1, t.2.2] • g t.1 t.2.1 t.2.2 := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Fin 3)))
    (t := trinomialTriples n)
    (g := fun w : Fin n → Fin 3 ↦ (wordUpCount w, wordMidCount w, wordDownCount w))
    (f := fun w : Fin n → Fin 3 ↦ g (wordUpCount w) (wordMidCount w) (wordDownCount w))
    (fun w _ ↦ mem_trinomialTriples.mpr (wordUpCount_add_mid_add_down w))
  rw [← hfib]
  refine Finset.sum_congr rfl fun ⟨a, b, d⟩ ht ↦ ?_
  rw [mem_trinomialTriples] at ht
  have hcongr : (∑ w ∈ Finset.univ.filter
      (fun w : Fin n → Fin 3 ↦ (wordUpCount w, wordMidCount w, wordDownCount w) = (a, b, d)),
      g (wordUpCount w) (wordMidCount w) (wordDownCount w)) =
      ∑ _w ∈ Finset.univ.filter
        (fun w : Fin n → Fin 3 ↦ wordUpCount w = a ∧ wordMidCount w = b ∧ wordDownCount w = d),
        g a b d := by
    refine Finset.sum_congr ?_ fun w hw ↦ ?_
    · ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    · rcases (Finset.mem_filter.mp hw).2 with ⟨ha, hb, hd⟩
      rw [ha, hb, hd]
  rw [hcongr, Finset.sum_const, card_words_with_counts n a b d ht]

/-- Three-step recombination identity at lattice node `(3, 4)`:
`S₀ * u₀ * m₀ ^ 2 = S₀ * u₀ ^ 2 * d₀` whenever `u₀ * d₀ = m₀ ^ 2`. -/
theorem fig1_node_3_4_recombine {S₀ u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2) :
    S₀ * u₀ * m₀ ^ 2 = S₀ * u₀ ^ 2 * d₀ := by
  rw [← hrec]; ring

/-- Node `(3, 4)` price identity in the three-step recombining trinomial tree. -/
theorem trinomialNodePrice_three_four {S₀ u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2) :
    trinomialNodePrice S₀ u₀ m₀ d₀ 3 4 = S₀ * u₀ * m₀ ^ 2 ∧
      trinomialNodePrice S₀ u₀ m₀ d₀ 3 4 = S₀ * u₀ ^ 2 * d₀ := by
  have hbase : trinomialNodePrice S₀ u₀ m₀ d₀ 3 4 = S₀ * u₀ * m₀ ^ 2 := by
    simp [trinomialNodePrice_def]
  exact ⟨hbase, hbase.trans (fig1_node_3_4_recombine hrec)⟩

/-- Three-step recombination identity at lattice node `(3, 3)`: `S₀ * m₀ ^ 3 = S₀ * u₀ * m₀ * d₀`
whenever `u₀ * d₀ = m₀ ^ 2`. -/
theorem fig1_node_3_3_recombine {S₀ u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2) :
    S₀ * m₀ ^ 3 = S₀ * u₀ * m₀ * d₀ := by
  calc
    S₀ * m₀ ^ 3 = S₀ * m₀ * m₀ ^ 2 := by ring
    _ = S₀ * m₀ * (u₀ * d₀) := by rw [hrec]
    _ = S₀ * u₀ * m₀ * d₀ := by ring

/-- Node `(3, 3)` price identity in the three-step recombining trinomial tree. -/
theorem trinomialNodePrice_three_three {S₀ u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2) :
    trinomialNodePrice S₀ u₀ m₀ d₀ 3 3 = S₀ * m₀ ^ 3 ∧
      trinomialNodePrice S₀ u₀ m₀ d₀ 3 3 = S₀ * u₀ * m₀ * d₀ := by
  have hbase : trinomialNodePrice S₀ u₀ m₀ d₀ 3 3 = S₀ * m₀ ^ 3 := by
    simp [trinomialNodePrice_def]
  exact ⟨hbase, hbase.trans (fig1_node_3_3_recombine hrec)⟩

end LatticeAndCombinatorics

end Papers.arxiv_2204_10692
