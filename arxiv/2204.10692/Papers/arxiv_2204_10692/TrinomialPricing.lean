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

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Probability.Finance.FundamentalTheorem
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2204_10692.TrinomialTree

/-!
# Trinomial Path Measure, Binomial Reduction, Black's Forward Tree, and European Pricing

This module formalizes the finite-horizon trinomial path measure, Remark 2 (`c = 1` binomial
specialization), Black's forward-rate trinomial parameters, and European call/put option pricing
formulas from Sections 3, 5, and 6 of Hossein Nohrouzian, Anatoliy Malyarenko, and Ying Ni,
"Constructing Trinomial Models Based on Cubature Method on Wiener Space: Applications to Pricing
Financial Derivatives" (`arXiv:2204.10692v1`):

1. **Finite-horizon trinomial path measure and Remark 2 (`c = 1` binomial reduction)**:
   `trinomialPathMeasure` and `trinomialMeasure` on `Fin n → Fin 3`, probability-measure
   verification (`isProbabilityMeasure_trinomialPathMeasure`,
   `isProbabilityMeasure_trinomialMeasure`), and reduction at `c = 1` (`p_u = p_d = 1 / 2`,
   `p_m = 0`) whose terminal upward step count pushes forward to
   `ProbabilityTheory.binomial n ⟨1 / 2, _⟩` (`map_wordUpCount_trinomialMeasure_one`).
2. **Black's forward-rate trinomial tree (`r = 0`)**:
   `blackTrinomialUpLog`, `blackTrinomialMidLog`, `blackTrinomialDownLog`,
   `blackTrinomialUpFactor`, `blackTrinomialMidFactor`, `blackTrinomialDownFactor`, recombination
   identities, and strict factor ordering.
3. **European call and put option pricing on the `n`-step recombining trinomial tree**:
   pathwise prices (`trinomialEuropeanCallPrice`, `trinomialEuropeanPutPrice`), measure-integral
   representations, multinomial triple-sum and `(2 * n + 1)`-node lattice-sum formulas
   (`trinomialEuropeanCallPrice_eq_sum_triples`, `trinomialEuropeanCallPrice_eq_sum_nodes`),
   expected terminal price (`sum_wordProb_mul_trinomialPathPrice`), and general and risk-neutral
   trinomial put--call parity (`trinomialEuropeanCallPrice_sub_putPrice`,
   `trinomialEuropeanCallPrice_sub_putPrice_of_martingale`).

## Main declarations

* `Papers.arxiv_2204_10692.trinomialPathMeasure`,
  `Papers.arxiv_2204_10692.trinomialMeasure`,
  `Papers.arxiv_2204_10692.map_wordUpCount_trinomialMeasure_one`.
* `Papers.arxiv_2204_10692.blackTrinomialUpLog`,
  `Papers.arxiv_2204_10692.blackTrinomialMidLog`,
  `Papers.arxiv_2204_10692.blackTrinomialDownLog`,
  `Papers.arxiv_2204_10692.blackTrinomialUpFactor`,
  `Papers.arxiv_2204_10692.blackTrinomialMidFactor`,
  `Papers.arxiv_2204_10692.blackTrinomialDownFactor`.
* `Papers.arxiv_2204_10692.trinomialEuropeanCallPrice`,
  `Papers.arxiv_2204_10692.trinomialEuropeanPutPrice`,
  `Papers.arxiv_2204_10692.trinomialNodeProb`,
  `Papers.arxiv_2204_10692.trinomialEuropeanCallPrice_eq_sum_triples`,
  `Papers.arxiv_2204_10692.trinomialEuropeanCallPrice_eq_sum_nodes`,
  `Papers.arxiv_2204_10692.trinomialEuropeanCallPrice_sub_putPrice`,
  `Papers.arxiv_2204_10692.trinomialEuropeanCallPrice_sub_putPrice_of_martingale`.

## Source correspondence

* Section 3 & Section 5 (`\eqref{Martingale condition}`):
  `trinomialEuropeanCallPrice`, `trinomialEuropeanPutPrice`,
  `sum_wordProb_mul_trinomialPathPrice`,
  `trinomialEuropeanCallPrice_sub_putPrice_of_martingale`.
* Section 6 (Remark 2 at `c = 1`, Black's model forward-rate tree, and European pricing):
  `trinomialPathMeasure`, `trinomialMeasure`, `map_wordUpCount_trinomialMeasure_one`,
  `blackTrinomialUpLog`, `blackTrinomialMidLog`, `blackTrinomialDownLog`,
  `blackTrinomialUpFactor`, `blackTrinomialMidFactor`, `blackTrinomialDownFactor`,
  `trinomialEuropeanCallPrice_eq_sum_triples`, `trinomialEuropeanCallPrice_eq_sum_nodes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10692

open MeasureTheory Finset
open scoped BigOperators MeasureTheory ProbabilityTheory

section BinomialBlackAndOptions

/-- Product trinomial measure on `Fin n → Fin 3` with step weights `p_u`, `p_m`, and `p_d`. -/
noncomputable def trinomialPathMeasure (n : ℕ) (p_u p_m p_d : ℝ) : Measure (Fin n → Fin 3) :=
  ProbabilityTheory.finiteWeightMeasure (wordProb p_u p_m p_d)

/-- Definitional formula for `trinomialPathMeasure`. -/
theorem trinomialPathMeasure_def (n : ℕ) (p_u p_m p_d : ℝ) :
    trinomialPathMeasure n p_u p_m p_d =
      ProbabilityTheory.finiteWeightMeasure (wordProb p_u p_m p_d) := by rfl

/-- Product trinomial measure on `Fin n → Fin 3` associated with parameter `c : ℝ`. -/
noncomputable def trinomialMeasure (n : ℕ) (c : ℝ) : Measure (Fin n → Fin 3) :=
  trinomialPathMeasure n (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c)

/-- Definitional formula for `trinomialMeasure`. -/
theorem trinomialMeasure_def (n : ℕ) (c : ℝ) :
    trinomialMeasure n c =
      trinomialPathMeasure n (trinomialUpProb c) (trinomialMidProb c) (trinomialDownProb c) := by
  rfl

/-- Nonnegativity of `wordProb p_u p_m p_d` when `0 ≤ p_u`, `0 ≤ p_m`, and `0 ≤ p_d`. -/
theorem wordProb_nonneg {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d)
    {n : ℕ} (w : Fin n → Fin 3) :
    0 ≤ wordProb p_u p_m p_d w := by
  rw [wordProb_def]
  exact mul_nonneg (mul_nonneg (pow_nonneg hu _) (pow_nonneg hm _)) (pow_nonneg hd _)

/-- When `0 ≤ p_u`, `0 ≤ p_m`, `0 ≤ p_d`, and `p_u + p_m + p_d = 1`, `trinomialPathMeasure` is a
probability measure. -/
theorem isProbabilityMeasure_trinomialPathMeasure {n : ℕ} {p_u p_m p_d : ℝ}
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) :
    IsProbabilityMeasure (trinomialPathMeasure n p_u p_m p_d) := by
  rw [trinomialPathMeasure_def]
  refine ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure
    (wordProb_nonneg hu hm hd) ?_
  rw [sum_wordProb_eq_one, hsum, one_pow]

/-- When `1 ≤ c`, `trinomialMeasure n c` is a probability measure on `Fin n → Fin 3`. -/
theorem isProbabilityMeasure_trinomialMeasure {n : ℕ} {c : ℝ} (hc : 1 ≤ c) :
    IsProbabilityMeasure (trinomialMeasure n c) :=
  isProbabilityMeasure_trinomialPathMeasure
    (trinomialUpProb_pos hc).le (trinomialMidProb_nonneg hc)
    (trinomialDownProb_pos hc).le (trinomialUpProb_add_mid_add_down_of_one_le hc)

/-- At `c = 1`, `trinomialUpProb 1 = 1 / 2`. -/
@[simp] theorem trinomialUpProb_one : trinomialUpProb 1 = 1 / 2 := by norm_num [trinomialUpProb_def]

/-- At `c = 1`, `trinomialDownProb 1 = 1 / 2`. -/
@[simp]
theorem trinomialDownProb_one : trinomialDownProb 1 = 1 / 2 := by norm_num [trinomialDownProb_def]

/-- At `c = 1`, `trinomialMidProb 1 = 0`. -/
@[simp] theorem trinomialMidProb_one : trinomialMidProb 1 = 0 := by norm_num [trinomialMidProb_def]

/-- At `c = 1`, `trinomialUpLog r σ h 1 = (r - σ ^ 2 / 2) * h + σ * Real.sqrt h`. -/
@[simp]
theorem trinomialUpLog_one (r σ h : ℝ) :
    trinomialUpLog r σ h 1 = (r - σ ^ 2 / 2) * h + σ * Real.sqrt h := by simp [trinomialUpLog_def]

/-- At `c = 1`, `trinomialDownLog r σ h 1 = (r - σ ^ 2 / 2) * h - σ * Real.sqrt h`. -/
@[simp]
theorem trinomialDownLog_one (r σ h : ℝ) :
    trinomialDownLog r σ h 1 = (r - σ ^ 2 / 2) * h - σ * Real.sqrt h := by
  simp [trinomialDownLog_def]

/-- At `c = 1`, the pushforward of `trinomialMeasure n 1` under `wordUpCount` equals
`ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩`. -/
theorem map_wordUpCount_trinomialMeasure_one (n : ℕ) :
    (trinomialMeasure n 1).map wordUpCount =
      ProbabilityTheory.binomial n ⟨1 / 2, by norm_num⟩ := by
  classical
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
    ProbabilityTheory.binomial_singleton]
  have hprob : IsProbabilityMeasure (trinomialMeasure n 1) :=
    isProbabilityMeasure_trinomialMeasure le_rfl
  have hreal : ((trinomialMeasure n 1) (wordUpCount ⁻¹' {k})).toReal =
      (n.choose k : ℝ) * ((1 / 2 : ℝ)) ^ k * (1 - (1 / 2 : ℝ)) ^ (n - k) := by
    have hind : ((trinomialMeasure n 1) (wordUpCount ⁻¹' {k})).toReal =
        ∫ w, (wordUpCount ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) w ∂trinomialMeasure n 1 := by
      rw [integral_indicator (DiscreteMeasurableSpace.forall_measurableSet _), setIntegral_const,
        Measure.real, smul_eq_mul, mul_one]
    have hwt : ∀ w : Fin n → Fin 3,
        0 ≤ wordProb (trinomialUpProb 1) (trinomialMidProb 1) (trinomialDownProb 1) w :=
      wordProb_nonneg (by norm_num) (by norm_num) (by norm_num)
    rw [hind, trinomialMeasure_def, trinomialPathMeasure_def,
      ProbabilityTheory.integral_finiteWeightMeasure hwt, dotProduct]
    have hpt : ∀ w : Fin n → Fin 3,
        wordProb (trinomialUpProb 1) (trinomialMidProb 1) (trinomialDownProb 1) w *
          (wordUpCount ⁻¹' {k}).indicator (fun _ ↦ (1 : ℝ)) w =
          if wordUpCount w = k ∧ wordMidCount w = 0 ∧ wordDownCount w = n - k then
            (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ)) ^ (n - k)
          else 0 := fun w ↦ by
      by_cases hk : wordUpCount w = k
      · have hmem : w ∈ wordUpCount ⁻¹' {k} := hk
        rw [Set.indicator_of_mem hmem, mul_one, wordProb_def, trinomialUpProb_one,
          trinomialMidProb_one, trinomialDownProb_one]
        by_cases hm0 : wordMidCount w = 0
        · have htot := wordUpCount_add_mid_add_down w
          have hd : wordDownCount w = n - k := by omega
          have hcond : wordUpCount w = k ∧ wordMidCount w = 0 ∧ wordDownCount w = n - k :=
            ⟨hk, hm0, hd⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), hk, hm0, hd, pow_zero, mul_one]
          norm_num
        · have hcond : ¬ (wordUpCount w = k ∧ wordMidCount w = 0 ∧ wordDownCount w = n - k) :=
            fun h ↦ hm0 h.2.1
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_pow hm0, mul_zero, zero_mul]
      · have hnot : w ∉ wordUpCount ⁻¹' {k} := hk
        have hcond : ¬ (wordUpCount w = k ∧ wordMidCount w = 0 ∧ wordDownCount w = n - k) :=
          fun h ↦ hk h.1
        rw [Set.indicator_of_notMem hnot, mul_zero, ite_eq_right_of_eq_false _ _ (eq_false hcond)]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hkn : k ≤ n
    · have habd : k + 0 + (n - k) = n := by omega
      rw [card_words_with_counts n k 0 (n - k) habd, Nat.multinomial_univ_three, habd]
      simp [Nat.choose_eq_factorial_div_factorial hkn, mul_comm]
      ring
    · have hempty : (Finset.univ.filter fun w : Fin n → Fin 3 ↦
          wordUpCount w = k ∧ wordMidCount w = 0 ∧ wordDownCount w = n - k) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        exact hkn (h.1 ▸ wordUpCount_le w)
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul,
        Nat.choose_eq_zero_of_lt (lt_of_not_ge hkn), Nat.cast_zero, zero_mul, zero_mul]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (trinomialMeasure n 1) _), hreal]

/-- Black's model upward logarithmic forward-rate increment `-(σ ^ 2 / 2) * h + σ * √(c * h)`. -/
noncomputable def blackTrinomialUpLog (σ h c : ℝ) : ℝ := trinomialUpLog 0 σ h c

/-- Definitional formula for `blackTrinomialUpLog`. -/
@[grind =]
theorem blackTrinomialUpLog_def (σ h c : ℝ) :
    blackTrinomialUpLog σ h c = trinomialUpLog 0 σ h c := by rfl

/-- Explicit formula `-(σ ^ 2 / 2) * h + σ * Real.sqrt (c * h)` for `blackTrinomialUpLog`. -/
theorem blackTrinomialUpLog_eq (σ h c : ℝ) :
    blackTrinomialUpLog σ h c = -(σ ^ 2 / 2) * h + σ * Real.sqrt (c * h) := by
  simp only [blackTrinomialUpLog_def, trinomialUpLog_def, zero_sub]

/-- Black's model middle logarithmic forward-rate increment `-(σ ^ 2 / 2) * h`. -/
noncomputable def blackTrinomialMidLog (σ h : ℝ) : ℝ := trinomialMidLog 0 σ h

/-- Definitional formula for `blackTrinomialMidLog`. -/
@[grind =]
theorem blackTrinomialMidLog_def (σ h : ℝ) :
    blackTrinomialMidLog σ h = trinomialMidLog 0 σ h := by rfl

/-- Explicit formula `-(σ ^ 2 / 2) * h` for `blackTrinomialMidLog`. -/
theorem blackTrinomialMidLog_eq (σ h : ℝ) :
    blackTrinomialMidLog σ h = -(σ ^ 2 / 2) * h := by
  simp only [blackTrinomialMidLog_def, trinomialMidLog_def, zero_sub]

/-- Black's model downward logarithmic forward-rate increment `-(σ ^ 2 / 2) * h - σ * √(c * h)`. -/
noncomputable def blackTrinomialDownLog (σ h c : ℝ) : ℝ := trinomialDownLog 0 σ h c

/-- Definitional formula for `blackTrinomialDownLog`. -/
@[grind =]
theorem blackTrinomialDownLog_def (σ h c : ℝ) :
    blackTrinomialDownLog σ h c = trinomialDownLog 0 σ h c := by rfl

/-- Explicit formula `-(σ ^ 2 / 2) * h - σ * Real.sqrt (c * h)` for `blackTrinomialDownLog`. -/
theorem blackTrinomialDownLog_eq (σ h c : ℝ) :
    blackTrinomialDownLog σ h c = -(σ ^ 2 / 2) * h - σ * Real.sqrt (c * h) := by
  simp only [blackTrinomialDownLog_def, trinomialDownLog_def, zero_sub]

/-- Black's model upward multiplicative forward-rate factor. -/
noncomputable def blackTrinomialUpFactor (σ h c : ℝ) : ℝ := Real.exp (blackTrinomialUpLog σ h c)

/-- Definitional formula for `blackTrinomialUpFactor`. -/
@[grind =]
theorem blackTrinomialUpFactor_def (σ h c : ℝ) :
    blackTrinomialUpFactor σ h c = Real.exp (blackTrinomialUpLog σ h c) := by rfl

/-- Black's model middle multiplicative forward-rate factor. -/
noncomputable def blackTrinomialMidFactor (σ h : ℝ) : ℝ := Real.exp (blackTrinomialMidLog σ h)

/-- Definitional formula for `blackTrinomialMidFactor`. -/
@[grind =]
theorem blackTrinomialMidFactor_def (σ h : ℝ) :
    blackTrinomialMidFactor σ h = Real.exp (blackTrinomialMidLog σ h) := by rfl

/-- Black's model downward multiplicative forward-rate factor. -/
noncomputable def blackTrinomialDownFactor (σ h c : ℝ) : ℝ := Real.exp (blackTrinomialDownLog σ h c)

/-- Definitional formula for `blackTrinomialDownFactor`. -/
@[grind =]
theorem blackTrinomialDownFactor_def (σ h c : ℝ) :
    blackTrinomialDownFactor σ h c = Real.exp (blackTrinomialDownLog σ h c) := by rfl

/-- Multiplicative recombination identity for Black's forward-rate trinomial tree. -/
theorem blackTrinomialUpFactor_mul_downFactor (σ h c : ℝ) :
    blackTrinomialUpFactor σ h c * blackTrinomialDownFactor σ h c =
      blackTrinomialMidFactor σ h ^ 2 := by
  simp only [blackTrinomialUpFactor_def, blackTrinomialDownFactor_def, blackTrinomialMidFactor_def,
    blackTrinomialUpLog_def, blackTrinomialDownLog_def, blackTrinomialMidLog_def,
    ← trinomialUpFactor_def, ← trinomialDownFactor_def, ← trinomialMidFactor_def]
  exact trinomialUpFactor_mul_trinomialDownFactor 0 σ h c

/-- Geometric-mean recombination identity for Black's forward-rate trinomial tree. -/
theorem blackTrinomialMidFactor_eq_sqrt (σ h c : ℝ) :
    blackTrinomialMidFactor σ h =
      Real.sqrt (blackTrinomialUpFactor σ h c * blackTrinomialDownFactor σ h c) := by
  simp only [blackTrinomialUpFactor_def, blackTrinomialDownFactor_def, blackTrinomialMidFactor_def,
    blackTrinomialUpLog_def, blackTrinomialDownLog_def, blackTrinomialMidLog_def,
    ← trinomialUpFactor_def, ← trinomialDownFactor_def, ← trinomialMidFactor_def]
  exact trinomialMidFactor_eq_sqrt 0 σ h c

/-- Arithmetic-mean log-recombination identity for Black's forward-rate trinomial tree. -/
theorem blackTrinomialMidLog_eq_avg (σ h c : ℝ) :
    blackTrinomialMidLog σ h =
      (blackTrinomialUpLog σ h c + blackTrinomialDownLog σ h c) / 2 := by
  simp only [blackTrinomialUpLog_def, blackTrinomialDownLog_def, blackTrinomialMidLog_def]
  exact trinomialMidLog_eq_avg 0 σ h c

/-- Strict ordering `blackTrinomialDownFactor < blackTrinomialMidFactor` when `0 < σ, h, c`. -/
theorem blackTrinomialDownFactor_lt_midFactor {σ h c : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hc : 0 < c) :
    blackTrinomialDownFactor σ h c < blackTrinomialMidFactor σ h := by
  simp only [blackTrinomialDownFactor_def, blackTrinomialMidFactor_def,
    blackTrinomialDownLog_def, blackTrinomialMidLog_def,
    ← trinomialDownFactor_def, ← trinomialMidFactor_def]
  exact trinomialDownFactor_lt_trinomialMidFactor 0 hσ hh hc

/-- Strict ordering `blackTrinomialMidFactor < blackTrinomialUpFactor` when `0 < σ, h, c`. -/
theorem blackTrinomialMidFactor_lt_upFactor {σ h c : ℝ}
    (hσ : 0 < σ) (hh : 0 < h) (hc : 0 < c) :
    blackTrinomialMidFactor σ h < blackTrinomialUpFactor σ h c := by
  simp only [blackTrinomialMidFactor_def, blackTrinomialUpFactor_def,
    blackTrinomialMidLog_def, blackTrinomialUpLog_def,
    ← trinomialMidFactor_def, ← trinomialUpFactor_def]
  exact trinomialMidFactor_lt_trinomialUpFactor 0 hσ hh hc

/-- Discounted European call option price in the `n`-step trinomial tree, defined pathwise via
`ProbabilityTheory.callPayoff K`. -/
noncomputable def trinomialEuropeanCallPrice (n : ℕ) (S₀ r T u₀ m₀ d₀ p_u p_m p_d K : ℝ) : ℝ :=
  Real.exp (-r * T) *
    ∑ w : Fin n → Fin 3,
      wordProb p_u p_m p_d w *
        ProbabilityTheory.callPayoff K (trinomialPathPrice S₀ u₀ m₀ d₀ w)

/-- Definitional formula for `trinomialEuropeanCallPrice`. -/
@[grind =]
theorem trinomialEuropeanCallPrice_def (n : ℕ) (S₀ r T u₀ m₀ d₀ p_u p_m p_d K : ℝ) :
    trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      Real.exp (-r * T) *
        ∑ w : Fin n → Fin 3,
          wordProb p_u p_m p_d w *
            ProbabilityTheory.callPayoff K (trinomialPathPrice S₀ u₀ m₀ d₀ w) := by
  rfl

/-- Discounted European put option price in the `n`-step trinomial tree, defined pathwise via
`ProbabilityTheory.callPayoff (trinomialPathPrice S₀ u₀ m₀ d₀ w) K = (K - S_n(w))⁺`. -/
noncomputable def trinomialEuropeanPutPrice (n : ℕ) (S₀ r T u₀ m₀ d₀ p_u p_m p_d K : ℝ) : ℝ :=
  Real.exp (-r * T) *
    ∑ w : Fin n → Fin 3,
      wordProb p_u p_m p_d w *
        ProbabilityTheory.callPayoff (trinomialPathPrice S₀ u₀ m₀ d₀ w) K

/-- Definitional formula for `trinomialEuropeanPutPrice`. -/
@[grind =]
theorem trinomialEuropeanPutPrice_def (n : ℕ) (S₀ r T u₀ m₀ d₀ p_u p_m p_d K : ℝ) :
    trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      Real.exp (-r * T) *
        ∑ w : Fin n → Fin 3,
          wordProb p_u p_m p_d w *
            ProbabilityTheory.callPayoff (trinomialPathPrice S₀ u₀ m₀ d₀ w) K := by
  rfl

/-- Measure-integral representation of `trinomialEuropeanCallPrice` against
`trinomialPathMeasure n p_u p_m p_d` for nonnegative step weights. -/
theorem trinomialEuropeanCallPrice_eq_integral (n : ℕ) (S₀ r T u₀ m₀ d₀ : ℝ)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (K : ℝ) :
    trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      Real.exp (-r * T) *
        ∫ w, ProbabilityTheory.callPayoff K (trinomialPathPrice S₀ u₀ m₀ d₀ w)
          ∂trinomialPathMeasure n p_u p_m p_d := by
  rw [trinomialEuropeanCallPrice_def, trinomialPathMeasure_def,
    ProbabilityTheory.integral_finiteWeightMeasure (wordProb_nonneg hu hm hd), dotProduct]

/-- Measure-integral representation of `trinomialEuropeanPutPrice` against
`trinomialPathMeasure n p_u p_m p_d` for nonnegative step weights. -/
theorem trinomialEuropeanPutPrice_eq_integral (n : ℕ) (S₀ r T u₀ m₀ d₀ : ℝ)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (K : ℝ) :
    trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      Real.exp (-r * T) *
        ∫ w, ProbabilityTheory.callPayoff (trinomialPathPrice S₀ u₀ m₀ d₀ w) K
          ∂trinomialPathMeasure n p_u p_m p_d := by
  rw [trinomialEuropeanPutPrice_def, trinomialPathMeasure_def,
    ProbabilityTheory.integral_finiteWeightMeasure (wordProb_nonneg hu hm hd), dotProduct]

private theorem sum_wordProb_mul_payoff_eq_sum_triples
    (n : ℕ) (S₀ u₀ m₀ d₀ p_u p_m p_d : ℝ) (φ : ℝ → ℝ) :
    ∑ w : Fin n → Fin 3, wordProb p_u p_m p_d w * φ (trinomialPathPrice S₀ u₀ m₀ d₀ w) =
      ∑ t ∈ trinomialTriples n,
        (Nat.multinomial Finset.univ ![t.1, t.2.1, t.2.2] : ℝ) *
          (p_u ^ t.1 * p_m ^ t.2.1 * p_d ^ t.2.2) *
          φ (S₀ * u₀ ^ t.1 * m₀ ^ t.2.1 * d₀ ^ t.2.2) := by
  have hcongr : (∑ w : Fin n → Fin 3,
      wordProb p_u p_m p_d w * φ (trinomialPathPrice S₀ u₀ m₀ d₀ w)) =
      ∑ w : Fin n → Fin 3,
        (p_u ^ wordUpCount w * p_m ^ wordMidCount w * p_d ^ wordDownCount w) *
          φ (S₀ * u₀ ^ wordUpCount w * m₀ ^ wordMidCount w * d₀ ^ wordDownCount w) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [wordProb_def, trinomialPathPrice_eq_pow]
  rw [hcongr, sum_words_eq_sum_trinomialTriples n fun a b d ↦
    (p_u ^ a * p_m ^ b * p_d ^ d) * φ (S₀ * u₀ ^ a * m₀ ^ b * d₀ ^ d)]
  simp only [nsmul_eq_mul, mul_assoc]

/-- Trinomial-expansion node-sum formula for `trinomialEuropeanCallPrice` over
`trinomialTriples n` with multinomial path counts. -/
theorem trinomialEuropeanCallPrice_eq_sum_triples (n : ℕ) (S₀ r T u₀ m₀ d₀ p_u p_m p_d K : ℝ) :
    trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      Real.exp (-r * T) *
        ∑ t ∈ trinomialTriples n,
          (Nat.multinomial Finset.univ ![t.1, t.2.1, t.2.2] : ℝ) *
            (p_u ^ t.1 * p_m ^ t.2.1 * p_d ^ t.2.2) *
            ProbabilityTheory.callPayoff K (S₀ * u₀ ^ t.1 * m₀ ^ t.2.1 * d₀ ^ t.2.2) := by
  rw [trinomialEuropeanCallPrice_def,
    sum_wordProb_mul_payoff_eq_sum_triples n S₀ u₀ m₀ d₀ p_u p_m p_d
      (ProbabilityTheory.callPayoff K)]

/-- Trinomial-expansion node-sum formula for `trinomialEuropeanPutPrice` over
`trinomialTriples n` with multinomial path counts. -/
theorem trinomialEuropeanPutPrice_eq_sum_triples (n : ℕ) (S₀ r T u₀ m₀ d₀ p_u p_m p_d K : ℝ) :
    trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      Real.exp (-r * T) *
        ∑ t ∈ trinomialTriples n,
          (Nat.multinomial Finset.univ ![t.1, t.2.1, t.2.2] : ℝ) *
            (p_u ^ t.1 * p_m ^ t.2.1 * p_d ^ t.2.2) *
            ProbabilityTheory.callPayoff (S₀ * u₀ ^ t.1 * m₀ ^ t.2.1 * d₀ ^ t.2.2) K := by
  rw [trinomialEuropeanPutPrice_def,
    sum_wordProb_mul_payoff_eq_sum_triples n S₀ u₀ m₀ d₀ p_u p_m p_d
      (fun x ↦ ProbabilityTheory.callPayoff x K)]

/-- Total probability weight of reaching terminal lattice node `(n, j)` in an `n`-step recombining
trinomial tree. -/
noncomputable def trinomialNodeProb (n : ℕ) (p_u p_m p_d : ℝ) (j : ℕ) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin 3 ↦ n + wordUpCount w - wordDownCount w = j),
    wordProb p_u p_m p_d w

/-- Definitional formula for `trinomialNodeProb`. -/
@[grind =]
theorem trinomialNodeProb_def (n : ℕ) (p_u p_m p_d : ℝ) (j : ℕ) :
    trinomialNodeProb n p_u p_m p_d j =
      ∑ w ∈ Finset.univ.filter
        (fun w : Fin n → Fin 3 ↦ n + wordUpCount w - wordDownCount w = j),
        wordProb p_u p_m p_d w := by
  rfl

/-- Multinomial fiber-sum formula for `trinomialNodeProb n p_u p_m p_d j`. -/
theorem trinomialNodeProb_eq_sum_triples (n : ℕ) (p_u p_m p_d : ℝ) (j : ℕ) :
    trinomialNodeProb n p_u p_m p_d j =
      ∑ t ∈ (trinomialTriples n).filter (fun t ↦ n + t.1 - t.2.2 = j),
        (Nat.multinomial Finset.univ ![t.1, t.2.1, t.2.2] : ℝ) *
          (p_u ^ t.1 * p_m ^ t.2.1 * p_d ^ t.2.2) := by
  classical
  rw [trinomialNodeProb_def]
  have hrew : (∑ w ∈ Finset.univ.filter
      (fun w : Fin n → Fin 3 ↦ n + wordUpCount w - wordDownCount w = j),
      wordProb p_u p_m p_d w) =
      ∑ w : Fin n → Fin 3,
        if n + wordUpCount w - wordDownCount w = j then
          p_u ^ wordUpCount w * p_m ^ wordMidCount w * p_d ^ wordDownCount w
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs <;> simp [wordProb_def]
  rw [hrew, sum_words_eq_sum_trinomialTriples n fun a b d ↦
    if n + a - d = j then p_u ^ a * p_m ^ b * p_d ^ d else 0]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · rw [nsmul_eq_mul]
  · simp

/-- Sum of terminal node probabilities across all `2 * n + 1` nodes equals
`(p_u + p_m + p_d) ^ n`. -/
theorem sum_trinomialNodeProb (n : ℕ) (p_u p_m p_d : ℝ) :
    ∑ j ∈ Finset.range (2 * n + 1), trinomialNodeProb n p_u p_m p_d j =
      (p_u + p_m + p_d) ^ n := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Fin 3)))
    (t := Finset.range (2 * n + 1))
    (g := fun w : Fin n → Fin 3 ↦ n + wordUpCount w - wordDownCount w)
    (f := fun w : Fin n → Fin 3 ↦ wordProb p_u p_m p_d w)
    (fun w _ ↦ Finset.mem_range.mpr (by have := wordUpCount_le w; omega))
  simpa only [trinomialNodeProb_def, sum_wordProb_eq_one] using hfib

private theorem sum_wordProb_mul_payoff_eq_sum_nodes (n : ℕ) (S₀ : ℝ)
    {u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2) (p_u p_m p_d : ℝ) (φ : ℝ → ℝ) :
    ∑ w : Fin n → Fin 3, wordProb p_u p_m p_d w * φ (trinomialPathPrice S₀ u₀ m₀ d₀ w) =
      ∑ j ∈ Finset.range (2 * n + 1),
        trinomialNodeProb n p_u p_m p_d j * φ (trinomialNodePrice S₀ u₀ m₀ d₀ n j) := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n → Fin 3)))
    (t := Finset.range (2 * n + 1))
    (g := fun w : Fin n → Fin 3 ↦ n + wordUpCount w - wordDownCount w)
    (f := fun w : Fin n → Fin 3 ↦
      wordProb p_u p_m p_d w * φ (trinomialPathPrice S₀ u₀ m₀ d₀ w))
    (fun w _ ↦ Finset.mem_range.mpr (by have := wordUpCount_le w; omega))
  rw [← hfib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trinomialNodeProb_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [trinomialPathPrice_eq_trinomialNodePrice S₀ hrec w, (Finset.mem_filter.mp hw).2]

/-- Recombining `(2 * n + 1)`-node sum formula for `trinomialEuropeanCallPrice` when
`u₀ * d₀ = m₀ ^ 2`. -/
theorem trinomialEuropeanCallPrice_eq_sum_nodes (n : ℕ) (S₀ r T : ℝ)
    {u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2) (p_u p_m p_d K : ℝ) :
    trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      Real.exp (-r * T) *
        ∑ j ∈ Finset.range (2 * n + 1),
          trinomialNodeProb n p_u p_m p_d j *
            ProbabilityTheory.callPayoff K (trinomialNodePrice S₀ u₀ m₀ d₀ n j) := by
  rw [trinomialEuropeanCallPrice_def,
    sum_wordProb_mul_payoff_eq_sum_nodes n S₀ hrec p_u p_m p_d
      (ProbabilityTheory.callPayoff K)]

/-- Recombining `(2 * n + 1)`-node sum formula for `trinomialEuropeanPutPrice` when
`u₀ * d₀ = m₀ ^ 2`. -/
theorem trinomialEuropeanPutPrice_eq_sum_nodes (n : ℕ) (S₀ r T : ℝ)
    {u₀ m₀ d₀ : ℝ} (hrec : u₀ * d₀ = m₀ ^ 2) (p_u p_m p_d K : ℝ) :
    trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      Real.exp (-r * T) *
        ∑ j ∈ Finset.range (2 * n + 1),
          trinomialNodeProb n p_u p_m p_d j *
            ProbabilityTheory.callPayoff (trinomialNodePrice S₀ u₀ m₀ d₀ n j) K := by
  rw [trinomialEuropeanPutPrice_def,
    sum_wordProb_mul_payoff_eq_sum_nodes n S₀ hrec p_u p_m p_d
      (fun x ↦ ProbabilityTheory.callPayoff x K)]

/-- Expected terminal asset price across all trinomial paths equals
`S₀ * (p_u * u₀ + p_m * m₀ + p_d * d₀) ^ n`. -/
theorem sum_wordProb_mul_trinomialPathPrice (n : ℕ) (S₀ u₀ m₀ d₀ p_u p_m p_d : ℝ) :
    ∑ w : Fin n → Fin 3, wordProb p_u p_m p_d w * trinomialPathPrice S₀ u₀ m₀ d₀ w =
      S₀ * (p_u * u₀ + p_m * m₀ + p_d * d₀) ^ n := by
  have hcongr : (∑ w : Fin n → Fin 3,
      wordProb p_u p_m p_d w * trinomialPathPrice S₀ u₀ m₀ d₀ w) =
      S₀ * ∑ w : Fin n → Fin 3, wordProb (p_u * u₀) (p_m * m₀) (p_d * d₀) w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [wordProb_def, trinomialPathPrice_eq_pow, wordProb_def, mul_pow, mul_pow, mul_pow]
    ring
  rw [hcongr, sum_wordProb_eq_one]

/-- General trinomial put--call parity for normalized weights `p_u + p_m + p_d = 1`:
`π_c - π_p = exp (-r * T) * S₀ * (p_u * u₀ + p_m * m₀ + p_d * d₀) ^ n - exp (-r * T) * K`. -/
theorem trinomialEuropeanCallPrice_sub_putPrice (n : ℕ) (S₀ r T u₀ m₀ d₀ : ℝ)
    {p_u p_m p_d : ℝ} (hprob : p_u + p_m + p_d = 1) (K : ℝ) :
    trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K -
        trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      Real.exp (-r * T) * S₀ * (p_u * u₀ + p_m * m₀ + p_d * d₀) ^ n -
        Real.exp (-r * T) * K := by
  have hpay : ∀ x : ℝ,
      ProbabilityTheory.callPayoff K x - ProbabilityTheory.callPayoff x K = x - K := fun x ↦ by
    simp only [ProbabilityTheory.callPayoff_apply]
    rcases le_total K x with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  rw [trinomialEuropeanCallPrice_def, trinomialEuropeanPutPrice_def, ← mul_sub,
    ← Finset.sum_sub_distrib]
  have hsum : (∑ w : Fin n → Fin 3,
      (wordProb p_u p_m p_d w * ProbabilityTheory.callPayoff K (trinomialPathPrice S₀ u₀ m₀ d₀ w) -
        wordProb p_u p_m p_d w *
          ProbabilityTheory.callPayoff (trinomialPathPrice S₀ u₀ m₀ d₀ w) K)) =
      S₀ * (p_u * u₀ + p_m * m₀ + p_d * d₀) ^ n - K := by
    have hpt : ∀ w : Fin n → Fin 3,
        wordProb p_u p_m p_d w * ProbabilityTheory.callPayoff K (trinomialPathPrice S₀ u₀ m₀ d₀ w) -
          wordProb p_u p_m p_d w *
            ProbabilityTheory.callPayoff (trinomialPathPrice S₀ u₀ m₀ d₀ w) K =
          wordProb p_u p_m p_d w * trinomialPathPrice S₀ u₀ m₀ d₀ w -
            wordProb p_u p_m p_d w * K := fun w ↦ by
      rw [← mul_sub, hpay, mul_sub]
    rw [Finset.sum_congr rfl fun w _ ↦ hpt w, Finset.sum_sub_distrib,
      sum_wordProb_mul_trinomialPathPrice, ← Finset.sum_mul, sum_wordProb_eq_one, hprob, one_pow,
      one_mul]
  rw [hsum]
  ring

/-- Risk-neutral trinomial put--call parity under the one-step martingale condition
`p_u * u₀ + p_m * m₀ + p_d * d₀ = Real.exp (r * h)` with `(n : ℝ) * h = T`:
`π_c - π_p = S₀ - Real.exp (-r * T) * K`. -/
theorem trinomialEuropeanCallPrice_sub_putPrice_of_martingale (n : ℕ) (S₀ r T h u₀ m₀ d₀ : ℝ)
    {p_u p_m p_d : ℝ} (hprob : p_u + p_m + p_d = 1) (hT : (n : ℝ) * h = T)
    (hmart : p_u * u₀ + p_m * m₀ + p_d * d₀ = Real.exp (r * h)) (K : ℝ) :
    trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K -
        trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      S₀ - Real.exp (-r * T) * K := by
  rw [trinomialEuropeanCallPrice_sub_putPrice n S₀ r T u₀ m₀ d₀ hprob K, hmart, ← Real.exp_nat_mul]
  have hexp : Real.exp (-r * T) * S₀ * Real.exp ((n : ℝ) * (r * h)) = S₀ := by
    have harg : (n : ℝ) * (r * h) = r * T := by
      calc
        (n : ℝ) * (r * h) = r * ((n : ℝ) * h) := by ring
        _ = r * T := by rw [hT]
    rw [harg, mul_comm (Real.exp (-r * T)) S₀, mul_assoc, ← Real.exp_add]
    simp
  rw [hexp]

/-- Risk-neutral trinomial put--call parity for `n ≠ 0` and `h = T / n`:
when `p_u * u₀ + p_m * m₀ + p_d * d₀ = Real.exp (r * (T / n))`,
`π_c - π_p = S₀ - Real.exp (-r * T) * K`. -/
theorem trinomialEuropeanCallPrice_sub_putPrice_of_martingale_div {n : ℕ} (hn : n ≠ 0)
    (S₀ r T u₀ m₀ d₀ : ℝ) {p_u p_m p_d : ℝ} (hprob : p_u + p_m + p_d = 1)
    (hmart : p_u * u₀ + p_m * m₀ + p_d * d₀ = Real.exp (r * (T / n))) (K : ℝ) :
    trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K -
        trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K =
      S₀ - Real.exp (-r * T) * K :=
  trinomialEuropeanCallPrice_sub_putPrice_of_martingale n S₀ r T (T / n) u₀ m₀ d₀ hprob
    (mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hn)) hmart K

end BinomialBlackAndOptions

end Papers.arxiv_2204_10692
