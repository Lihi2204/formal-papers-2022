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

public import PaperLib.Probability.Finance.Superhedging.AmericanOption
public import Papers.arxiv_2204_10692.MartingaleMeasure

/-!
# American Option Pricing by Backward Dynamic Programming, Snell Envelope, and Benchmarks

This module formalizes Section 6.1 (pricing American call and put options by backward recursion on
the recombining trinomial tree) and concrete intended-domain benchmarks from Sections 5 and 6 of
Hossein Nohrouzian, Anatoliy Malyarenko, and Ying Ni, "Constructing Trinomial Models Based on
Cubature Method on Wiener Space: Applications to Pricing Financial Derivatives"
(`arXiv:2204.10692v1`):

1. **Backward dynamic programming on the recombining trinomial lattice**:
   `trinomialAmericanValue` and `trinomialEuropeanValue`, terminal and Bellman recurrence
   identities, European-below-American dominance (`trinomialEuropeanValue_le_americanValue`), and
   equivalence of the lattice European value at `(0, 0)` with pathwise risk-neutral expectations
   `trinomialEuropeanCallPrice` and `trinomialEuropeanPutPrice`.
2. **Snell-envelope and optimal-stopping equivalence**:
   almost-everywhere and pointwise bridges (`discountedAmericanValue_trinomial_ae_eq`,
   `discountedAmericanValue_trinomial_eq`, `integral_discountedAmericanValue_trinomial_zero`)
   connecting `ProbabilityTheory.discountedAmericanValue` on `trinomialFiltration n` to
   `trinomialAmericanValue`, together with optimal-stopping supremum attainment over admissible
   stopping times (`isGreatest_trinomialAmericanValue_stoppedValue`).
3. **Non-dividend American call no-early-exercise and strict American put early exercise**:
   equality of non-dividend American and European call values across all lattice nodes under
   submartingale or exact martingale drift
   (`trinomialAmericanCall_eq_europeanCall_of_submartingale`,
   `trinomialAmericanCall_eq_europeanCall_of_martingale`), and a strict early-exercise witness for
   American puts (`exists_strict_early_exercise_americanPut`).
4. **Concrete intended-domain non-vacuity benchmarks**:
   `benchmark_blackScholes_trinomial_witness`, `benchmark_extended_trinomial_witness`, and
   `benchmark_american_call_no_early_exercise_witness`.

## Main declarations

* `Papers.arxiv_2204_10692.trinomialAmericanValue`,
  `Papers.arxiv_2204_10692.trinomialEuropeanValue`,
  `Papers.arxiv_2204_10692.trinomialEuropeanValue_eq_expectation`,
  `Papers.arxiv_2204_10692.discountedAmericanValue_trinomial_ae_eq`,
  `Papers.arxiv_2204_10692.discountedAmericanValue_trinomial_eq`,
  `Papers.arxiv_2204_10692.integral_discountedAmericanValue_trinomial_zero`,
  `Papers.arxiv_2204_10692.isGreatest_trinomialAmericanValue_stoppedValue`.
* `Papers.arxiv_2204_10692.trinomialAmericanCall_eq_europeanCall_of_submartingale`,
  `Papers.arxiv_2204_10692.trinomialAmericanCall_eq_europeanCall_of_martingale`,
  `Papers.arxiv_2204_10692.trinomialAmericanCall_eq_europeanCall_of_submartingale_terminal`,
  `Papers.arxiv_2204_10692.trinomialEuropeanPut_le_americanPut`,
  `Papers.arxiv_2204_10692.exists_strict_early_exercise_americanPut`.
* `Papers.arxiv_2204_10692.benchmark_blackScholes_trinomial_witness`,
  `Papers.arxiv_2204_10692.benchmark_extended_trinomial_witness`,
  `Papers.arxiv_2204_10692.benchmark_american_call_no_early_exercise_witness`.

## Source correspondence

* Section 6.1 ("Pricing American options using the trinomial tree", backward recursion, non-dividend
  American call coincidence with European call, and American put early exercise) in
  `Nohrouzianetal.tex`:
  `trinomialAmericanValue`, `trinomialEuropeanValue`, `discountedAmericanValue_trinomial_ae_eq`,
  `discountedAmericanValue_trinomial_eq`, `isGreatest_trinomialAmericanValue_stoppedValue`,
  `trinomialAmericanCall_eq_europeanCall_of_submartingale`,
  `trinomialAmericanCall_eq_europeanCall_of_martingale`,
  `trinomialAmericanCall_eq_europeanCall_of_submartingale_terminal`,
  `trinomialEuropeanPut_le_americanPut`, `exists_strict_early_exercise_americanPut`.
* Sections 5 & 6 concrete parameter benchmarks:
  `benchmark_blackScholes_trinomial_witness`, `benchmark_extended_trinomial_witness`,
  `benchmark_american_call_no_early_exercise_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10692

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators MeasureTheory ProbabilityTheory

/-! ### American option pricing by backward dynamic programming and optimal stopping -/

section AmericanOption

/-- Structural backward recursion helper for `trinomialAmericanValue` over `k` remaining steps from
lattice node `(i, j)`. -/
noncomputable def trinomialAmericanAux (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j)
  | k + 1, i, j =>
      max (Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j))
        (disc * (p_u * trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) (j + 2) +
                 p_m * trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) (j + 1) +
                 p_d * trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) j))

/-- Base case (`0` remaining steps) of `trinomialAmericanAux`. -/
@[simp]
theorem trinomialAmericanAux_zero (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ) (Φ : ℝ → ℝ) (i j : ℕ) :
    trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ 0 i j =
      Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j) := by rfl

/-- Inductive step (`k + 1` remaining steps) of `trinomialAmericanAux`. -/
@[simp]
theorem trinomialAmericanAux_succ (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ) (Φ : ℝ → ℝ) (k i j : ℕ) :
    trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (k + 1) i j =
      max (Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j))
        (disc * (p_u * trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) (j + 2) +
                 p_m * trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) (j + 1) +
                 p_d * trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) j)) := by
  rfl

/-- Recombining lattice backward dynamic programming value of an American option with payoff `Φ`
at step `i` and state index `j` (`0 ≤ j ≤ 2 * i`) on an `n`-step trinomial tree. -/
noncomputable def trinomialAmericanValue (n : ℕ) (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) (i j : ℕ) : ℝ :=
  trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (n - i) i j

/-- Definitional formula for `trinomialAmericanValue`. -/
@[grind =]
theorem trinomialAmericanValue_def (n : ℕ) (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) (i j : ℕ) :
    trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ i j =
      trinomialAmericanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (n - i) i j := by rfl

/-- At or after maturity (`n ≤ i`), `trinomialAmericanValue` equals
`Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j)`. -/
theorem trinomialAmericanValue_terminal {n : ℕ} (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) {i : ℕ} (hi : n ≤ i) (j : ℕ) :
    trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ i j =
      Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j) := by
  rw [trinomialAmericanValue_def, Nat.sub_eq_zero_of_le hi, trinomialAmericanAux_zero]

/-- One-step backward Bellman equation for `trinomialAmericanValue` when `i < n`. -/
theorem trinomialAmericanValue_step {n : ℕ} (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) {i : ℕ} (hi : i < n) (j : ℕ) :
    trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ i j =
      max (Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j))
        (disc * (p_u * trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (i + 1) (j + 2) +
                 p_m * trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (i + 1) (j + 1) +
                 p_d * trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (i + 1) j)) := by
  rw [trinomialAmericanValue_def, trinomialAmericanValue_def, trinomialAmericanValue_def,
    trinomialAmericanValue_def, show n - i = (n - (i + 1)) + 1 by omega,
    trinomialAmericanAux_succ]

/-- Structural backward recursion helper for `trinomialEuropeanValue` over `k` remaining steps from
lattice node `(i, j)`. -/
noncomputable def trinomialEuropeanAux (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j)
  | k + 1, i, j =>
      disc * (p_u * trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) (j + 2) +
              p_m * trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) (j + 1) +
              p_d * trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) j)

/-- Base case (`0` remaining steps) of `trinomialEuropeanAux`. -/
@[simp]
theorem trinomialEuropeanAux_zero (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ) (Φ : ℝ → ℝ) (i j : ℕ) :
    trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ 0 i j =
      Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j) := by rfl

/-- Inductive step (`k + 1` remaining steps) of `trinomialEuropeanAux`. -/
@[simp]
theorem trinomialEuropeanAux_succ (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ) (Φ : ℝ → ℝ) (k i j : ℕ) :
    trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (k + 1) i j =
      disc * (p_u * trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) (j + 2) +
              p_m * trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) (j + 1) +
              p_d * trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ k (i + 1) j) := by
  rfl

/-- Recombining lattice backward dynamic programming value of a European option with payoff `Φ`
at step `i` and state index `j` on an `n`-step trinomial tree. -/
noncomputable def trinomialEuropeanValue (n : ℕ) (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) (i j : ℕ) : ℝ :=
  trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (n - i) i j

/-- Definitional formula for `trinomialEuropeanValue`. -/
@[grind =]
theorem trinomialEuropeanValue_def (n : ℕ) (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) (i j : ℕ) :
    trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ i j =
      trinomialEuropeanAux S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (n - i) i j := by rfl

/-- At or after maturity (`n ≤ i`), `trinomialEuropeanValue` equals
`Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j)`. -/
theorem trinomialEuropeanValue_terminal {n : ℕ} (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) {i : ℕ} (hi : n ≤ i) (j : ℕ) :
    trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ i j =
      Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j) := by
  rw [trinomialEuropeanValue_def, Nat.sub_eq_zero_of_le hi, trinomialEuropeanAux_zero]

/-- One-step backward recurrence for `trinomialEuropeanValue` when `i < n`. -/
theorem trinomialEuropeanValue_step {n : ℕ} (S₀ u₀ m₀ d₀ disc p_u p_m p_d : ℝ)
    (Φ : ℝ → ℝ) {i : ℕ} (hi : i < n) (j : ℕ) :
    trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ i j =
      disc * (p_u * trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (i + 1) (j + 2) +
              p_m * trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (i + 1) (j + 1) +
              p_d * trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ (i + 1) j) := by
  rw [trinomialEuropeanValue_def, trinomialEuropeanValue_def, trinomialEuropeanValue_def,
    trinomialEuropeanValue_def, show n - i = (n - (i + 1)) + 1 by omega,
    trinomialEuropeanAux_succ]

/-- Pointwise dominance `trinomialEuropeanValue ≤ trinomialAmericanValue` whenever `0 ≤ disc` and
`0 ≤ p_u, 0 ≤ p_m, 0 ≤ p_d`. -/
theorem trinomialEuropeanValue_le_americanValue (n : ℕ) (S₀ u₀ m₀ d₀ : ℝ) {disc p_u p_m p_d : ℝ}
    (hdisc : 0 ≤ disc) (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d)
    (Φ : ℝ → ℝ) (i j : ℕ) :
    trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ i j ≤
      trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ i j := by
  obtain ⟨k, hk⟩ : ∃ k, n - i = k := ⟨n - i, rfl⟩
  induction k generalizing i j with
  | zero =>
    have hni : n ≤ i := by omega
    rw [trinomialEuropeanValue_terminal S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ hni j,
      trinomialAmericanValue_terminal S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ hni j]
  | succ k ih =>
    have hi : i < n := by omega
    rw [trinomialEuropeanValue_step S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ hi j,
      trinomialAmericanValue_step S₀ u₀ m₀ d₀ disc p_u p_m p_d Φ hi j]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih (i + 1) (j + 2) (by omega)) hu)
      (mul_le_mul_of_nonneg_left (ih (i + 1) (j + 1) (by omega)) hm))
      (mul_le_mul_of_nonneg_left (ih (i + 1) j (by omega)) hd)) hdisc)

private def nodeIdx (i : ℕ) {n : ℕ} (w : Fin n → Fin 3) : ℕ :=
  i + prefixUpCount i w - prefixDownCount i w

@[simp] private lemma nodeIdx_zero {n : ℕ} (w : Fin n → Fin 3) : nodeIdx 0 w = 0 := by
  simp [nodeIdx]

private lemma nodeIdx_eq_of_prefix_eq {n i : ℕ} {w₁ w₂ : Fin n → Fin 3}
    (h : trinomialPrefix n i w₁ = trinomialPrefix n i w₂) : nodeIdx i w₁ = nodeIdx i w₂ := by
  simp only [nodeIdx, prefixUpCount_def, prefixDownCount_def,
    prefixStepCount_eq_of_prefix_eq h stepUp, prefixStepCount_eq_of_prefix_eq h stepDown]

private lemma nodeIdx_update_succ {n i : ℕ} (hi : i < n) (w : Fin n → Fin 3) :
    nodeIdx (i + 1) (Function.update w ⟨i, hi⟩ stepUp) = nodeIdx i w + 2 ∧
    nodeIdx (i + 1) (Function.update w ⟨i, hi⟩ stepMid) = nodeIdx i w + 1 ∧
    nodeIdx (i + 1) (Function.update w ⟨i, hi⟩ stepDown) = nodeIdx i w := by
  have hcnt := prefixUpCount_add_mid_add_down i w
  rw [min_eq_left hi.le] at hcnt
  have hpd_le : prefixDownCount i w ≤ i := by omega
  have hpref_upd : ∀ s : Fin 3,
      trinomialPrefix n i (Function.update w ⟨i, hi⟩ s) = trinomialPrefix n i w := fun s ↦
    trinomialPrefix_eq_iff.mpr fun t ht ↦
      Function.update_of_ne (fun h : t = ⟨i, hi⟩ ↦ by
        have : t.1 = i := congrArg Fin.val h; omega) s w
  have hpu : ∀ s, prefixUpCount i (Function.update w ⟨i, hi⟩ s) = prefixUpCount i w := fun s ↦ by
    rw [prefixUpCount_def, prefixUpCount_def]
    exact prefixStepCount_eq_of_prefix_eq (hpref_upd s) stepUp
  have hpd : ∀ s, prefixDownCount i (Function.update w ⟨i, hi⟩ s) = prefixDownCount i w :=
    fun s ↦ by
      rw [prefixDownCount_def, prefixDownCount_def]
      exact prefixStepCount_eq_of_prefix_eq (hpref_upd s) stepDown
  have hpu_succ : ∀ s, prefixUpCount (i + 1) (Function.update w ⟨i, hi⟩ s) =
      prefixUpCount i w + if s = stepUp then 1 else 0 := fun s ↦ by
    rw [prefixUpCount_def, prefixStepCount_succ hi, Function.update_self,
      ← prefixUpCount_def, hpu s]
  have hpd_succ : ∀ s, prefixDownCount (i + 1) (Function.update w ⟨i, hi⟩ s) =
      prefixDownCount i w + if s = stepDown then 1 else 0 := fun s ↦ by
    rw [prefixDownCount_def, prefixStepCount_succ hi, Function.update_self,
      ← prefixDownCount_def, hpd s]
  have hne1 : stepUp ≠ stepDown := by decide
  have hne2 : stepMid ≠ stepUp := by decide
  have hne3 : stepMid ≠ stepDown := by decide
  have hne4 : stepDown ≠ stepUp := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp only [nodeIdx, hpu_succ, hpd_succ, ↓reduceIte, hne1]; omega
  · simp only [nodeIdx, hpu_succ, hpd_succ, hne2, hne3, ↓reduceIte]; omega
  · simp only [nodeIdx, hpu_succ, hpd_succ, hne4, ↓reduceIte]; omega

private lemma lattice_backward_bridge {n : ℕ} (S₀ r h u₀ m₀ d₀ : ℝ)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d)
    (hsum : p_u + p_m + p_d = 1) (Φ : ℝ → ℝ) (op : ℝ → ℝ → ℝ)
    (hop : ∀ c : ℝ, 0 ≤ c → ∀ x y : ℝ, c * op x y = op (c * x) (c * y))
    (V : ℕ → ℕ → ℝ) (hVt : ∀ j, V n j = Φ (trinomialNodePrice S₀ u₀ m₀ d₀ n j))
    (hVs : ∀ i < n, ∀ j, V i j = op (Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i j))
      (Real.exp (-r * h) * (p_u * V (i + 1) (j + 2) + p_m * V (i + 1) (j + 1) +
        p_d * V (i + 1) j)))
    (Z : ℕ → (Fin n → Fin 3) → ℝ)
    (hZt : Z n =ᵐ[trinomialPathMeasure n p_u p_m p_d] fun w ↦
      Real.exp (-r * (n : ℝ) * h) * Φ (trinomialNodePrice S₀ u₀ m₀ d₀ n (nodeIdx n w)))
    (hZs : ∀ i < n, Z i =ᵐ[trinomialPathMeasure n p_u p_m p_d] fun w ↦
      op (Real.exp (-r * (i : ℝ) * h) * Φ (trinomialNodePrice S₀ u₀ m₀ d₀ i (nodeIdx i w)))
        ((trinomialPathMeasure n p_u p_m p_d)[Z (i + 1) | trinomialFiltration n i] w)) :
    ∀ i ≤ n, Z i =ᵐ[trinomialPathMeasure n p_u p_m p_d] fun w ↦
      Real.exp (-r * (i : ℝ) * h) * V i (nodeIdx i w) := by
  let Q := trinomialPathMeasure n p_u p_m p_d
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_trinomialPathMeasure hu hm hd hsum
  intro i hi_le
  obtain ⟨k, hk⟩ : ∃ k, n - i = k := ⟨n - i, rfl⟩
  induction k generalizing i with
  | zero =>
    have hin : i = n := by omega
    subst hin
    simpa only [hVt] using hZt
  | succ k ih =>
    have hi : i < n := by omega
    have hsm : StronglyMeasurable[trinomialFiltration n (i + 1)]
        (fun w ↦ Real.exp (-r * ((i + 1 : ℕ) : ℝ) * h) * V (i + 1) (nodeIdx (i + 1) w)) := by
      rw [stronglyMeasurable_trinomialFiltration_iff]
      intro w₁ w₂ hp; rw [nodeIdx_eq_of_prefix_eq hp]
    have hce := (condExp_congr_ae (ih (i + 1) hi (by omega))).trans
      (condExp_trinomialFiltration_succ hi hu hm hd hsum hsm)
    refine (hZs i hi).trans ?_
    filter_upwards [hce] with w hw
    rcases nodeIdx_update_succ hi w with ⟨hu2, hm1, hd0⟩
    rw [hw, hu2, hm1, hd0, hVs i hi (nodeIdx i w), hop _ (Real.exp_pos _).le]
    congr 1
    rw [show Real.exp (-r * ((i + 1 : ℕ) : ℝ) * h) =
      Real.exp (-r * (i : ℝ) * h) * Real.exp (-r * h) by
        rw [← Real.exp_add]; congr 1; push_cast; ring]
    ring

/-- Discounted European lattice value `trinomialEuropeanValue ... 0 0` equals the risk-neutral
path expectation
`Real.exp (-r * (n : ℝ) * h) * ∑ w, wordProb p_u p_m p_d w * Φ (trinomialPathPrice ... w)`. -/
theorem trinomialEuropeanValue_eq_expectation (n : ℕ) (S₀ r h u₀ m₀ d₀ : ℝ)
    (hrec : u₀ * d₀ = m₀ ^ 2) {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m)
    (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (Φ : ℝ → ℝ) :
    trinomialEuropeanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ 0 0 =
      Real.exp (-r * (n : ℝ) * h) *
        ∑ w : Fin n → Fin 3,
          wordProb p_u p_m p_d w * Φ (trinomialPathPrice S₀ u₀ m₀ d₀ w) := by
  let Q := trinomialPathMeasure n p_u p_m p_d
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_trinomialPathMeasure hu hm hd hsum
  let payoff : (Fin n → Fin 3) → ℝ := fun w ↦
    Real.exp (-r * (n : ℝ) * h) * Φ (trinomialPathPrice S₀ u₀ m₀ d₀ w)
  have hsm_n : StronglyMeasurable[trinomialFiltration n n] payoff := by
    rw [stronglyMeasurable_trinomialFiltration_iff]
    intro w₁ w₂ hp; rw [show w₁ = w₂ from funext fun j ↦ trinomialPrefix_eq_iff.mp hp j j.2]
  have hZt : Q[payoff | trinomialFiltration n n] =ᵐ[Q] fun w ↦
      Real.exp (-r * (n : ℝ) * h) * Φ (trinomialNodePrice S₀ u₀ m₀ d₀ n (nodeIdx n w)) := by
    rw [condExp_of_stronglyMeasurable ((trinomialFiltration n).le n) hsm_n Integrable.of_finite]
    refine ae_of_all Q fun w ↦ ?_
    have hp := trinomialPrefixStock_eq_trinomialNodePrice S₀ hrec le_rfl w
    rw [trinomialPrefixStock_of_le S₀ u₀ m₀ d₀ le_rfl w] at hp
    dsimp only [payoff, nodeIdx]; rw [hp]
  have hbr := lattice_backward_bridge S₀ r h u₀ m₀ d₀ hu hm hd hsum Φ (fun _ y ↦ y)
    (fun _ _ _ _ ↦ rfl) (trinomialEuropeanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ)
    (fun j ↦ trinomialEuropeanValue_terminal S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ le_rfl j)
    (fun i hi j ↦ trinomialEuropeanValue_step S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ hi j)
    (fun i ↦ Q[payoff | trinomialFiltration n i]) hZt
    (fun i _ ↦ (condExp_condExp_of_le ((trinomialFiltration n).mono (Nat.le_succ i))
      ((trinomialFiltration n).le (i + 1))).symm) 0 (Nat.zero_le n)
  have hint : ∫ w, Q[payoff | trinomialFiltration n 0] w ∂Q =
      ∫ w, Real.exp (-r * ((0 : ℕ) : ℝ) * h) *
        trinomialEuropeanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ 0
          (nodeIdx 0 w) ∂Q := integral_congr_ae hbr
  rw [integral_condExp ((trinomialFiltration n).le 0)] at hint
  simp only [nodeIdx_zero, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul,
    integral_const, probReal_univ, one_smul] at hint
  dsimp only [Q] at hint
  rw [trinomialPathMeasure_def, integral_finiteWeightMeasure (wordProb_nonneg hu hm hd),
    dotProduct] at hint
  rw [← hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp only [payoff]; ring

/-- European lattice call value at `(0, 0)` equals `trinomialEuropeanCallPrice`. -/
theorem trinomialEuropeanValue_call_zero {n : ℕ} (hn : n ≠ 0) (S₀ r T u₀ m₀ d₀ : ℝ)
    (hrec : u₀ * d₀ = m₀ ^ 2) {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m)
    (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (K : ℝ) :
    trinomialEuropeanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * (T / n))) p_u p_m p_d
        (ProbabilityTheory.callPayoff K) 0 0 =
      trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K := by
  rw [trinomialEuropeanValue_eq_expectation n S₀ r (T / n) u₀ m₀ d₀ hrec hu hm hd hsum,
    trinomialEuropeanCallPrice_def,
    show -r * (n : ℝ) * (T / n) = -r * T by field_simp [Nat.cast_ne_zero.mpr hn]]

/-- European lattice put value at `(0, 0)` equals `trinomialEuropeanPutPrice`. -/
theorem trinomialEuropeanValue_put_zero {n : ℕ} (hn : n ≠ 0) (S₀ r T u₀ m₀ d₀ : ℝ)
    (hrec : u₀ * d₀ = m₀ ^ 2) {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m)
    (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (K : ℝ) :
    trinomialEuropeanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * (T / n))) p_u p_m p_d
        (fun s ↦ ProbabilityTheory.callPayoff s K) 0 0 =
      trinomialEuropeanPutPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K := by
  rw [trinomialEuropeanValue_eq_expectation n S₀ r (T / n) u₀ m₀ d₀ hrec hu hm hd hsum,
    trinomialEuropeanPutPrice_def,
    show -r * (n : ℝ) * (T / n) = -r * T by field_simp [Nat.cast_ne_zero.mpr hn]]

/-- Almost-everywhere Snell-envelope bridge identifying `ProbabilityTheory.discountedAmericanValue`
on the trinomial filtration with `trinomialAmericanValue`. -/
theorem discountedAmericanValue_trinomial_ae_eq (n : ℕ) (S₀ r h u₀ m₀ d₀ : ℝ)
    (hrec : u₀ * d₀ = m₀ ^ 2) {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m)
    (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (Φ : ℝ → ℝ) {i : ℕ} (hi : i ≤ n) :
    ProbabilityTheory.discountedAmericanValue (trinomialFiltration n)
        (trinomialPathMeasure n p_u p_m p_d) n
        (fun k _ ↦ Real.exp (r * (k : ℝ) * h))
        (fun k w ↦ Φ (trinomialPrefixStock S₀ u₀ m₀ d₀ k w)) i =ᵐ[
      trinomialPathMeasure n p_u p_m p_d]
      fun w ↦ Real.exp (-r * (i : ℝ) * h) *
        trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ i
          (i + prefixUpCount i w - prefixDownCount i w) := by
  let Q := trinomialPathMeasure n p_u p_m p_d
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_trinomialPathMeasure hu hm hd hsum
  let B : ℕ → (Fin n → Fin 3) → ℝ := fun k _ ↦ Real.exp (r * (k : ℝ) * h)
  let Y : ℕ → (Fin n → Fin 3) → ℝ := fun k w ↦ Φ (trinomialPrefixStock S₀ u₀ m₀ d₀ k w)
  have hdiv : ∀ k ≤ n, ∀ w, Y k w / B k w = Real.exp (-r * (k : ℝ) * h) *
      Φ (trinomialNodePrice S₀ u₀ m₀ d₀ k (nodeIdx k w)) := fun k hk w ↦ by
    rw [show Y k w = Φ (trinomialPrefixStock S₀ u₀ m₀ d₀ k w) from rfl,
      show B k w = Real.exp (r * (k : ℝ) * h) from rfl,
      trinomialPrefixStock_eq_trinomialNodePrice S₀ hrec hk w,
      div_eq_mul_inv, ← Real.exp_neg, show -(r * (k : ℝ) * h) = -r * (k : ℝ) * h by ring, mul_comm]
    rfl
  refine lattice_backward_bridge S₀ r h u₀ m₀ d₀ hu hm hd hsum Φ max
    (fun c hc x y ↦ mul_max_of_nonneg x y hc)
    (trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ)
    (fun j ↦ trinomialAmericanValue_terminal S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ le_rfl j)
    (fun k hk j ↦ trinomialAmericanValue_step S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ hk j)
    (ProbabilityTheory.discountedAmericanValue (trinomialFiltration n) Q n B Y)
    (ae_of_all Q fun w ↦ by rw [ProbabilityTheory.discountedAmericanValue_self, hdiv n le_rfl w])
    (fun k hk ↦ ae_of_all Q fun w ↦ by
      rw [ProbabilityTheory.discountedAmericanValue_of_lt _ _ hk, hdiv k hk.le w]) i hi

/-- Pointwise Snell-envelope bridge everywhere on `Fin n → Fin 3` when `0 < p_u, p_m, p_d`. -/
theorem discountedAmericanValue_trinomial_eq (n : ℕ) (S₀ r h u₀ m₀ d₀ : ℝ)
    (hrec : u₀ * d₀ = m₀ ^ 2) {p_u p_m p_d : ℝ} (hu : 0 < p_u) (hm : 0 < p_m)
    (hd : 0 < p_d) (hsum : p_u + p_m + p_d = 1) (Φ : ℝ → ℝ) {i : ℕ} (hi : i ≤ n)
    (w : Fin n → Fin 3) :
    ProbabilityTheory.discountedAmericanValue (trinomialFiltration n)
        (trinomialPathMeasure n p_u p_m p_d) n
        (fun k _ ↦ Real.exp (r * (k : ℝ) * h))
        (fun k w' ↦ Φ (trinomialPrefixStock S₀ u₀ m₀ d₀ k w')) i w =
      Real.exp (-r * (i : ℝ) * h) *
        trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ i
          (i + prefixUpCount i w - prefixDownCount i w) := by
  let Q := trinomialPathMeasure n p_u p_m p_d
  have hQprob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_trinomialPathMeasure hu.le hm.le hd.le hsum
  have hae := discountedAmericanValue_trinomial_ae_eq n S₀ r h u₀ m₀ d₀ hrec
    hu.le hm.le hd.le hsum Φ hi
  by_contra hne
  have hqw0 : Q {w} = 0 :=
    le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans (ae_iff.mp hae).le) bot_le
  exact trinomialPathMeasure_singleton_ne_zero n hu hm hd w hqw0

/-- Expected Snell envelope at `t = 0` equals `trinomialAmericanValue ... 0 0`. -/
theorem integral_discountedAmericanValue_trinomial_zero (n : ℕ) (S₀ r h u₀ m₀ d₀ : ℝ)
    (hrec : u₀ * d₀ = m₀ ^ 2) {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m)
    (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (Φ : ℝ → ℝ) :
    ∫ w, ProbabilityTheory.discountedAmericanValue (trinomialFiltration n)
        (trinomialPathMeasure n p_u p_m p_d) n
        (fun k _ ↦ Real.exp (r * (k : ℝ) * h))
        (fun k w' ↦ Φ (trinomialPrefixStock S₀ u₀ m₀ d₀ k w')) 0 w ∂
        (trinomialPathMeasure n p_u p_m p_d) =
      trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ 0 0 := by
  have hQprob : IsProbabilityMeasure (trinomialPathMeasure n p_u p_m p_d) :=
    isProbabilityMeasure_trinomialPathMeasure hu hm hd hsum
  rw [integral_congr_ae (discountedAmericanValue_trinomial_ae_eq n S₀ r h u₀ m₀ d₀ hrec
    hu hm hd hsum Φ (Nat.zero_le n))]
  simp

/-- **Bellman Optimal Stopping Representation on the Recombining Trinomial Tree**: at `t = 0`,
`trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ 0 0` is the greatest
expected discounted stopped payoff across all `[0, n]`-admissible stopping times on
`trinomialFiltration n`. -/
theorem isGreatest_trinomialAmericanValue_stoppedValue (n : ℕ) (S₀ r h u₀ m₀ d₀ : ℝ)
    (hrec : u₀ * d₀ = m₀ ^ 2) {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m)
    (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1) (Φ : ℝ → ℝ) :
    IsGreatest
      ((fun τ ↦ ∫ w, MeasureTheory.stoppedValue
          (fun k w' ↦ Φ (trinomialPrefixStock S₀ u₀ m₀ d₀ k w') /
            Real.exp (r * (k : ℝ) * h)) τ w ∂(trinomialPathMeasure n p_u p_m p_d)) ''
        {τ | ProbabilityTheory.IsAdmissibleStoppingTime (trinomialFiltration n) 0 n τ})
      (trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d Φ 0 0) := by
  let Q := trinomialPathMeasure n p_u p_m p_d
  have hQprob : IsProbabilityMeasure Q := isProbabilityMeasure_trinomialPathMeasure hu hm hd hsum
  rw [← integral_discountedAmericanValue_trinomial_zero n S₀ r h u₀ m₀ d₀ hrec hu hm hd hsum Φ]
  refine ProbabilityTheory.isGreatest_integral_discountedAmerican_stoppedValue (Nat.zero_le n)
    (fun k _ ↦ ?_) (fun _ _ ↦ Integrable.of_finite)
  rw [stronglyMeasurable_trinomialFiltration_iff]
  intro w₁ w₂ hp
  have hps : trinomialPrefixStock S₀ u₀ m₀ d₀ k w₁ = trinomialPrefixStock S₀ u₀ m₀ d₀ k w₂ := by
    simp only [trinomialPrefixStock_def, hp]
  rw [hps]

private lemma callPayoff_le_trinomialEuropeanValue (n : ℕ) {S₀ u₀ m₀ d₀ : ℝ}
    (hS₀ : 0 ≤ S₀) (hu₀ : 0 ≤ u₀) (hm₀ : 0 ≤ m₀) (hd₀ : 0 ≤ d₀) (hrec : u₀ * d₀ = m₀ ^ 2)
    {disc p_u p_m p_d : ℝ} (hdisc : 0 ≤ disc) (hdisc1 : disc ≤ 1)
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    (hsub : 1 ≤ disc * (p_u * u₀ + p_m * m₀ + p_d * d₀)) {K : ℝ} (hK : 0 ≤ K) :
    ∀ {i j : ℕ}, i ≤ n → j ≤ 2 * i →
      ProbabilityTheory.callPayoff K (trinomialNodePrice S₀ u₀ m₀ d₀ i j) ≤
        trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d
          (ProbabilityTheory.callPayoff K) i j := by
  let V := trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d (ProbabilityTheory.callPayoff K)
  let S := trinomialNodePrice S₀ u₀ m₀ d₀
  let μ := p_u * u₀ + p_m * m₀ + p_d * d₀
  have hnonneg : ∀ i j, 0 ≤ V i j := fun i j ↦ by
    obtain ⟨k, hk⟩ : ∃ k, n - i = k := ⟨n - i, rfl⟩
    induction k generalizing i j with
    | zero =>
      dsimp only [V]
      rw [trinomialEuropeanValue_terminal S₀ u₀ m₀ d₀ disc p_u p_m p_d _ (by omega) j,
        ProbabilityTheory.callPayoff_apply]; exact le_max_right _ _
    | succ k ih =>
      dsimp only [V]
      rw [trinomialEuropeanValue_step S₀ u₀ m₀ d₀ disc p_u p_m p_d _ (by omega) j]
      exact mul_nonneg hdisc (add_nonneg (add_nonneg
        (mul_nonneg hu (ih (i + 1) (j + 2) (by omega)))
        (mul_nonneg hm (ih (i + 1) (j + 1) (by omega))))
        (mul_nonneg hd (ih (i + 1) j (by omega))))
  have hlow : ∀ {i j : ℕ}, i ≤ n → j ≤ 2 * i →
      S i j * (disc * μ) ^ (n - i) - K * disc ^ (n - i) ≤ V i j := by
    intro i j hi hj
    obtain ⟨k, hk⟩ : ∃ k, n - i = k := ⟨n - i, rfl⟩
    induction k generalizing i j with
    | zero =>
      dsimp only [V, S]
      rw [trinomialEuropeanValue_terminal S₀ u₀ m₀ d₀ disc p_u p_m p_d _ (by omega) j, hk,
        pow_zero, pow_zero, mul_one, mul_one, ProbabilityTheory.callPayoff_apply]
      exact le_max_left _ _
    | succ k ih =>
      have hin : i < n := by omega
      have hnk : n - (i + 1) = k := by omega
      have ihu := ih (i := i + 1) (j := j + 2) (by omega) (by omega) hnk
      have ihm := ih (i := i + 1) (j := j + 1) (by omega) (by omega) hnk
      have ihd := ih (i := i + 1) (j := j) (by omega) (by omega) hnk
      dsimp only [S] at ihu ihm ihd ⊢
      rw [trinomialNodePrice_step_up S₀ hrec hj] at ihu
      rw [trinomialNodePrice_step_mid S₀ u₀ m₀ d₀ hj] at ihm
      rw [trinomialNodePrice_step_down S₀ hrec hj] at ihd
      have hcomb := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left ihu hu) (mul_le_mul_of_nonneg_left ihm hm))
        (mul_le_mul_of_nonneg_left ihd hd)) hdisc
      have hid : disc * (p_u * ((trinomialNodePrice S₀ u₀ m₀ d₀ i j * u₀) * (disc * μ) ^ k -
          K * disc ^ k) + p_m * ((trinomialNodePrice S₀ u₀ m₀ d₀ i j * m₀) * (disc * μ) ^ k -
          K * disc ^ k) + p_d * ((trinomialNodePrice S₀ u₀ m₀ d₀ i j * d₀) * (disc * μ) ^ k -
          K * disc ^ k)) =
          trinomialNodePrice S₀ u₀ m₀ d₀ i j * (disc * μ) ^ (k + 1) - K * disc ^ (k + 1) := by
        calc _ = disc * (μ * trinomialNodePrice S₀ u₀ m₀ d₀ i j * (disc * μ) ^ k -
            (p_u + p_m + p_d) * K * disc ^ k) := by dsimp only [μ]; ring
          _ = disc * (μ * trinomialNodePrice S₀ u₀ m₀ d₀ i j * (disc * μ) ^ k -
            1 * K * disc ^ k) := by rw [hsum]
          _ = trinomialNodePrice S₀ u₀ m₀ d₀ i j * (disc * μ) ^ (k + 1) -
            K * disc ^ (k + 1) := by rw [pow_succ', pow_succ']; ring
      have hstepV := trinomialEuropeanValue_step S₀ u₀ m₀ d₀ disc p_u p_m p_d
        (ProbabilityTheory.callPayoff K) hin j
      rw [← hnk] at hid; rw [hk, ← hnk]; dsimp only [V] at hcomb hstepV ⊢; linarith
  intro i j hi hj
  rw [ProbabilityTheory.callPayoff_apply]
  refine max_le ?_ (hnonneg i j)
  have hS_nn : 0 ≤ S i j := by
    dsimp only [S]; rw [trinomialNodePrice_def]; split_ifs <;> positivity
  have h1 : S i j ≤ S i j * (disc * μ) ^ (n - i) := le_mul_of_one_le_right hS_nn (one_le_pow₀ hsub)
  have h2 : K * disc ^ (n - i) ≤ K := mul_le_of_le_one_right hK (pow_le_one₀ hdisc hdisc1)
  linarith [hlow hi hj]

/-- **American Call No-Early-Exercise Theorem (Submartingale Drift)**: when `0 ≤ disc ≤ 1`,
`0 ≤ K`, `0 ≤ S₀, u₀, m₀, d₀`, `u₀ * d₀ = m₀ ^ 2`, and
`1 ≤ disc * (p_u * u₀ + p_m * m₀ + p_d * d₀)`, the American call value equals the European call
value at every node `(i, j)`. -/
theorem trinomialAmericanCall_eq_europeanCall_of_submartingale (n : ℕ) {S₀ u₀ m₀ d₀ : ℝ}
    (hS₀ : 0 ≤ S₀) (hu₀ : 0 ≤ u₀) (hm₀ : 0 ≤ m₀) (hd₀ : 0 ≤ d₀) (hrec : u₀ * d₀ = m₀ ^ 2)
    {disc p_u p_m p_d : ℝ} (hdisc : 0 ≤ disc) (hdisc1 : disc ≤ 1)
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    (hsub : 1 ≤ disc * (p_u * u₀ + p_m * m₀ + p_d * d₀)) {K : ℝ} (hK : 0 ≤ K)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ 2 * i) :
    trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d
        (ProbabilityTheory.callPayoff K) i j =
      trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d
        (ProbabilityTheory.callPayoff K) i j := by
  obtain ⟨k, hk⟩ : ∃ k, n - i = k := ⟨n - i, rfl⟩
  induction k generalizing i j with
  | zero =>
    have hni : n ≤ i := by omega
    rw [trinomialAmericanValue_terminal S₀ u₀ m₀ d₀ disc p_u p_m p_d _ hni j,
      trinomialEuropeanValue_terminal S₀ u₀ m₀ d₀ disc p_u p_m p_d _ hni j]
  | succ k ih =>
    have hin : i < n := by omega
    have hnk : n - (i + 1) = k := by omega
    rw [trinomialAmericanValue_step S₀ u₀ m₀ d₀ disc p_u p_m p_d _ hin j,
      ih (i := i + 1) (j := j + 2) (by omega) (by omega) hnk,
      ih (i := i + 1) (j := j + 1) (by omega) (by omega) hnk,
      ih (i := i + 1) (j := j) (by omega) (by omega) hnk,
      ← trinomialEuropeanValue_step S₀ u₀ m₀ d₀ disc p_u p_m p_d _ hin j]
    exact max_eq_right
      (callPayoff_le_trinomialEuropeanValue n hS₀ hu₀ hm₀ hd₀ hrec hdisc hdisc1 hu hm hd hsum
        hsub hK hi hj)

/-- **American Call No-Early-Exercise Theorem (Exact Martingale)**: under the risk-neutral
martingale condition `disc * (p_u * u₀ + p_m * m₀ + p_d * d₀) = 1` with `0 ≤ disc ≤ 1` and
`0 ≤ K`, the American call value equals the European call value at every node `(i, j)`. -/
theorem trinomialAmericanCall_eq_europeanCall_of_martingale (n : ℕ) {S₀ u₀ m₀ d₀ : ℝ}
    (hS₀ : 0 ≤ S₀) (hu₀ : 0 ≤ u₀) (hm₀ : 0 ≤ m₀) (hd₀ : 0 ≤ d₀) (hrec : u₀ * d₀ = m₀ ^ 2)
    {disc p_u p_m p_d : ℝ} (hdisc : 0 ≤ disc) (hdisc1 : disc ≤ 1)
    (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (hsum : p_u + p_m + p_d = 1)
    (hmart : disc * (p_u * u₀ + p_m * m₀ + p_d * d₀) = 1) {K : ℝ} (hK : 0 ≤ K)
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ 2 * i) :
    trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d
        (ProbabilityTheory.callPayoff K) i j =
      trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d
        (ProbabilityTheory.callPayoff K) i j :=
  trinomialAmericanCall_eq_europeanCall_of_submartingale n hS₀ hu₀ hm₀ hd₀ hrec hdisc hdisc1
    hu hm hd hsum hmart.ge hK hi hj

/-- At `t = 0`, the American call value coincides with `trinomialEuropeanCallPrice`. -/
theorem trinomialAmericanCall_eq_europeanCall_of_submartingale_terminal {n : ℕ} (hn : n ≠ 0)
    {S₀ r T u₀ m₀ d₀ : ℝ} (hS₀ : 0 ≤ S₀) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hu₀ : 0 ≤ u₀) (hm₀ : 0 ≤ m₀) (hd₀ : 0 ≤ d₀) (hrec : u₀ * d₀ = m₀ ^ 2)
    {p_u p_m p_d : ℝ} (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d)
    (hsum : p_u + p_m + p_d = 1)
    (hsub : 1 ≤ Real.exp (-r * (T / n)) * (p_u * u₀ + p_m * m₀ + p_d * d₀))
    {K : ℝ} (hK : 0 ≤ K) :
    trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * (T / n))) p_u p_m p_d
        (ProbabilityTheory.callPayoff K) 0 0 =
      trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K := by
  have hdisc1 : Real.exp (-r * (T / n)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    rw [neg_mul, neg_nonpos]; positivity)
  rw [trinomialAmericanCall_eq_europeanCall_of_submartingale n hS₀ hu₀ hm₀ hd₀ hrec
    (Real.exp_pos _).le hdisc1 hu hm hd hsum hsub hK (Nat.zero_le n) le_rfl,
    trinomialEuropeanValue_call_zero hn S₀ r T u₀ m₀ d₀ hrec hu hm hd hsum K]

/-- European put lattice value is always bounded above by the American put lattice value. -/
theorem trinomialEuropeanPut_le_americanPut (n : ℕ) (S₀ u₀ m₀ d₀ : ℝ) {disc p_u p_m p_d : ℝ}
    (hdisc : 0 ≤ disc) (hu : 0 ≤ p_u) (hm : 0 ≤ p_m) (hd : 0 ≤ p_d) (K : ℝ) (i j : ℕ) :
    trinomialEuropeanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d
        (fun s ↦ ProbabilityTheory.callPayoff s K) i j ≤
      trinomialAmericanValue n S₀ u₀ m₀ d₀ disc p_u p_m p_d
        (fun s ↦ ProbabilityTheory.callPayoff s K) i j :=
  trinomialEuropeanValue_le_americanValue n S₀ u₀ m₀ d₀ hdisc hu hm hd _ i j

/-- **Strict Early-Exercise American Put Witness**: there exist positive trinomial parameters
`(n, S₀, r, h, u₀, m₀, d₀, p_u, p_m, p_d, K)` satisfying recombination `u₀ * d₀ = m₀ ^ 2` and the
risk-neutral martingale condition `Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀` such that the
American put strictly exceeds the European put at `t = 0`. -/
theorem exists_strict_early_exercise_americanPut :
    ∃ (n : ℕ) (S₀ r h u₀ m₀ d₀ p_u p_m p_d K : ℝ),
      0 < n ∧ 0 < S₀ ∧ 0 < r ∧ 0 < h ∧ 0 < u₀ ∧ 0 < m₀ ∧ 0 < d₀ ∧
      u₀ * d₀ = m₀ ^ 2 ∧ 0 < p_u ∧ 0 < p_m ∧ 0 < p_d ∧ p_u + p_m + p_d = 1 ∧
      Real.exp (r * h) = p_u * u₀ + p_m * m₀ + p_d * d₀ ∧ 0 < K ∧
      trinomialEuropeanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d
        (fun s ↦ ProbabilityTheory.callPayoff s K) 0 0 <
      trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d
        (fun s ↦ ProbabilityTheory.callPayoff s K) 0 0 := by
  refine ⟨1, 1, Real.log (11 / 8), 1, 2, 1, 1 / 2, 1 / 2, 1 / 4, 1 / 4, 2,
    by norm_num, by norm_num, Real.log_pos (by norm_num), by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · rw [mul_one, Real.exp_log (by norm_num)]; norm_num
  · have hexp : Real.exp (-Real.log (11 / 8) * 1) = 8 / 11 := by
      rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    simp only [trinomialEuropeanValue_def, trinomialAmericanValue_def, Nat.sub_zero,
      trinomialEuropeanAux_succ, trinomialEuropeanAux_zero,
      trinomialAmericanAux_succ, trinomialAmericanAux_zero,
      trinomialNodePrice_def, ProbabilityTheory.callPayoff_apply, hexp]
    norm_num

end AmericanOption

/-! ### Concrete intended-domain non-vacuity benchmarks -/

section Benchmarks

/-- Concrete 2-step Black--Scholes cubature trinomial benchmark (`n = 2`, `r = 1 / 20`,
`σ = 1 / 5`, `T = 1`, `c = 3`), verifying positive probabilities, strict factor ordering,
recombination, probability measure normalization, and the `O(h ^ 3)` martingale-gap bound. -/
theorem benchmark_blackScholes_trinomial_witness :
    let n : ℕ := 2
    let r : ℝ := 1 / 20
    let σ : ℝ := 1 / 5
    let h : ℝ := 1 / 2
    let c : ℝ := 3
    let u₀ := trinomialUpFactor r σ h c
    let m₀ := trinomialMidFactor r σ h
    let d₀ := trinomialDownFactor r σ h c
    let p_u := trinomialUpProb c
    let p_m := trinomialMidProb c
    let p_d := trinomialDownProb c
    0 < p_u ∧ 0 < p_m ∧ 0 < p_d ∧ p_u + p_m + p_d = 1 ∧
      u₀ * d₀ = m₀ ^ 2 ∧ d₀ < m₀ ∧ m₀ < u₀ ∧
      IsProbabilityMeasure (trinomialMeasure n c) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {h' : ℝ}, 0 ≤ h' → h' ≤ 1 →
        |trinomialMartingaleGap r σ c h'| ≤ C * h' ^ 3 := by
  dsimp only
  have hc1 : (1 : ℝ) ≤ 3 := by norm_num
  obtain ⟨C, hC0, hbound⟩ := abs_trinomialMartingaleGap_sub_sq_le (1 / 20) (1 / 5)
    (by norm_num : (0 : ℝ) < 3)
  refine ⟨trinomialUpProb_pos hc1, trinomialMidProb_pos (by norm_num),
    trinomialDownProb_pos hc1, trinomialUpProb_add_mid_add_down (by norm_num),
    trinomialUpFactor_mul_trinomialDownFactor _ _ _ _,
    trinomialDownFactor_lt_trinomialMidFactor _ (by norm_num) (by norm_num) (by norm_num),
    trinomialMidFactor_lt_trinomialUpFactor _ (by norm_num) (by norm_num) (by norm_num),
    isProbabilityMeasure_trinomialMeasure hc1, C, hC0, fun {h'} hh0 hh1 ↦ ?_⟩
  simpa only [sub_self, zero_div, zero_mul, sub_zero] using hbound hh0 hh1

/-- Concrete 2-step extended trinomial martingale and American put early-exercise benchmark
(`n = 2`, `S₀ = 100`, `r = Real.log (11 / 8)`, `h = 1`, `u₀ = 2`, `m₀ = 1`, `d₀ = 1 / 2`,
`p_m = 1 / 4`, `K = 200`). -/
theorem benchmark_extended_trinomial_witness :
    let n : ℕ := 2
    let S₀ : ℝ := 100
    let r : ℝ := Real.log (11 / 8)
    let h : ℝ := 1
    let u₀ : ℝ := 2
    let m₀ : ℝ := 1
    let d₀ : ℝ := 1 / 2
    let p_m : ℝ := 1 / 4
    ∃ p_u p_d : ℝ,
      0 ≤ p_u ∧ 0 ≤ p_m ∧ 0 ≤ p_d ∧ p_u + p_m + p_d = 1 ∧
      MeasureTheory.Martingale (discountedTrinomialStock S₀ r h u₀ m₀ d₀)
        (trinomialFiltration n) (trinomialPathMeasure n p_u p_m p_d) ∧
      (∀ k : ℕ, ∫ w, |discountedTrinomialStock S₀ r h u₀ m₀ d₀ k w| ∂
        (trinomialPathMeasure n p_u p_m p_d) = S₀) ∧
      trinomialEuropeanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d
        (fun s ↦ ProbabilityTheory.callPayoff s 200) 0 0 <
      trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * h)) p_u p_m p_d
        (fun s ↦ ProbabilityTheory.callPayoff s 200) 0 0 := by
  dsimp only
  have hexp : Real.exp (Real.log (11 / 8) * 1) = 11 / 8 := by
    rw [mul_one, Real.exp_log (by norm_num)]
  obtain ⟨p_u, p_d, hu, hm, hd, hsum, _, hmart⟩ := exists_riskNeutral_trinomialProbs
    (r := Real.log (11 / 8)) (h := 1) (u₀ := 2) (m₀ := 1) (d₀ := 1 / 2) (p_m := 1 / 4)
    (by rw [hexp]; norm_num) (by rw [hexp]; norm_num)
    (by norm_num) (by norm_num) (by rw [hexp]; norm_num) (by rw [hexp]; norm_num)
  have hM := (martingale_discountedTrinomialStock_iff (by norm_num : (0 : ℝ) < 100)
    (Real.log (11 / 8)) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : 1 ≤ 2) hu hm hd hsum).mpr hmart
  have hint : ∀ k : ℕ, ∫ w, |discountedTrinomialStock 100 (Real.log (11 / 8)) 1 2 1 (1 / 2) k w| ∂
      (trinomialPathMeasure 2 p_u (1 / 4) p_d) = 100 := fun k ↦
    integral_abs_discountedTrinomialStock_of_martingale (by norm_num) (Real.log (11 / 8)) 1
      (by norm_num) (by norm_num) (by norm_num) k hu hm hd hsum hmart
  refine ⟨p_u, p_d, hu, hm, hd, hsum, hM, hint, ?_⟩
  have hpu : p_u = 1 / 2 := by linarith [hexp]
  have hpd : p_d = 1 / 4 := by linarith
  have hexp_neg : Real.exp (-Real.log (11 / 8) * 1) = 8 / 11 := by
    rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  simp only [trinomialEuropeanValue_def, trinomialAmericanValue_def, Nat.sub_zero,
    trinomialEuropeanAux_succ, trinomialEuropeanAux_zero,
    trinomialAmericanAux_succ, trinomialAmericanAux_zero,
    trinomialNodePrice_def, ProbabilityTheory.callPayoff_apply,
    hpu, hpd, hexp_neg]
  norm_num

/-- Concrete 2-step American call no-early-exercise and Snell-envelope benchmark (`n = 2`,
`S₀ = 100`, `r = Real.log (11 / 8)`, `T = 2`, `u₀ = 2`, `m₀ = 1`, `d₀ = 1 / 2`, `p_u = 1 / 2`,
`p_m = 1 / 4`, `p_d = 1 / 4`, `K = 110`). -/
theorem benchmark_american_call_no_early_exercise_witness :
    let n : ℕ := 2
    let S₀ : ℝ := 100
    let r : ℝ := Real.log (11 / 8)
    let T : ℝ := 2
    let u₀ : ℝ := 2
    let m₀ : ℝ := 1
    let d₀ : ℝ := 1 / 2
    let p_u : ℝ := 1 / 2
    let p_m : ℝ := 1 / 4
    let p_d : ℝ := 1 / 4
    let K : ℝ := 110
    trinomialAmericanValue n S₀ u₀ m₀ d₀ (Real.exp (-r * (T / n))) p_u p_m p_d
        (ProbabilityTheory.callPayoff K) 0 0 =
      trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K ∧
    ∫ w, ProbabilityTheory.discountedAmericanValue (trinomialFiltration n)
        (trinomialPathMeasure n p_u p_m p_d) n
        (fun k _ ↦ Real.exp (r * (k : ℝ) * (T / n)))
        (fun k w' ↦ ProbabilityTheory.callPayoff K (trinomialPrefixStock S₀ u₀ m₀ d₀ k w')) 0 w ∂
        (trinomialPathMeasure n p_u p_m p_d) =
      trinomialEuropeanCallPrice n S₀ r T u₀ m₀ d₀ p_u p_m p_d K := by
  dsimp only
  have hsub : 1 ≤ Real.exp (-Real.log (11 / 8) * (2 / (2 : ℕ))) *
      ((1 / 2 : ℝ) * 2 + (1 / 4) * 1 + (1 / 4) * (1 / 2)) := by
    rw [show (2 : ℝ) / (2 : ℕ) = 1 by norm_num, mul_one, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hcall := trinomialAmericanCall_eq_europeanCall_of_submartingale_terminal
    (by norm_num : (2 : ℕ) ≠ 0) (S₀ := 100) (r := Real.log (11 / 8)) (T := 2)
    (u₀ := 2) (m₀ := 1) (d₀ := 1 / 2) (p_u := 1 / 2) (p_m := 1 / 4) (p_d := 1 / 4)
    (K := 110) (by norm_num) (Real.log_pos (by norm_num)).le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsub (by norm_num)
  have hint := integral_discountedAmericanValue_trinomial_zero 2 100 (Real.log (11 / 8))
    (2 / (2 : ℕ)) 2 1 (1 / 2) (by norm_num) (p_u := 1 / 2) (p_m := 1 / 4) (p_d := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (ProbabilityTheory.callPayoff 110)
  exact ⟨hcall, hint.trans hcall⟩

end Benchmarks

end Papers.arxiv_2204_10692
