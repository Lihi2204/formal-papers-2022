module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On
   Permutations Avoiding Partially Ordered Patterns Defined by Bipartite Graphs",
   arXiv:2204.08936, https://arxiv.org/abs/2204.08936, DOI: https://doi.org/10.37236/11199.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08936.NPatternDefs

public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Closed-Form and Generating-Function Solvers for the Three N-Pattern Wilf Classes

Algebraic closed-form (including Pascal-telescoping of $\sum_{i=0}^{n-1} \binom{n+2i-1}{3i}$) and
ordinary generating function derivations for the three N-pattern Wilf-equivalence recurrences in
Section 3 of Sergey Kitaev and Artem Pyatkin, *On permutations
avoiding partially ordered patterns defined by bipartite graphs* (`arXiv:2204.08936`,
`main.tex`, lines 416–843), under standard Lean axioms.

## Main declarations

- `four_mul_avoidCount_classOne`, `avoidCount_classOne_guard`, `avoidCount_classOne`,
  `avoidCount_classOne_rat`, `avoidCount_classOne_init`, `mul_avoidOgf_classOne`,
  `avoidOgf_classOne`: closed form $(3^n - 2n + 3)/4$ and rational OGF
  $(1 - 2X)^2 / ((1 - 3X)(1 - X)^2)$ for the Wilf-class 1 recurrence
  $a(n) = 4a(n - 1) - 3a(n - 2) + 1$ ($n \ge 2$).
- `avoidCount_classTwo`, `avoidCount_classTwo_init`, `mul_avoidOgf_classTwo`,
  `avoidOgf_classTwo`: closed-form binomial sum $\sum_{i=0}^{n-1} \binom{n+2i-1}{3i}$ ($n \ge 1$)
  and rational OGF $(1 - 3X + X^2) / (1 - 4X + 3X^2 - X^3)$ for the Wilf-class 2 recurrence
  $a(n) = 4a(n - 1) - 3a(n - 2) + a(n - 3)$ ($n \ge 3$).
- `avoidCount_classThree_init`, `mul_avoidOgf_classThree`, `avoidOgf_classThree`: initial counts
  and rational OGF $(1 - 2X - 2X^2) / (1 - 3X - X^2 + X^3)$ for the Wilf-class 3 recurrence
  $a(n) = 3a(n - 1) + a(n - 2) - a(n - 3)$ ($n \ge 4$).

## Source correspondence

Corresponds to Section 3 of `main.tex`
(`arXiv:2204.08936`):
- Closed form and OGF in  /  and Table 1 Wilf-class 1
  (lines 431–437, 481–482): `four_mul_avoidCount_classOne`, `avoidCount_classOne`,
  `avoidCount_classOne_rat`, `avoidCount_classOne_init`, `mul_avoidOgf_classOne`,
  `avoidOgf_classOne`.
- Closed form and OGF in  /  and Table 1 Wilf-class 2
  (lines 454–460, 690–691): `avoidCount_classTwo`, `avoidCount_classTwo_init`,
  `mul_avoidOgf_classTwo`, `avoidOgf_classTwo`.
- Initial terms and OGF for Table 1 Wilf-class 3 (lines 809–811, 1060–1074):
  `avoidCount_classThree_init`, `mul_avoidOgf_classThree`, `avoidOgf_classThree`.

## Formalization Notes

None in the closed-form or generating-function derivations proved here. For Wilf-class 2
( and ), the three-term recurrence
$a(n) = 4a(n - 1) - 3a(n - 2) + a(n - 3)$ applies for $n \ge 3$ with initial values
$a(0) = 1$, $a(1) = 1$, $a(2) = 2$; explicit counterexamples at $n = 2$ are proved in
`Papers.arxiv_2204_08936.NPatternClassTwo3124` and
`Papers.arxiv_2204_08936.NPatternClassTwo1423`.
-/

public section

namespace Papers.arxiv_2204_08936

open PosetPattern

section SharedWilfClassSolvers

private lemma coeff_C_mul_X_pow (c : ℚ) (f : PowerSeries ℚ) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k * f) =
      if k ≤ n then c * PowerSeries.coeff (n - k) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul]
  by_cases h : k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [le_add_iff_nonneg_right, zero_le, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [add_comm k m, PowerSeries.coeff_X_pow_mul]
  · simp only [h, ↓reduceIte, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_zero fun p hp ↦ ?_, mul_zero]
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hne : p.1 ≠ k := by omega
    simp [PowerSeries.coeff_X_pow, hne]

private lemma cubic_ogf_eq (f : PowerSeries ℚ) (c₁ c₂ c₃ d₀ d₁ d₂ : ℚ)
    (h0 : PowerSeries.coeff 0 f = d₀)
    (h1 : PowerSeries.coeff 1 f + c₁ * PowerSeries.coeff 0 f = d₁)
    (h2 : PowerSeries.coeff 2 f + c₁ * PowerSeries.coeff 1 f + c₂ * PowerSeries.coeff 0 f = d₂)
    (hrec : ∀ m : ℕ,
      PowerSeries.coeff (m + 3) f + c₁ * PowerSeries.coeff (m + 2) f +
        c₂ * PowerSeries.coeff (m + 1) f + c₃ * PowerSeries.coeff m f = 0) :
    (1 + PowerSeries.C c₁ * PowerSeries.X + PowerSeries.C c₂ * PowerSeries.X ^ 2 +
        PowerSeries.C c₃ * PowerSeries.X ^ 3) * f =
      PowerSeries.C d₀ + PowerSeries.C d₁ * PowerSeries.X +
        PowerSeries.C d₂ * PowerSeries.X ^ 2 := by
  ext n
  have hlhs :
      (1 + PowerSeries.C c₁ * PowerSeries.X + PowerSeries.C c₂ * PowerSeries.X ^ 2 +
          PowerSeries.C c₃ * PowerSeries.X ^ 3) * f =
        f + PowerSeries.C c₁ * PowerSeries.X ^ 1 * f +
          PowerSeries.C c₂ * PowerSeries.X ^ 2 * f +
          PowerSeries.C c₃ * PowerSeries.X ^ 3 * f := by ring
  have hrhs :
      PowerSeries.C d₀ + PowerSeries.C d₁ * PowerSeries.X +
          PowerSeries.C d₂ * PowerSeries.X ^ 2 =
        PowerSeries.C d₀ + PowerSeries.C d₁ * PowerSeries.X ^ 1 +
          PowerSeries.C d₂ * PowerSeries.X ^ 2 := by ring
  rw [hlhs, hrhs, map_add, map_add, map_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
    coeff_C_mul_X_pow, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  match n with
  | 0 => simp [h0]
  | 1 => simpa using h1
  | 2 => simpa [add_assoc] using h2
  | m + 3 =>
    simp only [show 1 ≤ m + 3 by omega, show 2 ≤ m + 3 by omega, show 3 ≤ m + 3 by omega,
      show ¬ m + 3 = 0 by omega, show ¬ m + 3 = 1 by omega, show ¬ m + 3 = 2 by omega,
      ↓reduceIte, mul_zero, add_zero, show m + 3 - 1 = m + 2 by omega,
      show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel]
    exact hrec m

/-- Exact additive closed form `4 * a(n) + 2 * n = 3 ^ n + 3` for any POP `p` satisfying
`a(1) = 1` and `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` for all `n ≥ 2`. -/
theorem four_mul_avoidCount_classOne {p : PosetPattern} (h1 : p.avoidCount 1 = 1)
    (hrec : ∀ n ≥ 2,
      (p.avoidCount n : ℤ) = 4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) + 1)
    (n : ℕ) : 4 * p.avoidCount n + 2 * n = 3 ^ n + 3 := by
  match n with
  | 0 => simp
  | 1 => rw [h1]; rfl
  | m + 2 =>
    have ih0 : 4 * (p.avoidCount m : ℤ) + 2 * (m : ℤ) = (3 : ℤ) ^ m + 3 := by
      exact_mod_cast four_mul_avoidCount_classOne h1 hrec m
    have ih1 : 4 * (p.avoidCount (m + 1) : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) =
        (3 : ℤ) ^ (m + 1) + 3 := by exact_mod_cast four_mul_avoidCount_classOne h1 hrec (m + 1)
    have hr := hrec (m + 2) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hr
    have hstep : 4 * (p.avoidCount (m + 2) : ℤ) + 2 * ((m + 2 : ℕ) : ℤ) =
        (3 : ℤ) ^ (m + 2) + 3 := by
      push_cast at ih1 ⊢
      have hp1 : (3 : ℤ) ^ (m + 1) = 3 * (3 : ℤ) ^ m := by ring
      have hp2 : (3 : ℤ) ^ (m + 2) = 9 * (3 : ℤ) ^ m := by ring
      linarith
    exact_mod_cast hstep

/-- Positivity and divisibility guards `2 * n ≤ 3 ^ n + 3` and `4 ∣ 3 ^ n + 3 - 2 * n` for any POP
`p` satisfying `a(1) = 1` and `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`). -/
theorem avoidCount_classOne_guard {p : PosetPattern} (h1 : p.avoidCount 1 = 1)
    (hrec : ∀ n ≥ 2,
      (p.avoidCount n : ℤ) = 4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) + 1)
    (n : ℕ) : 2 * n ≤ 3 ^ n + 3 ∧ 4 ∣ 3 ^ n + 3 - 2 * n := by
  have h := four_mul_avoidCount_classOne h1 hrec n
  exact ⟨by omega, ⟨p.avoidCount n, by omega⟩⟩

/-- Closed-form natural-number formula `a(n) = (3 ^ n + 3 - 2 * n) / 4` for any POP `p` satisfying
`a(1) = 1` and `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`). -/
theorem avoidCount_classOne {p : PosetPattern} (h1 : p.avoidCount 1 = 1)
    (hrec : ∀ n ≥ 2,
      (p.avoidCount n : ℤ) = 4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) + 1)
    (n : ℕ) : p.avoidCount n = (3 ^ n + 3 - 2 * n) / 4 := by
  have h := four_mul_avoidCount_classOne h1 hrec n; omega

/-- Closed-form rational formula `a(n) = (3 ^ n - 2 * n + 3) / 4` for any POP `p` satisfying
`a(1) = 1` and `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`). -/
theorem avoidCount_classOne_rat {p : PosetPattern} (h1 : p.avoidCount 1 = 1)
    (hrec : ∀ n ≥ 2,
      (p.avoidCount n : ℤ) = 4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) + 1)
    (n : ℕ) : (p.avoidCount n : ℚ) = ((3 : ℚ) ^ n - 2 * (n : ℚ) + 3) / 4 := by
  have h : 4 * (p.avoidCount n : ℚ) + 2 * (n : ℚ) = (3 : ℚ) ^ n + 3 := by
    exact_mod_cast four_mul_avoidCount_classOne h1 hrec n
  linarith

/-- Initial avoidance counts `1, 1, 2, 6, 19, 59` for any POP `p` satisfying `a(1) = 1` and
`a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`). -/
theorem avoidCount_classOne_init {p : PosetPattern} (h1 : p.avoidCount 1 = 1)
    (hrec : ∀ n ≥ 2,
      (p.avoidCount n : ℤ) = 4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) + 1) :
    p.avoidCount 0 = 1 ∧ p.avoidCount 1 = 1 ∧ p.avoidCount 2 = 2 ∧
      p.avoidCount 3 = 6 ∧ p.avoidCount 4 = 19 ∧ p.avoidCount 5 = 59 := by
  refine ⟨by simp, h1, ?_, ?_, ?_, ?_⟩ <;> · rw [avoidCount_classOne h1 hrec]; decide

/-- Polynomial ordinary generating function identity `(1 - 3 X) (1 - X)^2 A(X) = (1 - 2 X)^2` for
any POP `p` satisfying `a(1) = 1` and `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`). -/
theorem mul_avoidOgf_classOne {p : PosetPattern} (h1 : p.avoidCount 1 = 1)
    (hrec : ∀ n ≥ 2,
      (p.avoidCount n : ℤ) = 4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) + 1) :
    (1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2 * p.avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 := by
  rcases avoidCount_classOne_init h1 hrec with ⟨ha0, _, ha2, _, _, _⟩
  have hcub := cubic_ogf_eq p.avoidOgf (-5) 7 (-3) 1 (-4) 4
    (by simp [ha0]) (by simp [ha0, h1]; ring) (by simp [ha0, h1, ha2]; ring)
    (fun m ↦ by
      simp only [coeff_avoidOgf]
      have hr1 : (p.avoidCount (m + 3) : ℚ) =
          4 * (p.avoidCount (m + 2) : ℚ) - 3 * (p.avoidCount (m + 1) : ℚ) + 1 := by
        simpa [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] using
          (by exact_mod_cast hrec (m + 3) (by omega) : (p.avoidCount (m + 3) : ℚ) = _)
      have hr2 : (p.avoidCount (m + 2) : ℚ) =
          4 * (p.avoidCount (m + 1) : ℚ) - 3 * (p.avoidCount m : ℚ) + 1 := by
        simpa [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] using
          (by exact_mod_cast hrec (m + 2) (by omega) : (p.avoidCount (m + 2) : ℚ) = _)
      linarith)
  simp only [map_neg, map_ofNat, map_one] at hcub
  rw [show (1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2 * p.avoidOgf =
      (1 + -5 * PowerSeries.X + 7 * PowerSeries.X ^ 2 + -3 * PowerSeries.X ^ 3) * p.avoidOgf by
      ring, hcub]
  ring

/-- Rational ordinary generating function `A(X) = (1 - 2 X)^2 * ((1 - 3 X) (1 - X)^2)⁻¹` for any
POP `p` satisfying `a(1) = 1` and `a(n) = 4 a(n - 1) - 3 a(n - 2) + 1` (`n ≥ 2`). -/
theorem avoidOgf_classOne {p : PosetPattern} (h1 : p.avoidCount 1 = 1)
    (hrec : ∀ n ≥ 2,
      (p.avoidCount n : ℤ) = 4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) + 1) :
    p.avoidOgf =
      (1 - 2 * PowerSeries.X) ^ 2 * ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2)⁻¹ := by
  have hcc : PowerSeries.constantCoeff
      ((1 - 3 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2 : PowerSeries ℚ) ≠ 0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm]
  exact mul_avoidOgf_classOne h1 hrec

private def classTwoSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (n + 2 * i - 1).choose (3 * i)

private lemma classTwoSum_split {k N : ℕ} (hk : 1 ≤ k) (hN : k ≤ N + 1) :
    classTwoSum k = 1 + ∑ x ∈ Finset.range N, (k + 2 * (x + 1) - 1).choose (3 * (x + 1)) := by
  have hext : classTwoSum k = ∑ i ∈ Finset.range (N + 1), (k + 2 * i - 1).choose (3 * i) := by
    refine Finset.sum_subset (Finset.range_mono hN) fun i _ hni ↦ ?_
    have hki : k ≤ i := not_lt.mp (Finset.mem_range.not.mp hni)
    exact Nat.choose_eq_zero_of_lt (by omega)
  rw [hext, Finset.sum_range_succ', mul_zero, Nat.choose_zero_right, add_comm]

private lemma pascal_three_step (A B : ℕ) :
    (A + 3).choose (B + 3) + 3 * (A + 1).choose (B + 3) =
      3 * (A + 2).choose (B + 3) + A.choose (B + 3) + A.choose B := by
  have p1 := Nat.choose_succ_succ (A + 2) (B + 2)
  have p2 := Nat.choose_succ_succ (A + 1) (B + 2)
  have p3 := Nat.choose_succ_succ A (B + 2)
  have p4 := Nat.choose_succ_succ (A + 1) (B + 1)
  have p5 := Nat.choose_succ_succ A (B + 1)
  have p6 := Nat.choose_succ_succ A B
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at p1 p2 p3 p4 p5 p6 ⊢
  omega

private lemma classTwoSum_rec (m : ℕ) :
    classTwoSum (m + 4) + 3 * classTwoSum (m + 2) =
      4 * classTwoSum (m + 3) + classTwoSum (m + 1) := by
  have hs4 := classTwoSum_split (k := m + 4) (N := m + 3) (by omega) le_rfl
  have hs3 := classTwoSum_split (k := m + 3) (N := m + 3) (by omega) (by omega)
  have hs2 := classTwoSum_split (k := m + 2) (N := m + 3) (by omega) (by omega)
  have hs1 := classTwoSum_split (k := m + 1) (N := m + 3) (by omega) (by omega)
  have hsum :
      (∑ x ∈ Finset.range (m + 3), (m + 4 + 2 * (x + 1) - 1).choose (3 * (x + 1))) +
        3 * ∑ x ∈ Finset.range (m + 3), (m + 2 + 2 * (x + 1) - 1).choose (3 * (x + 1)) =
      3 * (∑ x ∈ Finset.range (m + 3), (m + 3 + 2 * (x + 1) - 1).choose (3 * (x + 1))) +
        (∑ x ∈ Finset.range (m + 3), (m + 1 + 2 * (x + 1) - 1).choose (3 * (x + 1))) +
        classTwoSum (m + 3) := by
    change _ = _ + _ + ∑ x ∈ Finset.range (m + 3), (m + 3 + 2 * x - 1).choose (3 * x)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simpa only [show m + 4 + 2 * (x + 1) - 1 = m + 2 * x + 2 + 3 by omega,
      show m + 3 + 2 * (x + 1) - 1 = m + 2 * x + 2 + 2 by omega,
      show m + 2 + 2 * (x + 1) - 1 = m + 2 * x + 2 + 1 by omega,
      show m + 1 + 2 * (x + 1) - 1 = m + 2 * x + 2 by omega,
      show m + 3 + 2 * x - 1 = m + 2 * x + 2 by omega,
      show 3 * (x + 1) = 3 * x + 3 by omega] using pascal_three_step (m + 2 * x + 2) (3 * x)
  linarith

private lemma avoidCount_eq_classTwoSum {p : PosetPattern}
    (h1 : p.avoidCount 1 = 1) (h2 : p.avoidCount 2 = 2)
    (hrec : ∀ n ≥ 3, (p.avoidCount n : ℤ) =
      4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) +
        (p.avoidCount (n - 3) : ℤ)) :
    ∀ n : ℕ, 1 ≤ n → p.avoidCount n = classTwoSum n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => rw [h1]; decide
    | 2 => rw [h2]; decide
    | 3 =>
      have hr3 := hrec 3 (by decide)
      simp only [Nat.reduceSub, h2, h1, avoidCount_zero] at hr3
      have ha3 : p.avoidCount 3 = 6 := by omega
      rw [ha3]; decide
    | m + 4 =>
      have hr := hrec (m + 4) (by omega)
      have ih3 := ih (m + 3) (by omega) (by omega)
      have ih2 := ih (m + 2) (by omega) (by omega)
      have ih1 := ih (m + 1) (by omega) (by omega)
      have hpas := classTwoSum_rec m
      rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, ih3, ih2, ih1] at hr
      omega

/-- Closed-form binomial sum `a(n) = ∑_{i=0}^{n-1} C(n + 2i - 1, 3i)` (`n ≥ 1`) for any POP `p`
satisfying `a(1) = 1`, `a(2) = 2`, and `a(n) = 4 a(n - 1) - 3 a(n - 2) + a(n - 3)` (`n ≥ 3`). -/
theorem avoidCount_classTwo {p : PosetPattern} (h1 : p.avoidCount 1 = 1) (h2 : p.avoidCount 2 = 2)
    (hrec : ∀ n ≥ 3, (p.avoidCount n : ℤ) =
      4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) +
        (p.avoidCount (n - 3) : ℤ))
    {n : ℕ} (hn : 1 ≤ n) :
    p.avoidCount n = ∑ i ∈ Finset.range n, (n + 2 * i - 1).choose (3 * i) :=
  avoidCount_eq_classTwoSum h1 h2 hrec n hn

/-- Initial avoidance counts `1, 1, 2, 6, 19, 60` for any POP `p` satisfying `a(1) = 1`,
`a(2) = 2`, and `a(n) = 4 a(n - 1) - 3 a(n - 2) + a(n - 3)` (`n ≥ 3`). -/
theorem avoidCount_classTwo_init {p : PosetPattern} (h1 : p.avoidCount 1 = 1)
    (h2 : p.avoidCount 2 = 2)
    (hrec : ∀ n ≥ 3, (p.avoidCount n : ℤ) =
      4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) +
        (p.avoidCount (n - 3) : ℤ)) :
    p.avoidCount 0 = 1 ∧ p.avoidCount 1 = 1 ∧ p.avoidCount 2 = 2 ∧
      p.avoidCount 3 = 6 ∧ p.avoidCount 4 = 19 ∧ p.avoidCount 5 = 60 := by
  refine ⟨by simp, h1, h2, ?_, ?_, ?_⟩ <;> · rw [avoidCount_classTwo h1 h2 hrec (by decide)]; decide

/-- Polynomial ordinary generating function identity
`(1 - 4 X + 3 X^2 - X^3) A(X) = 1 - 3 X + X^2` for any POP `p` satisfying `a(1) = 1`, `a(2) = 2`,
and `a(n) = 4 a(n - 1) - 3 a(n - 2) + a(n - 3)` (`n ≥ 3`). -/
theorem mul_avoidOgf_classTwo {p : PosetPattern} (h1 : p.avoidCount 1 = 1)
    (h2 : p.avoidCount 2 = 2)
    (hrec : ∀ n ≥ 3, (p.avoidCount n : ℤ) =
      4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) +
        (p.avoidCount (n - 3) : ℤ)) :
    (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * p.avoidOgf =
      1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 := by
  have hcub := cubic_ogf_eq p.avoidOgf (-4) 3 (-1) 1 (-3) 1
    (by simp) (by simp [h1]; ring) (by simp [h1, h2]; ring)
    (fun m ↦ by
      simp only [coeff_avoidOgf]
      have hr : (p.avoidCount (m + 3) : ℚ) =
          4 * (p.avoidCount (m + 2) : ℚ) - 3 * (p.avoidCount (m + 1) : ℚ) +
            (p.avoidCount m : ℚ) := by
        simpa [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] using
          (by exact_mod_cast hrec (m + 3) (by omega) : (p.avoidCount (m + 3) : ℚ) = _)
      linarith)
  simp only [map_neg, map_ofNat, map_one] at hcub
  rw [show (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * p.avoidOgf =
      (1 + -4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 + -1 * PowerSeries.X ^ 3) * p.avoidOgf by
      ring, hcub]
  ring

/-- Rational ordinary generating function `A(X) = (1 - 3 X + X^2) * (1 - 4 X + 3 X^2 - X^3)⁻¹`
for any POP `p` satisfying `a(1) = 1`, `a(2) = 2`, and `a(n) = 4 a(n - 1) - 3 a(n - 2) + a(n - 3)`
(`n ≥ 3`). -/
theorem avoidOgf_classTwo {p : PosetPattern} (h1 : p.avoidCount 1 = 1) (h2 : p.avoidCount 2 = 2)
    (hrec : ∀ n ≥ 3, (p.avoidCount n : ℤ) =
      4 * (p.avoidCount (n - 1) : ℤ) - 3 * (p.avoidCount (n - 2) : ℤ) +
        (p.avoidCount (n - 3) : ℤ)) :
    p.avoidOgf =
      (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
        (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3)⁻¹ := by
  have hcc : PowerSeries.constantCoeff
      (1 - 4 * PowerSeries.X + 3 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℚ) ≠
        0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm]
  exact mul_avoidOgf_classTwo h1 h2 hrec

/-- Initial avoidance counts `1, 1, 2, 6, 19, 61` for any POP `p` satisfying `a(n) = n!` (`n ≤ 3`)
and `a(n) = 3 a(n - 1) + a(n - 2) - a(n - 3)` (`n ≥ 4`). -/
theorem avoidCount_classThree_init {p : PosetPattern}
    (hinit : ∀ n ≤ 3, p.avoidCount n = n.factorial)
    (hrec : ∀ n ≥ 4, (p.avoidCount n : ℤ) =
      3 * (p.avoidCount (n - 1) : ℤ) + (p.avoidCount (n - 2) : ℤ) -
        (p.avoidCount (n - 3) : ℤ)) :
    p.avoidCount 0 = 1 ∧ p.avoidCount 1 = 1 ∧ p.avoidCount 2 = 2 ∧
      p.avoidCount 3 = 6 ∧ p.avoidCount 4 = 19 ∧ p.avoidCount 5 = 61 := by
  have ha0 : p.avoidCount 0 = 1 := hinit 0 (by decide)
  have ha1 : p.avoidCount 1 = 1 := hinit 1 (by decide)
  have ha2 : p.avoidCount 2 = 2 := hinit 2 (by decide)
  have ha3 : p.avoidCount 3 = 6 := hinit 3 (by decide)
  have hr4 := hrec 4 (by decide)
  simp only [Nat.reduceSub, ha3, ha2, ha1] at hr4
  have ha4 : p.avoidCount 4 = 19 := by omega
  have hr5 := hrec 5 (by decide)
  simp only [Nat.reduceSub, ha4, ha3, ha2] at hr5
  exact ⟨ha0, ha1, ha2, ha3, ha4, by omega⟩

/-- Polynomial ordinary generating function identity
`(1 - 3 X - X^2 + X^3) A(X) = 1 - 2 X - 2 X^2` for any POP `p` satisfying `a(n) = n!` (`n ≤ 3`)
and `a(n) = 3 a(n - 1) + a(n - 2) - a(n - 3)` (`n ≥ 4`). -/
theorem mul_avoidOgf_classThree {p : PosetPattern}
    (hinit : ∀ n ≤ 3, p.avoidCount n = n.factorial)
    (hrec : ∀ n ≥ 4, (p.avoidCount n : ℤ) =
      3 * (p.avoidCount (n - 1) : ℤ) + (p.avoidCount (n - 2) : ℤ) -
        (p.avoidCount (n - 3) : ℤ)) :
    (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * p.avoidOgf =
      1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2 := by
  rcases avoidCount_classThree_init hinit hrec with ⟨ha0, ha1, ha2, ha3, _, _⟩
  have hcub := cubic_ogf_eq p.avoidOgf (-3) (-1) 1 1 (-2) (-2)
    (by simp [ha0]) (by simp [ha0, ha1]; ring) (by simp [ha0, ha1, ha2]; ring)
    (fun m ↦ by
      simp only [coeff_avoidOgf]
      cases m with
      | zero => simp [ha0, ha1, ha2, ha3]; ring
      | succ k =>
        have hr : (p.avoidCount (k + 4) : ℚ) =
            3 * (p.avoidCount (k + 3) : ℚ) + (p.avoidCount (k + 2) : ℚ) -
              (p.avoidCount (k + 1) : ℚ) := by
          simpa [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
            show k + 4 - 3 = k + 1 by omega] using
            (by exact_mod_cast hrec (k + 4) (by omega) : (p.avoidCount (k + 4) : ℚ) = _)
        linarith)
  simp only [map_neg, map_ofNat, map_one] at hcub
  rw [show (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) * p.avoidOgf =
      (1 + -3 * PowerSeries.X + -1 * PowerSeries.X ^ 2 + 1 * PowerSeries.X ^ 3) * p.avoidOgf by
      ring, hcub]
  ring

/-- Rational ordinary generating function `A(X) = (1 - 2 X - 2 X^2) * (1 - 3 X - X^2 + X^3)⁻¹`
for any POP `p` satisfying `a(n) = n!` (`n ≤ 3`) and `a(n) = 3 a(n - 1) + a(n - 2) - a(n - 3)`
(`n ≥ 4`). -/
theorem avoidOgf_classThree {p : PosetPattern}
    (hinit : ∀ n ≤ 3, p.avoidCount n = n.factorial)
    (hrec : ∀ n ≥ 4, (p.avoidCount n : ℤ) =
      3 * (p.avoidCount (n - 1) : ℤ) + (p.avoidCount (n - 2) : ℤ) -
        (p.avoidCount (n - 3) : ℤ)) :
    p.avoidOgf =
      (1 - 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2) *
        (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3)⁻¹ := by
  have hcc : PowerSeries.constantCoeff
      (1 - 3 * PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 : PowerSeries ℚ) ≠
        0 := by simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm]
  exact mul_avoidOgf_classThree hinit hrec

end SharedWilfClassSolvers

end Papers.arxiv_2204_08936
