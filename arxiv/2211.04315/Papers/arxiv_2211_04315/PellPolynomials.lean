module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2211_04315.PellSolutions

import Mathlib.Algebra.Polynomial.Div

/-!
# Pell Polynomials `p_n(X)` and `u_n(X)`, Binomial Formulas, and Divisibility

This module formalizes the Pell polynomials `p_n(X), u_n(X) ∈ ℤ[X]` from Subsection 2.1 of
Buzek, Hasan, Liu, Naehrig, and Vigil, *Finding twin smooth integers by solving Pell equations*
(`arXiv:2211.04315v1`).

## Main declarations

* `Papers.arxiv_2211_04315.pellPolyP`, `Papers.arxiv_2211_04315.pellPolyU`: the Pell
  polynomials `p_n(X)` and `u_n(X)` evaluating to `(x_n, U_n(x₁))`
  (`pellNthSol_eq_pellPoly`).
* `Papers.arxiv_2211_04315.pellPolyP_eq_sum_sub`,
  `Papers.arxiv_2211_04315.pellPolyP_eq_sum`,
  `Papers.arxiv_2211_04315.pellPolyU_eq_sum_sub`,
  `Papers.arxiv_2211_04315.pellPolyU_eq_sum`,
  `Papers.arxiv_2211_04315.pellNthSol_x_eq_sum`,
  `Papers.arxiv_2211_04315.pellLucasU_eq_sum`: binomial and reordered sum formulas.
* `Papers.arxiv_2211_04315.pellPolyP_one_eq`–`Papers.arxiv_2211_04315.pellPolyP_twelve_eq`
  and
  `Papers.arxiv_2211_04315.pellPolyU_one_eq`–`Papers.arxiv_2211_04315.pellPolyU_twelve_eq`:
  explicit polynomial factorizations for `1 ≤ n ≤ 12`.
* `Papers.arxiv_2211_04315.X_dvd_pellPolyP_of_odd`, `Papers.arxiv_2211_04315.pellPolyP_mul`,
  `Papers.arxiv_2211_04315.pellPolyP_dvd_pellPolyP_mul_of_odd`,
  `Papers.arxiv_2211_04315.pellPolyU_mul`,
  `Papers.arxiv_2211_04315.pellPolyU_dvd_pellPolyU_of_dvd`,
  `Papers.arxiv_2211_04315.leadingCoeff_pellPolyP`,
  `Papers.arxiv_2211_04315.leadingCoeff_pellPolyU`: degrees, divisibility, composition, and
  leading coefficients (Lemma `\label{lem:pnun}` parts `(a)`–`(d)`).

## Source correspondence

* Equations `\eqref{eqn:xnUn}`, `\eqref{eqn:pn}`, `\eqref{eqn:un}` and tables for `1 ≤ n ≤ 12`:
  `pellPolyP`, `pellPolyU`, `pellNthSol_eq_pellPoly`, `pellPolyP_eq_sum_sub`, `pellPolyP_eq_sum`,
  `pellPolyU_eq_sum_sub`, `pellPolyU_eq_sum`, `pellNthSol_x_eq_sum`, `pellLucasU_eq_sum`,
  `pellPolyP_one_eq`–`pellPolyP_twelve_eq`, `pellPolyU_one_eq`–`pellPolyU_twelve_eq`.
* Lemma `\label{lem:pnun}` parts `(a)`–`(d)`: `degree_pellPolyP`, `degree_pellPolyU`,
  `X_dvd_pellPolyP_of_odd`, `pellPolyP_mul`, `pellPolyP_dvd_pellPolyP_mul_of_odd`,
  `pellPolyU_mul`, `pellPolyU_dvd_pellPolyU_of_dvd`, `leadingCoeff_pellPolyP`,
  `leadingCoeff_pellPolyU`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_04315

open Polynomial

/-! ### Pell Polynomials `p_n(X)` and `u_n(X)` -/

/-- The `n`-th Pell polynomial `p_n(X) ∈ ℤ[X]`, defined as `Polynomial.Chebyshev.T ℤ n`. -/
noncomputable def pellPolyP (n : ℕ) : Polynomial ℤ :=
  Polynomial.Chebyshev.T ℤ n

/-- Defining equation for `pellPolyP`. -/
theorem pellPolyP_def (n : ℕ) : pellPolyP n = Polynomial.Chebyshev.T ℤ n := by
  rfl

@[simp, grind =]
theorem pellPolyP_zero : pellPolyP 0 = 1 :=
  Polynomial.Chebyshev.T_zero ℤ

@[simp, grind =]
theorem pellPolyP_one : pellPolyP 1 = Polynomial.X :=
  Polynomial.Chebyshev.T_one ℤ

/-- Explicit value `p_2(X) = 2 * X^2 - 1`. -/
theorem pellPolyP_two : pellPolyP 2 = 2 * Polynomial.X ^ 2 - 1 :=
  Polynomial.Chebyshev.T_two ℤ

@[simp]
theorem pellPolyP_add_two (n : ℕ) :
    pellPolyP (n + 2) = 2 * Polynomial.X * pellPolyP (n + 1) - pellPolyP n := by
  simp [pellPolyP_def]

/-- The `n`-th Pell-Lucas polynomial `u_n(X) ∈ ℤ[X]`, equal to `0` for `n = 0` and
`Polynomial.Chebyshev.U ℤ (n - 1)` for `n ≥ 1`. -/
noncomputable def pellPolyU (n : ℕ) : Polynomial ℤ :=
    if n = 0 then 0 else Polynomial.Chebyshev.U ℤ (n - 1)

/-- Defining equation for `pellPolyU`. -/
theorem pellPolyU_def (n : ℕ) :
    pellPolyU n = if n = 0 then 0 else Polynomial.Chebyshev.U ℤ (n - 1) := by
  rfl

@[simp, grind =]
theorem pellPolyU_zero : pellPolyU 0 = 0 := by
  rfl

@[simp, grind =]
theorem pellPolyU_one : pellPolyU 1 = 1 := by
  simp [pellPolyU_def]

/-- Explicit value `u_2(X) = 2 * X`. -/
theorem pellPolyU_two : pellPolyU 2 = 2 * Polynomial.X := by
  simp [pellPolyU_def]

@[simp]
theorem pellPolyU_add_two (n : ℕ) :
    pellPolyU (n + 2) = 2 * Polynomial.X * pellPolyU (n + 1) - pellPolyU n := by
  cases n with
  | zero => simp [pellPolyU_def]
  | succ m =>
    rw [pellPolyU_def, ite_eq_right (by omega), pellPolyU_def, ite_eq_right (by omega),
      pellPolyU_def, ite_eq_right (by omega)]
    have hU := Polynomial.Chebyshev.U_add_two ℤ m
    have h1 : (m : ℤ) + 2 = ((m + 1 + 2 : ℕ) : ℤ) - 1 := by omega
    have h2 : (m : ℤ) + 1 = ((m + 1 + 1 : ℕ) : ℤ) - 1 := by omega
    have h3 : (m : ℤ) = ((m + 1 : ℕ) : ℤ) - 1 := by omega
    rw [h1, h2, h3] at hU
    exact hU

/-- Evaluation of `pellPolyP n` at `a₁.x` equals `(pellNthSol a₁ n).x`. -/
@[simp]
theorem pellPolyP_eval_x {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    (pellPolyP n).eval a₁.x = (pellNthSol a₁ n).x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [pellPolyP_add_two, pellNthSol_x_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, ih0, ih1]

/-- Evaluation of `pellPolyU n` at `x₁` equals `pellLucasU x₁ n`. -/
@[simp]
theorem pellPolyU_eval (x₁ : ℤ) (n : ℕ) :
    (pellPolyU n).eval x₁ = pellLucasU x₁ n := by
  cases n with
  | zero => simp
  | succ m => simp [pellPolyU_def, pellLucasU_def]

/-- Coordinate parameterization `(x_n, y_n) = (p_n(x₁), y₁ * u_n(x₁))` for all `n : ℕ`. -/
theorem pellNthSol_eq_pellPoly {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    ((pellNthSol a₁ n).x, (pellNthSol a₁ n).y) =
      ((pellPolyP n).eval a₁.x, a₁.y * (pellPolyU n).eval a₁.x) := by
  rw [pellPolyP_eval_x, pellPolyU_eval, pellNthSol_y_eq_mul_pellLucasU]

/-! ### Explicit binomial expansions `\eqref{eqn:xnUn}`, `\eqref{eqn:pn}`, `\eqref{eqn:un}` -/

private noncomputable def pellBinomP (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n / 2 + 1),
    (n.choose (2 * i) : Polynomial ℤ) * (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (n - 2 * i)

private noncomputable def pellBinomU (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range ((n + 1) / 2),
    (n.choose (2 * i + 1) : Polynomial ℤ) * (Polynomial.X ^ 2 - 1) ^ i *
      Polynomial.X ^ (n - 2 * i - 1)

private theorem pellBinomP_succ_even (m : ℕ) :
    pellBinomP (2 * m + 1) =
      Polynomial.X * pellBinomP (2 * m) + (Polynomial.X ^ 2 - 1) * pellBinomU (2 * m) := by
  simp only [pellBinomP, pellBinomU]
  rw [show (2 * m + 1) / 2 + 1 = m + 1 by omega, show 2 * m / 2 + 1 = m + 1 by omega,
    show (2 * m + 1) / 2 = m by omega, Finset.mul_sum, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [Finset.sum_range_succ' (f := fun i ↦
      ((2 * m + 1).choose (2 * i) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (2 * m + 1 - 2 * i)),
    Finset.sum_range_succ' (f := fun i ↦
      Polynomial.X * ((2 * m).choose (2 * i) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (2 * m - 2 * i))]
  simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, mul_one,
    Nat.sub_zero]
  rw [pow_succ' (Polynomial.X (R := ℤ)) (2 * m), add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hch : ((2 * m + 1).choose (2 * (i + 1)) : Polynomial ℤ) =
      ((2 * m).choose (2 * (i + 1)) : Polynomial ℤ) +
        ((2 * m).choose (2 * i + 1) : Polynomial ℤ) := by
    exact_mod_cast (by
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, Nat.choose_succ_succ, add_comm] :
      (2 * m + 1).choose (2 * (i + 1)) =
        (2 * m).choose (2 * (i + 1)) + (2 * m).choose (2 * i + 1))
  have hp : Polynomial.X ^ (2 * m - 2 * (i + 1)) * Polynomial.X =
      (Polynomial.X : Polynomial ℤ) ^ (2 * m - 2 * i - 1) := by
    rw [← show 2 * m - 2 * (i + 1) + 1 = 2 * m - 2 * i - 1 by omega, pow_succ']
    ring
  rw [hch, show 2 * m + 1 - 2 * (i + 1) = 2 * m - 2 * i - 1 by omega, ← hp]
  ring

private theorem pellBinomU_succ_even (m : ℕ) :
    pellBinomU (2 * m + 1) = pellBinomP (2 * m) + Polynomial.X * pellBinomU (2 * m) := by
  simp only [pellBinomP, pellBinomU]
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show 2 * m / 2 + 1 = m + 1 by omega,
    show (2 * m + 1) / 2 = m by omega, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [Finset.sum_range_succ (f := fun i ↦
      ((2 * m + 1).choose (2 * i + 1) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (2 * m + 1 - 2 * i - 1)),
    Finset.sum_range_succ (f := fun i ↦
      ((2 * m).choose (2 * i) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (2 * m - 2 * i))]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  rw [show 2 * m + 1 - 2 * m - 1 = 0 by omega, pow_zero, mul_one, add_right_comm,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hch : ((2 * m + 1).choose (2 * i + 1) : Polynomial ℤ) =
      ((2 * m).choose (2 * i) : Polynomial ℤ) +
        ((2 * m).choose (2 * i + 1) : Polynomial ℤ) := by
    exact_mod_cast Nat.choose_succ_succ (2 * m) (2 * i)
  have hp : Polynomial.X * Polynomial.X ^ (2 * m - 2 * i - 1) =
      (Polynomial.X : Polynomial ℤ) ^ (2 * m - 2 * i) := by
    rw [← show 2 * m - 2 * i - 1 + 1 = 2 * m - 2 * i by omega, pow_succ']
    simp only [Nat.add_sub_cancel]
  rw [hch, show 2 * m + 1 - 2 * i - 1 = 2 * m - 2 * i by omega, ← hp]
  ring

private theorem pellBinomP_succ_odd (m : ℕ) :
    pellBinomP (2 * m + 2) =
      Polynomial.X * pellBinomP (2 * m + 1) +
        (Polynomial.X ^ 2 - 1) * pellBinomU (2 * m + 1) := by
  simp only [pellBinomP, pellBinomU]
  rw [show (2 * m + 2) / 2 + 1 = m + 2 by omega, show (2 * m + 1) / 2 + 1 = m + 1 by omega,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, Finset.mul_sum, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [Finset.sum_range_succ (f := fun i ↦
      ((2 * m + 2).choose (2 * i) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (2 * m + 2 - 2 * i)),
    Finset.sum_range_succ' (f := fun i ↦
      ((2 * m + 2).choose (2 * i) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (2 * m + 2 - 2 * i)),
    Finset.sum_range_succ' (f := fun i ↦
      Polynomial.X * ((2 * m + 1).choose (2 * i) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (2 * m + 1 - 2 * i)),
    Finset.sum_range_succ (f := fun i ↦
      (Polynomial.X ^ 2 - 1) * ((2 * m + 1).choose (2 * i + 1) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (2 * m + 1 - 2 * i - 1))]
  simp only [mul_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
    mul_one, Nat.sub_zero]
  have hch_top : (2 * m + 2).choose (2 * (m + 1)) = 1 := by
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.choose_self]
  rw [hch_top, Nat.cast_one, one_mul, show 2 * m + 2 - 2 * (m + 1) = 0 by omega,
    show 2 * m + 1 - 2 * m - 1 = 0 by omega, pow_zero, mul_one, mul_one]
  have hsum :
      (∑ i ∈ Finset.range m, ((2 * m + 2).choose (2 * (i + 1)) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ (i + 1) * Polynomial.X ^ (2 * m + 2 - 2 * (i + 1))) =
      (∑ i ∈ Finset.range m, Polynomial.X * ((2 * m + 1).choose (2 * (i + 1)) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ (i + 1) * Polynomial.X ^ (2 * m + 1 - 2 * (i + 1))) +
      (∑ i ∈ Finset.range m, (Polynomial.X ^ 2 - 1) *
        ((2 * m + 1).choose (2 * i + 1) : Polynomial ℤ) *
        (Polynomial.X ^ 2 - 1) ^ i * Polynomial.X ^ (2 * m + 1 - 2 * i - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hch : ((2 * m + 2).choose (2 * (i + 1)) : Polynomial ℤ) =
        ((2 * m + 1).choose (2 * (i + 1)) : Polynomial ℤ) +
          ((2 * m + 1).choose (2 * i + 1) : Polynomial ℤ) := by
      exact_mod_cast (by
        rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, Nat.choose_succ_succ, add_comm] :
        (2 * m + 2).choose (2 * (i + 1)) =
          (2 * m + 1).choose (2 * (i + 1)) + (2 * m + 1).choose (2 * i + 1))
    have hp : Polynomial.X * Polynomial.X ^ (2 * m + 1 - 2 * (i + 1)) =
        (Polynomial.X : Polynomial ℤ) ^ (2 * m - 2 * i) := by
      rw [← show 2 * m + 1 - 2 * (i + 1) + 1 = 2 * m - 2 * i by omega, pow_succ']
    rw [hch, show 2 * m + 2 - 2 * (i + 1) = 2 * m - 2 * i by omega,
      show 2 * m + 1 - 2 * i - 1 = 2 * m - 2 * i by omega, ← hp]
    ring
  rw [hsum]
  ring

private theorem pellBinomU_succ_odd (m : ℕ) :
    pellBinomU (2 * m + 2) =
      pellBinomP (2 * m + 1) + Polynomial.X * pellBinomU (2 * m + 1) := by
  simp only [pellBinomP, pellBinomU]
  rw [show (2 * m + 2 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 + 1 = m + 1 by omega,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hch : ((2 * m + 2).choose (2 * i + 1) : Polynomial ℤ) =
      ((2 * m + 1).choose (2 * i) : Polynomial ℤ) +
        ((2 * m + 1).choose (2 * i + 1) : Polynomial ℤ) := by
    exact_mod_cast Nat.choose_succ_succ (2 * m + 1) (2 * i)
  have hp : Polynomial.X * Polynomial.X ^ (2 * m + 1 - 2 * i - 1) =
      (Polynomial.X : Polynomial ℤ) ^ (2 * m + 1 - 2 * i) := by
    rw [← show 2 * m + 1 - 2 * i - 1 + 1 = 2 * m + 1 - 2 * i by omega, pow_succ']
    simp only [Nat.add_sub_cancel]
  rw [hch, show 2 * m + 2 - 2 * i - 1 = 2 * m + 1 - 2 * i by omega, ← hp]
  ring

private theorem pellBinomP_succ (n : ℕ) :
    pellBinomP (n + 1) =
      Polynomial.X * pellBinomP n + (Polynomial.X ^ 2 - 1) * pellBinomU n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    exact pellBinomP_succ_even m
  · exact pellBinomP_succ_odd m

private theorem pellBinomU_succ (n : ℕ) :
    pellBinomU (n + 1) = pellBinomP n + Polynomial.X * pellBinomU n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul]
    exact pellBinomU_succ_even m
  · exact pellBinomU_succ_odd m

private theorem pellBinomP_eq_pellPolyP (n : ℕ) : pellBinomP n = pellPolyP n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pellBinomP]
  | one => simp [pellBinomP]
  | more n ih0 ih1 =>
    rw [pellPolyP_add_two, ← ih1, ← ih0, pellBinomP_succ (n + 1), pellBinomP_succ n,
      pellBinomU_succ n]
    ring

private theorem pellBinomU_eq_pellPolyU (n : ℕ) : pellBinomU n = pellPolyU n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [pellBinomU]
  | one => simp [pellBinomU]
  | more n ih0 ih1 =>
    rw [pellPolyU_add_two, ← ih1, ← ih0, pellBinomU_succ (n + 1), pellBinomU_succ n,
      pellBinomP_succ n]
    ring

/-- Binomial expansion of `p_n(X)` in powers of `X^2 - 1` and `X`:
`p_n(X) = ∑_{i=0}^{⌊n/2⌋} C(n, 2i) * (X^2 - 1)^i * X^{n - 2i}`. -/
theorem pellPolyP_eq_sum_sub (n : ℕ) :
    pellPolyP n =
      ∑ i ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * i) : Polynomial ℤ) * (Polynomial.X ^ 2 - 1) ^ i *
          Polynomial.X ^ (n - 2 * i) :=
  (pellBinomP_eq_pellPolyP n).symm

/-- Binomial expansion of `u_n(X)` in powers of `X^2 - 1` and `X`:
`u_n(X) = ∑_{i=0}^{⌈n/2⌉ - 1} C(n, 2i + 1) * (X^2 - 1)^i * X^{n - 2i - 1}`. -/
theorem pellPolyU_eq_sum_sub (n : ℕ) :
    pellPolyU n =
      ∑ i ∈ Finset.range ((n + 1) / 2),
        (n.choose (2 * i + 1) : Polynomial ℤ) * (Polynomial.X ^ 2 - 1) ^ i *
          Polynomial.X ^ (n - 2 * i - 1) :=
  (pellBinomU_eq_pellPolyU n).symm

/-- Explicit binomial sum for `x_n = (pellNthSol a₁ n).x`. -/
theorem pellNthSol_x_eq_sum {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    (pellNthSol a₁ n).x =
      ∑ i ∈ Finset.range (n / 2 + 1),
        (n.choose (2 * i) : ℤ) * (D * a₁.y ^ 2) ^ i * a₁.x ^ (n - 2 * i) := by
  rw [← pellPolyP_eval_x a₁ n, pellPolyP_eq_sum_sub]
  simp only [Polynomial.eval_finsetSum, eval_mul, eval_natCast, eval_pow, eval_sub, eval_X,
    eval_one, a₁.prop_y]

/-- Explicit binomial sum for `U_n(a₁.x)`. -/
theorem pellLucasU_eq_sum {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    pellLucasU a₁.x n =
      ∑ i ∈ Finset.range ((n + 1) / 2),
        (n.choose (2 * i + 1) : ℤ) * (D * a₁.y ^ 2) ^ i * a₁.x ^ (n - 2 * i - 1) := by
  rw [← pellPolyU_eval a₁.x n, pellPolyU_eq_sum_sub]
  simp only [Polynomial.eval_finsetSum, eval_mul, eval_natCast, eval_pow, eval_sub, eval_X,
    eval_one, a₁.prop_y]

/-- Double-sum expansion of `p_n(X)` before reordering:
`p_n(X) = ∑_{i=0}^{⌊n/2⌋} ∑_{j=0}^i C(n, 2i) * C(i, j) * (-1)^j * X^{n - 2j}`. -/
theorem pellPolyP_eq_double_sum (n : ℕ) :
    pellPolyP n =
      ∑ i ∈ Finset.range (n / 2 + 1), ∑ j ∈ Finset.range (i + 1),
        (n.choose (2 * i) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * Polynomial.X ^ (n - 2 * j) := by
  rw [pellPolyP_eq_sum_sub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hpow : (Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ i =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : Polynomial ℤ) ^ j * (Polynomial.X ^ 2) ^ (i - j) * (i.choose j : Polynomial ℤ) := by
    rw [sub_eq_neg_add]
    exact add_pow (-1 : Polynomial ℤ) (Polynomial.X ^ 2) i
  rw [hpow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hexp : 2 * (i - j) + (n - 2 * i) = n - 2 * j := by omega
  calc
    (n.choose (2 * i) : Polynomial ℤ) *
        ((-1 : Polynomial ℤ) ^ j * (Polynomial.X ^ 2) ^ (i - j) *
          (i.choose j : Polynomial ℤ)) * Polynomial.X ^ (n - 2 * i)
      = (n.choose (2 * i) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * (Polynomial.X ^ (2 * (i - j)) * Polynomial.X ^ (n - 2 * i)) := by
        rw [← pow_mul]
        ring
    _ = (n.choose (2 * i) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * Polynomial.X ^ (n - 2 * j) := by
        rw [← pow_add, hexp]

private theorem pellPolyC_mul_sum_mul {ι : Type*} (c : ℤ) (s : Finset ι) (f : ι → ℤ)
    (q : Polynomial ℤ) :
    Polynomial.C (c * ∑ i ∈ s, f i) * q = ∑ i ∈ s, Polynomial.C (c * f i) * q := by
  rw [Finset.mul_sum, map_sum, Finset.sum_mul]

/-- Reordered explicit polynomial formula for `p_n(X)`:
`p_n(X) = ∑_{j=0}^{⌊n/2⌋} ((-1)^j * ∑_{i=j}^{⌊n/2⌋} C(n, 2i) * C(i, j)) * X^{n - 2j}`. -/
theorem pellPolyP_eq_sum (n : ℕ) :
    pellPolyP n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : ℤ) ^ j * ∑ i ∈ Finset.Icc j (n / 2),
          (n.choose (2 * i) : ℤ) * (i.choose j : ℤ)) * Polynomial.X ^ (n - 2 * j) := by
  rw [pellPolyP_eq_double_sum]
  have hcomm :
      (∑ i ∈ Finset.range (n / 2 + 1), ∑ j ∈ Finset.range (i + 1),
        (n.choose (2 * i) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * Polynomial.X ^ (n - 2 * j)) =
      ∑ j ∈ Finset.range (n / 2 + 1), ∑ i ∈ Finset.Icc j (n / 2),
        (n.choose (2 * i) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * Polynomial.X ^ (n - 2 * j) := by
    refine Finset.sum_comm' fun i j ↦ ?_
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hcomm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pellPolyC_mul_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, map_one Polynomial.C,
    Polynomial.C_eq_natCast]
  ring

/-- Double-sum expansion of `u_n(X)` before reordering:
`u_n(X) = ∑_{i=0}^{⌈n/2⌉ - 1} ∑_{j=0}^i C(n, 2i + 1) * C(i, j) * (-1)^j * X^{n - 2j - 1}`. -/
theorem pellPolyU_eq_double_sum (n : ℕ) :
    pellPolyU n =
      ∑ i ∈ Finset.range ((n + 1) / 2), ∑ j ∈ Finset.range (i + 1),
        (n.choose (2 * i + 1) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * Polynomial.X ^ (n - 2 * j - 1) := by
  rw [pellPolyU_eq_sum_sub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hpow : (Polynomial.X ^ 2 - 1 : Polynomial ℤ) ^ i =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : Polynomial ℤ) ^ j * (Polynomial.X ^ 2) ^ (i - j) * (i.choose j : Polynomial ℤ) := by
    rw [sub_eq_neg_add]
    exact add_pow (-1 : Polynomial ℤ) (Polynomial.X ^ 2) i
  rw [hpow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hexp : 2 * (i - j) + (n - 2 * i - 1) = n - 2 * j - 1 := by omega
  calc
    (n.choose (2 * i + 1) : Polynomial ℤ) *
        ((-1 : Polynomial ℤ) ^ j * (Polynomial.X ^ 2) ^ (i - j) *
          (i.choose j : Polynomial ℤ)) * Polynomial.X ^ (n - 2 * i - 1)
      = (n.choose (2 * i + 1) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * (Polynomial.X ^ (2 * (i - j)) * Polynomial.X ^ (n - 2 * i - 1)) := by
        rw [← pow_mul]
        ring
    _ = (n.choose (2 * i + 1) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * Polynomial.X ^ (n - 2 * j - 1) := by
        rw [← pow_add, hexp]

/-- Reordered explicit polynomial formula for `u_n(X)`:
`u_n(X) = ∑_{j=0}^{⌈n/2⌉ - 1} ((-1)^j * ∑_{i=j}^{⌈n/2⌉ - 1} C(n, 2i + 1) * C(i, j)) *`
`X^{n - 2j - 1}`. -/
theorem pellPolyU_eq_sum (n : ℕ) :
    pellPolyU n =
      ∑ j ∈ Finset.range ((n + 1) / 2),
        Polynomial.C ((-1 : ℤ) ^ j * ∑ i ∈ Finset.Icc j ((n + 1) / 2 - 1),
          (n.choose (2 * i + 1) : ℤ) * (i.choose j : ℤ)) *
          Polynomial.X ^ (n - 2 * j - 1) := by
  rw [pellPolyU_eq_double_sum]
  have hcomm :
      (∑ i ∈ Finset.range ((n + 1) / 2), ∑ j ∈ Finset.range (i + 1),
        (n.choose (2 * i + 1) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * Polynomial.X ^ (n - 2 * j - 1)) =
      ∑ j ∈ Finset.range ((n + 1) / 2), ∑ i ∈ Finset.Icc j ((n + 1) / 2 - 1),
        (n.choose (2 * i + 1) : Polynomial ℤ) * (i.choose j : Polynomial ℤ) *
          (-1) ^ j * Polynomial.X ^ (n - 2 * j - 1) := by
    refine Finset.sum_comm' fun i j ↦ ?_
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hcomm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pellPolyC_mul_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, map_one Polynomial.C,
    Polynomial.C_eq_natCast]
  ring

/-! ### Explicit factorizations of `p_n` and `u_n` for `n ∈ {1, ..., 12}` -/

/-- Explicit factorization `p_1(X) = X`. -/
theorem pellPolyP_one_eq : pellPolyP 1 = Polynomial.X :=
  pellPolyP_one

/-- Explicit factorization `p_2(X) = 2 * X^2 - 1`. -/
theorem pellPolyP_two_eq : pellPolyP 2 = 2 * Polynomial.X ^ 2 - 1 :=
  pellPolyP_two

/-- Explicit factorization `p_3(X) = X * (4 * X^2 - 3)`. -/
theorem pellPolyP_three_eq : pellPolyP 3 = Polynomial.X * (4 * Polynomial.X ^ 2 - 3) := by
  rw [show pellPolyP 3 = pellPolyP (1 + 2) from rfl, pellPolyP_add_two, pellPolyP_two_eq,
    pellPolyP_one]; ring

/-- Explicit factorization `p_4(X) = 8 * X^4 - 8 * X^2 + 1`. -/
theorem pellPolyP_four_eq : pellPolyP 4 = 8 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1 := by
  rw [show pellPolyP 4 = pellPolyP (2 + 2) from rfl, pellPolyP_add_two, pellPolyP_three_eq,
    pellPolyP_two_eq]; ring

/-- Explicit factorization `p_5(X) = X * (16 * X^4 - 20 * X^2 + 5)`. -/
theorem pellPolyP_five_eq :
    pellPolyP 5 = Polynomial.X * (16 * Polynomial.X ^ 4 - 20 * Polynomial.X ^ 2 + 5) := by
  rw [show pellPolyP 5 = pellPolyP (3 + 2) from rfl, pellPolyP_add_two, pellPolyP_four_eq,
    pellPolyP_three_eq]; ring

/-- Explicit factorization `p_6(X) = (2 * X^2 - 1) * (16 * X^4 - 16 * X^2 + 1)`. -/
theorem pellPolyP_six_eq :
    pellPolyP 6 =
      (2 * Polynomial.X ^ 2 - 1) * (16 * Polynomial.X ^ 4 - 16 * Polynomial.X ^ 2 + 1) := by
  rw [show pellPolyP 6 = pellPolyP (4 + 2) from rfl, pellPolyP_add_two, pellPolyP_five_eq,
    pellPolyP_four_eq]; ring

/-- Explicit factorization `p_7(X) = X * (64 * X^6 - 112 * X^4 + 56 * X^2 - 7)`. -/
theorem pellPolyP_seven_eq :
    pellPolyP 7 =
      Polynomial.X *
        (64 * Polynomial.X ^ 6 - 112 * Polynomial.X ^ 4 + 56 * Polynomial.X ^ 2 - 7) := by
  rw [show pellPolyP 7 = pellPolyP (5 + 2) from rfl, pellPolyP_add_two, pellPolyP_six_eq,
    pellPolyP_five_eq]; ring

/-- Explicit factorization `p_8(X) = 128 * X^8 - 256 * X^6 + 160 * X^4 - 32 * X^2 + 1`. -/
theorem pellPolyP_eight_eq :
    pellPolyP 8 =
      128 * Polynomial.X ^ 8 - 256 * Polynomial.X ^ 6 + 160 * Polynomial.X ^ 4 -
        32 * Polynomial.X ^ 2 + 1 := by
  rw [show pellPolyP 8 = pellPolyP (6 + 2) from rfl, pellPolyP_add_two, pellPolyP_seven_eq,
    pellPolyP_six_eq]; ring

/-- Explicit factorization `p_9(X) = X * (4 * X^2 - 3) * (64 * X^6 - 96 * X^4 + 36 * X^2 - 3)`. -/
theorem pellPolyP_nine_eq :
    pellPolyP 9 =
      Polynomial.X * (4 * Polynomial.X ^ 2 - 3) *
        (64 * Polynomial.X ^ 6 - 96 * Polynomial.X ^ 4 + 36 * Polynomial.X ^ 2 - 3) := by
  rw [show pellPolyP 9 = pellPolyP (7 + 2) from rfl, pellPolyP_add_two, pellPolyP_eight_eq,
    pellPolyP_seven_eq]; ring

/-- Explicit factorization
`p_{10}(X) = (2 * X^2 - 1) * (256 * X^8 - 512 * X^6 + 304 * X^4 - 48 * X^2 + 1)`. -/
theorem pellPolyP_ten_eq :
    pellPolyP 10 =
      (2 * Polynomial.X ^ 2 - 1) *
        (256 * Polynomial.X ^ 8 - 512 * Polynomial.X ^ 6 + 304 * Polynomial.X ^ 4 -
          48 * Polynomial.X ^ 2 + 1) := by
  rw [show pellPolyP 10 = pellPolyP (8 + 2) from rfl, pellPolyP_add_two, pellPolyP_nine_eq,
    pellPolyP_eight_eq]; ring

/-- Explicit factorization
`p_{11}(X) = X * (1024 * X^{10} - 2816 * X^8 + 2816 * X^6 - 1232 * X^4 + 220 * X^2 - 11)`. -/
theorem pellPolyP_eleven_eq :
    pellPolyP 11 =
      Polynomial.X *
        (1024 * Polynomial.X ^ 10 - 2816 * Polynomial.X ^ 8 + 2816 * Polynomial.X ^ 6 -
          1232 * Polynomial.X ^ 4 + 220 * Polynomial.X ^ 2 - 11) := by
  rw [show pellPolyP 11 = pellPolyP (9 + 2) from rfl, pellPolyP_add_two, pellPolyP_ten_eq,
    pellPolyP_nine_eq]; ring

/-- Explicit factorization
`p_{12}(X) = (8 * X^4 - 8 * X^2 + 1) * (256 * X^8 - 512 * X^6 + 320 * X^4 - 64 * X^2 + 1)`. -/
theorem pellPolyP_twelve_eq :
    pellPolyP 12 =
      (8 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1) *
        (256 * Polynomial.X ^ 8 - 512 * Polynomial.X ^ 6 + 320 * Polynomial.X ^ 4 -
          64 * Polynomial.X ^ 2 + 1) := by
  rw [show pellPolyP 12 = pellPolyP (10 + 2) from rfl, pellPolyP_add_two, pellPolyP_eleven_eq,
    pellPolyP_ten_eq]; ring

/-- Explicit factorization `u_1(X) = 1`. -/
theorem pellPolyU_one_eq : pellPolyU 1 = 1 :=
  pellPolyU_one

/-- Explicit factorization `u_2(X) = 2 * X`. -/
theorem pellPolyU_two_eq : pellPolyU 2 = 2 * Polynomial.X :=
  pellPolyU_two

/-- Explicit factorization `u_3(X) = (2 * X - 1) * (2 * X + 1)`. -/
theorem pellPolyU_three_eq : pellPolyU 3 = (2 * Polynomial.X - 1) * (2 * Polynomial.X + 1) := by
  rw [show pellPolyU 3 = pellPolyU (1 + 2) from rfl, pellPolyU_add_two, pellPolyU_two_eq,
    pellPolyU_one]; ring

/-- Explicit factorization `u_4(X) = 4 * X * (2 * X^2 - 1)`. -/
theorem pellPolyU_four_eq : pellPolyU 4 = 4 * Polynomial.X * (2 * Polynomial.X ^ 2 - 1) := by
  rw [show pellPolyU 4 = pellPolyU (2 + 2) from rfl, pellPolyU_add_two, pellPolyU_three_eq,
    pellPolyU_two_eq]; ring

/-- Explicit factorization `u_5(X) = (4 * X^2 - 2 * X - 1) * (4 * X^2 + 2 * X - 1)`. -/
theorem pellPolyU_five_eq :
    pellPolyU 5 = (4 * Polynomial.X ^ 2 - 2 * Polynomial.X - 1) *
      (4 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1) := by
  rw [show pellPolyU 5 = pellPolyU (3 + 2) from rfl, pellPolyU_add_two, pellPolyU_four_eq,
    pellPolyU_three_eq]; ring

/-- Explicit factorization `u_6(X) = 2 * X * (2 * X - 1) * (2 * X + 1) * (4 * X^2 - 3)`. -/
theorem pellPolyU_six_eq :
    pellPolyU 6 =
      2 * Polynomial.X * (2 * Polynomial.X - 1) * (2 * Polynomial.X + 1) *
        (4 * Polynomial.X ^ 2 - 3) := by
  rw [show pellPolyU 6 = pellPolyU (4 + 2) from rfl, pellPolyU_add_two, pellPolyU_five_eq,
    pellPolyU_four_eq]; ring

/-- Explicit factorization
`u_7(X) = (8 * X^3 - 4 * X^2 - 4 * X + 1) * (8 * X^3 + 4 * X^2 - 4 * X - 1)`. -/
theorem pellPolyU_seven_eq :
    pellPolyU 7 =
      (8 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1) *
        (8 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 - 4 * Polynomial.X - 1) := by
  rw [show pellPolyU 7 = pellPolyU (5 + 2) from rfl, pellPolyU_add_two, pellPolyU_six_eq,
    pellPolyU_five_eq]; ring

/-- Explicit factorization `u_8(X) = 8 * X * (2 * X^2 - 1) * (8 * X^4 - 8 * X^2 + 1)`. -/
theorem pellPolyU_eight_eq :
    pellPolyU 8 =
      8 * Polynomial.X * (2 * Polynomial.X ^ 2 - 1) *
        (8 * Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 1) := by
  rw [show pellPolyU 8 = pellPolyU (6 + 2) from rfl, pellPolyU_add_two, pellPolyU_seven_eq,
    pellPolyU_six_eq]; ring

/-- Explicit factorization
`u_9(X) = (2 * X - 1) * (2 * X + 1) * (8 * X^3 - 6 * X - 1) * (8 * X^3 - 6 * X + 1)`. -/
theorem pellPolyU_nine_eq :
    pellPolyU 9 =
      (2 * Polynomial.X - 1) * (2 * Polynomial.X + 1) *
        (8 * Polynomial.X ^ 3 - 6 * Polynomial.X - 1) *
        (8 * Polynomial.X ^ 3 - 6 * Polynomial.X + 1) := by
  rw [show pellPolyU 9 = pellPolyU (7 + 2) from rfl, pellPolyU_add_two, pellPolyU_eight_eq,
    pellPolyU_seven_eq]; ring

/-- Explicit factorization
`u_{10}(X) = 2 * X * (4 * X^2 - 2 * X - 1) * (4 * X^2 + 2 * X - 1) * (16 * X^4 - 20 * X^2 + 5)`. -/
theorem pellPolyU_ten_eq :
    pellPolyU 10 =
      2 * Polynomial.X * (4 * Polynomial.X ^ 2 - 2 * Polynomial.X - 1) *
        (4 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1) *
        (16 * Polynomial.X ^ 4 - 20 * Polynomial.X ^ 2 + 5) := by
  rw [show pellPolyU 10 = pellPolyU (8 + 2) from rfl, pellPolyU_add_two, pellPolyU_nine_eq,
    pellPolyU_eight_eq]; ring

/-- Explicit factorization of `u_{11}(X)` as a product of two degree-5 factors. -/
theorem pellPolyU_eleven_eq :
    pellPolyU 11 =
      (32 * Polynomial.X ^ 5 - 16 * Polynomial.X ^ 4 - 32 * Polynomial.X ^ 3 +
          12 * Polynomial.X ^ 2 + 6 * Polynomial.X - 1) *
        (32 * Polynomial.X ^ 5 + 16 * Polynomial.X ^ 4 - 32 * Polynomial.X ^ 3 -
          12 * Polynomial.X ^ 2 + 6 * Polynomial.X + 1) := by
  rw [show pellPolyU 11 = pellPolyU (9 + 2) from rfl, pellPolyU_add_two, pellPolyU_ten_eq,
    pellPolyU_nine_eq]; ring

/-- Explicit factorization of `u_{12}(X)` into six integer factors. -/
theorem pellPolyU_twelve_eq :
    pellPolyU 12 =
      4 * Polynomial.X * (2 * Polynomial.X - 1) * (2 * Polynomial.X + 1) *
        (2 * Polynomial.X ^ 2 - 1) * (4 * Polynomial.X ^ 2 - 3) *
        (16 * Polynomial.X ^ 4 - 16 * Polynomial.X ^ 2 + 1) := by
  rw [show pellPolyU 12 = pellPolyU (10 + 2) from rfl, pellPolyU_add_two, pellPolyU_eleven_eq,
    pellPolyU_ten_eq]; ring

/-! ### Degrees, Composition, Divisibility, and Leading Coefficients (`\label{lem:pnun}` (a)–(d)) -/

/-- `pellPolyP n` is nonzero for every `n : ℕ`. -/
theorem pellPolyP_ne_zero (n : ℕ) : pellPolyP n ≠ 0 :=
  Polynomial.Chebyshev.T_ne_zero ℤ n

/-- Degree of `pellPolyP n`: `(pellPolyP n).degree = n`. -/
theorem degree_pellPolyP (n : ℕ) : (pellPolyP n).degree = n := by
  simp [pellPolyP_def]

/-- Natural degree of `pellPolyP n`: `(pellPolyP n).natDegree = n`. -/
theorem natDegree_pellPolyP (n : ℕ) : (pellPolyP n).natDegree = n := by
  simp [pellPolyP_def]

/-- `pellPolyU n` is nonzero for every `n ≥ 1`. -/
theorem pellPolyU_ne_zero {n : ℕ} (hn : 1 ≤ n) : pellPolyU n ≠ 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [pellPolyU_def, ite_eq_right (fun h ↦ absurd h hn0)]
  exact Polynomial.Chebyshev.U_ne_zero ℤ _ (by omega)

/-- Degree of `pellPolyU n` for `n ≥ 1`: `(pellPolyU n).degree = (n - 1 : ℕ)`. -/
theorem degree_pellPolyU {n : ℕ} (hn : 1 ≤ n) : (pellPolyU n).degree = (n - 1 : ℕ) := by
  have hn0 : n ≠ 0 := by omega
  rw [pellPolyU_def, ite_eq_right (fun h ↦ absurd h hn0)]
  have hsub : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hsub]
  exact Polynomial.Chebyshev.degree_U_natCast ℤ (n - 1)

/-- Natural degree of `pellPolyU n`: `(pellPolyU n).natDegree = n - 1`. -/
theorem natDegree_pellPolyU (n : ℕ) : (pellPolyU n).natDegree = n - 1 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [pellPolyU_def, ite_eq_right (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      Nat.add_sub_cancel]
    have hsub : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [hsub]
    exact Polynomial.Chebyshev.natDegree_U_natCast ℤ m

/-- If `n` is odd, then `X ∣ p_n(X)`. -/
theorem X_dvd_pellPolyP_of_odd {n : ℕ} (hn : Odd n) : Polynomial.X ∣ pellPolyP n := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, pellPolyP_def]
  obtain ⟨k, rfl⟩ := hn
  exact Polynomial.Chebyshev.T_eval_zero_of_odd (R := ℤ) (odd_two_mul_add_one (k : ℤ))

/-- Composition law `p_{k * m}(X) = p_m(p_k(X))`. -/
theorem pellPolyP_mul (k m : ℕ) :
    pellPolyP (k * m) = (pellPolyP m).comp (pellPolyP k) := by
  simp only [pellPolyP_def, Nat.cast_mul, mul_comm (k : ℤ) (m : ℤ)]
  exact Polynomial.Chebyshev.T_mul ℤ m k

/-- If `m` is odd, then `p_k(X) ∣ p_{k * m}(X)`. -/
theorem pellPolyP_dvd_pellPolyP_mul_of_odd (k : ℕ) {m : ℕ} (hm : Odd m) :
    pellPolyP k ∣ pellPolyP (k * m) := by
  obtain ⟨g, hg⟩ := X_dvd_pellPolyP_of_odd hm
  refine ⟨g.comp (pellPolyP k), ?_⟩
  rw [pellPolyP_mul, hg, Polynomial.mul_comp, Polynomial.X_comp]

/-- Multiplicative composition law `u_{k * m}(X) = u_k(X) * u_m(p_k(X))`. -/
theorem pellPolyU_mul (k m : ℕ) :
    pellPolyU (k * m) = pellPolyU k * (pellPolyU m).comp (pellPolyP k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hkm : 0 < k * m := Nat.mul_pos hk hm
  have hT := congrArg Polynomial.derivative (Polynomial.Chebyshev.T_mul ℤ m k)
  have hL : Polynomial.derivative (Polynomial.Chebyshev.T ℤ ((m : ℤ) * (k : ℤ))) =
      ((k * m : ℕ) : Polynomial ℤ) * pellPolyU (k * m) := by
    rw [Polynomial.Chebyshev.T_derivative_eq_U, pellPolyU_def, ite_eq_right hkm.ne']
    have h2 : (m : ℤ) * (k : ℤ) = ((k * m : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h2]
    have h1 : ((k * m : ℕ) : ℤ) - 1 = ((k * m - 1 : ℕ) : ℤ) := by omega
    rw [h1]
    push_cast
    ring
  have hR : Polynomial.derivative ((Polynomial.Chebyshev.T ℤ m).comp (Polynomial.Chebyshev.T ℤ k)) =
      ((k * m : ℕ) : Polynomial ℤ) * (pellPolyU k * (pellPolyU m).comp (pellPolyP k)) := by
    rw [Polynomial.derivative_comp, Polynomial.Chebyshev.T_derivative_eq_U,
      Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.mul_comp, Polynomial.intCast_comp]
    rw [pellPolyU_def k, pellPolyU_def m, pellPolyP_def k, ite_eq_right hk.ne', ite_eq_right hm.ne']
    push_cast
    ring
  rw [hL, hR] at hT
  have hne : ((k * m : ℕ) : Polynomial ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hkm.ne'
  exact mul_left_cancel₀ hne hT

/-- Doubling formula `U_{2n}(x₁) = 2 * p_n(x₁) * U_n(x₁)`. -/
theorem pellLucasU_two_mul (x₁ : ℤ) (n : ℕ) :
    pellLucasU x₁ (2 * n) = 2 * (pellPolyP n).eval x₁ * pellLucasU x₁ n := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.eval x₁) (pellPolyU_mul n 2)
  rw [mul_comm n 2] at h
  simp only [pellPolyU_eval, pellPolyU_two, Polynomial.mul_comp, Polynomial.ofNat_comp,
    Polynomial.X_comp, eval_mul, eval_natCast] at h
  rw [h]
  ring

/-- Doubling formula `U_{2n}(a₁.x) = 2 * x_n * U_n(a₁.x)` for any Pell solution `a₁`. -/
theorem pellLucasU_two_mul_sol {D : ℤ} (a₁ : Pell.Solution₁ D) (n : ℕ) :
    pellLucasU a₁.x (2 * n) = 2 * (pellNthSol a₁ n).x * pellLucasU a₁.x n := by
  rw [pellLucasU_two_mul, pellPolyP_eval_x]

/-- If `k ∣ n`, then `u_k(X) ∣ u_n(X)`. -/
theorem pellPolyU_dvd_pellPolyU_of_dvd {k n : ℕ} (hkn : k ∣ n) :
    pellPolyU k ∣ pellPolyU n := by
  rcases hkn with ⟨m, rfl⟩
  exact ⟨(pellPolyU m).comp (pellPolyP k), pellPolyU_mul k m⟩

/-- The leading coefficient of `p_n(X)` is `2 ^ (n - 1)` for `n ≥ 1`. -/
theorem leadingCoeff_pellPolyP {n : ℕ} (hn : 1 ≤ n) :
    (pellPolyP n).leadingCoeff = 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp [pellPolyP_def]
  omega

/-- The leading coefficient of `u_n(X)` is `2 ^ (n - 1)` for `n ≥ 1`. -/
theorem leadingCoeff_pellPolyU {n : ℕ} (hn : 1 ≤ n) :
    (pellPolyU n).leadingCoeff = 2 ^ (n - 1) := by
  rw [pellPolyU_def, ite_eq_right (fun h ↦ absurd h (by omega))]
  have hsub : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hsub]
  exact Polynomial.Chebyshev.leadingCoeff_U_natCast ℤ (n - 1)

end Papers.arxiv_2211_04315
