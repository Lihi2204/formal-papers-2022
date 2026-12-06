module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "The Muirhead-Rado
   inequality, 2: Symmetric means and inequalities", arXiv:2201.01270,
   https://arxiv.org/abs/2201.01270. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A Simple Inequality and Two-Variable Muirhead Inequalities

This module formalizes Section 1 ("A simple inequality", including its exercises) of Melvyn B.
Nathanson, *The Muirhead-Rado inequality, 2: Symmetric means and inequalities* (`arXiv:2201.01270`),
under standard Lean axioms. Starting from the sign characterization of positive real products, we
establish the fundamental two-term real-power rearrangement inequalities, symmetric exponent-pair
comparison inequalities, the general two-variable monomial Muirhead inequality, concrete degree-ten
monomial chains, and integer-exponent symmetric shift inequalities.

## Main declarations

* `Papers.arxiv_2201_01270.mul_pos_iff_both_pos_or_both_neg`: the product of two real numbers is
  positive if and only if both are positive or both are negative.
* `Papers.arxiv_2201_01270.simpleIneq1_neg_counterexample`: counterexample showing that
  $x_1^a x_2^b + x_1^b x_2^a < x_1^{a+b} + x_2^{a+b}$ fails for distinct real numbers of opposite
  sign even for positive integer exponents $a, b$.
* `Papers.arxiv_2201_01270.rpow_mul_add_lt_rpow_add`,
  `Papers.arxiv_2201_01270.rpow_mul_add_eq_rpow_add`,
  `Papers.arxiv_2201_01270.rpow_mul_add_le_rpow_add`,
  `Papers.arxiv_2201_01270.rpow_mul_add_lt_rpow_add_iff`: strict, equality, non-strict, and iff
  forms of $x_1^a x_2^b + x_1^b x_2^a \le x_1^{a+b} + x_2^{a+b}$ for nonnegative real $x_1, x_2$.
* `Papers.arxiv_2201_01270.rpow_sym_pair_lt_of_abs_lt`,
  `Papers.arxiv_2201_01270.rpow_sym_pair_le_of_abs_le`: symmetric real-power pair inequalities
  comparing exponents $\rho \pm \delta$ against $\rho \pm \Delta$ for $|\delta| < \Delta$ (and
  $|\delta| \le \Delta$) and arbitrary real $\rho$.
* `Papers.arxiv_2201_01270.pow_six_four_lt_pow_seven_three`,
  `Papers.arxiv_2201_01270.pow_six_four_not_lt_of_nonpos_witness`: the degree-ten inequality
  $x_1^6 x_2^4 + x_1^4 x_2^6 < x_1^7 x_2^3 + x_1^3 x_2^7$ for $x_1 x_2 > 0$, $x_1 \neq x_2$, and a
  witness showing failure when $x_1 x_2 \le 0$.
* `Papers.arxiv_2201_01270.two_var_muirhead`,
  `Papers.arxiv_2201_01270.two_var_muirhead_le`: two-variable monomial Muirhead inequality for
  $a_2 < b_2 \le b_1 < a_1$ (and non-strict $a_2 \le b_2 \le b_1 \le a_1$) with
  $b_1 + b_2 = a_1 + a_2$ and $x_1, x_2 > 0$.
* `Papers.arxiv_2201_01270.pow_ten_muirhead_chain`,
  `Papers.arxiv_2201_01270.pow_ten_even_chain`: degree-ten Muirhead monomial chains on
  $x_1 x_2 > 0$, $x_1 \neq x_2$ and on $x_1 x_2 \neq 0$, $x_1 \neq \pm x_2$.
* `Papers.arxiv_2201_01270.zpow_sym_shift_two_counterexample`,
  `Papers.arxiv_2201_01270.zpow_sym_shift_two_mul_pos_odd_counterexample`,
  `Papers.arxiv_2201_01270.zpow_sym_shift_two_lt_of_even`,
  `Papers.arxiv_2201_01270.zpow_sym_shift_two_lt_of_pos`,
  `Papers.arxiv_2201_01270.zpow_sym_shift_two_lt_of_mul_pos`,
  `Papers.arxiv_2201_01270.zpow_sym_shift_two_forall_iff_even`: counterexamples and sharp
  domain/parity characterizations for the integer-exponent shift inequality
  $x_1^{a_1-2} x_2^{a_2+2} + x_1^{a_2+2} x_2^{a_1-2} < x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$.

## Source correspondence

* Theorem 1 (, `main.tex:198–201`):
  `mul_pos_iff_both_pos_or_both_neg`.
* Corollary 1 (, `main.tex:208–219`):
  `simpleIneq1_neg_counterexample`, `rpow_mul_add_lt_rpow_add`, `rpow_mul_add_eq_rpow_add`,
  `rpow_mul_add_le_rpow_add`, `rpow_mul_add_lt_rpow_add_iff`.
* Corollary 2 ( and `\eqref{Muirhead:SimpleIneq-3}`,
  `main.tex:238–249`): `rpow_sym_pair_lt_of_abs_lt` and `rpow_sym_pair_le_of_abs_le` (generalized to
  arbitrary $\rho \in \mathbb{R}$, omitting the unused hypothesis $\rho > 0$).
* Equation (2) (`\eqref{Muirhead:73-64}`, `main.tex:269–274`):
  `pow_six_four_lt_pow_seven_three` and `pow_six_four_not_lt_of_nonpos_witness`.
* Theorem 2 ( and `\eqref{Muirhead:Muirhead-0}`,
  `main.tex:279–290`): `two_var_muirhead` and `two_var_muirhead_le` (generalized to arbitrary real
  exponents $a_1, a_2, b_1, b_2 \in \mathbb{R}$, omitting the unused nonnegativity assumption).
* Section 1, Exercise 1 (`main.tex:326–333`): `pow_ten_muirhead_chain`.
* Section 1, Exercise 2 (`main.tex:334–338`): `pow_ten_even_chain`.
* Section 1, Exercise 3 (`main.tex:340–346`): `zpow_sym_shift_two_counterexample`,
  `zpow_sym_shift_two_mul_pos_odd_counterexample`, `zpow_sym_shift_two_lt_of_even`,
  `zpow_sym_shift_two_lt_of_pos`, `zpow_sym_shift_two_lt_of_mul_pos`,
  `zpow_sym_shift_two_forall_iff_even`.

## Formalization Notes

* In Corollary 1 (`main.tex:208–219`), $x_1$ and $x_2$ are stated as arbitrary real numbers without
  a nonnegativity restriction. Even for positive integer exponents (where real and integer powers
  coincide without branch conventions), such as $a = 1, b = 2, x_1 = 1, x_2 = -2$, the left-hand
  side equals $2$ while the right-hand side equals $-7$ (`simpleIneq1_neg_counterexample`). The
  proof step $x_1 > x_2 \implies x_1^a > x_2^a$ requires $x_1, x_2 \ge 0$, under which the theorem
  holds (`rpow_mul_add_lt_rpow_add`).
* In Section 1, Exercise 3 (`main.tex:340–346`), the inequality
  $x_1^{a_1-2} x_2^{a_2+2} + x_1^{a_2+2} x_2^{a_1-2} < x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$
  is stated for arbitrary integers $a_1 - a_2 \ge 4$ and real $x_1 x_2 \neq 0$, $x_1 \neq \pm x_2$.
  For $x_1 x_2 < 0$ when $a_1, a_2$ are not both even (for example $a_1 = 3, a_2 = -1$,
  $x_1 = -2, x_2 = 1$), and for $x_1, x_2 < 0$ when $a_1 + a_2$ is odd (for example $a_1 = 5,
  a_2 = 0, x_1 = -2, x_2 = -1$), the inequality reverses (`zpow_sym_shift_two_counterexample`,
  `zpow_sym_shift_two_mul_pos_odd_counterexample`). It holds over all $x_1 x_2 \neq 0$,
  $x_1 \neq \pm x_2$ if and only if $a_1$ and $a_2$ are both even (`zpow_sym_shift_two_lt_of_even`,
  `zpow_sym_shift_two_forall_iff_even`), over $x_1, x_2 > 0$ for all $a_1 - a_2 \ge 4$
  (`zpow_sym_shift_two_lt_of_pos`), and over $x_1 x_2 > 0$, $x_1 \neq x_2$ when $a_1 + a_2$ is even
  (`zpow_sym_shift_two_lt_of_mul_pos`).
-/

public section

namespace Papers.arxiv_2201_01270

/-- The product of two real numbers is strictly positive if and only if either both factors are
strictly positive or both factors are strictly negative. -/
theorem mul_pos_iff_both_pos_or_both_neg {u v : ℝ} :
    0 < u * v ↔ (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0) :=
  mul_pos_iff

/-- Counterexample showing that $x_1^a x_2^b + x_1^b x_2^a < x_1^{a+b} + x_2^{a+b}$ does not hold
for arbitrary distinct real numbers $x_1, x_2$ when negative values are permitted, even for
positive natural-number exponents $a, b$ (both for natural-number powers and for real powers). -/
theorem simpleIneq1_neg_counterexample :
    ∃ (a b : ℕ) (x₁ x₂ : ℝ), 0 < a ∧ 0 < b ∧ x₁ ≠ x₂ ∧
      ¬ (x₁ ^ a * x₂ ^ b + x₁ ^ b * x₂ ^ a < x₁ ^ (a + b) + x₂ ^ (a + b)) ∧
      ¬ (x₁ ^ (a : ℝ) * x₂ ^ (b : ℝ) + x₁ ^ (b : ℝ) * x₂ ^ (a : ℝ) <
          x₁ ^ ((a + b : ℕ) : ℝ) + x₂ ^ ((a + b : ℕ) : ℝ)) := by
  refine ⟨1, 2, 1, -2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [Real.rpow_natCast]
  norm_num

/-- For positive real exponents $a, b > 0$ and distinct nonnegative real numbers $x_1, x_2 \ge 0$,
the mixed-exponent sum $x_1^a x_2^b + x_1^b x_2^a$ is strictly less than $x_1^{a+b} + x_2^{a+b}$. -/
theorem rpow_mul_add_lt_rpow_add {a b x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hne : x₁ ≠ x₂) :
    x₁ ^ a * x₂ ^ b + x₁ ^ b * x₂ ^ a < x₁ ^ (a + b) + x₂ ^ (a + b) := by
  rw [Real.rpow_add_of_nonneg hx₁ ha.le hb.le, Real.rpow_add_of_nonneg hx₂ ha.le hb.le]
  have hprod : 0 < (x₁ ^ a - x₂ ^ a) * (x₁ ^ b - x₂ ^ b) := by
    rw [mul_pos_iff_both_pos_or_both_neg]
    rcases hne.lt_or_gt with hlt | hgt
    · right
      exact ⟨sub_neg.mpr (Real.rpow_lt_rpow hx₁ hlt ha),
        sub_neg.mpr (Real.rpow_lt_rpow hx₁ hlt hb)⟩
    · left
      exact ⟨sub_pos.mpr (Real.rpow_lt_rpow hx₂ hgt ha),
        sub_pos.mpr (Real.rpow_lt_rpow hx₂ hgt hb)⟩
  linarith

/-- For positive real exponents $a, b > 0$ and equal nonnegative real numbers $x_1 = x_2 \ge 0$,
$x_1^a x_2^b + x_1^b x_2^a$ equals $x_1^{a+b} + x_2^{a+b}$. -/
theorem rpow_mul_add_eq_rpow_add {a b x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₁ : 0 ≤ x₁) (heq : x₁ = x₂) :
    x₁ ^ a * x₂ ^ b + x₁ ^ b * x₂ ^ a = x₁ ^ (a + b) + x₂ ^ (a + b) := by
  subst heq
  rw [Real.rpow_add_of_nonneg hx₁ ha.le hb.le]
  ring

/-- For nonnegative real exponents $a, b \ge 0$ and nonnegative real numbers $x_1, x_2 \ge 0$,
$x_1^a x_2^b + x_1^b x_2^a \le x_1^{a+b} + x_2^{a+b}$. -/
theorem rpow_mul_add_le_rpow_add {a b x₁ x₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    x₁ ^ a * x₂ ^ b + x₁ ^ b * x₂ ^ a ≤ x₁ ^ (a + b) + x₂ ^ (a + b) := by
  rw [Real.rpow_add_of_nonneg hx₁ ha hb, Real.rpow_add_of_nonneg hx₂ ha hb]
  have hprod : 0 ≤ (x₁ ^ a - x₂ ^ a) * (x₁ ^ b - x₂ ^ b) := by
    rcases le_total x₁ x₂ with hle | hge
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow hx₁ hle ha))
        (sub_nonpos.mpr (Real.rpow_le_rpow hx₁ hle hb))
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow hx₂ hge ha))
        (sub_nonneg.mpr (Real.rpow_le_rpow hx₂ hge hb))
  linarith

/-- For positive real exponents $a, b > 0$ and nonnegative real numbers $x_1, x_2 \ge 0$, the strict
inequality $x_1^a x_2^b + x_1^b x_2^a < x_1^{a+b} + x_2^{a+b}$ holds if and only if $x_1 \neq x_2$.
-/
theorem rpow_mul_add_lt_rpow_add_iff {a b x₁ x₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    x₁ ^ a * x₂ ^ b + x₁ ^ b * x₂ ^ a < x₁ ^ (a + b) + x₂ ^ (a + b) ↔ x₁ ≠ x₂ := by
  refine ⟨fun hlt heq => ?_, rpow_mul_add_lt_rpow_add ha hb hx₁ hx₂⟩
  exact (rpow_mul_add_eq_rpow_add ha hb hx₁ heq).not_lt hlt

private lemma rpow_sym_pair_factor_lhs (ρ δ Δ : ℝ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    x₁ ^ (ρ + δ) * x₂ ^ (ρ - δ) + x₁ ^ (ρ - δ) * x₂ ^ (ρ + δ) =
      (x₁ ^ (ρ - Δ) * x₂ ^ (ρ - Δ)) *
        (x₁ ^ (Δ + δ) * x₂ ^ (Δ - δ) + x₁ ^ (Δ - δ) * x₂ ^ (Δ + δ)) := by
  have hx₁_pd : x₁ ^ (ρ + δ) = x₁ ^ (ρ - Δ) * x₁ ^ (Δ + δ) := by
    rw [← Real.rpow_add hx₁]
    ring_nf
  have hx₂_md : x₂ ^ (ρ - δ) = x₂ ^ (ρ - Δ) * x₂ ^ (Δ - δ) := by
    rw [← Real.rpow_add hx₂]
    ring_nf
  have hx₁_md : x₁ ^ (ρ - δ) = x₁ ^ (ρ - Δ) * x₁ ^ (Δ - δ) := by
    rw [← Real.rpow_add hx₁]
    ring_nf
  have hx₂_pd : x₂ ^ (ρ + δ) = x₂ ^ (ρ - Δ) * x₂ ^ (Δ + δ) := by
    rw [← Real.rpow_add hx₂]
    ring_nf
  rw [hx₁_pd, hx₂_md, hx₁_md, hx₂_pd]
  ring

private lemma rpow_sym_pair_factor_rhs (ρ δ Δ : ℝ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    x₁ ^ (ρ + Δ) * x₂ ^ (ρ - Δ) + x₁ ^ (ρ - Δ) * x₂ ^ (ρ + Δ) =
      (x₁ ^ (ρ - Δ) * x₂ ^ (ρ - Δ)) *
        (x₁ ^ ((Δ + δ) + (Δ - δ)) + x₂ ^ ((Δ + δ) + (Δ - δ))) := by
  have hx₁_pD : x₁ ^ (ρ + Δ) = x₁ ^ (ρ - Δ) * x₁ ^ ((Δ + δ) + (Δ - δ)) := by
    rw [← Real.rpow_add hx₁]
    ring_nf
  have hx₂_pD : x₂ ^ (ρ + Δ) = x₂ ^ (ρ - Δ) * x₂ ^ ((Δ + δ) + (Δ - δ)) := by
    rw [← Real.rpow_add hx₂]
    ring_nf
  rw [hx₁_pD, hx₂_pD]
  ring

/-- For any real center $\rho$, offsets $|\delta| < \Delta$, and distinct positive real numbers
$x_1, x_2 > 0$, the symmetric pair sum with exponents $\rho \pm \delta$ is strictly less than the
symmetric pair sum with exponents $\rho \pm \Delta$. -/
theorem rpow_sym_pair_lt_of_abs_lt {ρ δ Δ x₁ x₂ : ℝ} (hδ : |δ| < Δ)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hne : x₁ ≠ x₂) :
    x₁ ^ (ρ + δ) * x₂ ^ (ρ - δ) + x₁ ^ (ρ - δ) * x₂ ^ (ρ + δ) <
      x₁ ^ (ρ + Δ) * x₂ ^ (ρ - Δ) + x₁ ^ (ρ - Δ) * x₂ ^ (ρ + Δ) := by
  obtain ⟨hneg, hpos⟩ := abs_lt.mp hδ
  have ha : 0 < Δ + δ := by linarith
  have hb : 0 < Δ - δ := by linarith
  have hc : 0 < x₁ ^ (ρ - Δ) * x₂ ^ (ρ - Δ) :=
    mul_pos (Real.rpow_pos_of_pos hx₁ _) (Real.rpow_pos_of_pos hx₂ _)
  rw [rpow_sym_pair_factor_lhs ρ δ Δ hx₁ hx₂, rpow_sym_pair_factor_rhs ρ δ Δ hx₁ hx₂]
  exact mul_lt_mul_of_pos_left (rpow_mul_add_lt_rpow_add ha hb hx₁.le hx₂.le hne) hc

/-- For any real center $\rho$, offsets $|\delta| \le \Delta$, and positive real numbers
$x_1, x_2 > 0$, the symmetric pair sum with exponents $\rho \pm \delta$ is at most the symmetric
pair sum with exponents $\rho \pm \Delta$. -/
theorem rpow_sym_pair_le_of_abs_le {ρ δ Δ x₁ x₂ : ℝ} (hδ : |δ| ≤ Δ)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    x₁ ^ (ρ + δ) * x₂ ^ (ρ - δ) + x₁ ^ (ρ - δ) * x₂ ^ (ρ + δ) ≤
      x₁ ^ (ρ + Δ) * x₂ ^ (ρ - Δ) + x₁ ^ (ρ - Δ) * x₂ ^ (ρ + Δ) := by
  obtain ⟨hneg, hpos⟩ := abs_le.mp hδ
  have ha : 0 ≤ Δ + δ := by linarith
  have hb : 0 ≤ Δ - δ := by linarith
  have hc : 0 ≤ x₁ ^ (ρ - Δ) * x₂ ^ (ρ - Δ) :=
    mul_nonneg (Real.rpow_nonneg hx₁.le _) (Real.rpow_nonneg hx₂.le _)
  rw [rpow_sym_pair_factor_lhs ρ δ Δ hx₁ hx₂, rpow_sym_pair_factor_rhs ρ δ Δ hx₁ hx₂]
  exact mul_le_mul_of_nonneg_left (rpow_mul_add_le_rpow_add ha hb hx₁.le hx₂.le) hc

private lemma pow_sym_pair_ten_pos {x₁ x₂ : ℝ} {a b : ℕ} (hab : a < b) (hb : b ≤ 5)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hne : x₁ ≠ x₂) :
    x₁ ^ (5 + a) * x₂ ^ (5 - a) + x₁ ^ (5 - a) * x₂ ^ (5 + a) <
      x₁ ^ (5 + b) * x₂ ^ (5 - b) + x₁ ^ (5 - b) * x₂ ^ (5 + b) := by
  have hδ : |(a : ℝ)| < (b : ℝ) := by
    rw [abs_of_nonneg (Nat.cast_nonneg a)]
    exact Nat.cast_lt.mpr hab
  have h := rpow_sym_pair_lt_of_abs_lt (ρ := 5) hδ hx₁ hx₂ hne
  have ha₁ : (5 : ℝ) + (a : ℝ) = ((5 + a : ℕ) : ℝ) := by push_cast; ring
  have ha₂ : (5 : ℝ) - (a : ℝ) = ((5 - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (hab.le.trans hb)]
    norm_num
  have hb₁ : (5 : ℝ) + (b : ℝ) = ((5 + b : ℕ) : ℝ) := by push_cast; ring
  have hb₂ : (5 : ℝ) - (b : ℝ) = ((5 - b : ℕ) : ℝ) := by
    rw [Nat.cast_sub hb]
    norm_num
  rw [ha₁, ha₂, hb₁, hb₂] at h
  simpa only [Real.rpow_natCast] using h

private lemma pow_ten_muirhead_chain_of_pos {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hne : x₁ ≠ x₂) :
    2 * x₁ ^ 5 * x₂ ^ 5 < x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 ∧
    x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 < x₁ ^ 7 * x₂ ^ 3 + x₁ ^ 3 * x₂ ^ 7 ∧
    x₁ ^ 7 * x₂ ^ 3 + x₁ ^ 3 * x₂ ^ 7 < x₁ ^ 8 * x₂ ^ 2 + x₁ ^ 2 * x₂ ^ 8 ∧
    x₁ ^ 8 * x₂ ^ 2 + x₁ ^ 2 * x₂ ^ 8 < x₁ ^ 9 * x₂ + x₁ * x₂ ^ 9 ∧
    x₁ ^ 9 * x₂ + x₁ * x₂ ^ 9 < x₁ ^ 10 + x₂ ^ 10 := by
  have h01 := pow_sym_pair_ten_pos (a := 0) (b := 1) (by omega) (by omega) hx₁ hx₂ hne
  have h12 := pow_sym_pair_ten_pos (a := 1) (b := 2) (by omega) (by omega) hx₁ hx₂ hne
  have h23 := pow_sym_pair_ten_pos (a := 2) (b := 3) (by omega) (by omega) hx₁ hx₂ hne
  have h34 := pow_sym_pair_ten_pos (a := 3) (b := 4) (by omega) (by omega) hx₁ hx₂ hne
  have h45 := pow_sym_pair_ten_pos (a := 4) (b := 5) (by omega) (by omega) hx₁ hx₂ hne
  norm_num at h01 h12 h23 h34 h45
  refine ⟨?_, h12, h23, h34, h45⟩
  linarith

/-- For distinct real numbers $x_1 \neq x_2$ of the same nonzero sign ($x_1 x_2 > 0$),
$x_1^6 x_2^4 + x_1^4 x_2^6 < x_1^7 x_2^3 + x_1^3 x_2^7$. -/
theorem pow_six_four_lt_pow_seven_three {x₁ x₂ : ℝ} (hprod : 0 < x₁ * x₂) (hne : x₁ ≠ x₂) :
    x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 < x₁ ^ 7 * x₂ ^ 3 + x₁ ^ 3 * x₂ ^ 7 := by
  rcases (mul_pos_iff_both_pos_or_both_neg.mp hprod) with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · exact (pow_ten_muirhead_chain_of_pos hx₁ hx₂ hne).2.1
  · have h := (pow_ten_muirhead_chain_of_pos (neg_pos.mpr hx₁) (neg_pos.mpr hx₂)
      (neg_inj.ne.mpr hne)).2.1
    have e6 : (-x₁) ^ 6 * (-x₂) ^ 4 + (-x₁) ^ 4 * (-x₂) ^ 6 =
        x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 := by ring
    have e7 : (-x₁) ^ 7 * (-x₂) ^ 3 + (-x₁) ^ 3 * (-x₂) ^ 7 =
        x₁ ^ 7 * x₂ ^ 3 + x₁ ^ 3 * x₂ ^ 7 := by ring
    linarith

/-- Witness showing that $x_1^6 x_2^4 + x_1^4 x_2^6 < x_1^7 x_2^3 + x_1^3 x_2^7$ can fail for
distinct real numbers when $x_1 x_2 \le 0$. -/
theorem pow_six_four_not_lt_of_nonpos_witness :
    ∃ x₁ x₂ : ℝ, x₁ * x₂ ≤ 0 ∧ x₁ ≠ x₂ ∧
      ¬ (x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 < x₁ ^ 7 * x₂ ^ 3 + x₁ ^ 3 * x₂ ^ 7) :=
  ⟨1, -1, by norm_num, by norm_num, by norm_num⟩

/-- Two-variable monomial Muirhead strict inequality: for real exponents satisfying
$a_2 < b_2 \le b_1 < a_1$ and $b_1 + b_2 = a_1 + a_2$, and distinct positive real numbers
$x_1, x_2 > 0$, we have $x_1^{b_1} x_2^{b_2} + x_1^{b_2} x_2^{b_1} <
x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$. -/
theorem two_var_muirhead {a₁ a₂ b₁ b₂ x₁ x₂ : ℝ} (hab₁ : a₂ < b₂) (hab₂ : b₂ ≤ b₁)
    (hab₃ : b₁ < a₁) (hsum : b₁ + b₂ = a₁ + a₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hne : x₁ ≠ x₂) :
    x₁ ^ b₁ * x₂ ^ b₂ + x₁ ^ b₂ * x₂ ^ b₁ < x₁ ^ a₁ * x₂ ^ a₂ + x₁ ^ a₂ * x₂ ^ a₁ := by
  let ρ : ℝ := (a₁ + a₂) / 2
  let δ : ℝ := (b₁ - b₂) / 2
  let Δ : ℝ := (a₁ - a₂) / 2
  have hδ_nonneg : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab₂) zero_le_two
  have hδ_lt : δ < Δ := div_lt_div_of_pos_right (sub_lt_sub hab₃ hab₁) zero_lt_two
  have habs : |δ| < Δ := by
    rw [abs_of_nonneg hδ_nonneg]
    exact hδ_lt
  have hb₁ : ρ + δ = b₁ := by
    change (a₁ + a₂) / 2 + (b₁ - b₂) / 2 = b₁
    rw [← hsum]
    ring
  have hb₂ : ρ - δ = b₂ := by
    change (a₁ + a₂) / 2 - (b₁ - b₂) / 2 = b₂
    rw [← hsum]
    ring
  have ha₁ : ρ + Δ = a₁ := by change (a₁ + a₂) / 2 + (a₁ - a₂) / 2 = a₁; ring
  have ha₂ : ρ - Δ = a₂ := by change (a₁ + a₂) / 2 - (a₁ - a₂) / 2 = a₂; ring
  have h := rpow_sym_pair_lt_of_abs_lt (ρ := ρ) habs hx₁ hx₂ hne
  rwa [hb₁, hb₂, ha₁, ha₂] at h

/-- Non-strict two-variable monomial Muirhead inequality: for real exponents satisfying
$a_2 \le b_2 \le b_1 \le a_1$ and $b_1 + b_2 = a_1 + a_2$, and positive real numbers
$x_1, x_2 > 0$, we have $x_1^{b_1} x_2^{b_2} + x_1^{b_2} x_2^{b_1} \le
x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$. -/
theorem two_var_muirhead_le {a₁ a₂ b₁ b₂ x₁ x₂ : ℝ} (hab₁ : a₂ ≤ b₂) (hab₂ : b₂ ≤ b₁)
    (hab₃ : b₁ ≤ a₁) (hsum : b₁ + b₂ = a₁ + a₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    x₁ ^ b₁ * x₂ ^ b₂ + x₁ ^ b₂ * x₂ ^ b₁ ≤ x₁ ^ a₁ * x₂ ^ a₂ + x₁ ^ a₂ * x₂ ^ a₁ := by
  let ρ : ℝ := (a₁ + a₂) / 2
  let δ : ℝ := (b₁ - b₂) / 2
  let Δ : ℝ := (a₁ - a₂) / 2
  have hδ_nonneg : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab₂) zero_le_two
  have hδ_le : δ ≤ Δ := div_le_div_of_nonneg_right (sub_le_sub hab₃ hab₁) zero_le_two
  have habs : |δ| ≤ Δ := by
    rw [abs_of_nonneg hδ_nonneg]
    exact hδ_le
  have hb₁ : ρ + δ = b₁ := by
    change (a₁ + a₂) / 2 + (b₁ - b₂) / 2 = b₁
    rw [← hsum]
    ring
  have hb₂ : ρ - δ = b₂ := by
    change (a₁ + a₂) / 2 - (b₁ - b₂) / 2 = b₂
    rw [← hsum]
    ring
  have ha₁ : ρ + Δ = a₁ := by change (a₁ + a₂) / 2 + (a₁ - a₂) / 2 = a₁; ring
  have ha₂ : ρ - Δ = a₂ := by change (a₁ + a₂) / 2 - (a₁ - a₂) / 2 = a₂; ring
  have h := rpow_sym_pair_le_of_abs_le (ρ := ρ) habs hx₁ hx₂
  rwa [hb₁, hb₂, ha₁, ha₂] at h

/-- Complete strict chain of degree-ten symmetric two-variable monomial sums for distinct real
numbers $x_1 \neq x_2$ of the same nonzero sign ($x_1 x_2 > 0$). -/
theorem pow_ten_muirhead_chain {x₁ x₂ : ℝ} (hprod : 0 < x₁ * x₂) (hne : x₁ ≠ x₂) :
    2 * x₁ ^ 5 * x₂ ^ 5 < x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 ∧
    x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 < x₁ ^ 7 * x₂ ^ 3 + x₁ ^ 3 * x₂ ^ 7 ∧
    x₁ ^ 7 * x₂ ^ 3 + x₁ ^ 3 * x₂ ^ 7 < x₁ ^ 8 * x₂ ^ 2 + x₁ ^ 2 * x₂ ^ 8 ∧
    x₁ ^ 8 * x₂ ^ 2 + x₁ ^ 2 * x₂ ^ 8 < x₁ ^ 9 * x₂ + x₁ * x₂ ^ 9 ∧
    x₁ ^ 9 * x₂ + x₁ * x₂ ^ 9 < x₁ ^ 10 + x₂ ^ 10 := by
  rcases (mul_pos_iff_both_pos_or_both_neg.mp hprod) with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · exact pow_ten_muirhead_chain_of_pos hx₁ hx₂ hne
  · obtain ⟨h1, h2, h3, h4, h5⟩ := pow_ten_muirhead_chain_of_pos
      (neg_pos.mpr hx₁) (neg_pos.mpr hx₂) (neg_inj.ne.mpr hne)
    have e5 : 2 * (-x₁) ^ 5 * (-x₂) ^ 5 = 2 * x₁ ^ 5 * x₂ ^ 5 := by ring
    have e6 : (-x₁) ^ 6 * (-x₂) ^ 4 + (-x₁) ^ 4 * (-x₂) ^ 6 =
        x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 := by ring
    have e7 : (-x₁) ^ 7 * (-x₂) ^ 3 + (-x₁) ^ 3 * (-x₂) ^ 7 =
        x₁ ^ 7 * x₂ ^ 3 + x₁ ^ 3 * x₂ ^ 7 := by ring
    have e8 : (-x₁) ^ 8 * (-x₂) ^ 2 + (-x₁) ^ 2 * (-x₂) ^ 8 =
        x₁ ^ 8 * x₂ ^ 2 + x₁ ^ 2 * x₂ ^ 8 := by ring
    have e9 : (-x₁) ^ 9 * (-x₂) + (-x₁) * (-x₂) ^ 9 = x₁ ^ 9 * x₂ + x₁ * x₂ ^ 9 := by ring
    have e10 : (-x₁) ^ 10 + (-x₂) ^ 10 = x₁ ^ 10 + x₂ ^ 10 := by ring
    rw [e5, e6] at h1
    rw [e6, e7] at h2
    rw [e7, e8] at h3
    rw [e8, e9] at h4
    rw [e9, e10] at h5
    exact ⟨h1, h2, h3, h4, h5⟩

/-- Strict chain of even-exponent degree-ten symmetric monomial sums for nonzero real numbers
$x_1, x_2$ satisfying $x_1 x_2 \neq 0$, $x_1 \neq x_2$, and $x_1 \neq -x_2$. -/
theorem pow_ten_even_chain {x₁ x₂ : ℝ} (hnz : x₁ * x₂ ≠ 0) (hne : x₁ ≠ x₂) (hneg : x₁ ≠ -x₂) :
    x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 < x₁ ^ 8 * x₂ ^ 2 + x₁ ^ 2 * x₂ ^ 8 ∧
    x₁ ^ 8 * x₂ ^ 2 + x₁ ^ 2 * x₂ ^ 8 < x₁ ^ 10 + x₂ ^ 10 := by
  obtain ⟨hx₁, hx₂⟩ := mul_ne_zero_iff.mp hnz
  have hu : 0 < x₁ ^ 2 := sq_pos_of_ne_zero hx₁
  have hv : 0 < x₂ ^ 2 := sq_pos_of_ne_zero hx₂
  have huv : x₁ ^ 2 ≠ x₂ ^ 2 :=
    fun h => (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim hne hneg
  have h1 := two_var_muirhead (a₁ := 4) (a₂ := 1) (b₁ := 3) (b₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hv huv
  have h2 := two_var_muirhead (a₁ := 5) (a₂ := 0) (b₁ := 4) (b₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hv huv
  have p1 : (x₁ ^ 2) ^ (3 : ℝ) * (x₂ ^ 2) ^ (2 : ℝ) + (x₁ ^ 2) ^ (2 : ℝ) * (x₂ ^ 2) ^ (3 : ℝ) =
      x₁ ^ 6 * x₂ ^ 4 + x₁ ^ 4 * x₂ ^ 6 := by
    norm_cast
    ring
  have p2 : (x₁ ^ 2) ^ (4 : ℝ) * (x₂ ^ 2) ^ (1 : ℝ) + (x₁ ^ 2) ^ (1 : ℝ) * (x₂ ^ 2) ^ (4 : ℝ) =
      x₁ ^ 8 * x₂ ^ 2 + x₁ ^ 2 * x₂ ^ 8 := by
    norm_cast
    ring
  have p3 : (x₁ ^ 2) ^ (5 : ℝ) * (x₂ ^ 2) ^ (0 : ℝ) + (x₁ ^ 2) ^ (0 : ℝ) * (x₂ ^ 2) ^ (5 : ℝ) =
      x₁ ^ 10 + x₂ ^ 10 := by
    norm_cast
    ring
  rw [p1, p2] at h1
  rw [p2, p3] at h2
  exact ⟨h1, h2⟩

/-- Counterexample showing that for integer exponents $a_1 - a_2 \ge 4$ and real numbers with
$x_1 x_2 \neq 0$ and $x_1 \neq \pm x_2$, the strict inequality
$x_1^{a_1-2} x_2^{a_2+2} + x_1^{a_2+2} x_2^{a_1-2} < x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$
fails when $x_1 x_2 < 0$ and $a_1, a_2$ are odd. -/
theorem zpow_sym_shift_two_counterexample :
    ∃ (a₁ a₂ : ℤ) (x₁ x₂ : ℝ), 4 ≤ a₁ - a₂ ∧ x₁ * x₂ ≠ 0 ∧ x₁ ≠ x₂ ∧ x₁ ≠ -x₂ ∧
      ¬ (x₁ ^ (a₁ - 2) * x₂ ^ (a₂ + 2) + x₁ ^ (a₂ + 2) * x₂ ^ (a₁ - 2) <
          x₁ ^ a₁ * x₂ ^ a₂ + x₁ ^ a₂ * x₂ ^ a₁) :=
  ⟨3, -1, -2, 1, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Counterexample showing that even under $x_1 x_2 > 0$ and $x_1 \neq \pm x_2$, the integer-shift
inequality $x_1^{a_1-2} x_2^{a_2+2} + x_1^{a_2+2} x_2^{a_1-2} <
x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$ fails when $x_1, x_2 < 0$ and $a_1 + a_2$ is odd. -/
theorem zpow_sym_shift_two_mul_pos_odd_counterexample :
    ∃ (a₁ a₂ : ℤ) (x₁ x₂ : ℝ), 4 ≤ a₁ - a₂ ∧ 0 < x₁ * x₂ ∧ x₁ ≠ x₂ ∧ x₁ ≠ -x₂ ∧
      ¬ (x₁ ^ (a₁ - 2) * x₂ ^ (a₂ + 2) + x₁ ^ (a₂ + 2) * x₂ ^ (a₁ - 2) <
          x₁ ^ a₁ * x₂ ^ a₂ + x₁ ^ a₂ * x₂ ^ a₁) :=
  ⟨5, 0, -2, -1, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- For integer exponents satisfying $a_1 - a_2 \ge 4$ and distinct positive real numbers
$x_1, x_2 > 0$, shifting exponents inward by $2$ strictly decreases the symmetric monomial sum:
$x_1^{a_1-2} x_2^{a_2+2} + x_1^{a_2+2} x_2^{a_1-2} < x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$. -/
theorem zpow_sym_shift_two_lt_of_pos {a₁ a₂ : ℤ} {x₁ x₂ : ℝ}
    (hgap : 4 ≤ a₁ - a₂) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hne : x₁ ≠ x₂) :
    x₁ ^ (a₁ - 2) * x₂ ^ (a₂ + 2) + x₁ ^ (a₂ + 2) * x₂ ^ (a₁ - 2) <
      x₁ ^ a₁ * x₂ ^ a₂ + x₁ ^ a₂ * x₂ ^ a₁ := by
  have hab₁ : (a₂ : ℝ) < ((a₂ + 2 : ℤ) : ℝ) := Int.cast_lt.mpr (by omega)
  have hab₂ : ((a₂ + 2 : ℤ) : ℝ) ≤ ((a₁ - 2 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
  have hab₃ : ((a₁ - 2 : ℤ) : ℝ) < (a₁ : ℝ) := Int.cast_lt.mpr (by omega)
  have hsum : ((a₁ - 2 : ℤ) : ℝ) + ((a₂ + 2 : ℤ) : ℝ) = (a₁ : ℝ) + (a₂ : ℝ) := by
    push_cast
    ring
  have h := two_var_muirhead hab₁ hab₂ hab₃ hsum hx₁ hx₂ hne
  simpa only [Real.rpow_intCast] using h

/-- For even integer exponents $a_1, a_2$ with $a_1 - a_2 \ge 4$ and real numbers $x_1, x_2$
satisfying $x_1 x_2 \neq 0$, $x_1 \neq x_2$, and $x_1 \neq -x_2$, we have
$x_1^{a_1-2} x_2^{a_2+2} + x_1^{a_2+2} x_2^{a_1-2} < x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$. -/
theorem zpow_sym_shift_two_lt_of_even {a₁ a₂ : ℤ} {x₁ x₂ : ℝ}
    (ha₁ : Even a₁) (ha₂ : Even a₂) (hgap : 4 ≤ a₁ - a₂)
    (hnz : x₁ * x₂ ≠ 0) (hne : x₁ ≠ x₂) (hneg : x₁ ≠ -x₂) :
    x₁ ^ (a₁ - 2) * x₂ ^ (a₂ + 2) + x₁ ^ (a₂ + 2) * x₂ ^ (a₁ - 2) <
      x₁ ^ a₁ * x₂ ^ a₂ + x₁ ^ a₂ * x₂ ^ a₁ := by
  rcases ha₁ with ⟨k₁, rfl⟩
  rcases ha₂ with ⟨k₂, rfl⟩
  obtain ⟨hx₁, hx₂⟩ := mul_ne_zero_iff.mp hnz
  have hu : 0 < x₁ ^ 2 := sq_pos_of_ne_zero hx₁
  have hv : 0 < x₂ ^ 2 := sq_pos_of_ne_zero hx₂
  have huv : x₁ ^ 2 ≠ x₂ ^ 2 :=
    fun h => (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim hne hneg
  have hab₁ : (k₂ : ℝ) < ((k₂ + 1 : ℤ) : ℝ) := Int.cast_lt.mpr (by omega)
  have hab₂ : ((k₂ + 1 : ℤ) : ℝ) ≤ ((k₁ - 1 : ℤ) : ℝ) := Int.cast_le.mpr (by omega)
  have hab₃ : ((k₁ - 1 : ℤ) : ℝ) < (k₁ : ℝ) := Int.cast_lt.mpr (by omega)
  have hsum : ((k₁ - 1 : ℤ) : ℝ) + ((k₂ + 1 : ℤ) : ℝ) = (k₁ : ℝ) + (k₂ : ℝ) := by
    push_cast
    ring
  have h := two_var_muirhead hab₁ hab₂ hab₃ hsum hu hv huv
  simp only [Real.rpow_intCast] at h
  have zpow_sq : ∀ (x : ℝ) (m : ℤ), (x ^ 2) ^ m = x ^ (2 * m) := fun x m => by
    rw [← zpow_natCast x 2, ← zpow_mul]
    rfl
  rw [zpow_sq, zpow_sq, zpow_sq, zpow_sq, zpow_sq, zpow_sq, zpow_sq, zpow_sq] at h
  have e₁ : 2 * (k₁ - 1) = k₁ + k₁ - 2 := by omega
  have e₂ : 2 * (k₂ + 1) = k₂ + k₂ + 2 := by omega
  have e₃ : 2 * k₁ = k₁ + k₁ := by omega
  have e₄ : 2 * k₂ = k₂ + k₂ := by omega
  rwa [e₁, e₂, e₃, e₄] at h

private lemma neg_zpow_mul_neg_zpow_of_even {x₁ x₂ : ℝ} {p q : ℤ} (heven : Even (p + q)) :
    (-x₁) ^ p * (-x₂) ^ q = x₁ ^ p * x₂ ^ q := by
  have h₁ : (-x₁) ^ p = (-1 : ℝ) ^ p * x₁ ^ p := by
    rw [← neg_one_mul x₁, mul_zpow]
  have h₂ : (-x₂) ^ q = (-1 : ℝ) ^ q * x₂ ^ q := by
    rw [← neg_one_mul x₂, mul_zpow]
  rw [h₁, h₂]
  calc
    ((-1 : ℝ) ^ p * x₁ ^ p) * ((-1 : ℝ) ^ q * x₂ ^ q)
        = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ q) * (x₁ ^ p * x₂ ^ q) := by ring
    _ = (-1 : ℝ) ^ (p + q) * (x₁ ^ p * x₂ ^ q) := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    _ = x₁ ^ p * x₂ ^ q := by rw [heven.neg_one_zpow, one_mul]

/-- For integer exponents with $a_1 + a_2$ even and $a_1 - a_2 \ge 4$, and distinct real numbers
$x_1 \neq x_2$ of the same nonzero sign ($x_1 x_2 > 0$), we have
$x_1^{a_1-2} x_2^{a_2+2} + x_1^{a_2+2} x_2^{a_1-2} < x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$. -/
theorem zpow_sym_shift_two_lt_of_mul_pos {a₁ a₂ : ℤ} {x₁ x₂ : ℝ}
    (heven : Even (a₁ + a₂)) (hgap : 4 ≤ a₁ - a₂) (hprod : 0 < x₁ * x₂) (hne : x₁ ≠ x₂) :
    x₁ ^ (a₁ - 2) * x₂ ^ (a₂ + 2) + x₁ ^ (a₂ + 2) * x₂ ^ (a₁ - 2) <
      x₁ ^ a₁ * x₂ ^ a₂ + x₁ ^ a₂ * x₂ ^ a₁ := by
  rcases (mul_pos_iff_both_pos_or_both_neg.mp hprod) with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · exact zpow_sym_shift_two_lt_of_pos hgap hx₁ hx₂ hne
  · have h := zpow_sym_shift_two_lt_of_pos hgap (neg_pos.mpr hx₁) (neg_pos.mpr hx₂)
      (neg_inj.ne.mpr hne)
    have he₁ : Even ((a₁ - 2) + (a₂ + 2)) := by
      convert heven using 1
      omega
    have he₂ : Even ((a₂ + 2) + (a₁ - 2)) := by
      convert heven using 1
      omega
    have he₃ : Even (a₂ + a₁) := by
      convert heven using 1
      omega
    rwa [neg_zpow_mul_neg_zpow_of_even he₁, neg_zpow_mul_neg_zpow_of_even he₂,
      neg_zpow_mul_neg_zpow_of_even heven, neg_zpow_mul_neg_zpow_of_even he₃] at h

/-- Exact parity characterization: for fixed integers $a_1, a_2$ with $a_1 - a_2 \ge 4$, the strict
inequality $x_1^{a_1-2} x_2^{a_2+2} + x_1^{a_2+2} x_2^{a_1-2} <
x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}$ holds for all real $x_1, x_2$ with $x_1 x_2 \neq 0$,
$x_1 \neq x_2$, and $x_1 \neq -x_2$ if and only if $a_1$ and $a_2$ are both even. -/
theorem zpow_sym_shift_two_forall_iff_even {a₁ a₂ : ℤ} (hgap : 4 ≤ a₁ - a₂) :
    (∀ x₁ x₂ : ℝ, x₁ * x₂ ≠ 0 → x₁ ≠ x₂ → x₁ ≠ -x₂ →
      x₁ ^ (a₁ - 2) * x₂ ^ (a₂ + 2) + x₁ ^ (a₂ + 2) * x₂ ^ (a₁ - 2) <
        x₁ ^ a₁ * x₂ ^ a₂ + x₁ ^ a₂ * x₂ ^ a₁) ↔
      Even a₁ ∧ Even a₂ := by
  refine ⟨fun hall => ?_, fun ⟨ha₁, ha₂⟩ _ _ hnz hne hneg =>
    zpow_sym_shift_two_lt_of_even ha₁ ha₂ hgap hnz hne hneg⟩
  have hpos := zpow_sym_shift_two_lt_of_pos hgap (x₁ := 2) (x₂ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hneg_pair := hall (-2) (-1) (by norm_num) (by norm_num) (by norm_num)
  have hneg2 : (-2 : ℝ) = (-1 : ℝ) * 2 := by norm_num
  have hsum_even : Even (a₁ + a₂) := by
    by_contra hodd
    replace hodd : Odd (a₁ + a₂) := Int.not_even_iff_odd.mp hodd
    have neg_term : ∀ (p q : ℤ), Odd (p + q) →
        (-2 : ℝ) ^ p * (-1 : ℝ) ^ q = -((2 : ℝ) ^ p * (1 : ℝ) ^ q) := fun p q hpq => by
      have h₁ : (-2 : ℝ) ^ p = (-1 : ℝ) ^ p * (2 : ℝ) ^ p := by
        rw [hneg2, mul_zpow]
      rw [h₁]
      calc
        ((-1 : ℝ) ^ p * (2 : ℝ) ^ p) * (-1 : ℝ) ^ q
            = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ q) * ((2 : ℝ) ^ p * (1 : ℝ) ^ q) := by
                rw [one_zpow, mul_one]; ring
        _ = (-1 : ℝ) ^ (p + q) * ((2 : ℝ) ^ p * (1 : ℝ) ^ q) := by
              rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        _ = -((2 : ℝ) ^ p * (1 : ℝ) ^ q) := by rw [hpq.neg_one_zpow, neg_one_mul]
    have ho₁ : Odd ((a₁ - 2) + (a₂ + 2)) := by convert hodd using 1; omega
    have ho₂ : Odd ((a₂ + 2) + (a₁ - 2)) := by convert hodd using 1; omega
    have ho₃ : Odd (a₂ + a₁) := by convert hodd using 1; omega
    rw [neg_term _ _ ho₁, neg_term _ _ ho₂, neg_term _ _ hodd, neg_term _ _ ho₃] at hneg_pair
    linarith
  have ha₂ : Even a₂ := by
    by_contra hodd₂
    replace hodd₂ : Odd a₂ := Int.not_even_iff_odd.mp hodd₂
    have hodd₁ : Odd a₁ := by
      rcases hsum_even with ⟨s, hs⟩
      rcases hodd₂ with ⟨t, ht⟩
      refine ⟨s - t - 1, ?_⟩
      omega
    have hmixed := hall (-2) 1 (by norm_num) (by norm_num) (by norm_num)
    have odd_neg2 : ∀ p : ℤ, Odd p → (-2 : ℝ) ^ p = -((2 : ℝ) ^ p) := fun p hp => by
      rw [hneg2, mul_zpow, hp.neg_one_zpow, neg_one_mul]
    have ho_a₁m2 : Odd (a₁ - 2) := by
      rcases hodd₁ with ⟨t, rfl⟩
      exact ⟨t - 1, by omega⟩
    have ho_a₂p2 : Odd (a₂ + 2) := by
      rcases hodd₂ with ⟨t, rfl⟩
      exact ⟨t + 1, by omega⟩
    rw [odd_neg2 _ ho_a₁m2, odd_neg2 _ ho_a₂p2, odd_neg2 _ hodd₁, odd_neg2 _ hodd₂,
      one_zpow, one_zpow, one_zpow, one_zpow] at hmixed
    simp only [one_zpow] at hpos
    linarith
  have ha₁ : Even a₁ := by
    rcases hsum_even with ⟨s, hs⟩
    rcases ha₂ with ⟨t, ht⟩
    exact ⟨s - t, by omega⟩
  exact ⟨ha₁, ha₂⟩

end Papers.arxiv_2201_01270
