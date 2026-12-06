module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kisan Bhoi and Prasanta Kumar Ray,
"On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$",
arXiv:2212.06372 (v1), https://arxiv.org/abs/2212.06372 (DOI: 10.46298/cm.10476).
Original paper copyright (c) 2022-2023 Kisan Bhoi and Prasanta Kumar Ray, arXiv source licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2212_06372.Balancing

import Papers.arxiv_2212_06372.Convergents
import Papers.arxiv_2212_06372.LogBounds
import Papers.arxiv_2212_06372.Preliminaries

/-!
# Binet Rearrangements and Linear-Form Upper Bounds for $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} +
2^{a_3}$

This module formalizes the preparatory Section 3.1 algebraic, Galois-conjugation, and analytic
setup from Kisan Bhoi and Prasanta Kumar Ray,
*On the Diophantine equation $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$*
(`arXiv:2212.06372v1`, Communications in Mathematics 31 (2023), no. 1, 375--389). All declarations
in this module are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
alone and isolated inside `Papers.arxiv_2212_06372`:

1. **Galois-conjugation nonvanishing**: proving that all six multiplicative linear forms
   $\Gamma, \Gamma_1, \Gamma_A, \Gamma_B, \Gamma_2, \Gamma_3$ over $\mathbb{Q}(\sqrt{2})$ are
   nonzero.
2. **Binet expansion and the six rearrangements**: expanding $B_{n_1} + B_{n_2} = 2^{a_1} +
   2^{a_2} + 2^{a_3}$ via Binet's formula and isolating dominant exponential terms in six forms.
3. **Exponential upper bounds on the six multiplicative linear forms**: deriving explicit upper
   bounds in terms of $2^{a_j - a_1}$, $\alpha^{n_2 - n_1}$, and $\alpha^{-n_1}$ for $n_1 > 100$
   (covering both $n_2 \ge 1$ and the boundary case $n_2 = 0$).
4. **Valid Matveev exponent bound**: proving $a_1 < 2.56 n_1$ for all solutions with $n_1 > 100$.

## Main declarations

* `Papers.arxiv_2212_06372.balancingGamma_step1_ne_zero`,
  `Papers.arxiv_2212_06372.balancingGamma_step2_ne_zero`,
  `Papers.arxiv_2212_06372.balancingGamma_step3_ne_zero`,
  `Papers.arxiv_2212_06372.balancingGamma_step4_ne_zero`,
  `Papers.arxiv_2212_06372.balancingGamma_step5_ne_zero`,
  `Papers.arxiv_2212_06372.balancingGamma_step7_ne_zero`: nonvanishing of the six multiplicative
  linear forms over $\mathbb{Q}(\sqrt{2})$.
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.binet_sum_eq`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.binet_rearrangement_one`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.binet_rearrangement_two`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.binet_rearrangement_three`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.binet_rearrangement_four`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.binet_rearrangement_five`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.binet_rearrangement_six`: Binet expansion
  and the six rearrangements.
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.abs_mulForm_step1_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.abs_mulForm_step2_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.abs_mulForm_step3_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.abs_mulForm_step4_lt_of_one_le`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.abs_mulForm_step4_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.abs_mulForm_step5_lt`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.abs_mulForm_step7_lt_of_one_le`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.abs_mulForm_step7_lt`: upper bounds on the
  six multiplicative linear forms for $n_1 > 100$ (both $n_2 \ge 0$ and sharp $n_2 \ge 1$).
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_exp_lt_mul_first`: valid exponent
  bound $a_1 < 2.56 n_1$ for $n_1 > 100$.

## Source correspondence

* `\eqref{eq:2}` and `\eqref{eq:2a}`--`\eqref{eq:2f}` (lines 228--249):
  `IsBalancingThreePowTwoSol.binet_sum_eq`,
  `IsBalancingThreePowTwoSol.binet_rearrangement_one`--`binet_rearrangement_six`.
* Step 1 (`\eqref{eq:3}`, `\eqref{eq:4}`, lines 251--297): `balancingGamma_step1_ne_zero`,
  `IsBalancingThreePowTwoSol.abs_mulForm_step1_lt`.
* Step 2 (`\eqref{in:4}`, `\eqref{in:3}`, lines 298--357): `balancingGamma_step2_ne_zero`,
  `IsBalancingThreePowTwoSol.abs_mulForm_step2_lt`.
* Step 3 (`\eqref{en:Z}`, `\eqref{en:B}`, lines 358--406): `balancingGamma_step3_ne_zero`,
  `IsBalancingThreePowTwoSol.abs_mulForm_step3_lt`.
* Step 4 (`\eqref{en:A1}`, `\eqref{en:B1}`, lines 407--447): `balancingGamma_step4_ne_zero`,
  `IsBalancingThreePowTwoSol.abs_mulForm_step4_lt_of_one_le`,
  `IsBalancingThreePowTwoSol.abs_mulForm_step4_lt`.
* Step 5 (`\eqref{in:MM}`, `\eqref{en:B2}`, `\eqref{in:a3}`, lines 448--492):
  `balancingGamma_step5_ne_zero`, `IsBalancingThreePowTwoSol.abs_mulForm_step5_lt`.
* Step 7 (`\eqref{en:B21}`, lines 534--584): `balancingGamma_step7_ne_zero`,
  `IsBalancingThreePowTwoSol.abs_mulForm_step7_lt_of_one_le`,
  `IsBalancingThreePowTwoSol.abs_mulForm_step7_lt`.

## Formalization notes

* **Formalization notes on Section 3.1 setup**:
  1. On lines 276, 328, 424, 469, and 555, the text states $a_1 < n_1$ (or $a_2 < n_1$) and sets
     $D = n_1$. Since $\alpha > 2$, large solutions satisfy $a_1 > n_1$; for $n_1 > 100$ we have
     $a_1 < 2.56 n_1$ (`IsBalancingThreePowTwoSol.first_exp_lt_mul_first`).
  2. Equation `\eqref{eq:1}` permits $n_2 = 0$, where $\beta^{n_2} = 1$. In `\eqref{en:B1}` /
     `\eqref{en:B12}` (lines 417, 496) and `\eqref{en:B21}` (line 544), the factors $1.1$ and $0.6$
     hold for $n_2 \ge 1$ (`IsBalancingThreePowTwoSol.abs_mulForm_step4_lt_of_one_le`,
     `IsBalancingThreePowTwoSol.abs_mulForm_step7_lt_of_one_le`), while for $n_2 \ge 0$ they hold
     with $1.18$ and $1.01$ (`IsBalancingThreePowTwoSol.abs_mulForm_step4_lt`,
     `IsBalancingThreePowTwoSol.abs_mulForm_step7_lt`).
-/

public section

namespace Papers.arxiv_2212_06372

open scoped Papers.arxiv_2212_06372

/-! ### Nonvanishing of the six multiplicative linear forms over $\mathbb{Q}(\sqrt{2})$ -/

private lemma balancingAlpha_zpow_linComb_ne_mul_sqrt_two
    (n₁ n₂ : ℤ) {c₁ c₂ c₃ : ℚ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 < c₃) :
    (c₁ : ℝ) * balancingAlpha ^ n₁ + (c₂ : ℝ) * balancingAlpha ^ n₂ ≠
      (c₃ : ℝ) * Real.sqrt 2 := by
  rw [balancingAlpha_def]
  exact zpow_linComb_three_add_sqrt_eight_ne_mul_sqrt_two n₁ n₂ hc₁ hc₂ hc₃

/-- Nonvanishing of $\Gamma = \frac{\alpha^{n_1}}{4\sqrt{2}} 2^{-a_1} - 1$. -/
theorem balancingGamma_step1_ne_zero (n₁ : ℕ) (a₁ : ℤ) :
    (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) * (2 : ℝ) ^ (-a₁) - 1 ≠ 0 := by
  intro h0
  have hfs2 : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have h2a : (2 : ℝ) ^ a₁ ≠ 0 := zpow_ne_zero a₁ two_ne_zero
  have h1 : balancingAlpha ^ n₁ / (4 * Real.sqrt 2) * ((2 : ℝ) ^ a₁)⁻¹ = 1 := by
    rw [← zpow_neg]; exact sub_eq_zero.mp h0
  have heq : ((1 : ℚ) : ℝ) * balancingAlpha ^ (n₁ : ℤ) +
      ((0 : ℚ) : ℝ) * balancingAlpha ^ (0 : ℤ) =
      ((4 * (2 : ℚ) ^ a₁ : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [zpow_natCast]; push_cast; field_simp [hfs2, h2a] at h1; linarith
  exact balancingAlpha_zpow_linComb_ne_mul_sqrt_two (n₁ : ℤ) 0 (by norm_num) (by norm_num)
    (mul_pos (by norm_num) (zpow_pos (by norm_num) a₁)) heq

/-- Nonvanishing of $\Gamma_1 = 1 - \alpha^{-n_1} 2^{a_2} (4\sqrt{2}(2^{a_1 - a_2} + 1))$. -/
theorem balancingGamma_step2_ne_zero (n₁ a₁ a₂ : ℕ) :
    1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₂ : ℤ) *
      (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1)) ≠ 0 := by
  intro h0
  have hα : balancingAlpha ^ n₁ ≠ 0 := pow_ne_zero n₁ balancingAlpha_pos.ne'
  have h2a2 : (2 : ℝ) ^ a₂ ≠ 0 := pow_ne_zero a₂ two_ne_zero
  have hterm : balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₂ : ℤ) *
      (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1)) = 1 := by linarith
  rw [zpow_neg, zpow_natCast, zpow_natCast, zpow_sub₀ two_ne_zero, zpow_natCast,
    zpow_natCast] at hterm
  have heq : ((1 : ℚ) : ℝ) * balancingAlpha ^ (n₁ : ℤ) +
      ((0 : ℚ) : ℝ) * balancingAlpha ^ (0 : ℤ) =
      ((4 * (2 ^ a₁ + 2 ^ a₂) : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [zpow_natCast]; push_cast; field_simp [hα, h2a2] at hterm; linarith
  exact balancingAlpha_zpow_linComb_ne_mul_sqrt_two (n₁ : ℤ) 0 (by norm_num) (by norm_num)
    (by positivity) heq

/-- Nonvanishing of
$\Gamma_A = 1 - \alpha^{-n_1} 2^{a_1} (4\sqrt{2}(1 + 2^{a_2 - a_1} + 2^{a_3 - a_1}))$. -/
theorem balancingGamma_step3_ne_zero (n₁ a₁ a₂ a₃ : ℕ) :
    1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
      (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
        (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)))) ≠ 0 := by
  intro h0
  have hα : balancingAlpha ^ n₁ ≠ 0 := pow_ne_zero n₁ balancingAlpha_pos.ne'
  have h2a1 : (2 : ℝ) ^ a₁ ≠ 0 := pow_ne_zero a₁ two_ne_zero
  have hterm : balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
      (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
        (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)))) = 1 := by linarith
  rw [zpow_neg, zpow_natCast, zpow_natCast, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero,
    zpow_natCast, zpow_natCast, zpow_natCast] at hterm
  have heq : ((1 : ℚ) : ℝ) * balancingAlpha ^ (n₁ : ℤ) +
      ((0 : ℚ) : ℝ) * balancingAlpha ^ (0 : ℤ) =
      ((4 * (2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [zpow_natCast]; push_cast; field_simp [hα, h2a1] at hterm; linarith
  exact balancingAlpha_zpow_linComb_ne_mul_sqrt_two (n₁ : ℤ) 0 (by norm_num) (by norm_num)
    (by positivity) heq

/-- Nonvanishing of $\Gamma_B = \alpha^{n_2} 2^{-a_2}
\frac{1 + \alpha^{n_1 - n_2}}{4\sqrt{2}(2^{a_1 - a_2} + 1)} - 1$. -/
theorem balancingGamma_step4_ne_zero (n₁ n₂ a₁ a₂ : ℕ) :
    balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₂ : ℤ)) *
      ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) /
        (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1))) - 1 ≠ 0 := by
  intro h0
  have hα2 : balancingAlpha ^ n₂ ≠ 0 := pow_ne_zero n₂ balancingAlpha_pos.ne'
  have h2a2 : (2 : ℝ) ^ a₂ ≠ 0 := pow_ne_zero a₂ two_ne_zero
  have hfs2 : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hden2 : (2 : ℝ) ^ a₁ / (2 : ℝ) ^ a₂ + 1 ≠ 0 := by positivity
  have hterm : balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₂ : ℤ)) *
      ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) /
        (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1))) = 1 := sub_eq_zero.mp h0
  rw [zpow_neg, zpow_sub₀ balancingAlpha_pos.ne', zpow_sub₀ two_ne_zero,
    zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast] at hterm
  have heq : ((1 : ℚ) : ℝ) * balancingAlpha ^ (n₁ : ℤ) +
      ((1 : ℚ) : ℝ) * balancingAlpha ^ (n₂ : ℤ) =
      ((4 * (2 ^ a₁ + 2 ^ a₂) : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [zpow_natCast, zpow_natCast]; push_cast; field_simp [hα2, h2a2, hfs2, hden2] at hterm
    linarith
  exact balancingAlpha_zpow_linComb_ne_mul_sqrt_two (n₁ : ℤ) (n₂ : ℤ)
    (by norm_num) (by norm_num) (by positivity) heq

/-- Nonvanishing of
$\Gamma_2 = \alpha^{n_2} 2^{-a_1} \frac{1 + \alpha^{n_1 - n_2}}{4\sqrt{2}} - 1$. -/
theorem balancingGamma_step5_ne_zero (n₁ n₂ a₁ : ℕ) :
    balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₁ : ℤ)) *
      ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) / (4 * Real.sqrt 2)) - 1 ≠ 0 := by
  intro h0
  have hα2 : balancingAlpha ^ n₂ ≠ 0 := pow_ne_zero n₂ balancingAlpha_pos.ne'
  have h2a1 : (2 : ℝ) ^ a₁ ≠ 0 := pow_ne_zero a₁ two_ne_zero
  have hfs2 : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hterm : balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₁ : ℤ)) *
      ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) / (4 * Real.sqrt 2)) = 1 := sub_eq_zero.mp h0
  rw [zpow_neg, zpow_sub₀ balancingAlpha_pos.ne', zpow_natCast, zpow_natCast,
    zpow_natCast] at hterm
  have heq : ((1 : ℚ) : ℝ) * balancingAlpha ^ (n₁ : ℤ) +
      ((1 : ℚ) : ℝ) * balancingAlpha ^ (n₂ : ℤ) =
      ((4 * 2 ^ a₁ : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [zpow_natCast, zpow_natCast]; push_cast; field_simp [hα2, h2a1, hfs2] at hterm; linarith
  exact balancingAlpha_zpow_linComb_ne_mul_sqrt_two (n₁ : ℤ) (n₂ : ℤ)
    (by norm_num) (by norm_num) (by positivity) heq

/-- Nonvanishing of $\Gamma_3 = 1 - \alpha^{-n_1} 2^{a_1}
\frac{4\sqrt{2}(1 + 2^{a_2 - a_1} + 2^{a_3 - a_1})}{1 + \alpha^{n_2 - n_1}}$. -/
theorem balancingGamma_step7_ne_zero (n₁ n₂ a₁ a₂ a₃ : ℕ) :
    1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
      (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
        (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))) /
        (1 + balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)))) ≠ 0 := by
  intro h0
  have hα1 : balancingAlpha ^ n₁ ≠ 0 := pow_ne_zero n₁ balancingAlpha_pos.ne'
  have h2a1 : (2 : ℝ) ^ a₁ ≠ 0 := pow_ne_zero a₁ two_ne_zero
  have hsumα : balancingAlpha ^ n₁ + balancingAlpha ^ n₂ ≠ 0 :=
    (add_pos (pow_pos balancingAlpha_pos n₁) (pow_pos balancingAlpha_pos n₂)).ne'
  have hdenα : 1 + balancingAlpha ^ n₂ / balancingAlpha ^ n₁ ≠ 0 := by
    linarith [div_pos (pow_pos balancingAlpha_pos n₂) (pow_pos balancingAlpha_pos n₁)]
  have hterm : balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
      (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
        (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))) /
        (1 + balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)))) = 1 := by linarith
  rw [zpow_neg, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero, zpow_sub₀ balancingAlpha_pos.ne',
    zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast] at hterm
  field_simp [hα1, h2a1, hdenα, hsumα] at hterm
  have heq : ((1 : ℚ) : ℝ) * balancingAlpha ^ (n₁ : ℤ) +
      ((1 : ℚ) : ℝ) * balancingAlpha ^ (n₂ : ℤ) =
      ((4 * (2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) : ℚ) : ℝ) * Real.sqrt 2 := by
    rw [zpow_natCast, zpow_natCast]; push_cast; linarith
  exact balancingAlpha_zpow_linComb_ne_mul_sqrt_two (n₁ : ℤ) (n₂ : ℤ)
    (by norm_num) (by norm_num) (by positivity) heq

/-! ### Binet expansion and the six rearrangements -/

/-- **Binet expansion of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$.** -/
theorem IsBalancingThreePowTwoSol.binet_sum_eq {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    (balancingAlpha ^ n₁ - balancingBeta ^ n₁) / (4 * Real.sqrt 2) +
        (balancingAlpha ^ n₂ - balancingBeta ^ n₂) / (4 * Real.sqrt 2) =
      (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃ := by
  obtain ⟨_, _, _, heq⟩ := isBalancingThreePowTwoSol_iff.mp h
  have hcast : ((balancingNumber n₁ + balancingNumber n₂ : ℕ) : ℝ) =
      ((2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃ : ℕ) : ℝ) := congrArg Nat.cast heq
  push_cast at hcast
  rwa [cast_balancingNumber_eq_binet, cast_balancingNumber_eq_binet] at hcast

/-- **First Binet rearrangement**: isolating $\frac{\alpha^{n_1}}{4\sqrt{2}} - 2^{a_1}$. -/
theorem IsBalancingThreePowTwoSol.binet_rearrangement_one {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁ =
      (2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) -
        (balancingAlpha ^ n₂ - balancingBeta ^ n₂) / (4 * Real.sqrt 2) := by
  linear_combination h.binet_sum_eq

/-- **Second Binet rearrangement**:
isolating $\frac{\alpha^{n_1}}{4\sqrt{2}} - 2^{a_1} - 2^{a_2}$. -/
theorem IsBalancingThreePowTwoSol.binet_rearrangement_two {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁ - (2 : ℝ) ^ a₂ =
      (2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) -
        (balancingAlpha ^ n₂ - balancingBeta ^ n₂) / (4 * Real.sqrt 2) := by
  linear_combination h.binet_sum_eq

/-- **Third Binet rearrangement**: isolating
$\frac{\alpha^{n_1}}{4\sqrt{2}} - 2^{a_1} - 2^{a_2} - 2^{a_3}$. -/
theorem IsBalancingThreePowTwoSol.binet_rearrangement_three {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁ - (2 : ℝ) ^ a₂ - (2 : ℝ) ^ a₃ =
      balancingBeta ^ n₁ / (4 * Real.sqrt 2) -
        (balancingAlpha ^ n₂ - balancingBeta ^ n₂) / (4 * Real.sqrt 2) := by
  linear_combination h.binet_sum_eq

/-- **Fourth Binet rearrangement**: isolating
$\frac{\alpha^{n_1}}{4\sqrt{2}} + \frac{\alpha^{n_2}}{4\sqrt{2}} - 2^{a_1} - 2^{a_2}$. -/
theorem IsBalancingThreePowTwoSol.binet_rearrangement_four {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    balancingAlpha ^ n₁ / (4 * Real.sqrt 2) + balancingAlpha ^ n₂ / (4 * Real.sqrt 2) -
        (2 : ℝ) ^ a₁ - (2 : ℝ) ^ a₂ =
      (2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) +
        balancingBeta ^ n₂ / (4 * Real.sqrt 2) := by
  linear_combination h.binet_sum_eq

/-- **Fifth Binet rearrangement**: isolating
$\frac{\alpha^{n_1}}{4\sqrt{2}} + \frac{\alpha^{n_2}}{4\sqrt{2}} - 2^{a_1}$. -/
theorem IsBalancingThreePowTwoSol.binet_rearrangement_five {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    balancingAlpha ^ n₁ / (4 * Real.sqrt 2) + balancingAlpha ^ n₂ / (4 * Real.sqrt 2) -
        (2 : ℝ) ^ a₁ =
      (2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) +
        balancingBeta ^ n₂ / (4 * Real.sqrt 2) := by
  linear_combination h.binet_sum_eq

/-- **Sixth Binet rearrangement**: isolating
$\frac{\alpha^{n_1}}{4\sqrt{2}} + \frac{\alpha^{n_2}}{4\sqrt{2}} - 2^{a_1} - 2^{a_2} - 2^{a_3}$. -/
theorem IsBalancingThreePowTwoSol.binet_rearrangement_six {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    balancingAlpha ^ n₁ / (4 * Real.sqrt 2) + balancingAlpha ^ n₂ / (4 * Real.sqrt 2) -
        (2 : ℝ) ^ a₁ - (2 : ℝ) ^ a₂ - (2 : ℝ) ^ a₃ =
      balancingBeta ^ n₁ / (4 * Real.sqrt 2) +
        balancingBeta ^ n₂ / (4 * Real.sqrt 2) := by
  linear_combination h.binet_sum_eq

/-! ### Exponential upper bounds on the six multiplicative linear forms -/

private lemma balancingBeta_pow_le_one (n : ℕ) : balancingBeta ^ n ≤ 1 :=
  pow_le_one₀ balancingBeta_pos.le balancingBeta_lt_one.le

private lemma balancingBeta_pow_lt_d2 {n : ℕ} (hn : 1 ≤ n) : balancingBeta ^ n < 0.18 :=
  (pow_le_pow_of_le_one balancingBeta_pos.le balancingBeta_lt_one.le hn).trans_lt
    (by simpa using balancingBeta_lt_d2)

private lemma balancingBeta_pow_lt_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    balancingBeta ^ n < 0.006 := by
  have h1 := pow_le_pow_of_le_one balancingBeta_pos.le balancingBeta_lt_one.le hn
  have h2 := pow_lt_pow_left₀ balancingBeta_lt_d2 balancingBeta_pos.le (by decide : 3 ≠ 0)
  linarith [show (0.18 : ℝ) ^ 3 < 0.006 by norm_num]

private lemma binet_term_nonneg (n : ℕ) :
    0 ≤ (balancingAlpha ^ n - balancingBeta ^ n) / (4 * Real.sqrt 2) := by
  rw [← cast_balancingNumber_eq_binet]; exact Nat.cast_nonneg _

private lemma binet_term_lt_div (n : ℕ) :
    (balancingAlpha ^ n - balancingBeta ^ n) / (4 * Real.sqrt 2) <
      balancingAlpha ^ n / (4 * Real.sqrt 2) :=
  div_lt_div_of_pos_right (by linarith [pow_pos balancingBeta_pos n]) (by positivity)

/-- **Upper bound on the Step 1 multiplicative linear form**: for any solution with $n_1 > 100$,
$\left|\frac{\alpha^{n_1}}{4\sqrt{2}} 2^{-a_1} - 1\right| < 43.72 \max\{2^{a_2 - a_1},
\alpha^{n_2 - n_1}\}$. -/
theorem IsBalancingThreePowTwoSol.abs_mulForm_step1_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    |(balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) * (2 : ℝ) ^ (-(a₁ : ℤ)) - 1| <
      43.72 * max ((2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)))
        (balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ))) := by
  obtain ⟨_, ha32, ha21, _⟩ := isBalancingThreePowTwoSol_iff.mp h
  set M : ℝ := max ((2 : ℝ) ^ a₂) (balancingAlpha ^ n₂)
  have hM_ge_1 : 1 ≤ M := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_left _ _)
  have h2a3_le : (2 : ℝ) ^ a₃ ≤ M := (pow_le_pow_right₀ (by norm_num) ha32).trans (le_max_left _ _)
  have h2a2_le : (2 : ℝ) ^ a₂ ≤ M := le_max_left _ _
  have hαn2_le : balancingAlpha ^ n₂ ≤ M := le_max_right _ _
  have hβ := balancingBeta_pow_lt_d2 (by omega : 1 ≤ n₁)
  have hfs2_gt : 5.65 < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  have hfs2_pos : 0 < 4 * Real.sqrt 2 := by positivity
  have hβ_div : balancingBeta ^ n₁ / (4 * Real.sqrt 2) < 0.04 * M := by
    rw [div_lt_iff₀ hfs2_pos]; nlinarith
  have hα_div : balancingAlpha ^ n₂ / (4 * Real.sqrt 2) < 0.18 * M := by
    rw [div_lt_iff₀ hfs2_pos]; nlinarith
  have hnum_abs : |balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁| < 2.5 * M := by
    rw [h.binet_rearrangement_one]
    have hX : 0 < (2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) :=
      add_pos (by positivity) (div_pos (pow_pos balancingBeta_pos n₁) hfs2_pos)
    have hY0 := binet_term_nonneg n₂; have hY1 := binet_term_lt_div n₂
    rw [abs_lt]; constructor <;> linarith
  have h2a1_pos : (0 : ℝ) < (2 : ℝ) ^ a₁ := by positivity
  have hlhs_eq : (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) * (2 : ℝ) ^ (-(a₁ : ℤ)) - 1 =
      (balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁) / (2 : ℝ) ^ a₁ := by
    rw [zpow_neg, zpow_natCast]; field_simp [h2a1_pos.ne']
  rw [hlhs_eq, abs_div, abs_of_pos h2a1_pos]
  have hquot : |balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁| / (2 : ℝ) ^ a₁ <
      2.5 * (M / (2 : ℝ) ^ a₁) := by
    rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hnum_abs h2a1_pos
  refine hquot.trans_le ?_
  have hsum_le : balancingNumber n₁ ≤ 3 * 2 ^ a₁ := by
    have p2 := Nat.pow_le_pow_right (by decide : 0 < 2) ha21
    have p3 := Nat.pow_le_pow_right (by decide : 0 < 2) (ha32.trans ha21); omega
  have hα_lt_3a1 : balancingAlpha ^ n₁ < 3 * balancingAlpha * (2 : ℝ) ^ a₁ := by
    have hlt : balancingAlpha ^ (n₁ - 1) < 3 * (2 : ℝ) ^ a₁ :=
      (balancingAlpha_pow_sub_one_lt_balancingNumber (by omega)).trans_le
        (by exact_mod_cast hsum_le)
    rw [show n₁ = 1 + (n₁ - 1) by omega, pow_add, pow_one]; nlinarith [balancingAlpha_pos]
  rcases le_total (balancingAlpha ^ n₂) ((2 : ℝ) ^ a₂) with hmax | hmax
  · have hMeq : M = (2 : ℝ) ^ a₂ := max_eq_left hmax
    have hdiv_eq : (2 : ℝ) ^ a₂ / (2 : ℝ) ^ a₁ = (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) := by
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    have hle_max := le_max_left ((2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)))
      (balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)))
    have hpos_z : 0 < (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) := zpow_pos zero_lt_two _
    rw [hMeq, hdiv_eq] at *; nlinarith
  · have hMeq : M = balancingAlpha ^ n₂ := max_eq_right hmax
    have hαn1_pos : 0 < balancingAlpha ^ n₁ := pow_pos balancingAlpha_pos n₁
    have hdiv_le : balancingAlpha ^ n₂ / (2 : ℝ) ^ a₁ ≤
        3 * balancingAlpha * balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)) := by
      rw [zpow_sub₀ balancingAlpha_pos.ne', zpow_natCast, zpow_natCast,
        mul_div_assoc', div_le_div_iff₀ h2a1_pos hαn1_pos]
      nlinarith [pow_pos balancingAlpha_pos n₂]
    have hα_ub : balancingAlpha < 5.828428 := by
      rw [balancingAlpha_eq_three_add_two_mul_sqrt_two]; linarith [sqrt_two_lt_1414214]
    have hle_max := le_max_right ((2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)))
      (balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)))
    have hpos_z : 0 < balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)) :=
      zpow_pos balancingAlpha_pos _
    rw [hMeq] at *; nlinarith

/-- **Upper bound on the Step 2 multiplicative linear form**: for any solution with $n_1 > 100$,
$\left|1 - \alpha^{-n_1} 2^{a_2} (4\sqrt{2}(2^{a_1 - a_2} + 1))\right| <
13.57 \max\{2^{a_3 - a_1}, \alpha^{n_2 - n_1}\}$. -/
theorem IsBalancingThreePowTwoSol.abs_mulForm_step2_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    |1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₂ : ℤ) *
        (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1))| <
      13.57 * max ((2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)))
        (balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ))) := by
  obtain ⟨hn21, _, _, _⟩ := isBalancingThreePowTwoSol_iff.mp h
  set M : ℝ := max ((2 : ℝ) ^ a₃) (balancingAlpha ^ n₂)
  have hM_ge_1 : 1 ≤ M := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_left _ _)
  have h2a3_le : (2 : ℝ) ^ a₃ ≤ M := le_max_left _ _
  have hαn2_le : balancingAlpha ^ n₂ ≤ M := le_max_right _ _
  have hβ := balancingBeta_pow_lt_d2 (by omega : 1 ≤ n₁)
  have hfs2_gt : 5.65 < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  have hfs2_lt : 4 * Real.sqrt 2 < 5.66 := by linarith [sqrt_two_lt_1414214]
  have hfs2_pos : 0 < 4 * Real.sqrt 2 := by positivity
  have hβ_div : balancingBeta ^ n₁ / (4 * Real.sqrt 2) < 0.04 * M := by
    rw [div_lt_iff₀ hfs2_pos]; nlinarith
  have hα_div : balancingAlpha ^ n₂ / (4 * Real.sqrt 2) < 0.18 * M := by
    rw [div_lt_iff₀ hfs2_pos]; nlinarith
  have hnum_abs :
      |balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁ - (2 : ℝ) ^ a₂| < 1.22 * M := by
    rw [h.binet_rearrangement_two]
    have hX : 0 < (2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) :=
      add_pos (by positivity) (div_pos (pow_pos balancingBeta_pos n₁) hfs2_pos)
    have hY0 := binet_term_nonneg n₂; have hY1 := binet_term_lt_div n₂
    rw [abs_lt]; constructor <;> linarith
  have hαn1_pos : 0 < balancingAlpha ^ n₁ := pow_pos balancingAlpha_pos n₁
  have hden_pos : 0 < balancingAlpha ^ n₁ / (4 * Real.sqrt 2) :=
    div_pos hαn1_pos hfs2_pos
  have h2a2_ne : (2 : ℝ) ^ a₂ ≠ 0 := pow_ne_zero a₂ two_ne_zero
  have hlhs_eq :
      1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₂ : ℤ) *
          (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1)) =
        (balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁ - (2 : ℝ) ^ a₂) /
          (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) := by
    rw [zpow_neg, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, zpow_natCast]
    field_simp [hαn1_pos.ne', hfs2_pos.ne', h2a2_ne]; ring
  rw [hlhs_eq, abs_div, abs_of_pos hden_pos]
  have hquot :
      |balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁ - (2 : ℝ) ^ a₂| /
          (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) <
        1.22 * (M / (balancingAlpha ^ n₁ / (4 * Real.sqrt 2))) := by
    rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hnum_abs hden_pos
  refine hquot.trans_le ?_
  have hBn1_gt : (2 : ℝ) ^ a₁ / 2 < balancingAlpha ^ n₁ / (4 * Real.sqrt 2) := by
    have hBn2 := balancingNumber_strictMono.monotone hn21
    have hp2 : 1 ≤ 2 ^ a₂ := Nat.one_le_two_pow; have hp3 : 1 ≤ 2 ^ a₃ := Nat.one_le_two_pow
    have hreal : (2 : ℝ) ^ a₁ < 2 * (balancingNumber n₁ : ℝ) := by
      exact_mod_cast (by omega : 2 ^ a₁ < 2 * balancingNumber n₁)
    rw [cast_balancingNumber_eq_binet] at hreal; linarith [binet_term_lt_div n₁]
  rcases le_total (balancingAlpha ^ n₂) ((2 : ℝ) ^ a₃) with hmax | hmax
  · have hMeq : M = (2 : ℝ) ^ a₃ := max_eq_left hmax
    have h2a1_pos : (0 : ℝ) < (2 : ℝ) ^ a₁ := by positivity
    have hdiv_le : (2 : ℝ) ^ a₃ / (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) ≤
        2 * (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)) := by
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc',
        div_le_div_iff₀ hden_pos h2a1_pos]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) a₃]
    have hle_max := le_max_left ((2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)))
      (balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)))
    have hpos_z : 0 < (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)) := zpow_pos zero_lt_two _
    rw [hMeq] at *; nlinarith
  · have hMeq : M = balancingAlpha ^ n₂ := max_eq_right hmax
    have hdiv_eq : balancingAlpha ^ n₂ / (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) =
        4 * Real.sqrt 2 * balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)) := by
      rw [zpow_sub₀ balancingAlpha_pos.ne', zpow_natCast, zpow_natCast]
      field_simp [hαn1_pos.ne', hfs2_pos.ne']
    have hle_max := le_max_right ((2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)))
      (balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)))
    have hpos_z : 0 < balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)) :=
      zpow_pos balancingAlpha_pos _
    rw [hMeq, hdiv_eq] at *; nlinarith

/-- **Upper bound on the Step 3 multiplicative linear form**: for any solution with $n_1 > 100$,
$\left|1 - \alpha^{-n_1} 2^{a_1} (4\sqrt{2}(1 + 2^{a_2 - a_1} + 2^{a_3 - a_1}))\right| <
1.7 \alpha^{n_2 - n_1}$. -/
theorem IsBalancingThreePowTwoSol.abs_mulForm_step3_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    |1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
        (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
          (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))))| <
      1.7 * balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)) := by
  have hfs2_pos : 0 < 4 * Real.sqrt 2 := by positivity
  have hαn1_pos : 0 < balancingAlpha ^ n₁ := pow_pos balancingAlpha_pos n₁
  have hαn2_ge1 : 1 ≤ balancingAlpha ^ n₂ := one_le_pow₀ one_lt_balancingAlpha.le
  have h2a1_ne : (2 : ℝ) ^ a₁ ≠ 0 := pow_ne_zero a₁ two_ne_zero
  have hlhs_eq :
      1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
          (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
            (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)))) =
        (balancingAlpha ^ n₁ / (4 * Real.sqrt 2) -
            (2 : ℝ) ^ a₁ - (2 : ℝ) ^ a₂ - (2 : ℝ) ^ a₃) /
          (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) := by
    rw [zpow_neg, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero,
      zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    field_simp [hαn1_pos.ne', hfs2_pos.ne', h2a1_ne]; ring
  rw [hlhs_eq, h.binet_rearrangement_three]
  have hsimp : (balancingBeta ^ n₁ / (4 * Real.sqrt 2) -
        (balancingAlpha ^ n₂ - balancingBeta ^ n₂) / (4 * Real.sqrt 2)) /
        (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) =
      (balancingBeta ^ n₁ + balancingBeta ^ n₂ - balancingAlpha ^ n₂) /
        balancingAlpha ^ n₁ := by field_simp [hfs2_pos.ne', hαn1_pos.ne']; ring
  rw [hsimp, abs_div, abs_of_pos hαn1_pos, zpow_sub₀ balancingAlpha_pos.ne',
    zpow_natCast, zpow_natCast, ← mul_div_assoc]
  refine div_lt_div_of_pos_right ?_ hαn1_pos
  have hβ1 := balancingBeta_pow_lt_d2 (by omega : 1 ≤ n₁); have hβ2 := balancingBeta_pow_le_one n₂
  have hβpos := add_pos (pow_pos balancingBeta_pos n₁) (pow_pos balancingBeta_pos n₂)
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma abs_mulForm_step4_lt_of_bound {n₁ n₂ a₁ a₂ a₃ : ℕ} {c : ℝ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hβ : balancingBeta ^ n₁ + balancingBeta ^ n₂ < c * (4 * Real.sqrt 2)) :
    |balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₂ : ℤ)) *
        ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) /
          (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1))) - 1| <
      (1 + c) * (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)) := by
  have hα2 : balancingAlpha ^ n₂ ≠ 0 := pow_ne_zero n₂ balancingAlpha_pos.ne'
  have h2a2 : (2 : ℝ) ^ a₂ ≠ 0 := pow_ne_zero a₂ two_ne_zero
  have hfs2_pos : 0 < 4 * Real.sqrt 2 := by positivity
  have hsum2 : (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ ≠ 0 := by positivity
  have hden2 : (2 : ℝ) ^ a₁ / (2 : ℝ) ^ a₂ + 1 ≠ 0 := by positivity
  have heq4 :
      balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₂ : ℤ)) *
          ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) /
            (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1))) - 1 =
        ((2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) +
            balancingBeta ^ n₂ / (4 * Real.sqrt 2)) / ((2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂) := by
    rw [zpow_neg, zpow_sub₀ balancingAlpha_pos.ne', zpow_sub₀ two_ne_zero,
      zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, ← h.binet_rearrangement_four]
    field_simp [hα2, h2a2, hfs2_pos.ne', hsum2, hden2]; ring
  rw [heq4]
  have h2a3_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ a₃ := one_le_pow₀ (by norm_num)
  have h2a1_pos : (0 : ℝ) < (2 : ℝ) ^ a₁ := by positivity
  have h2a2_pos : (0 : ℝ) < (2 : ℝ) ^ a₂ := by positivity
  have hnum_pos : 0 < (2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) +
      balancingBeta ^ n₂ / (4 * Real.sqrt 2) :=
    add_pos (add_pos (by positivity) (div_pos (pow_pos balancingBeta_pos n₁) hfs2_pos))
      (div_pos (pow_pos balancingBeta_pos n₂) hfs2_pos)
  have hden_pos : 0 < (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ := by positivity
  have hc_pos : 0 < c := by
    have := add_pos (pow_pos balancingBeta_pos n₁) (pow_pos balancingBeta_pos n₂)
    nlinarith
  have hβ_sum : balancingBeta ^ n₁ / (4 * Real.sqrt 2) +
      balancingBeta ^ n₂ / (4 * Real.sqrt 2) < c * (2 : ℝ) ^ a₃ := by
    rw [← add_div]
    exact ((div_lt_iff₀ hfs2_pos).mpr hβ).trans_le (le_mul_of_one_le_right hc_pos.le h2a3_ge1)
  rw [abs_of_pos (div_pos hnum_pos hden_pos), zpow_sub₀ two_ne_zero, zpow_natCast,
    zpow_natCast, ← mul_div_assoc, div_lt_div_iff₀ hden_pos h2a1_pos]
  nlinarith

/-- **Upper bound on the Step 4/6 multiplicative linear form ($n_2 \ge 1$)**: for $n_1 > 100$ and
$n_2 \ge 1$, $\left|\alpha^{n_2} 2^{-a_2} \frac{1 + \alpha^{n_1 - n_2}}{4\sqrt{2}(2^{a_1 - a_2} +
1)} - 1\right| < 1.1 \cdot 2^{a_3 - a_1}$. -/
theorem IsBalancingThreePowTwoSol.abs_mulForm_step4_lt_of_one_le {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) (hn₂ : 1 ≤ n₂) :
    |balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₂ : ℤ)) *
        ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) /
          (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1))) - 1| <
      1.1 * (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)) := by
  have hfs2_gt : 5.65 < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  have hβ1 := balancingBeta_pow_lt_d2 (by omega : 1 ≤ n₁); have hβ2 := balancingBeta_pow_lt_d2 hn₂
  simpa [show (1 : ℝ) + 0.1 = 1.1 by norm_num] using
    abs_mulForm_step4_lt_of_bound (c := 0.1) h (by linarith)

/-- **Unrestricted upper bound on the Step 4/6 multiplicative linear form ($n_2 \ge 0$)**: for
$n_1 > 100$, $\left|\alpha^{n_2} 2^{-a_2} \frac{1 + \alpha^{n_1 - n_2}}{4\sqrt{2}(2^{a_1 - a_2} +
1)} - 1\right| < 1.18 \cdot 2^{a_3 - a_1}$. -/
theorem IsBalancingThreePowTwoSol.abs_mulForm_step4_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    |balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₂ : ℤ)) *
        ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) /
          (4 * Real.sqrt 2 * ((2 : ℝ) ^ ((a₁ : ℤ) - (a₂ : ℤ)) + 1))) - 1| <
      1.18 * (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ)) := by
  have hfs2_gt : 5.65685 < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  have hβ1 := balancingBeta_pow_lt_of_three_le (by omega : 3 ≤ n₁)
  have hβ2 := balancingBeta_pow_le_one n₂
  simpa [show (1 : ℝ) + 0.18 = 1.18 by norm_num] using
    abs_mulForm_step4_lt_of_bound (c := 0.18) h (by linarith)

/-- **Upper bound on the Step 5 multiplicative linear form**: for $n_1 > 100$,
$\left|\alpha^{n_2} 2^{-a_1} \frac{1 + \alpha^{n_1 - n_2}}{4\sqrt{2}} - 1\right| <
2.2 \cdot 2^{a_2 - a_1}$. -/
theorem IsBalancingThreePowTwoSol.abs_mulForm_step5_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    |balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₁ : ℤ)) *
        ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) / (4 * Real.sqrt 2)) - 1| <
      2.2 * (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) := by
  obtain ⟨_, ha32, _, _⟩ := isBalancingThreePowTwoSol_iff.mp h
  have hα2 : balancingAlpha ^ n₂ ≠ 0 := pow_ne_zero n₂ balancingAlpha_pos.ne'
  have h2a1_pos : (0 : ℝ) < (2 : ℝ) ^ a₁ := by positivity
  have hfs2_gt : 5.65685 < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  have hfs2_pos : 0 < 4 * Real.sqrt 2 := by positivity
  have hlhs_eq :
      balancingAlpha ^ (n₂ : ℤ) * (2 : ℝ) ^ (-(a₁ : ℤ)) *
          ((1 + balancingAlpha ^ ((n₁ : ℤ) - (n₂ : ℤ))) / (4 * Real.sqrt 2)) - 1 =
        ((2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) +
            balancingBeta ^ n₂ / (4 * Real.sqrt 2)) / (2 : ℝ) ^ a₁ := by
    rw [zpow_neg, zpow_sub₀ balancingAlpha_pos.ne', zpow_natCast, zpow_natCast, zpow_natCast,
      ← h.binet_rearrangement_five]
    field_simp [hα2, h2a1_pos.ne', hfs2_pos.ne']; ring
  rw [hlhs_eq]
  have hβ1 := balancingBeta_pow_lt_of_three_le (by omega : 3 ≤ n₁)
  have hβ2 := balancingBeta_pow_le_one n₂
  have h2a2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ a₂ := one_le_pow₀ (by norm_num)
  have h2a3_le : (2 : ℝ) ^ a₃ ≤ (2 : ℝ) ^ a₂ := pow_le_pow_right₀ (by norm_num) ha32
  have hnum_pos : 0 < (2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃ + balancingBeta ^ n₁ / (4 * Real.sqrt 2) +
      balancingBeta ^ n₂ / (4 * Real.sqrt 2) :=
    add_pos (add_pos (by positivity) (div_pos (pow_pos balancingBeta_pos n₁) hfs2_pos))
      (div_pos (pow_pos balancingBeta_pos n₂) hfs2_pos)
  have hβ_sum : balancingBeta ^ n₁ / (4 * Real.sqrt 2) +
      balancingBeta ^ n₂ / (4 * Real.sqrt 2) < 0.2 * (2 : ℝ) ^ a₂ := by
    rw [← add_div, div_lt_iff₀ hfs2_pos]; nlinarith
  rw [abs_of_pos (div_pos hnum_pos h2a1_pos), zpow_sub₀ two_ne_zero, zpow_natCast,
    zpow_natCast, ← mul_div_assoc]
  exact div_lt_div_of_pos_right (by linarith) h2a1_pos

private lemma abs_mulForm_step7_lt_of_bound {n₁ n₂ a₁ a₂ a₃ : ℕ} {c : ℝ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hβ : balancingBeta ^ n₁ + balancingBeta ^ n₂ < c) :
    |1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
        (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
          (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))) /
          (1 + balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ))))| <
      c * balancingAlpha ^ (-(n₁ : ℤ)) := by
  have hα1_pos : 0 < balancingAlpha ^ n₁ := pow_pos balancingAlpha_pos n₁
  have hα2_pos : 0 < balancingAlpha ^ n₂ := pow_pos balancingAlpha_pos n₂
  have h2a1 : (2 : ℝ) ^ a₁ ≠ 0 := pow_ne_zero a₁ two_ne_zero
  have hfs2 : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hden_pos := add_pos hα1_pos hα2_pos
  have hdenα : 1 + balancingAlpha ^ n₂ / balancingAlpha ^ n₁ ≠ 0 := by
    linarith [div_pos hα2_pos hα1_pos]
  have heq7 :
      1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
          (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
            (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))) /
            (1 + balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ)))) =
        (balancingBeta ^ n₁ + balancingBeta ^ n₂) /
          (balancingAlpha ^ n₁ + balancingAlpha ^ n₂) := by
    have h6 := h.binet_rearrangement_six
    rw [zpow_neg, zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero,
      zpow_sub₀ balancingAlpha_pos.ne',
      zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
    field_simp [hα1_pos.ne', h2a1, hfs2, hden_pos.ne', hdenα] at h6 ⊢; linarith
  rw [heq7]
  have hnum_pos := add_pos (pow_pos balancingBeta_pos n₁) (pow_pos balancingBeta_pos n₂)
  rw [abs_of_pos (div_pos hnum_pos hden_pos), zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    div_lt_div_iff₀ hden_pos hα1_pos]
  nlinarith

/-- **Upper bound on the Step 7 multiplicative linear form ($n_2 \ge 1$)**: for $n_1 > 100$ and
$n_2 \ge 1$, $\left|1 - \alpha^{-n_1} 2^{a_1} \frac{4\sqrt{2}(1 + 2^{a_2 - a_1} + 2^{a_3 -
a_1})}{1 + \alpha^{n_2 - n_1}}\right| < 0.6 \alpha^{-n_1}$. -/
theorem IsBalancingThreePowTwoSol.abs_mulForm_step7_lt_of_one_le {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) (hn₂ : 1 ≤ n₂) :
    |1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
        (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
          (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))) /
          (1 + balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ))))| <
      0.6 * balancingAlpha ^ (-(n₁ : ℤ)) :=
  abs_mulForm_step7_lt_of_bound h
    (by linarith [balancingBeta_pow_lt_d2 (by omega : 1 ≤ n₁), balancingBeta_pow_lt_d2 hn₂])

/-- **Unrestricted upper bound on the Step 7 multiplicative linear form ($n_2 \ge 0$)**: for
$n_1 > 100$, $\left|1 - \alpha^{-n_1} 2^{a_1} \frac{4\sqrt{2}(1 + 2^{a_2 - a_1} + 2^{a_3 -
a_1})}{1 + \alpha^{n_2 - n_1}}\right| < 1.01 \alpha^{-n_1}$. -/
theorem IsBalancingThreePowTwoSol.abs_mulForm_step7_lt {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    |1 - balancingAlpha ^ (-(n₁ : ℤ)) * (2 : ℝ) ^ (a₁ : ℤ) *
        (4 * Real.sqrt 2 * (1 + (2 : ℝ) ^ ((a₂ : ℤ) - (a₁ : ℤ)) +
          (2 : ℝ) ^ ((a₃ : ℤ) - (a₁ : ℤ))) /
          (1 + balancingAlpha ^ ((n₂ : ℤ) - (n₁ : ℤ))))| <
      1.01 * balancingAlpha ^ (-(n₁ : ℤ)) :=
  abs_mulForm_step7_lt_of_bound h (by
    linarith [balancingBeta_pow_lt_of_three_le (by omega : 3 ≤ n₁), balancingBeta_pow_le_one n₂])

/-! ### Exponent bound $a_1 < 2.56 n_1$ -/

/-- For every solution of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with $n_1 > 100$, the
dominant power-of-$2$ exponent satisfies $a_1 < 2.56 n_1$. -/
theorem IsBalancingThreePowTwoSol.first_exp_lt_mul_first {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 100 < n₁) :
    (a₁ : ℝ) < 2.56 * (n₁ : ℝ) := by
  have hgt := h.gt_sub_one_mul_div_log_balancingAlpha
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogα_pos := log_balancingAlpha_pos
  have htau : Real.log balancingAlpha / Real.log 2 < 2.543107 := by
    rw [balancingAlpha_def]; linarith [tauBalancing_def, tauBalancing_lt]
  have h1 : (a₁ : ℝ) - 1 < (n₁ : ℝ) * (Real.log balancingAlpha / Real.log 2) := by
    have hmul := mul_lt_mul_of_pos_right hgt (div_pos hlogα_pos hlog2_pos)
    have hcancel : (Real.log 2 / Real.log balancingAlpha) *
        (Real.log balancingAlpha / Real.log 2) = 1 := by
      field_simp [hlog2_pos.ne', hlogα_pos.ne']
    rwa [mul_assoc, hcancel, mul_one] at hmul
  have hn1_ge : (101 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
  nlinarith

end Papers.arxiv_2212_06372
