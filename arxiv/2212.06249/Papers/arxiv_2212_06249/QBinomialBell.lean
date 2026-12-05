module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06249.ZetaDefs
import Mathlib.Algebra.Polynomial.Roots

/-!
# Integer $q$-Binomial, $q$-Bernstein, and Homogeneous Bell Identities

This module establishes the algebraic and generating-function identities of Sections 3–5 of
Giuseppe Cotardo, *Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard
Lean axioms:

* Rational positivity and integer-indexed Gaussian $q$-binomial bridges (`intQBinom` vs `qBinom`),
  upper-negation symmetry, and integer $q$-Pascal recurrences.
* Absorption, $q$-Vandermonde convolution, and Cauchy's $q$-binomial theorem (`lem:bin`).
* The bivariate $q$-Bernstein basis inversion formula (`pow_mul_pow_eq_sum_qBernsteinEval`).
* $Q$-difference annihilation of integer $q$-binomials and universal $s$-TBMD Ravagnani zeta
  polynomial identities (`tbmdZeta_mul_prod_eq`).
* Homogeneous ordinary Bell polynomial formal power-series inversion and quotient formulas.

## Main declarations

* `Papers.arxiv_2212_06249.intQBinom_natCast`
* `Papers.arxiv_2212_06249.intQBinom_mul_intQBinom`
* `Papers.arxiv_2212_06249.intQBinom_add_eq_sum_left`
* `Papers.arxiv_2212_06249.intQBinom_add_eq_sum_right`
* `Papers.arxiv_2212_06249.sum_qBinom_neg_one_pow_mul`
* `Papers.arxiv_2212_06249.pow_mul_pow_eq_sum_qBernsteinEval`
* `Papers.arxiv_2212_06249.sum_qBinom_pow_intQBinom_step_eq_zero`
* `Papers.arxiv_2212_06249.tbmdZeta_mul_prod_eq`
* `Papers.arxiv_2212_06249.mul_homogBell_powerSeries_eq_one`
* `Papers.arxiv_2212_06249.powerSeries_eq_mul_homogBell_quotient`

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Sections 3–5:
  `lem:bin`, `sec:zetaR`, `thm:zetapol`, `not:binombeta`.

## Formalization notes

* In `lem:bin` (`L512–517`), integer $q$-binomial absorption requires $a \ge 0$ (witnessed false
  at $q = 2, a = -1, b = c = 0$ by `counterexample_lem_bin_1`), and Cauchy's $q$-binomial sum at
  $c = 0$ equals $1$ (the empty product) rather than $0$ (`counterexample_lem_bin_3`).
* In `not:binombeta`, omitting the $a - p < 0$ truncation from `def:ba` inside
  $p_{\rho, a}^{(\mathrm{R}, s)}$ makes $p_{\rho, 0}^{(\mathrm{R}, s)} = 0$
  (`counterexample_tbmdZetaCoeff_unguarded`); `tbmdZetaCoeff` uses `tbmdNormMoment` so
  $p_{\rho, 0}^{(\mathrm{R}, s)} = b_{\rho, 0} > 0$.
* In Section 5 (`sec:zetaR`), starting the Bell power-series sum at $a = 0$ (`L1271`) produces a
  zero constant term (`counterexample_bell_inv_zero_const`), and in `L1252` the partial Bell
  formula writes $a!$ instead of $b!$ and $x_{a-b+1}^{a-b+1}$ instead of $x_{a-b+1}^{c_{a-b+1}}$
  (`counterexample_partial_bell_formula`).
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators

/-! ### 1. Integer $q$-Binomial Bridges and $q$-Pascal Identities -/

/-- For rational $q > 1$ and $k \le n$, the Gaussian $q$-binomial coefficient $\binom{n}{k}_q$
is strictly positive. -/
theorem qBinom_rat_pos {q : ℚ} (hq : 1 < q) {n k : ℕ} (h : k ≤ n) : 0 < qBinom q n k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]
      have hq0 : 0 ≤ q := by linarith
      have hk_le : k ≤ n := Nat.le_of_succ_le_succ h
      rcases lt_or_ge n (k + 1) with hlt | hge
      · rw [qBinom_eq_zero_of_lt q hlt, mul_zero, zero_add]; exact ih hk_le
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (pow_nonneg hq0 _) (ih hge).le) (ih hk_le)

/-- For rational $q > 1$ and $k \le n$, $\binom{n}{k}_q \ne 0$. -/
theorem qBinom_rat_ne_zero {q : ℚ} (hq : 1 < q) {n k : ℕ} (h : k ≤ n) : qBinom q n k ≠ 0 :=
  (qBinom_rat_pos hq h).ne'

private lemma zpow_pos_sub_one_ne_zero {q : ℚ} (hq : 1 < q) {m : ℤ} (hm : 0 < m) :
    q ^ m - 1 ≠ 0 := by
  linarith [one_lt_zpow₀ hq hm]

/-- On nonnegative integer arguments, `intQBinom` agrees with `qBinom` whenever $q > 1$. -/
theorem intQBinom_natCast {q : ℚ} (hq : 1 < q) (a b : ℕ) :
    intQBinom q (a : ℤ) (b : ℤ) = qBinom q a b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [intQBinom_def]; split_ifs with hb_neg; · omega
    simp only [Int.toNat_natCast, Finset.prod_range_succ]
    have hprev : (∏ i ∈ Finset.range b, (q ^ ((a : ℤ) - (i : ℤ)) - 1) / (q ^ ((i : ℤ) + 1) - 1)) =
        intQBinom q (a : ℤ) (b : ℤ) := by
      rw [intQBinom_def]; split_ifs with hb0 <;> [omega; simp]
    rw [hprev, ih]
    have hden_nat : q ^ (b + 1) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero b)).ne'
    rcases lt_or_ge a b with hlt | hge
    · rw [qBinom_eq_zero_of_lt q hlt, qBinom_eq_zero_of_lt q (Nat.lt_succ_of_lt hlt), zero_mul]
    · apply mul_right_cancel₀ hden_nat
      have hsub : q ^ ((a : ℤ) - (b : ℤ)) = q ^ (a - b) := by rw [← Int.ofNat_sub hge, zpow_natCast]
      have hbpow : q ^ ((b : ℤ) + 1) = q ^ (b + 1) := by exact_mod_cast zpow_natCast q (b + 1)
      rw [hsub, hbpow, mul_div_assoc', div_mul_cancel₀ _ hden_nat, qBinom_mul_pow_sub_one_ring]

/-- For $0 \le a < b$, the integer $q$-binomial coefficient vanishes: $\binom{a}{b}_q = 0$. -/
theorem intQBinom_of_nonneg_of_lt {q : ℚ} {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    intQBinom q a b = 0 := by
  rw [intQBinom_def]; split_ifs with hb; · omega
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : a.toNat < b.toNat))
    (by rw [Int.toNat_of_nonneg ha, sub_self, zpow_zero, sub_self, zero_div])

/-- Diagonal evaluation $\binom{a}{a}_q = 1$ for $q > 1$ and $a \ge 0$. -/
theorem intQBinom_self_of_nonneg {q : ℚ} (hq : 1 < q) {a : ℤ} (ha : 0 ≤ a) :
    intQBinom q a a = 1 := by
  lift a to ℕ using ha; rw [intQBinom_natCast hq, qBinom_self]

/-- First-column formula $\binom{a}{1}_q = \frac{q^a - 1}{q - 1}$ for $q > 1$ and
$a \in \mathbb{Z}$. -/
theorem intQBinom_one_right {q : ℚ} (hq : 1 < q) (a : ℤ) :
    intQBinom q a 1 = (q ^ a - 1) / (q - 1) := by
  have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  apply mul_right_cancel₀ hne; rw [intQBinom_def]; simp [div_mul_cancel₀ _ hne]

private lemma prod_zpow_eq_zpow_sum {q : ℚ} (hq0 : q ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, q ^ f i) = q ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih => rw [Finset.prod_insert hxs, Finset.sum_insert hxs, ih, zpow_add₀ hq0]

private lemma sum_range_natCast_eq_choose_two (b : ℕ) :
    (∑ i ∈ Finset.range b, (i : ℤ)) = (b.choose 2 : ℤ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring

/-- Upper-negation transformation for integer $q$-binomial coefficients ($q > 1$,
$a \in \mathbb{Z}$, $b \in \mathbb{N}$):
$\binom{a}{b}_q = (-1)^b q^{a b - \binom{b}{2}} \binom{-a + b - 1}{b}_q$. -/
theorem intQBinom_neg_upper {q : ℚ} (hq : 1 < q) (a : ℤ) (b : ℕ) :
    intQBinom q a (b : ℤ) =
      (-1 : ℚ) ^ b * q ^ (a * (b : ℤ) - (b.choose 2 : ℤ)) *
        intQBinom q (-a + (b : ℤ) - 1) (b : ℤ) := by
  have hq0 : q ≠ 0 := by linarith
  rw [intQBinom_def, intQBinom_def]; split_ifs with hb; · omega
  simp only [Int.toNat_natCast, Finset.prod_div_distrib]
  have hfac : ∀ i ∈ Finset.range b,
      q ^ (a - (i : ℤ)) - 1 = (-1 : ℚ) * q ^ (a - (i : ℤ)) * (q ^ ((i : ℤ) - a) - 1) := fun i _ ↦ by
    have he : a - (i : ℤ) + ((i : ℤ) - a) = 0 := by ring
    rw [mul_sub, mul_one, mul_assoc, ← zpow_add₀ hq0, he, zpow_zero]; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, prod_zpow_eq_zpow_sum hq0]
  have hsum : (∑ i ∈ Finset.range b, (a - (i : ℤ))) = a * (b : ℤ) - (b.choose 2 : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sum_range_natCast_eq_choose_two]; ring
  have hrefl : (∏ i ∈ Finset.range b, (q ^ ((i : ℤ) - a) - 1)) =
      ∏ i ∈ Finset.range b, (q ^ (-a + (b : ℤ) - 1 - (i : ℤ)) - 1) := by
    rw [← Finset.prod_range_reflect (fun i ↦ q ^ ((i : ℤ) - a) - 1) b]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [show ((b - 1 - i : ℕ) : ℤ) - a = -a + (b : ℤ) - 1 - (i : ℤ) by omega]
  rw [hsum, hrefl, mul_div_assoc]

private lemma intQBinom_succ_right_mul {q : ℚ} (hq : 1 < q) (a : ℤ) (k : ℕ) :
    intQBinom q a ((k + 1 : ℕ) : ℤ) * (q ^ ((k : ℤ) + 1) - 1) =
      intQBinom q a (k : ℤ) * (q ^ (a - (k : ℤ)) - 1) := by
  have hden : q ^ ((k : ℤ) + 1) - 1 ≠ 0 := zpow_pos_sub_one_ne_zero hq (by omega)
  rw [intQBinom_def, intQBinom_def]
  split_ifs <;> [omega; omega; omega;
    simp only [Int.toNat_natCast, Finset.prod_range_succ, mul_assoc, div_mul_cancel₀ _ hden]]

private lemma intQBinom_succ_succ_nat_mul {q : ℚ} (hq : 1 < q) (a : ℤ) (k : ℕ) :
    intQBinom q (a + 1) ((k + 1 : ℕ) : ℤ) * (q ^ ((k : ℤ) + 1) - 1) =
      (q ^ (a + 1) - 1) * intQBinom q a (k : ℤ) := by
  induction k with
  | zero => simpa [mul_comm] using intQBinom_succ_right_mul hq (a + 1) 0
  | succ k ih =>
    apply mul_right_cancel₀ (zpow_pos_sub_one_ne_zero hq (by omega : (0 : ℤ) < (k : ℤ) + 1))
    have h1 := intQBinom_succ_right_mul hq (a + 1) (k + 1)
    have h2 := intQBinom_succ_right_mul hq a k
    have hexp : a + 1 - ((k + 1 : ℕ) : ℤ) = a - (k : ℤ) := by push_cast; ring
    calc intQBinom q (a + 1) ((k + 1 + 1 : ℕ) : ℤ) * (q ^ (((k + 1 : ℕ) : ℤ) + 1) - 1) *
            (q ^ ((k : ℤ) + 1) - 1)
        = (intQBinom q (a + 1) ((k + 1 : ℕ) : ℤ) * (q ^ ((k : ℤ) + 1) - 1)) *
            (q ^ (a - (k : ℤ)) - 1) := by rw [h1, hexp]; ring
      _ = (q ^ (a + 1) - 1) * (intQBinom q a (k : ℤ) * (q ^ (a - (k : ℤ)) - 1)) := by
          rw [ih, mul_assoc]
      _ = (q ^ (a + 1) - 1) * intQBinom q a ((k + 1 : ℕ) : ℤ) * (q ^ ((k : ℤ) + 1) - 1) := by
          rw [← h2, mul_assoc]

/-- Primary $q$-Pascal identity for integer $q$-binomial coefficients ($q > 1$,
$a, b \in \mathbb{Z}$):
$\binom{a + 1}{b}_q = q^b \binom{a}{b}_q + \binom{a}{b - 1}_q$. -/
theorem intQBinom_add_one_left {q : ℚ} (hq : 1 < q) (a b : ℤ) :
    intQBinom q (a + 1) b = q ^ b * intQBinom q a b + intQBinom q a (b - 1) := by
  have hq0 : q ≠ 0 := by linarith
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · rw [intQBinom_of_neg q _ hb_neg, intQBinom_of_neg q _ hb_neg,
      intQBinom_of_neg q _ (by omega : b - 1 < 0), mul_zero, add_zero]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = ((k + 1 : ℕ) : ℤ) := ⟨(b - 1).toNat, by omega⟩
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
    apply mul_right_cancel₀ (zpow_pos_sub_one_ne_zero hq (by omega : (0 : ℤ) < (k : ℤ) + 1))
    rw [intQBinom_succ_succ_nat_mul hq a k, add_mul, mul_assoc,
      intQBinom_succ_right_mul hq a k, show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
    have hpow : q ^ ((k : ℤ) + 1) * (q ^ (a - (k : ℤ)) - 1) =
        q ^ (a + 1) - q ^ ((k : ℤ) + 1) := by
      rw [mul_sub, mul_one, ← zpow_add₀ hq0, show (k : ℤ) + 1 + (a - (k : ℤ)) = a + 1 by ring]
    linear_combination -intQBinom q a (k : ℤ) * hpow

/-- Dual $q$-Pascal identity for integer $q$-binomial coefficients ($q > 1$,
$a, b \in \mathbb{Z}$):
$\binom{a + 1}{b}_q = \binom{a}{b}_q + q^{a + 1 - b} \binom{a}{b - 1}_q$. -/
theorem intQBinom_add_one_left' {q : ℚ} (hq : 1 < q) (a b : ℤ) :
    intQBinom q (a + 1) b = intQBinom q a b + q ^ (a + 1 - b) * intQBinom q a (b - 1) := by
  have hq0 : q ≠ 0 := by linarith
  rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
  · rw [intQBinom_of_neg q _ hb_neg, intQBinom_of_neg q _ hb_neg,
      intQBinom_of_neg q _ (by omega : b - 1 < 0), mul_zero, add_zero]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = ((k + 1 : ℕ) : ℤ) := ⟨(b - 1).toNat, by omega⟩
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
      show a + 1 - ((k + 1 : ℕ) : ℤ) = a - (k : ℤ) by omega]
    apply mul_right_cancel₀ (zpow_pos_sub_one_ne_zero hq (by omega : (0 : ℤ) < (k : ℤ) + 1))
    rw [intQBinom_succ_succ_nat_mul hq a k, add_mul, intQBinom_succ_right_mul hq a k, mul_assoc]
    have hpow : q ^ (a - (k : ℤ)) * (q ^ ((k : ℤ) + 1) - 1) =
        q ^ (a + 1) - q ^ (a - (k : ℤ)) := by
      rw [mul_sub, mul_one, ← zpow_add₀ hq0, show a - (k : ℤ) + ((k : ℤ) + 1) = a + 1 by ring]
    linear_combination -intQBinom q a (k : ℤ) * hpow

/-! ### 2. Absorption, $q$-Vandermonde, and Cauchy's $q$-Binomial Theorem (`lem:bin`) -/

/-- Rational Gaussian $q$-binomial absorption for natural indices ($q > 1$, $c \le b \le a$):
$\binom{a}{b}_q \binom{b}{c}_q = \binom{a}{c}_q \binom{a - c}{b - c}_q$. -/
theorem qBinom_rat_mul_qBinom {q : ℚ} (hq : 1 < q) {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    qBinom q a b * qBinom q b c = qBinom q a c * qBinom q (a - c) (b - c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hden : q ^ (c + 1) - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.succ_ne_zero c)).ne'
    apply mul_right_cancel₀ hden
    have h1 := qBinom_mul_pow_sub_one_ring q b c
    have h2 := qBinom_mul_pow_sub_one_ring q a c
    have h3 := qBinom_succ_succ_mul_pow_sub_one_ring q (a - (c + 1)) (b - (c + 1))
    rw [show a - (c + 1) + 1 = a - c by omega, show b - (c + 1) + 1 = b - c by omega] at h3
    calc qBinom q a b * qBinom q b (c + 1) * (q ^ (c + 1) - 1)
        = (qBinom q a b * qBinom q b c) * (q ^ (b - c) - 1) := by rw [mul_assoc, h1, ← mul_assoc]
      _ = qBinom q a c * (qBinom q (a - c) (b - c) * (q ^ (b - c) - 1)) := by
          rw [ih (Nat.le_of_succ_le hcb), mul_assoc]
      _ = qBinom q a (c + 1) * qBinom q (a - (c + 1)) (b - (c + 1)) * (q ^ (c + 1) - 1) := by
          rw [h3]; linear_combination -qBinom q (a - (c + 1)) (b - (c + 1)) * h2

/-- Absorption identity for integer $q$-binomial coefficients ($q > 1$, $a \ge 0$, and arbitrary
$b, c \in \mathbb{Z}$):
$\binom{a}{b}_q \binom{b}{c}_q = \binom{a}{c}_q \binom{a - c}{a - b}_q$. -/
theorem intQBinom_mul_intQBinom {q : ℚ} (hq : 1 < q) {a : ℤ} (ha : 0 ≤ a) (b c : ℤ) :
    intQBinom q a b * intQBinom q b c = intQBinom q a c * intQBinom q (a - c) (a - b) := by
  lift a to ℕ using ha
  rcases lt_or_ge c 0 with hc_neg | hc_nn
  · rw [intQBinom_of_neg q _ hc_neg, intQBinom_of_neg q _ hc_neg, mul_zero, zero_mul]
  · lift c to ℕ using hc_nn
    rcases lt_or_ge b 0 with hb_neg | hb_nn
    · rw [intQBinom_of_neg q _ hb_neg, zero_mul]
      rcases lt_or_ge a c with hac | hca
      · rw [intQBinom_of_nonneg_of_lt (Nat.cast_nonneg a) (by exact_mod_cast hac), zero_mul]
      · rw [intQBinom_of_nonneg_of_lt (a := (a : ℤ) - (c : ℤ)) (by omega) (by omega), mul_zero]
    · lift b to ℕ using hb_nn
      rcases lt_or_ge a b with hab | hba
      · rw [intQBinom_of_nonneg_of_lt (Nat.cast_nonneg a) (by exact_mod_cast hab),
          intQBinom_of_neg q _ (by omega : (a : ℤ) - (b : ℤ) < 0), zero_mul, mul_zero]
      · rcases lt_or_ge b c with hbc | hcb
        · rw [intQBinom_of_nonneg_of_lt (Nat.cast_nonneg b) (by exact_mod_cast hbc), mul_zero]
          rcases lt_or_ge a c with hac | hca
          · rw [intQBinom_of_nonneg_of_lt (Nat.cast_nonneg a) (by exact_mod_cast hac), zero_mul]
          · rw [intQBinom_of_nonneg_of_lt (a := (a : ℤ) - (c : ℤ)) (by omega) (by omega), mul_zero]
        · have hca : c ≤ a := le_trans hcb hba
          rw [← Int.ofNat_sub hca, ← Int.ofNat_sub hba, intQBinom_natCast hq, intQBinom_natCast hq,
            intQBinom_natCast hq, intQBinom_natCast hq, qBinom_rat_mul_qBinom hq hcb hba]
          have hsym := qBinom_symm q (by omega : b - c ≤ a - c)
          rw [show a - c - (b - c) = a - b by omega] at hsym; rw [hsym]

/-- Counterexample showing that integer $q$-binomial absorption requires $a \ge 0$: at $q = 2$,
$a = -1$, $b = c = 0$, the left-hand side equals $1$ whereas the right-hand side equals $0$. -/
theorem counterexample_lem_bin_1 :
    intQBinom 2 (-1) 0 * intQBinom 2 0 0 ≠
      intQBinom 2 (-1) 0 * intQBinom 2 (-1 - 0) (-1 - 0) := by
  norm_num [intQBinom_def]

private noncomputable def qBinomPoly (q : ℚ) (j : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range j,
    Polynomial.C (1 / (q ^ ((i : ℤ) + 1) - 1)) *
      (Polynomial.C (q ^ (-(i : ℤ))) * Polynomial.X - 1)

private lemma eval_qBinomPoly {q : ℚ} (hq : 1 < q) (j : ℕ) (a : ℤ) :
    (qBinomPoly q j).eval (q ^ a) = intQBinom q a (j : ℤ) := by
  have hq0 : q ≠ 0 := by linarith
  rw [qBinomPoly, Polynomial.eval_prod, intQBinom_def]; split_ifs with hj; · omega
  simp only [Int.toNat_natCast]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  rw [← zpow_add₀ hq0, show -(i : ℤ) + a = a - (i : ℤ) by ring, one_div_mul_eq_div]

private lemma natDegree_qBinomPoly_le (q : ℚ) (j : ℕ) : (qBinomPoly q j).natDegree ≤ j := by
  rw [qBinomPoly]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ ?_) (by simp)
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
  simp only [Polynomial.natDegree_one, max_le_iff, Nat.zero_le, and_true]
  exact le_trans Polynomial.natDegree_mul_le (by simp)

private lemma poly_eq_of_eval_pow_eq {q : ℚ} (hq : 1 < q) {P₁ P₂ : Polynomial ℚ}
    (h : ∀ n : ℕ, P₁.eval (q ^ n) = P₂.eval (q ^ n)) : P₁ = P₂ := by
  by_contra hne
  have hsub_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  let N := (P₁ - P₂).natDegree + 1
  have hinj : Function.Injective (fun n : ℕ ↦ q ^ n) :=
    StrictMono.injective fun _ _ hmn ↦ pow_lt_pow_right₀ hq hmn
  have hsub : (Finset.range N).image (fun n : ℕ ↦ q ^ n) ⊆ (P₁ - P₂).roots.toFinset := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h n, sub_self]
  have hle : N ≤ (P₁ - P₂).natDegree := by
    have hc1 : ((Finset.range N).image (fun n : ℕ ↦ q ^ n)).card = N := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    exact hc1 ▸ le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
  omega

private lemma intQBinom_nat_add_eq_sum_left {q : ℚ} (hq : 1 < q) (n : ℕ) (b : ℤ) (c : ℕ) :
    intQBinom q ((n : ℤ) + b) (c : ℤ) =
      ∑ j ∈ Finset.range (c + 1),
        q ^ ((j : ℤ) * (b - (c : ℤ) + (j : ℤ))) *
          intQBinom q (n : ℤ) (j : ℤ) * intQBinom q b ((c - j : ℕ) : ℤ) := by
  have hq0 : q ≠ 0 := by linarith
  induction n generalizing c with
  | zero =>
    rw [Nat.cast_zero, zero_add, Finset.sum_eq_single 0]; · simp
    · intro j _ hj0
      rw [intQBinom_of_nonneg_of_lt le_rfl (by omega : 0 < (j : ℤ)), mul_zero, zero_mul]
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos c)) h0
  | succ n ih =>
    cases c with
    | zero => simp
    | succ d =>
      rw [show ((n + 1 : ℕ) : ℤ) + b = ((n : ℤ) + b) + 1 by push_cast; ring,
        intQBinom_add_one_left' hq ((n : ℤ) + b) ((d + 1 : ℕ) : ℤ),
        show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by omega,
        show ((n : ℤ) + b) + 1 - ((d + 1 : ℕ) : ℤ) = (n : ℤ) + b - (d : ℤ) by omega,
        ih (d + 1), ih d, Finset.mul_sum,
        Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 1)]
      simp only [Nat.cast_zero, zero_mul, zpow_zero, one_mul, intQBinom_zero_right, Nat.sub_zero]
      rw [add_right_comm, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ d k, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
        intQBinom_add_one_left' hq (n : ℤ) ((k + 1 : ℕ) : ℤ),
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
        show (n : ℤ) + 1 - ((k + 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega]
      have hzpow : q ^ (((k + 1 : ℕ) : ℤ) * (b - ((d + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ))) *
            q ^ ((n : ℤ) - (k : ℤ)) =
          q ^ ((n : ℤ) + b - (d : ℤ)) * q ^ ((k : ℤ) * (b - (d : ℤ) + (k : ℤ))) := by
        rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; congr 1; push_cast; ring
      linear_combination intQBinom q (n : ℤ) (k : ℤ) * intQBinom q b ((d - k : ℕ) : ℤ) * hzpow.symm

/-- First $q$-Vandermonde convolution identity for $q > 1$, all $a, b \in \mathbb{Z}$, and
$c \in \mathbb{N}$:
$\binom{a + b}{c}_q = \sum_{j=0}^c q^{j(b - c + j)} \binom{a}{j}_q \binom{b}{c - j}_q$. -/
theorem intQBinom_add_eq_sum_left {q : ℚ} (hq : 1 < q) (a b : ℤ) (c : ℕ) :
    intQBinom q (a + b) (c : ℤ) =
      ∑ j ∈ Finset.range (c + 1),
        q ^ ((j : ℤ) * (b - (c : ℤ) + (j : ℤ))) *
          intQBinom q a (j : ℤ) * intQBinom q b ((c - j : ℕ) : ℤ) := by
  have hq0 : q ≠ 0 := by linarith
  let P₁ : Polynomial ℚ := (qBinomPoly q c).comp (Polynomial.C (q ^ b) * Polynomial.X)
  let P₂ : Polynomial ℚ :=
    ∑ j ∈ Finset.range (c + 1),
      Polynomial.C (q ^ ((j : ℤ) * (b - (c : ℤ) + (j : ℤ))) * intQBinom q b ((c - j : ℕ) : ℤ)) *
        qBinomPoly q j
  have heval₁ : ∀ z : ℤ, P₁.eval (q ^ z) = intQBinom q (z + b) (c : ℤ) := fun z ↦ by
    simp only [P₁, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_comm (q ^ b), ← zpow_add₀ hq0, eval_qBinomPoly hq]
  have heval₂ : ∀ z : ℤ, P₂.eval (q ^ z) =
      ∑ j ∈ Finset.range (c + 1),
        q ^ ((j : ℤ) * (b - (c : ℤ) + (j : ℤ))) *
          intQBinom q z (j : ℤ) * intQBinom q b ((c - j : ℕ) : ℤ) := fun z ↦ by
    rw [← Polynomial.coe_evalRingHom]
    simp only [P₂, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      eval_qBinomPoly hq]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP : P₁ = P₂ := poly_eq_of_eval_pow_eq hq fun n ↦ by
    rw [← zpow_natCast q n, heval₁, heval₂, intQBinom_nat_add_eq_sum_left hq]
  simpa [heval₁, heval₂] using congrArg (Polynomial.eval (q ^ a)) hP

/-- Second $q$-Vandermonde convolution identity for $q > 1$, all $a, b \in \mathbb{Z}$, and
$c \in \mathbb{N}$:
$\binom{a + b}{c}_q = \sum_{j=0}^c q^{(c - j)(a - j)} \binom{a}{j}_q \binom{b}{c - j}_q$. -/
theorem intQBinom_add_eq_sum_right {q : ℚ} (hq : 1 < q) (a b : ℤ) (c : ℕ) :
    intQBinom q (a + b) (c : ℤ) =
      ∑ j ∈ Finset.range (c + 1),
        q ^ (((c - j : ℕ) : ℤ) * (a - (j : ℤ))) *
          intQBinom q a (j : ℤ) * intQBinom q b ((c - j : ℕ) : ℤ) := by
  rw [add_comm a b, intQBinom_add_eq_sum_left hq b a c,
    ← Finset.sum_range_reflect (fun j ↦
      q ^ ((j : ℤ) * (a - (c : ℤ) + (j : ℤ))) *
        intQBinom q b (j : ℤ) * intQBinom q a ((c - j : ℕ) : ℤ)) (c + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hexp : ((c - j : ℕ) : ℤ) * (a - (c : ℤ) + ((c - j : ℕ) : ℤ)) =
      ((c - j : ℕ) : ℤ) * (a - (j : ℤ)) := by
    rw [show ((c - j : ℕ) : ℤ) = (c : ℤ) - (j : ℤ) by omega]; ring
  rw [show c + 1 - 1 - j = c - j by omega, show c - (c - j) = j by omega, hexp]; ring

/-- Cauchy's homogeneous $q$-binomial theorem over any commutative ring $R$:
$\sum_{j=0}^c \binom{c}{j}_q (-1)^j q^{\binom{j}{2}} x^{c - j} y^j =
\prod_{j=0}^{c-1} (x - q^j y)$. -/
theorem sum_qBinom_neg_one_pow_mul {R : Type*} [CommRing R] (q x y : R) (c : ℕ) :
    ∑ j ∈ Finset.range (c + 1),
      qBinom q c j * (-1 : R) ^ j * q ^ (j.choose 2) * x ^ (c - j) * y ^ j =
    ∏ j ∈ Finset.range c, (x - q ^ j * y) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.prod_range_succ, ← ih, Finset.sum_range_succ' _ (c + 1)]
    have hc0 : Nat.choose 0 2 = 0 := rfl
    simp only [qBinom_zero_right, pow_zero, hc0, one_mul, Nat.sub_zero, mul_one]
    have hsplit : (∑ k ∈ Finset.range (c + 1),
          qBinom q (c + 1) (k + 1) * (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) *
            x ^ (c + 1 - (k + 1)) * y ^ (k + 1)) =
        (∑ k ∈ Finset.range (c + 1),
          qBinom q c (k + 1) * (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) *
            x ^ (c - (k + 1)) * x * y ^ (k + 1)) -
        (∑ k ∈ Finset.range (c + 1),
          qBinom q c k * (-1 : R) ^ k * q ^ (k.choose 2) * x ^ (c - k) * y ^ k * (q ^ c * y)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; rw [qBinom_succ_succ_dual, Nat.succ_sub_succ]
      have hch : (k + 1).choose 2 = k.choose 2 + k := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hqpow : q ^ (c - k) * q ^ ((k + 1).choose 2) = q ^ (k.choose 2) * q ^ c := by
        rw [hch, ← pow_add, ← pow_add, show c - k + (k.choose 2 + k) = k.choose 2 + c by omega]
      have hx_term : qBinom q c (k + 1) * x ^ (c - k) =
          qBinom q c (k + 1) * x ^ (c - (k + 1)) * x := by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
        · simp [qBinom_eq_zero_of_lt q (Nat.lt_succ_self k)]
        · rw [show c - k = (c - (k + 1)) + 1 by omega, pow_succ, mul_assoc]
      rw [pow_succ y, pow_succ (-1 : R)]
      linear_combination hx_term * (-1 : R) ^ k * (-1) * q ^ ((k + 1).choose 2) * (y ^ k * y) +
        hqpow * qBinom q c k * (-1 : R) ^ k * (-1) * x ^ (c - k) * (y ^ k * y)
    have hfirst : (∑ k ∈ Finset.range (c + 1),
          qBinom q c (k + 1) * (-1 : R) ^ (k + 1) * q ^ ((k + 1).choose 2) *
            x ^ (c - (k + 1)) * x * y ^ (k + 1)) + x ^ (c + 1) =
        (∑ j ∈ Finset.range (c + 1),
          qBinom q c j * (-1 : R) ^ j * q ^ (j.choose 2) * x ^ (c - j) * y ^ j) * x := by
      rw [Finset.sum_range_succ _ c]
      simp only [qBinom_eq_zero_of_lt q (Nat.lt_succ_self c), zero_mul, add_zero]
      rw [Finset.sum_range_succ' _ c, add_mul]
      simp only [qBinom_zero_right, pow_zero, hc0, one_mul, Nat.sub_zero, mul_one, ← pow_succ]
      congr 1; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, sub_add_eq_add_sub, hfirst, ← Finset.sum_mul, mul_sub]

/-- Rational integer-$q$-binomial specialization of Cauchy's $q$-binomial theorem:
for $q > 1$, $x, y \in \mathbb{Q}$, and $c \in \mathbb{N}$,
$\sum_{j=0}^c \binom{c}{j}_q (-1)^j q^{\binom{j}{2}} x^{c - j} y^j =
\prod_{j=0}^{c-1} (x - q^j y)$. -/
theorem sum_intQBinom_neg_one_pow {q : ℚ} (hq : 1 < q) (x y : ℚ) (c : ℕ) :
    ∑ j ∈ Finset.range (c + 1),
      intQBinom q (c : ℤ) (j : ℤ) * (-1 : ℚ) ^ j * q ^ (j.choose 2) * x ^ (c - j) * y ^ j =
    ∏ j ∈ Finset.range c, (x - q ^ j * y) := by
  simp_rw [intQBinom_natCast hq]; exact sum_qBinom_neg_one_pow_mul q x y c

/-- Counterexample showing that at $c = 0$, the Cauchy $q$-binomial sum equals $1$ (the empty
product) rather than $0$. -/
theorem counterexample_lem_bin_3 :
    (∑ j ∈ Finset.range (0 + 1),
      intQBinom 2 (0 : ℤ) (j : ℤ) * (-1 : ℚ) ^ j * (2 : ℚ) ^ (j.choose 2) *
        (1 : ℚ) ^ (0 - j) * (1 : ℚ) ^ j) ≠ 0 := by
  simp

/-! ### 3. $q$-Bernstein Basis Inversion Formula (`sec:zetaR`) -/

private lemma qBinom_rat_triple_prod {q : ℚ} (hq : 1 < q) {a b k t : ℕ} (hkt : k ≤ t)
    (htm : t ≤ b - a) (hab : a ≤ b) :
    qBinom q (a + k) a * qBinom q b (a + k) * qBinom q (b - a - k) (t - k) =
      qBinom q b a * qBinom q (b - a) t * qBinom q t (t - k) := by
  have h1 := qBinom_rat_mul_qBinom hq (Nat.le_add_right a k) (by omega : a + k ≤ b)
  rw [Nat.add_sub_cancel_left] at h1
  have h2 := qBinom_rat_mul_qBinom hq hkt htm
  have hsym1 := qBinom_symm q (by omega : t - k ≤ b - a - k)
  rw [show b - a - k - (t - k) = b - a - t by omega] at hsym1
  have hsym2 := qBinom_symm q hkt
  calc qBinom q (a + k) a * qBinom q b (a + k) * qBinom q (b - a - k) (t - k)
      = (qBinom q b (a + k) * qBinom q (a + k) a) * qBinom q (b - a - k) (t - k) := by ring
    _ = qBinom q b a * (qBinom q (b - a) k * qBinom q (b - a - k) (b - a - t)) := by
        rw [h1, hsym1, mul_assoc]
    _ = qBinom q b a * (qBinom q (b - a) t * qBinom q t k) := by rw [hsym1, ← h2]
    _ = qBinom q b a * qBinom q (b - a) t * qBinom q t (t - k) := by rw [← hsym2, mul_assoc]

/-- Bivariate $q$-Bernstein basis inversion formula: for $q > 1$, $a \le b$, and any commutative
$\mathbb{Q}$-algebra $R$,
$X^{b - a} Y^a = \binom{b}{a}_q^{-1} \sum_{c = a}^b \binom{c}{a}_q \mathcal{B}_{b, c}(X, Y; q)$. -/
theorem pow_mul_pow_eq_sum_qBernsteinEval {R : Type*} [CommRing R] [Algebra ℚ R] {q : ℚ}
    (hq : 1 < q) {a b : ℕ} (hab : a ≤ b) (X_val Y_val : R) :
    X_val ^ (b - a) * Y_val ^ a =
      (qBinom q b a)⁻¹ •
        ∑ c ∈ Finset.Icc a b,
          (qBinom q c a) • qBernsteinEval (algebraMap ℚ R q) b c X_val Y_val := by
  let qR : R := algebraMap ℚ R q
  let m : ℕ := b - a
  suffices hsum : (∑ c ∈ Finset.Icc a b, (qBinom q c a) • qBernsteinEval qR b c X_val Y_val) =
      (qBinom q b a) • (X_val ^ m * Y_val ^ a) by
    change X_val ^ m * Y_val ^ a = (qBinom q b a)⁻¹ • _
    rw [hsum, smul_smul, inv_mul_cancel₀ (qBinom_rat_ne_zero hq hab), one_smul]
  have hshift_Icc :
      (∑ c ∈ Finset.Icc a b, (qBinom q c a) • qBernsteinEval qR b c X_val Y_val) =
        ∑ k ∈ Finset.range (m + 1),
          (qBinom q (a + k) a) • qBernsteinEval qR b (a + k) X_val Y_val := by
    refine Finset.sum_bij (fun c _ ↦ c - a) ?_ ?_ ?_ ?_
    · intro c hc; rw [Finset.mem_Icc] at hc; exact Finset.mem_range.mpr (by omega)
    · intro c₁ hc₁ c₂ hc₂ heq; rw [Finset.mem_Icc] at hc₁ hc₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro c hc; rw [Finset.mem_Icc] at hc; rw [Nat.add_sub_of_le hc.1]
  rw [hshift_Icc]
  let term : ℕ → ℕ → R := fun k t ↦
    algebraMap ℚ R (qBinom q (a + k) a * qBinom q b (a + k) * qBinom q (m - k) (t - k)) *
      (-1 : R) ^ (t - k) * qR ^ ((t - k).choose 2) * X_val ^ (m - t) * Y_val ^ (a + t)
  have hexpand : ∀ k ∈ Finset.range (m + 1),
      (qBinom q (a + k) a) • qBernsteinEval qR b (a + k) X_val Y_val =
        ∑ t ∈ Finset.Icc k m, term k t := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [Algebra.smul_def, qBernsteinEval_def, show b - (a + k) = m - k by omega,
      ← sum_qBinom_neg_one_pow_mul qR X_val Y_val (m - k), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ k + s) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_range] at hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro s₁ _ s₂ _ heq; omega
    · intro t ht; rw [Finset.mem_Icc] at ht
      exact ⟨t - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro s hs; rw [Finset.mem_range] at hs
      dsimp only [term]
      rw [Nat.add_sub_cancel_left, show m - (k + s) = m - k - s by omega,
        show a + (k + s) = a + k + s by omega, pow_add Y_val]
      simp only [map_mul, RingHom.map_qBinom, qR]; ring
  rw [Finset.sum_congr rfl hexpand]
  have hswap : (∑ k ∈ Finset.range (m + 1), ∑ t ∈ Finset.Icc k m, term k t) =
      ∑ t ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (t + 1), term k t := by
    rw [← Finset.sum_sigma (s := Finset.range (m + 1)) (t := fun k ↦ Finset.Icc k m)
        (f := fun p ↦ term p.1 p.2),
      ← Finset.sum_sigma (s := Finset.range (m + 1)) (t := fun t ↦ Finset.range (t + 1))
        (f := fun p ↦ term p.2 p.1)]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨k, t⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
    · rintro ⟨k₁, t₁⟩ _ ⟨k₂, t₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢; exact ⟨heq.2, heq.1⟩
    · rintro ⟨t, k⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      exact ⟨⟨k, t⟩, by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega, rfl⟩
  rw [hswap, Finset.sum_eq_single 0]
  · simp [term, Algebra.smul_def, qBinom_self, mul_assoc]
  · intro t ht ht0; rw [Finset.mem_range] at ht
    have hinner : (∑ k ∈ Finset.range (t + 1), term k t) =
        algebraMap ℚ R (qBinom q b a * qBinom q m t) *
          (∑ k ∈ Finset.range (t + 1),
            (-1 : R) ^ (t - k) * qR ^ ((t - k).choose 2) * qBinom qR t (t - k)) *
          (X_val ^ (m - t) * Y_val ^ (a + t)) := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk; dsimp only [term]
      rw [qBinom_rat_triple_prod hq (by omega) (by omega) hab, map_mul, RingHom.map_qBinom]; ring
    have hrefl := Finset.sum_range_reflect
      (fun s ↦ (-1 : R) ^ s * qR ^ (s.choose 2) * qBinom qR t s) (t + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hinner, hrefl, sum_neg_one_pow_mul_pow_choose_two_mul_qBinom]; simp [ht0]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0

/-! ### 4. $Q$-Difference Annihilation and Universal TBMD Zeta Identities (`not:binombeta`) -/

/-- Order-$(j + 1)$ $Q$-difference annihilation of integer $q$-binomials along steps of size $m$
($q > 1$, $m > 0$, $j \in \mathbb{N}$, $u_0, a \in \mathbb{Z}$, $Q = q^m$):
$\sum_{s=0}^{j+1} \binom{j+1}{s}_Q (-1)^s Q^{\binom{s}{2}} \binom{u_0 + m(a - s)}{j}_q = 0$. -/
theorem sum_qBinom_pow_intQBinom_step_eq_zero {q : ℚ} (hq : 1 < q) {m : ℕ} (hm : 0 < m)
    (j : ℕ) (u₀ a : ℤ) :
    ∑ s ∈ Finset.range (j + 2),
      (qBinom (q ^ m) (j + 1) s : ℚ) * (-1 : ℚ) ^ s * (q ^ m) ^ (s.choose 2) *
        intQBinom q (u₀ + (m : ℤ) * (a - (s : ℤ))) (j : ℤ) = 0 := by
  let Q : ℚ := q ^ m
  have hq0 : q ≠ 0 := by linarith
  have hQ0 : Q ≠ 0 := by linarith [one_lt_pow₀ hq hm.ne']
  have hdeg : (qBinomPoly q j).natDegree < j + 1 := Nat.lt_succ_of_le (natDegree_qBinomPoly_le q j)
  have hterm : ∀ s ∈ Finset.range (j + 2),
      (qBinom Q (j + 1) s : ℚ) * (-1 : ℚ) ^ s * Q ^ (s.choose 2) *
          intQBinom q (u₀ + (m : ℤ) * (a - (s : ℤ))) (j : ℤ) =
        ∑ r ∈ Finset.range (j + 1),
          (qBinomPoly q j).coeff r * (q ^ u₀) ^ r * (Q ^ r) ^ a *
            (qBinom Q (j + 1) s * (-1 : ℚ) ^ s * Q ^ (s.choose 2) *
              (1 : ℚ) ^ (j + 1 - s) * ((Q ^ r)⁻¹) ^ s) := fun s _ ↦ by
    have hpow : q ^ (u₀ + (m : ℤ) * (a - (s : ℤ))) = q ^ u₀ * Q ^ (a - (s : ℤ)) := by
      rw [zpow_add₀ hq0, zpow_mul, zpow_natCast]
    rw [← eval_qBinomPoly hq, hpow, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrpow : (q ^ u₀ * Q ^ (a - (s : ℤ))) ^ r =
        (q ^ u₀) ^ r * (Q ^ r) ^ a * ((Q ^ r)⁻¹) ^ s := by
      rw [mul_pow, ← zpow_natCast (Q ^ (a - (s : ℤ))) r, ← zpow_mul,
        show (a - (s : ℤ)) * (r : ℤ) = (r : ℤ) * a + (r : ℤ) * (-(s : ℤ)) by ring,
        zpow_add₀ hQ0, zpow_mul, zpow_mul, zpow_natCast Q r, zpow_neg, zpow_natCast (Q ^ r) s,
        inv_pow, mul_assoc]
    rw [hrpow, one_pow]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  rw [← Finset.mul_sum, sum_qBinom_neg_one_pow_mul Q 1 (Q ^ r)⁻¹ (j + 1),
    Finset.prod_eq_zero (Finset.mem_range.mpr hr) (by simp [mul_inv_cancel₀ (pow_ne_zero r hQ0)]),
    mul_zero]

/-- Strict positivity of the constant term $b_{\rho, 0}^{(\mathrm{R}, s)}$ for $q > 1$ and
positive Ravagnani step size. -/
theorem tbmdNormMoment_zero_pos {q : ℚ} (hq : 1 < q) {r : ℕ} {dims : Fin r → ℕ}
    (hm : 0 < ravagnaniStep dims) (ρ s : ℕ) :
    0 < tbmdNormMoment q dims ρ s 0 := by
  rw [tbmdNormMoment_of_nonneg q dims ρ s le_rfl]
  let m : ℤ := (ravagnaniStep dims : ℤ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm
  have hdiv : m * Int.ediv ((ρ : ℤ) - (s : ℤ)) m + ((ρ : ℤ) - (s : ℤ)) % m =
      (ρ : ℤ) - (s : ℤ) := Int.mul_ediv_add_emod ((ρ : ℤ) - (s : ℤ)) m
  have hmod_nn : 0 ≤ ((ρ : ℤ) - (s : ℤ)) % m := Int.emod_nonneg _ hm_pos.ne'
  let u : ℤ := (ρ : ℤ) + m * (0 - Int.ediv ((ρ : ℤ) - (s : ℤ)) m)
  change 0 < intQBinom q u (s : ℤ)
  have hu_ge : (s : ℤ) ≤ u := by dsimp only [u]; linarith
  obtain ⟨uNat, huNat⟩ := Int.eq_ofNat_of_zero_le (le_trans (Nat.cast_nonneg s) hu_ge)
  rw [huNat] at hu_ge ⊢
  rw [intQBinom_natCast hq]
  exact qBinom_rat_pos hq (Nat.cast_le.mp hu_ge)

/-- Vanishing of universal TBMD zeta-polynomial coefficients at negative indices. -/
@[simp]
theorem tbmdZetaCoeff_of_neg (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) {a : ℤ} (ha : a < 0) :
    tbmdZetaCoeff q dims ρ s a = 0 := by
  rw [tbmdZetaCoeff_def]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [tbmdNormMoment_of_neg _ _ _ _ (by omega : a - (p : ℤ) < 0), mul_zero]

/-- Zeroth universal TBMD zeta-polynomial coefficient equals $b_{\rho, 0}^{(\mathrm{R}, s)}$. -/
@[simp]
theorem tbmdZetaCoeff_zero_eq (q : ℚ) {r : ℕ} (dims : Fin r → ℕ) (ρ s : ℕ) :
    tbmdZetaCoeff q dims ρ s 0 = tbmdNormMoment q dims ρ s 0 := by
  rw [tbmdZetaCoeff_def, Finset.sum_eq_single 0]
  · simp
  · intro p _ hp0
    rw [tbmdNormMoment_of_neg _ _ _ _ (by omega : (0 : ℤ) - (p : ℤ) < 0), mul_zero]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos (s + 1))) h0

/-- Vanishing of universal TBMD zeta-polynomial coefficients above degree $s + 1$. -/
theorem tbmdZetaCoeff_eq_zero_of_gt {q : ℚ} (hq : 1 < q) {r : ℕ} {dims : Fin r → ℕ}
    (hm : 0 < ravagnaniStep dims) (ρ s : ℕ) {a : ℤ} (ha : (s : ℤ) + 1 < a) :
    tbmdZetaCoeff q dims ρ s a = 0 := by
  rw [tbmdZetaCoeff_def]
  let m := ravagnaniStep dims
  let u₀ : ℤ := (ρ : ℤ) - (m : ℤ) * Int.ediv ((ρ : ℤ) - (s : ℤ)) (m : ℤ)
  have hcongr : ∀ p ∈ Finset.range (s + 2),
      (qBinom (q ^ m) (s + 1) p : ℚ) * (-1 : ℚ) ^ p * (q ^ m) ^ (p.choose 2) *
          tbmdNormMoment q dims ρ s (a - (p : ℤ)) =
        (qBinom (q ^ m) (s + 1) p : ℚ) * (-1 : ℚ) ^ p * (q ^ m) ^ (p.choose 2) *
          intQBinom q (u₀ + (m : ℤ) * (a - (p : ℤ))) (s : ℤ) := fun p hp ↦ by
    rw [Finset.mem_range] at hp
    rw [tbmdNormMoment_of_nonneg q dims ρ s (by omega : 0 ≤ a - (p : ℤ))]
    congr 2; dsimp only [u₀, m]; ring
  rw [Finset.sum_congr rfl hcongr]
  exact sum_qBinom_pow_intQBinom_step_eq_zero hq hm s u₀ a

private lemma coeff_sum_C_mul_X_pow_step {N m : ℕ} (hm : 0 < m) (f : ℕ → ℚ) (k : ℕ) :
    (∑ i ∈ Finset.range N, Polynomial.C (f i) * Polynomial.X ^ (m * i)).coeff k =
      if m ∣ k then (if k / m < N then f (k / m) else 0) else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hmk : m ∣ k
  · rcases hmk with ⟨d, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right m d) h, Nat.mul_div_cancel_left d hm]
    by_cases hd : d < N
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h, Finset.sum_eq_single d]
      · simp
      · intro i _ hid
        have hne : m * d ≠ m * i := fun heq ↦ hid (Nat.eq_of_mul_eq_mul_left hm heq).symm
        simp [hne]
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hd) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd, Finset.sum_eq_zero]
      intro i hi; rw [Finset.mem_range] at hi
      have hne : m * d ≠ m * i := fun heq ↦ by have := Nat.eq_of_mul_eq_mul_left hm heq; omega
      simp [hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmk]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ m * i := fun heq ↦ hmk ⟨i, heq⟩
    simp [hne]

/-- Rational generating-function identity for the universal $s$-TBMD Ravagnani zeta series:
$Z_\rho^{(\mathrm{R}, s)}(T) \prod_{p=0}^s (1 - (q^m)^p T^m) = P_\rho^{(\mathrm{R}, s)}(T^m)$. -/
theorem tbmdZeta_mul_prod_eq {q : ℚ} (hq : 1 < q) {r : ℕ} {dims : Fin r → ℕ}
    (hm : 0 < ravagnaniStep dims) (ρ s : ℕ) :
    tbmdZeta q dims ρ s *
        ∏ p ∈ Finset.range (s + 1),
          (1 - PowerSeries.C ((q ^ ravagnaniStep dims) ^ p) * PowerSeries.X ^ ravagnaniStep dims) =
      ((tbmdZetaPoly q dims ρ s).comp (Polynomial.X ^ ravagnaniStep dims) : PowerSeries ℚ) := by
  let m := ravagnaniStep dims
  let Q : ℚ := q ^ m
  have hm0 : m ≠ 0 := hm.ne'
  have hprod_eq :
      (∏ p ∈ Finset.range (s + 1), (1 - PowerSeries.C (Q ^ p) * PowerSeries.X ^ m)) =
        ∑ p ∈ Finset.range (s + 2),
          PowerSeries.C (qBinom Q (s + 1) p * (-1 : ℚ) ^ p * Q ^ (p.choose 2)) *
            PowerSeries.X ^ (m * p) := by
    rw [show (∏ p ∈ Finset.range (s + 1), (1 - PowerSeries.C (Q ^ p) * PowerSeries.X ^ m)) =
        ∏ p ∈ Finset.range (s + 1), (1 - (PowerSeries.C Q) ^ p * PowerSeries.X ^ m) from
      Finset.prod_congr rfl fun _ _ ↦ by rw [map_pow],
      ← sum_qBinom_neg_one_pow_mul (PowerSeries.C Q) 1 (PowerSeries.X ^ m) (s + 1)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, RingHom.map_qBinom, one_pow, mul_one, ← pow_mul]
  have hcomp_poly : (tbmdZetaPoly q dims ρ s).comp (Polynomial.X ^ m) =
      ∑ a ∈ Finset.range (s + 2),
        Polynomial.C (tbmdZetaCoeff q dims ρ s (a : ℤ)) * Polynomial.X ^ (m * a) := by
    rw [tbmdZetaPoly_def, Polynomial.sum_comp]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, ← pow_mul]
  change tbmdZeta q dims ρ s *
      (∏ p ∈ Finset.range (s + 1), (1 - PowerSeries.C (Q ^ p) * PowerSeries.X ^ m)) =
    ((tbmdZetaPoly q dims ρ s).comp (Polynomial.X ^ m) : PowerSeries ℚ)
  rw [hprod_eq, Finset.mul_sum, hcomp_poly]
  ext k
  rw [map_sum, Polynomial.coeff_coe, coeff_sum_C_mul_X_pow_step hm]
  have hterm_coeff : ∀ p ∈ Finset.range (s + 2),
      PowerSeries.coeff k (tbmdZeta q dims ρ s *
          (PowerSeries.C (qBinom Q (s + 1) p * (-1 : ℚ) ^ p * Q ^ (p.choose 2)) *
            PowerSeries.X ^ (m * p))) =
        (qBinom Q (s + 1) p * (-1 : ℚ) ^ p * Q ^ (p.choose 2)) *
          if m * p ≤ k then PowerSeries.coeff (k - m * p) (tbmdZeta q dims ρ s) else 0 :=
    fun p _ ↦ by
      rw [show tbmdZeta q dims ρ s *
            (PowerSeries.C (qBinom Q (s + 1) p * (-1 : ℚ) ^ p * Q ^ (p.choose 2)) *
              PowerSeries.X ^ (m * p)) =
          PowerSeries.C (qBinom Q (s + 1) p * (-1 : ℚ) ^ p * Q ^ (p.choose 2)) *
            (PowerSeries.X ^ (m * p) * tbmdZeta q dims ρ s) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [Finset.sum_congr rfl hterm_coeff]
  by_cases hmk : m ∣ k
  · rcases hmk with ⟨d, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right m d) h, Nat.mul_div_cancel_left d hm]
    have hsum_coeff :
        (∑ p ∈ Finset.range (s + 2),
          (qBinom Q (s + 1) p * (-1 : ℚ) ^ p * Q ^ (p.choose 2)) *
            if m * p ≤ m * d then PowerSeries.coeff (m * d - m * p) (tbmdZeta q dims ρ s) else 0) =
        tbmdZetaCoeff q dims ρ s (d : ℤ) := by
      rw [tbmdZetaCoeff_def]; refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
      rcases le_or_gt p d with hpd | hdp
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.mul_le_mul_left m hpd) h,
          (Nat.mul_sub_left_distrib m d p).symm, coeff_tbmdZeta]
        change (if m = 0 then _ else if m ∣ m * (d - p) then
          tbmdNormMoment q dims ρ s ((m * (d - p) / m : ℕ) : ℤ) else 0) = _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0,
          ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right m (d - p)) h,
          Nat.mul_div_cancel_left (d - p) hm, Int.ofNat_sub hpd]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Nat.mul_lt_mul_of_pos_left hdp hm)),
          tbmdNormMoment_of_neg _ _ _ _ (by omega : (d : ℤ) - (p : ℤ) < 0)]
    rw [hsum_coeff]
    split_ifs with hds
    · rfl
    · exact tbmdZetaCoeff_eq_zero_of_gt hq hm ρ s (by omega : (s : ℤ) + 1 < (d : ℤ))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmk]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    split_ifs with hle
    · rw [coeff_tbmdZeta]
      have hnotdvd : ¬m ∣ k - m * p := fun hdvd ↦ hmk <| by
        have hadd := dvd_add hdvd (dvd_mul_right m p); rwa [Nat.sub_add_cancel hle] at hadd
      change _ * (if m = 0 then _ else if m ∣ k - m * p then _ else 0) = 0
      simp [hm0, hnotdvd]
    · simp

/-- Counterexample showing that omitting the $a - p < 0$ truncation in
$p_{\rho, a}^{(\mathrm{R}, s)}$ forces the constant term to vanish, whereas `tbmdZetaCoeff` at
$q = 2, \mathrm{dims} = (2, 3), \rho = 1, s = 1, a = 0$ equals $1$. -/
theorem counterexample_tbmdZetaCoeff_unguarded :
    (∑ p ∈ Finset.range 3,
        (qBinom (2 ^ 3 : ℚ) 2 p : ℚ) * (-1 : ℚ) ^ p * (2 ^ 3 : ℚ) ^ (p.choose 2) *
          intQBinom 2 (1 + 3 * (0 - (p : ℤ) - Int.ediv (1 - 1) 3)) 1) = 0 ∧
      tbmdZetaCoeff 2 ![2, 3] 1 1 0 = 1 := by
  refine ⟨?_, ?_⟩
  · convert sum_qBinom_pow_intQBinom_step_eq_zero (q := 2) (by norm_num) (m := 3) (by decide)
      1 1 0 using 2 with p
    have hz : Int.ediv (1 - 1) 3 = 0 := by decide
    rw [hz, sub_zero]; rfl
  · rw [tbmdZetaCoeff_zero_eq, tbmdNormMoment_def, ravagnaniStep_def, totalDim_def, firstDim_def]
    norm_num [Fin.prod_univ_two, intQBinom_def]

/-! ### 5. Homogeneous Ordinary Bell Power-Series Inversion (`sec:zetaR`) -/

/-- Boundary vanishing $\mathcal{P}_{a, 0}(x) = 0$ for $a > 0$. -/
@[simp]
theorem homogPartialBell_zero_left {R : Type*} [CommSemiring R] {a : ℕ} (ha : 0 < a)
    (x : ℕ → R) : homogPartialBell a 0 x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp [homogPartialBell_def]

/-- Boundary vanishing $\mathcal{P}_{0, b}(x) = 0$ for $b > 0$. -/
@[simp]
theorem homogPartialBell_zero_right {R : Type*} [CommSemiring R] {b : ℕ} (hb : 0 < b)
    (x : ℕ → R) : homogPartialBell 0 b x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  simp [homogPartialBell_def]

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (f : R) (N : ℕ) :
    (1 - f) * (∑ b ∈ Finset.range (N + 1), f ^ b) = 1 - f ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel

/-- Formal power-series multiplicative inverse in terms of homogeneous ordinary Bell polynomials:
for $c : \mathbb{N} \to \mathbb{Q}$ with $c_0 \ne 0$,
$(1 - \sum_{a \ge 1} \frac{c_a}{c_0} T^a)(1 + \sum_{a \ge 1} c_0^{-a} \mathcal{P}_a(c) T^a) = 1$. -/
theorem mul_homogBell_powerSeries_eq_one {c : ℕ → ℚ} (hc0 : c 0 ≠ 0) :
    (1 - PowerSeries.mk (fun a ↦ if a = 0 then 0 else c a / c 0)) *
        PowerSeries.mk (fun a ↦ if a = 0 then 1 else (1 / c 0) ^ a * homogBell a c) = 1 := by
  let f : PowerSeries ℚ := PowerSeries.mk fun a ↦ if a = 0 then 0 else c a / c 0
  let R : PowerSeries ℚ :=
    PowerSeries.mk fun a ↦ if a = 0 then 1 else (1 / c 0) ^ a * homogBell a c
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hR_coeff : ∀ k : ℕ,
      PowerSeries.coeff k R = ∑ b ∈ Finset.range (k + 1), PowerSeries.coeff k (f ^ b) := fun k ↦ by
    have hR_val : PowerSeries.coeff k R = (1 / c 0) ^ k * homogBell k c := by
      rcases eq_or_ne k 0 with rfl | hk0 <;> simp [R, *]
    rw [hR_val, homogBell_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb_le : b ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [homogPartialBell_def, PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0]
    have hpow_split : (1 / c 0) ^ k * c 0 ^ (k - b) = (1 / c 0) ^ b := by
      nth_rw 1 [(Nat.sub_add_cancel hb_le).symm]
      rw [pow_add, mul_right_comm, ← mul_pow, one_div_mul_cancel hc0, one_pow, one_mul]
    have hcongr : ordBellPoly k b (fun m ↦ PowerSeries.coeff m f) =
        ordBellPoly k b (fun m ↦ (1 / c 0) * c m) :=
      ordBellPoly_congr fun m hm1 _ ↦ by simp [f, show m ≠ 0 by omega, div_eq_inv_mul]
    rw [hcongr, ordBellPoly_smul, ← mul_assoc, hpow_split]
  change (1 - f) * R = 1
  ext n
  let Pn : PowerSeries ℚ := ∑ b ∈ Finset.range (n + 1), f ^ b
  have hRP : ∀ k ≤ n, PowerSeries.coeff k R = PowerSeries.coeff k Pn := fun k hkn ↦ by
    rw [hR_coeff k, map_sum]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun b _ hbnot ↦ ?_
    rw [Finset.mem_range] at hbnot
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0, ordBellPoly_eq_zero_of_lt (by omega)]
  have hmul_congr : PowerSeries.coeff n ((1 - f) * R) = PowerSeries.coeff n ((1 - f) * Pn) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun uv huv ↦ by
      rw [hRP uv.2 (by have := Finset.mem_antidiagonal.mp huv; omega)]
  rw [hmul_congr, one_sub_mul_geom_sum f n, map_sub,
    PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0,
    ordBellPoly_eq_zero_of_lt (Nat.lt_succ_self n), sub_zero]

/-- Explicit formal power-series division via homogeneous ordinary Bell polynomials: for
$A, B \in \mathbb{Q}\llbracket T \rrbracket$ with $B(0) \ne 0$, the series with $a$-th coefficient
$\sum_{b=0}^a \frac{[T^b] A}{B(0)^{a - b + 1}} \mathcal{P}_{a - b}(B(0), -[T^1]B, -[T^2]B, \ldots)$
is the unique formal power series $S$ satisfying $A = B \cdot S$. -/
theorem powerSeries_eq_mul_homogBell_quotient (A : PowerSeries ℚ) {B : PowerSeries ℚ}
    (hB0 : PowerSeries.constantCoeff B ≠ 0) :
    let β : ℕ → ℚ := fun a ↦
      ∑ b ∈ Finset.range (a + 1),
        PowerSeries.coeff b A / (PowerSeries.constantCoeff B) ^ (a - b + 1) *
          homogBell (a - b) (fun k ↦
            if k = 0 then PowerSeries.constantCoeff B else -PowerSeries.coeff k B)
    A = B * PowerSeries.mk β ∧ ∀ S : PowerSeries ℚ, A = B * S → S = PowerSeries.mk β := by
  intro β
  let b0 : ℚ := PowerSeries.constantCoeff B
  let c : ℕ → ℚ := fun k ↦ if k = 0 then b0 else -PowerSeries.coeff k B
  let f : PowerSeries ℚ := PowerSeries.mk fun a ↦ if a = 0 then 0 else c a / c 0
  let R : PowerSeries ℚ :=
    PowerSeries.mk fun a ↦ if a = 0 then 1 else (1 / c 0) ^ a * homogBell a c
  have hfR : (1 - f) * R = 1 := mul_homogBell_powerSeries_eq_one hB0
  have hB_eq : B = PowerSeries.C b0 * (1 - f) := by
    ext k; rw [PowerSeries.coeff_C_mul, map_sub]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [f, b0]
    · simp only [f, c, hk0, ↓reduceIte, PowerSeries.coeff_one, PowerSeries.coeff_mk, zero_sub]
      change PowerSeries.coeff k B = b0 * -(-PowerSeries.coeff k B / b0)
      rw [mul_neg, mul_div_cancel₀ _ hB0, neg_neg]
  let Binv : PowerSeries ℚ := PowerSeries.C (1 / b0) * R
  have hBBinv : B * Binv = 1 := calc
    B * Binv = (PowerSeries.C b0 * PowerSeries.C (1 / b0)) * ((1 - f) * R) := by rw [hB_eq]; ring
    _ = 1 := by rw [hfR, mul_one, ← map_mul, mul_one_div_cancel hB0, map_one]
  have hβ_eq : PowerSeries.mk β = A * Binv := by
    ext a
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [PowerSeries.coeff_C_mul]
    have hR_val : PowerSeries.coeff (a - b) R = (1 / b0) ^ (a - b) * homogBell (a - b) c := by
      rcases eq_or_ne (a - b) 0 with hz | hnz <;> simp [R, c, *]
    rw [hR_val]
    have hpow : (1 / b0) * (1 / b0) ^ (a - b) = 1 / b0 ^ (a - b + 1) := by
      rw [← pow_succ', one_div_pow]
    calc PowerSeries.coeff b A / b0 ^ (a - b + 1) * homogBell (a - b) c
        = PowerSeries.coeff b A * ((1 / b0 ^ (a - b + 1)) * homogBell (a - b) c) := by
          rw [div_eq_mul_one_div]; ring
      _ = PowerSeries.coeff b A * (1 / b0 * ((1 / b0) ^ (a - b) * homogBell (a - b) c)) := by
          rw [← hpow, mul_assoc]
  refine ⟨?_, fun S hS ↦ ?_⟩
  · calc A = (B * Binv) * A := by rw [hBBinv, one_mul]
      _ = B * (A * Binv) := by ring
      _ = B * PowerSeries.mk β := by rw [← hβ_eq]
  · calc S = (Binv * B) * S := by rw [mul_comm Binv B, hBBinv, one_mul]
      _ = Binv * (B * S) := mul_assoc _ _ _
      _ = A * Binv := by rw [← hS, mul_comm]
      _ = PowerSeries.mk β := hβ_eq.symm

/-- Counterexample showing that starting the series $Q(T) = 1 - \sum_{a \ge 0} (c_a / c_0) T^a$
at $a = 0$ yields zero constant coefficient, so $Q(T)$ has no multiplicative inverse in
$\mathbb{Q}\llbracket T \rrbracket$. -/
theorem counterexample_bell_inv_zero_const {c : ℕ → ℚ} (hc0 : c 0 ≠ 0) :
    PowerSeries.constantCoeff ((1 : PowerSeries ℚ) - PowerSeries.mk (fun a ↦ c a / c 0)) = 0 ∧
      ¬IsUnit ((1 : PowerSeries ℚ) - PowerSeries.mk (fun a ↦ c a / c 0)) := by
  have hconst :
      PowerSeries.constantCoeff ((1 : PowerSeries ℚ) - PowerSeries.mk (fun a ↦ c a / c 0)) = 0 := by
    simp [div_self hc0]
  refine ⟨hconst, fun hu ↦ ?_⟩
  have hunit := hu.map (PowerSeries.constantCoeff (R := ℚ))
  rw [hconst] at hunit
  exact not_isUnit_zero hunit

/-- Counterexample showing that the literal formula in `L1252` (writing $a!$ instead of $b!$ in
the numerator and exponent $a - b + 1$ on $x_{a - b + 1}$ instead of $c_{a - b + 1}$) differs
from the ordinary homogeneous partial Bell polynomial: at $(a, b) = (3, 2)$ on constant $1$
(unique composition $c_1 = c_2 = 1$), `homogPartialBell 3 2 1 = 2`, whereas $3! / (1! 1!) = 6$;
at $(a, b) = (2, 2)$ on constant $2$ (unique composition $c_1 = 2$), `homogPartialBell 2 2 2 = 4`,
whereas $(2! / 2!) \cdot 2^{2 - 2 + 1} = 2$. -/
theorem counterexample_partial_bell_formula :
    homogPartialBell 3 2 (fun _ ↦ (1 : ℚ)) = 2 ∧
      (Nat.factorial 3 : ℚ) / ((Nat.factorial 1 : ℚ) * (Nat.factorial 1 : ℚ)) = 6 ∧
      (2 : ℚ) ≠ 6 ∧
      homogPartialBell 2 2 (fun _ ↦ (2 : ℚ)) = 4 ∧
      (Nat.factorial 2 : ℚ) / (Nat.factorial 2 : ℚ) * (2 : ℚ) ^ (2 - 2 + 1) = 2 ∧
      (4 : ℚ) ≠ 2 := by
  simp only [homogPartialBell_def, ordBellPoly_three_two, ordBellPoly_two_two]
  norm_num [Nat.factorial]

end Papers.arxiv_2212_06249
