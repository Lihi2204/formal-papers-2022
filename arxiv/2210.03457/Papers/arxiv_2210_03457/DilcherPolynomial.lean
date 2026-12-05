module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Agarwal, Subhash Chand Bhoria,
   Pramod Eyyunni, Bibekananda Maji, "Bressoud-Subbarao type weighted partition identities for a
   generalized divisor function", arXiv:2210.03457, https://arxiv.org/abs/2210.03457. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2210_03457.CompleteBell
public import Papers.arxiv_2210_03457.UchimuraBell

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Papers.arxiv_2210_03457.DilcherBinomial

/-!
# Dilcher's Rational Polynomial Identity for Divisor Generating Series

This module formalizes under standard Lean axioms Dilcher's rational multivariate polynomial
identity expressing $\sum_{n=1}^\infty (-1)^{n-1} q^{\binom{n+1}{2}} / ((1 - q^n)^m (q; q)_n)$ as
a polynomial with rational coefficients in the classical divisor generating series
$K_1(q), \dots, K_m(q)$ from Section 1 of Agarwal, Bhoria, Eyyunni, and Maji (`arXiv:2210.03457v1`),
together with non-degenerate counterexample witnesses for two Section 1 typographical discrepancies:

- **Rising-factorial binomial polynomial**:
  Defines `risingBinomPoly m` as $\frac{1}{m!} \prod_{i=0}^{m-1} (X + i) \in \mathbb{Q}[X]$, proves
  vanishing of its constant term for $m \ge 1$, evaluates it at $N + 1$ to $\binom{N + m}{m}$, and
  expands $\binom{N + m}{m}$ in positive powers $(N + 1)^{j + 1}$ for $0 \le j < m$.
- **Dilcher's rational multivariate polynomial**:
  Defines `dilcherPoly m` in $\mathbb{Q}[X_0, \dots, X_{m-1}]$ as the linear combination of renamed
  complete exponential Bell polynomials $Y_{j+1}(X_0, \dots, X_j)$ weighted by the positive-degree
  coefficients of `risingBinomPoly m`, and evaluates $N_0, N_1, N_2$ explicitly.
- **Dilcher's $q$-series polynomial identity**:
  Establishes absolute convergence for $\lVert q \rVert < 1$, reduces the $(1 - q^n)^{-m}$ series
  to $\sum_{n=0}^\infty \binom{n + m}{m} q^{n + 1} (q^{n + 2}; q)_\infty$ via binomial partial
  fractions, `dilcher_binomial_qseries`, and Vandermonde's identity, deduces both the explicit
  evaluation at `dilcherPoly m` and the existential polynomial statement for $m \ge 1$ and
  $\lVert q \rVert < 1$, and provides a concrete nonvanishing witness at $(m, q) = (2, 1 / 2)$.
- **Non-degenerate Section 1 errata witnesses**:
  Records a $q = 1 / 2$ witness for the $n!$ numerator typo in $Y_m$ and a $4$-partition $n = 6$
  counterexample to the stray $c^{s(\pi)}$ factor in the displayed $C_m(n)$ formula.

## Main declarations

- `Papers.arxiv_2210_03457.risingBinomPoly`,
  `Papers.arxiv_2210_03457.risingBinomPoly_def`,
  `Papers.arxiv_2210_03457.risingBinomPoly_zero`,
  `Papers.arxiv_2210_03457.risingBinomPoly_one`,
  `Papers.arxiv_2210_03457.risingBinomPoly_two`,
  `Papers.arxiv_2210_03457.coeff_risingBinomPoly_zero`,
  `Papers.arxiv_2210_03457.eval_natCast_risingBinomPoly`,
  `Papers.arxiv_2210_03457.choose_add_eq_sum_coeff_risingBinomPoly`
- `Papers.arxiv_2210_03457.dilcherPoly`, `Papers.arxiv_2210_03457.dilcherPoly_def`,
  `Papers.arxiv_2210_03457.dilcherPoly_zero`, `Papers.arxiv_2210_03457.dilcherPoly_one`,
  `Papers.arxiv_2210_03457.dilcherPoly_two`
- `Papers.arxiv_2210_03457.summable_dilcher_qseries`,
  `Papers.arxiv_2210_03457.tsum_dilcher_eq_rising_uchimura`,
  `Papers.arxiv_2210_03457.tsum_dilcher_eq_aeval_dilcherPoly`,
  `Papers.arxiv_2210_03457.hasSum_dilcher_eq_aeval_dilcherPoly`,
  `Papers.arxiv_2210_03457.exists_mvPolynomial_dilcher_qseries`,
  `Papers.arxiv_2210_03457.dilcher_poly_two_half_witness`
- `Papers.arxiv_2210_03457.uchimura_bell_numerator_typo_witness`,
  `Papers.arxiv_2210_03457.uchimura_coeff_extra_param_six_counterexample`

## Source correspondence

Source file: `main.tex` (`arXiv:2210.03457v1`):

- : `risingBinomPoly`, `dilcherPoly`, `summable_dilcher_qseries`,
  `tsum_dilcher_eq_rising_uchimura`, `tsum_dilcher_eq_aeval_dilcherPoly`,
  `hasSum_dilcher_eq_aeval_dilcherPoly`, `exists_mvPolynomial_dilcher_qseries`,
  `dilcher_poly_two_half_witness`.
- : `uchimura_bell_numerator_typo_witness`.
-  (partition formula on line 223):
  `uchimura_coeff_extra_param_six_counterexample`.

## Formalization Notes

Statement discrepancies and formalization notes:

- In  (`main.tex:206`), the displayed formula for the Bell polynomial
  $Y_m(u_1, \dots, u_m)$ writes an unbound $n!$ in the numerator where $m!$ is intended; at
  $m = 1, n = 2, q = 1 / 2$ this yields $2 K_1(1 / 2) \ne M_1(1 / 2)$
  (`uchimura_bell_numerator_typo_witness`).
- In the displayed partition formula for the coefficient $C_m(n)$ of $q^n$ in Uchimura's
  parameter-free series $M_m(q)$ (`main.tex:223`), an unbound factor $c^{s(\pi)}$ appears on the
  right-hand side; at $n = 6, m = 1, c = 2$ (where $|\mathcal{D}(6)| = 4$ and $d(6) = 4$), this
  $c$-weighted sum evaluates to $376 \ne 4$ (`uchimura_coeff_extra_param_six_counterexample`).
-/

public section

namespace Papers.arxiv_2210_03457

open Nat.Partition
open scoped Finset Topology

/-! ### Section 1: Rising-Factorial Binomial Polynomial -/

/-- The rising-factorial binomial polynomial
$\frac{1}{m!} \prod_{i=0}^{m-1} (X + i) \in \mathbb{Q}[X]$, whose evaluation at `N + 1` equals
$\binom{N + m}{m}$. -/
noncomputable def risingBinomPoly (m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((m.factorial : ℚ)⁻¹) *
    ∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C (i : ℚ))

/-- Definitional unfolding of `risingBinomPoly`. -/
theorem risingBinomPoly_def (m : ℕ) :
    risingBinomPoly m =
      Polynomial.C ((m.factorial : ℚ)⁻¹) *
        ∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C (i : ℚ)) := by
  rfl

/-- Zeroth rising-factorial binomial polynomial: `risingBinomPoly 0 = 1`. -/
@[simp, grind =]
theorem risingBinomPoly_zero : risingBinomPoly 0 = 1 := by
  simp [risingBinomPoly_def]

/-- First rising-factorial binomial polynomial: `risingBinomPoly 1 = X`. -/
theorem risingBinomPoly_one : risingBinomPoly 1 = Polynomial.X := by
  simp [risingBinomPoly_def]

/-- Second rising-factorial binomial polynomial:
`risingBinomPoly 2 = C (1 / 2) * X ^ 2 + C (1 / 2) * X`. -/
theorem risingBinomPoly_two :
    risingBinomPoly 2 =
      Polynomial.C (1 / 2) * Polynomial.X ^ 2 + Polynomial.C (1 / 2) * Polynomial.X := by
  rw [risingBinomPoly_def, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [Nat.factorial_two, Nat.cast_ofNat, Nat.cast_zero, map_zero, add_zero, Nat.cast_one,
    map_one, one_div]
  ring

/-- For `1 ≤ m`, the constant coefficient of `risingBinomPoly m` vanishes. -/
theorem coeff_risingBinomPoly_zero {m : ℕ} (hm : 1 ≤ m) :
    (risingBinomPoly m).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, risingBinomPoly_def, Polynomial.eval_mul,
    Polynomial.eval_prod]
  have hzero : ∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C (i : ℚ)).eval 0 = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < m)) (by simp)
  rw [hzero, mul_zero]

private lemma prod_natCast_add_eq_factorial_mul_choose (m N : ℕ) :
    (∏ i ∈ Finset.range m, ((N + 1 + i : ℕ) : ℚ)) =
      (m.factorial : ℚ) * ((N + m).choose m : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, show N + 1 + m = N + m + 1 by omega]
    have hch : (N + m + 1) * (N + m).choose m = (N + m + 1).choose (m + 1) * (m + 1) :=
      Nat.add_one_mul_choose_eq (N + m) m
    have hch_q : ((N + m + 1 : ℕ) : ℚ) * ((N + m).choose m : ℚ) =
        ((N + m + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) := by exact_mod_cast hch
    rw [Nat.factorial_succ, Nat.cast_mul, show N + (m + 1) = N + m + 1 by omega]
    calc (m.factorial : ℚ) * ((N + m).choose m : ℚ) * ((N + m + 1 : ℕ) : ℚ)
        = (m.factorial : ℚ) * (((N + m + 1 : ℕ) : ℚ) * ((N + m).choose m : ℚ)) := by ring
      _ = (m.factorial : ℚ) * (((N + m + 1).choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ)) := by
          rw [hch_q]
      _ = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) * ((N + m + 1).choose (m + 1) : ℚ) := by ring

/-- Evaluating `risingBinomPoly m` at `N + 1` yields the binomial coefficient
$\binom{N + m}{m}$. -/
theorem eval_natCast_risingBinomPoly (m N : ℕ) :
    (risingBinomPoly m).eval ((N + 1 : ℕ) : ℚ) = ((N + m).choose m : ℚ) := by
  rw [risingBinomPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hprod : (∏ i ∈ Finset.range m,
      (Polynomial.X + Polynomial.C (i : ℚ)).eval ((N + 1 : ℕ) : ℚ)) =
      ∏ i ∈ Finset.range m, ((N + 1 + i : ℕ) : ℚ) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [Nat.cast_add]
  rw [hprod, prod_natCast_add_eq_factorial_mul_choose]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) _

private lemma degree_prod_X_add_C_le (m : ℕ) :
    (∏ i ∈ Finset.range m, (Polynomial.X + Polynomial.C (i : ℚ))).degree ≤ (m : WithBot ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
    have hdeg : (Polynomial.X + Polynomial.C (m : ℚ)).degree ≤ (1 : WithBot ℕ) :=
      (Polynomial.degree_add_le _ _).trans
        (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by decide)))
    exact (Polynomial.degree_mul_le _ _).trans (add_le_add ih hdeg)

private lemma degree_risingBinomPoly_le (m : ℕ) :
    (risingBinomPoly m).degree ≤ (m : WithBot ℕ) := by
  have hne : ((m.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  rw [risingBinomPoly_def, Polynomial.degree_C_mul hne]
  exact degree_prod_X_add_C_le m

/-- For `1 ≤ m`, the binomial coefficient $\binom{N + m}{m}$ expands in positive powers of `N + 1`
weighted by the positive-degree coefficients of `risingBinomPoly m`:
$$\binom{N + m}{m} = \sum_{j=0}^{m-1} [X^{j+1}](\mathrm{risingBinomPoly}\,m) \cdot (N + 1)^{j+1}.$$
-/
theorem choose_add_eq_sum_coeff_risingBinomPoly {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ((N + m).choose m : ℚ) =
      ∑ j : Fin m, (risingBinomPoly m).coeff (j.val + 1) * ((N + 1 : ℕ) : ℚ) ^ (j.val + 1) := by
  rw [← eval_natCast_risingBinomPoly m N, Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hsub : (risingBinomPoly m).support ⊆ Finset.range (m + 1) := fun k hk ↦ by
    rw [Finset.mem_range]
    by_contra hnot
    have hmk : m < k := by omega
    have hlt : (risingBinomPoly m).degree < (k : WithBot ℕ) :=
      (degree_risingBinomPoly_le m).trans_lt (WithBot.coe_lt_coe.mpr hmk)
    exact Polynomial.mem_support_iff.mp hk (Polynomial.coeff_eq_zero_of_degree_lt hlt)
  rw [Finset.sum_subset hsub (fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, zero_mul]),
    Finset.sum_range_succ', coeff_risingBinomPoly_zero hm, zero_mul, add_zero,
    ← Fin.sum_univ_eq_sum_range
      (fun j ↦ (risingBinomPoly m).coeff (j + 1) * ((N + 1 : ℕ) : ℚ) ^ (j + 1)) m]

/-! ### Section 2: Dilcher's Rational Multivariate Polynomial -/

/-- Dilcher's rational $m$-variable polynomial $N_m(X_0, \dots, X_{m-1}) \in
\mathbb{Q}[X_0, \dots, X_{m-1}]$, defined as the linear combination of complete exponential Bell
polynomials $Y_{j+1}(X_0, \dots, X_j)$ weighted by the positive-degree coefficients of
`risingBinomPoly m`. -/
noncomputable def dilcherPoly (m : ℕ) : MvPolynomial (Fin m) ℚ :=
  ∑ j : Fin m,
    MvPolynomial.C ((risingBinomPoly m).coeff (j.val + 1)) *
      MvPolynomial.rename (Fin.castLE (Nat.succ_le_of_lt j.isLt))
        (completeBellMvPoly (j.val + 1))

/-- Definitional unfolding of `dilcherPoly`. -/
theorem dilcherPoly_def (m : ℕ) :
    dilcherPoly m =
      ∑ j : Fin m,
        MvPolynomial.C ((risingBinomPoly m).coeff (j.val + 1)) *
          MvPolynomial.rename (Fin.castLE (Nat.succ_le_of_lt j.isLt))
            (completeBellMvPoly (j.val + 1)) := by
  rfl

/-- Zeroth Dilcher polynomial: `dilcherPoly 0 = 0`. -/
@[simp, grind =]
theorem dilcherPoly_zero : dilcherPoly 0 = 0 := by
  simp [dilcherPoly_def]

/-- First Dilcher polynomial: $N_1(X_0) = X_0$. -/
theorem dilcherPoly_one : dilcherPoly 1 = MvPolynomial.X 0 := by
  rw [dilcherPoly_def, Fin.sum_univ_one]
  simp [risingBinomPoly_one, completeBellMvPoly_one]

/-- Second Dilcher polynomial:
$N_2(X_0, X_1) = \frac{1}{2} X_0 + \frac{1}{2} (X_1 + X_0^2)$. -/
theorem dilcherPoly_two :
    dilcherPoly 2 =
      MvPolynomial.C (1 / 2) * MvPolynomial.X 0 +
        MvPolynomial.C (1 / 2) * (MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2) := by
  rw [dilcherPoly_def, Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one, zero_add]
  have hc1 : (risingBinomPoly 2).coeff 1 = 1 / 2 := by
    rw [risingBinomPoly_two]; simp
  have hc2 : (risingBinomPoly 2).coeff 2 = 1 / 2 := by
    rw [risingBinomPoly_two]; simp
  rw [hc1, hc2, completeBellMvPoly_one, completeBellMvPoly_two]
  simp only [map_add, map_pow, MvPolynomial.rename_X]
  rfl

/-! ### Section 3: Dilcher's Rational Polynomial $q$-Series Identity -/

section Helpers

private lemma choose_two_succ' (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]

private lemma choose_two_add' (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, choose_two_succ', ih, choose_two_succ', Nat.mul_succ]; omega

private lemma choose_two_shift_eq (n j : ℕ) :
    (n + 2).choose 2 + (n + 1) * j = (n + 1 + (j + 1)).choose 2 - (j + 1).choose 2 := by
  rw [show n + 2 = (n + 1) + 1 by omega, choose_two_succ' (n + 1),
    choose_two_add' (n + 1) (j + 1), Nat.mul_succ]
  omega

private lemma one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    1 - q ^ (n + 1) ≠ 0 := fun h ↦ by
  have hlt : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma inv_one_sub_pow_succ_eq_sum {x : ℂ} (hx : 1 - x ≠ 0) (r : ℕ) :
    (1 : ℂ) / (1 - x) ^ (r + 1) =
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * x ^ j / (1 - x) ^ (j + 1) := by
  have h1 : (1 : ℂ) = ∑ j ∈ Finset.range (r + 1), x ^ j * (1 - x) ^ (r - j) * (r.choose j : ℂ) := by
    have hpow := add_pow x (1 - x) r
    rw [add_sub_cancel, one_pow] at hpow
    exact hpow
  calc (1 : ℂ) / (1 - x) ^ (r + 1)
      = (∑ j ∈ Finset.range (r + 1), x ^ j * (1 - x) ^ (r - j) * (r.choose j : ℂ)) /
          (1 - x) ^ (r + 1) := by conv_lhs => arg 1; rw [h1]
    _ = ∑ j ∈ Finset.range (r + 1),
          (x ^ j * (1 - x) ^ (r - j) * (r.choose j : ℂ)) / (1 - x) ^ (r + 1) := Finset.sum_div _ _ _
    _ = ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * x ^ j / (1 - x) ^ (j + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : (1 - x) ^ (r + 1) = (1 - x) ^ (r - j) * (1 - x) ^ (j + 1) := by
          rw [← pow_add, show r - j + (j + 1) = r + 1 by omega]
        rw [hpow, show x ^ j * (1 - x) ^ (r - j) * (r.choose j : ℂ) =
            (1 - x) ^ (r - j) * ((r.choose j : ℂ) * x ^ j) by ring,
          mul_div_mul_left _ _ (pow_ne_zero _ hx)]

private lemma summable_dilcher_gen (m : ℕ) (e : ℕ → ℕ) (he : ∀ n, n + 1 ≤ e n) {q : ℂ}
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ (e n) / ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1)) := by
  set L : ℂ := TauCeti.qPochhammerInf q q
  have hL : L ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq0 : Filter.Tendsto (fun n : ℕ ↦ q ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat 1)
  have h1q : Filter.Tendsto (fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ m) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub hq0).pow m
  have hpoch := (TauCeti.tendsto_qPochhammer hq q).comp (Filter.tendsto_add_atTop_nat 1)
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ (1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1))
      Filter.atTop (nhds L) := by
    simpa only [Function.comp_apply, one_mul] using h1q.mul hpoch
  have hinv := hden.inv₀ hL
  have hu : Summable fun n : ℕ ↦ (‖L⁻¹‖ + 1) * ‖q‖ ^ (n + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).comp_injective Nat.succ_injective).mul_left _
  refine (Summable.of_norm_bounded_eventually_nat hu ?_).of_norm
  filter_upwards [hinv.eventually (Metric.ball_mem_nhds L⁻¹ one_pos)] with n hn
  rw [dist_eq_norm] at hn
  have hle_inv : ‖((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1))⁻¹‖ ≤ ‖L⁻¹‖ + 1 := by
    linarith [norm_le_norm_sub_add
      ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1))⁻¹ L⁻¹]
  have hle_num : ‖(-1 : ℂ) ^ n * q ^ (e n)‖ ≤ ‖q‖ ^ (n + 1) := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)
  rw [norm_norm, div_eq_mul_inv, norm_mul, mul_comm (‖L⁻¹‖ + 1)]
  exact mul_le_mul hle_num hle_inv (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)

private lemma nat_choose_le_pow : ∀ a b : ℕ, a.choose b ≤ a ^ b
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | a + 1, b + 1 => by
    have hmul : (b + 1) * (a + 1).choose (b + 1) = (a + 1) * a.choose b := by
      rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    have h1 : (a + 1).choose (b + 1) ≤ (b + 1) * (a + 1).choose (b + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
    have h2 : a.choose b ≤ (a + 1) ^ b :=
      (nat_choose_le_pow a b).trans (Nat.pow_le_pow_left (Nat.le_succ a) b)
    calc (a + 1).choose (b + 1)
        ≤ (a + 1) * a.choose b := hmul ▸ h1
      _ ≤ (a + 1) * (a + 1) ^ b := Nat.mul_le_mul_left (a + 1) h2
      _ = (a + 1) ^ (b + 1) := (pow_succ' (a + 1) b).symm

private lemma summable_choose_succ_qPochhammerInf (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun N : ℕ ↦
      (((N + 1).choose k : ℂ) * q ^ (N + 1) * TauCeti.qPochhammerInf (q ^ (N + 2)) q) := by
  have hM := (summable_uchimuraM_term k hq (c := 1) (by simpa using hq)).norm
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hM).of_norm
  simp only [one_pow, mul_one, norm_mul, Complex.norm_natCast, norm_pow]
  have hch : (((N + 1).choose k : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ k := by
    exact_mod_cast nat_choose_le_pow (N + 1) k
  gcongr

private lemma sum_choose_mul_choose_succ_eq (r N : ℕ) :
    (∑ j ∈ Finset.range (r + 1), r.choose j * (N + 1).choose (j + 1)) =
      (N + r + 1).choose (r + 1) := by
  have hv := Nat.add_choose_eq r (N + 1) (r + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Nat.choose_succ_self r, zero_mul, add_zero, ← Finset.sum_range_reflect] at hv
  rw [show N + r + 1 = r + (N + 1) by omega, hv]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show r + 1 - 1 - j = r - j by omega, Nat.choose_symm hjr,
    show r + 1 - (r - j) = j + 1 by omega]

end Helpers

/-- Summability of Dilcher's $q$-series
$\sum_{n=0}^\infty (-1)^n q^{\binom{n+2}{2}} / ((1 - q^{n+1})^m (q; q)_{n+1})$ for all `m : ℕ`
and `‖q‖ < 1`. -/
theorem summable_dilcher_qseries (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1)) :=
  summable_dilcher_gen m (fun n ↦ (n + 2).choose 2)
    (fun n ↦ by rw [show n + 2 = (n + 1) + 1 by omega, choose_two_succ']; omega) hq

/-- Binomial Uchimura reduction for Dilcher's $q$-series: for `1 ≤ m` and `‖q‖ < 1`,
$$\sum_{n=1}^\infty \frac{(-1)^{n-1} q^{\binom{n+1}{2}}}{(1 - q^n)^m (q; q)_n}
  = \sum_{n=0}^\infty \binom{n + m}{m} q^{n+1} (q^{n+2}; q)_\infty.$$ -/
theorem tsum_dilcher_eq_rising_uchimura {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, ((n + m).choose m : ℂ) * q ^ (n + 1) *
        TauCeti.qPochhammerInf (q ^ (n + 2)) q := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let mid : ℕ → ℕ → ℂ := fun j n ↦
    (-1 : ℂ) ^ n * q ^ ((n + 1 + (j + 1)).choose 2 - (j + 1).choose 2) /
      ((1 - q ^ (n + 1)) ^ (j + 1) * TauCeti.qPochhammer q q (n + 1))
  have hmid_sum : ∀ j : ℕ, Summable (mid j) := fun j ↦
    summable_dilcher_gen (j + 1) (fun n ↦ (n + 1 + (j + 1)).choose 2 - (j + 1).choose 2)
      (fun n ↦ by
        rw [← choose_two_shift_eq n j, show n + 2 = (n + 1) + 1 by omega, choose_two_succ']
        omega) hq
  have hpt : ∀ n : ℕ,
      (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) ^ (r + 1) * TauCeti.qPochhammer q q (n + 1)) =
        ∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * mid j n := fun n ↦ by
    have hinv := inv_one_sub_pow_succ_eq_sum (one_sub_pow_succ_ne_zero hq n) r
    have hlhs : (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ (r + 1) * TauCeti.qPochhammer q q (n + 1)) =
        ((-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) / TauCeti.qPochhammer q q (n + 1)) *
          ((1 : ℂ) / (1 - q ^ (n + 1)) ^ (r + 1)) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hlhs, hinv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [mid]
    rw [← choose_two_shift_eq n j, pow_add q ((n + 2).choose 2) ((n + 1) * j), pow_mul]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [tsum_congr hpt,
    Summable.tsum_finsetSum (fun j _ ↦ (hmid_sum j).mul_left (r.choose j : ℂ))]
  let f : ℕ → ℕ → ℂ := fun j N ↦
    ((N + 1).choose (j + 1) : ℂ) * q ^ (N + 1) * TauCeti.qPochhammerInf (q ^ (N + 2)) q
  have hf_sum : ∀ j : ℕ, Summable (f j) := fun j ↦ summable_choose_succ_qPochhammerInf (j + 1) hq
  have hj_eq : ∀ j : ℕ,
      (∑' n : ℕ, (r.choose j : ℂ) * mid j n) = ∑' N : ℕ, (r.choose j : ℂ) * f j N := fun j ↦ by
    rw [tsum_mul_left, tsum_mul_left]
    congr 1
    rw [(dilcher_binomial_qseries (Nat.succ_pos j) hq).1.symm,
      ← (hf_sum j).sum_add_tsum_nat_add j]
    have hvan : ∑ N ∈ Finset.range j, f j N = 0 := Finset.sum_eq_zero fun N hN ↦ by
      have hlt : N + 1 < j + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hN)
      simp [f, Nat.choose_eq_zero_of_lt hlt]
    rw [hvan, zero_add]
    exact tsum_congr fun n ↦ by
      dsimp only [f]
      rw [show n + j + 1 = n + (j + 1) by omega, show n + j + 2 = n + (j + 1) + 1 by omega]
  rw [Finset.sum_congr rfl (fun j _ ↦ hj_eq j),
    ← Summable.tsum_finsetSum (fun j _ ↦ (hf_sum j).mul_left (r.choose j : ℂ))]
  refine tsum_congr fun N ↦ ?_
  dsimp only [f]
  have hfactor :
      (∑ j ∈ Finset.range (r + 1),
          (r.choose j : ℂ) *
            (((N + 1).choose (j + 1) : ℂ) * q ^ (N + 1) *
              TauCeti.qPochhammerInf (q ^ (N + 2)) q)) =
        (∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * ((N + 1).choose (j + 1) : ℂ)) *
          q ^ (N + 1) * TauCeti.qPochhammerInf (q ^ (N + 2)) q := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor]
  have hv_c : (∑ j ∈ Finset.range (r + 1), (r.choose j : ℂ) * ((N + 1).choose (j + 1) : ℂ)) =
      ((N + (r + 1)).choose (r + 1) : ℂ) := by
    rw [show N + (r + 1) = N + r + 1 by omega]
    exact_mod_cast sum_choose_mul_choose_succ_eq r N
  rw [hv_c]

/-- Dilcher's rational multivariate polynomial identity: for `1 ≤ m` and `‖q‖ < 1`,
$$\sum_{n=1}^\infty \frac{(-1)^{n-1} q^{\binom{n+1}{2}}}{(1 - q^n)^m (q; q)_n}
  = N_m(K_1(q), \dots, K_m(q)),$$
where $N_m$ is `dilcherPoly m` and $K_i(q)$ is `uchimuraK i 1 q`. -/
theorem tsum_dilcher_eq_aeval_dilcherPoly {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
        ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1))) =
      MvPolynomial.aeval (fun i : Fin m ↦ uchimuraK (i.val + 1) 1 q)
        (dilcherPoly m) := by
  rw [tsum_dilcher_eq_rising_uchimura hm hq]
  have hterm : ∀ n : ℕ,
      ((n + m).choose m : ℂ) * q ^ (n + 1) * TauCeti.qPochhammerInf (q ^ (n + 2)) q =
        ∑ j : Fin m,
          algebraMap ℚ ℂ ((risingBinomPoly m).coeff (j.val + 1)) *
            (((n + 1 : ℕ) : ℂ) ^ (j.val + 1) * (1 : ℂ) ^ (n + 1) * q ^ (n + 1) *
              TauCeti.qPochhammerInf (q ^ (n + 2)) q) := fun n ↦ by
    have hch := congrArg (algebraMap ℚ ℂ) (choose_add_eq_sum_coeff_risingBinomPoly hm n)
    simp only [map_natCast, map_sum, map_mul, map_pow] at hch
    rw [hch, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
  rw [tsum_congr hterm, Summable.tsum_finsetSum (fun j _ ↦
    (summable_uchimuraM_term (j.val + 1) hq (c := 1) (by simpa using hq)).mul_left _)]
  rw [dilcherPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tsum_mul_left, ← uchimuraM_def, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_rename]
  congr 1
  exact uchimuraM_one_eq_completeBellPoly (Nat.succ_pos j.val) hq

/-- `HasSum` formulation of Dilcher's rational multivariate polynomial identity for `1 ≤ m` and
`‖q‖ < 1`. -/
theorem hasSum_dilcher_eq_aeval_dilcherPoly {m : ℕ} (hm : 1 ≤ m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1)))
      (MvPolynomial.aeval (fun i : Fin m ↦ uchimuraK (i.val + 1) 1 q)
        (dilcherPoly m)) :=
  tsum_dilcher_eq_aeval_dilcherPoly hm hq ▸ (summable_dilcher_qseries m hq).hasSum

/-- Existential formulation of Dilcher's rational polynomial theorem: for every `1 ≤ m`, there
exists an $m$-variable rational polynomial `N : MvPolynomial (Fin m) ℚ` evaluating at
$(K_1(q), \dots, K_m(q))$ to Dilcher's $q$-series for all `‖q‖ < 1`. -/
theorem exists_mvPolynomial_dilcher_qseries {m : ℕ} (hm : 1 ≤ m) :
    ∃ N : MvPolynomial (Fin m) ℚ, ∀ {q : ℂ}, ‖q‖ < 1 →
      (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 2).choose 2) /
          ((1 - q ^ (n + 1)) ^ m * TauCeti.qPochhammer q q (n + 1))) =
        MvPolynomial.aeval (fun i : Fin m ↦ uchimuraK (i.val + 1) 1 q) N :=
  ⟨dilcherPoly m, fun hq ↦ tsum_dilcher_eq_aeval_dilcherPoly hm hq⟩

private lemma uchimuraK_succ_one_half_real_pos (m : ℕ) :
    ∃ r : ℝ, 0 < r ∧ uchimuraK (m + 1) 1 (1 / 2 : ℂ) = (r : ℂ) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [uchimuraK_succ_eq_tsum_lambert m hq (by simpa using hq)]
  let g : ℕ → ℝ := fun d ↦
    ((d + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (d + 1) / (1 - (1 / 2 : ℝ) ^ (d + 1))
  have hg_nn : ∀ d : ℕ, 0 ≤ g d := fun d ↦
    div_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  have hbase : Summable fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (d + 1) :=
    (summable_pow_mul_geometric_of_norm_lt_one m (r := (1 / 2 : ℝ))
      (by norm_num)).comp_injective Nat.succ_injective
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le hg_nn (fun d ↦ ?_) (hbase.mul_left 2)
    have hpow : (1 / 2 : ℝ) ^ (d + 1) ≤ 1 / 2 :=
      pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero d)
    have hden : 1 / 2 ≤ 1 - (1 / 2 : ℝ) ^ (d + 1) := by linarith
    calc g d ≤ ((d + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (d + 1) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = 2 * (((d + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (d + 1)) := by ring
  have hcast : (fun d : ℕ ↦ ((g d : ℝ) : ℂ)) = fun d : ℕ ↦
      ((d + 1 : ℕ) : ℂ) ^ m * (1 : ℂ) ^ (d + 1) * (1 / 2 : ℂ) ^ (d + 1) /
        (1 - (1 / 2 : ℂ) ^ (d + 1)) := by
    ext d; dsimp only [g]; push_cast; simp
  refine ⟨∑' d : ℕ, g d, hg_sum.tsum_pos hg_nn 0 (by norm_num [g]), ?_⟩
  rw [← hcast, Complex.ofReal_tsum]

/-- Concrete non-vacuity and nonvanishing witness for Dilcher's rational polynomial identity at
`m = 2` and `q = 1 / 2`: the $q$-series equals
$\frac{1}{2} K_1(1 / 2) + \frac{1}{2} (K_2(1 / 2) + K_1(1 / 2)^2)$ and is nonzero. -/
theorem dilcher_poly_two_half_witness :
    ((∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n + 2).choose 2) /
        ((1 - (1 / 2 : ℂ) ^ (n + 1)) ^ 2 *
          TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) (n + 1))) =
      (1 / 2 : ℂ) * uchimuraK 1 1 (1 / 2 : ℂ) +
        (1 / 2 : ℂ) * (uchimuraK 2 1 (1 / 2 : ℂ) + uchimuraK 1 1 (1 / 2 : ℂ) ^ 2)) ∧
    (∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n + 2).choose 2) /
        ((1 - (1 / 2 : ℂ) ^ (n + 1)) ^ 2 *
          TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) (n + 1))) ≠ 0 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have heq : (∑' n : ℕ, (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ ((n + 2).choose 2) /
        ((1 - (1 / 2 : ℂ) ^ (n + 1)) ^ 2 *
          TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2 : ℂ) (n + 1))) =
      (1 / 2 : ℂ) * uchimuraK 1 1 (1 / 2 : ℂ) +
        (1 / 2 : ℂ) * (uchimuraK 2 1 (1 / 2 : ℂ) + uchimuraK 1 1 (1 / 2 : ℂ) ^ 2) := by
    rw [tsum_dilcher_eq_aeval_dilcherPoly (by decide : 1 ≤ 2) hq, dilcherPoly_two]
    simp
  refine ⟨heq, ?_⟩
  rw [heq]
  obtain ⟨r₁, hr₁, hK₁⟩ := uchimuraK_succ_one_half_real_pos 0
  obtain ⟨r₂, hr₂, hK₂⟩ := uchimuraK_succ_one_half_real_pos 1
  rw [hK₁, hK₂]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * (r₂ + r₁ ^ 2) := by positivity
  have hcast_eq : (1 / 2 : ℂ) * (r₁ : ℂ) + (1 / 2 : ℂ) * ((r₂ : ℂ) + (r₁ : ℂ) ^ 2) =
      (((1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * (r₂ + r₁ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [hcast_eq]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-! ### Section 4: Non-Degenerate Section 1 Errata Witnesses -/

/-- Witness at `m = 1, n = 2, q = 1 / 2` showing that replacing $m!$ by an unbound $n!$ in the
numerator of the complete Bell polynomial $Y_m$ yields $n! K_1(1 / 2) = 2 K_1(1 / 2) \ne
M_1(1 / 2)$. -/
theorem uchimura_bell_numerator_typo_witness :
    ‖(1 / 2 : ℂ)‖ < 1 ∧
      uchimuraM 1 1 (1 / 2 : ℂ) ≠ ((2 : ℕ).factorial : ℂ) * uchimuraK 1 1 (1 / 2 : ℂ) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  refine ⟨hq, ?_⟩
  have hM1 : uchimuraM 1 1 (1 / 2 : ℂ) = uchimuraK 1 1 (1 / 2 : ℂ) := by
    rw [uchimuraM_one_eq_completeBellPoly (le_refl 1) hq, completeBellMvPoly_one]
    simp
  obtain ⟨r₁, hr₁, hK₁⟩ := uchimuraK_succ_one_half_real_pos 0
  rw [hM1, hK₁, Nat.factorial_two, Nat.cast_ofNat]
  intro h
  have h0 : (r₁ : ℂ) = 0 := by linear_combination -h
  exact hr₁.ne' (Complex.ofReal_eq_zero.mp h0)

private def distinctPartsFinsets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter fun S ↦ ∑ x ∈ S, x = n

private lemma card_and_sum_distincts_eq_distinctPartsFinsets (n : ℕ) :
    (distincts n).card = (distinctPartsFinsets n).card ∧
      (∑ p ∈ distincts n,
          (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ) ^ 1 * (2 : ℤ) ^ p.smallestPart) =
        ∑ S ∈ distinctPartsFinsets n,
          (-1 : ℤ) ^ (S.card - 1) * (S.min.getD 0 : ℤ) ^ 1 * (2 : ℤ) ^ (S.min.getD 0) := by
  have hmem : ∀ p ∈ distincts n, p.parts.toFinset ∈ distinctPartsFinsets n := fun p hp ↦ by
    have hnodup := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ ?_, ?_⟩
    · have ham := Multiset.mem_toFinset.mp ha
      exact Finset.mem_Icc.mpr ⟨p.parts_pos ham, p.le_of_mem_parts ham⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
        Multiset.map_id', p.parts_sum]
  have hinj : ∀ p₁ ∈ distincts n, ∀ p₂ ∈ distincts n,
      p₁.parts.toFinset = p₂.parts.toFinset → p₁ = p₂ := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    apply Nat.Partition.ext
    have hval := congrArg Finset.val heq
    rwa [Multiset.toFinset_val, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (Finset.mem_filter.mp hp₁).2,
      Multiset.dedup_eq_self.mpr (Finset.mem_filter.mp hp₂).2] at hval
  have hsurj : ∀ S ∈ distinctPartsFinsets n, ∃ p, ∃ _ : p ∈ distincts n, p.parts.toFinset = S :=
    fun S hS ↦ by
      obtain ⟨hsub, hsum⟩ := Finset.mem_filter.mp hS
      have hsub' := Finset.mem_powerset.mp hsub
      let p : n.Partition :=
        { parts := S.val
          parts_pos := fun ha ↦ (Finset.mem_Icc.mp (hsub' ha)).1
          parts_sum := by rwa [Finset.sum_eq_multiset_sum, Multiset.map_id'] at hsum }
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.nodup⟩, S.val_toFinset⟩
  refine ⟨Finset.card_bij (fun p _ ↦ p.parts.toFinset) hmem hinj hsurj,
    Finset.sum_bij (fun p _ ↦ p.parts.toFinset) hmem hinj hsurj fun p hp ↦ ?_⟩
  rw [Multiset.toFinset_card_of_nodup (Finset.mem_filter.mp hp).2, smallestPart_def]

/-- Non-degenerate $4$-partition counterexample at $n = 6, m = 1, c = 2$ showing that the unbound
$c^{s(\pi)}$ factor in the displayed partition formula for the coefficient $C_m(n)$ of $q^n$ in
$M_m(q)$ evaluates to $376 \ne 4 = d(6)$. -/
theorem uchimura_coeff_extra_param_six_counterexample :
    (distincts 6).card = 4 ∧
      ((6 : ℕ).divisors.card : ℂ) = 4 ∧
      (∑ p ∈ distincts 6,
          (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ 1 *
            (2 : ℂ) ^ p.smallestPart = 376) ∧
      (∑ p ∈ distincts 6,
          (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ 1 *
            (2 : ℂ) ^ p.smallestPart ≠ ((6 : ℕ).divisors.card : ℂ)) := by
  obtain ⟨hcard_eq, hsum_eq⟩ := card_and_sum_distincts_eq_distinctPartsFinsets 6
  have hcard : (distincts 6).card = 4 := hcard_eq.trans (by decide)
  have hdiv : ((6 : ℕ).divisors.card : ℂ) = 4 := by
    exact_mod_cast (by decide : (6 : ℕ).divisors.card = 4)
  have hsum_int :
      ∑ p ∈ distincts 6,
          (-1 : ℤ) ^ (p.parts.card - 1) * (p.smallestPart : ℤ) ^ 1 * (2 : ℤ) ^ p.smallestPart =
        376 := hsum_eq.trans (by decide)
  have hsum_c :
      ∑ p ∈ distincts 6,
          (-1 : ℂ) ^ (p.parts.card - 1) * (p.smallestPart : ℂ) ^ 1 * (2 : ℂ) ^ p.smallestPart =
        376 := by
    simpa using congrArg (Int.cast (R := ℂ)) hsum_int
  exact ⟨hcard, hdiv, hsum_c, by rw [hsum_c, hdiv]; norm_num⟩

end Papers.arxiv_2210_03457
