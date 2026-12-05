module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Hyekyung Kim (Hye Kyung Kim),
   and Taekyun Kim, "Some identities on generalized harmonic numbers and generalized harmonic
   functions", arXiv:2212.14850 (v1), https://arxiv.org/abs/2212.14850.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2212_14850.LowOrderIdentities

/-!
# Order-Five Generalized Harmonic Identities ($r = 5$)

This module establishes the fourth-derivative beta-sequence identities, alternating binomial sum
identities, binomial inversions, Hurwitz and Riemann zeta series evaluations, and $5!$-factorial
series identities for order $r = 5$ in Section 2 (`\eqref{24}`–`\eqref{29}` and Theorem 2.5) of
Dae San Kim, Hyekyung Kim, and Taekyun Kim, *Some identities on generalized harmonic numbers and
generalized harmonic functions*, `arXiv:2212.14850v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2212_14850.iteratedDeriv_four_betaSeq_eq_mul_betaSeq`,
  `Papers.arxiv_2212_14850.iteratedDeriv_four_betaSeq_zero`: fourth derivative of `betaSeq n`
  for $x > -1$ and at $x = 0$.
- `Papers.arxiv_2212_14850.alternating_sum_inv_pow_five_eq_div_choose`,
  `Papers.arxiv_2212_14850.alternating_sum_inv_pow_five_zero_x_eq_div_succ`: order-$5$
  alternating binomial identities for $x > -1$ and $x = 0$.
- `Papers.arxiv_2212_14850.alternating_sum_genHarmonicFun_order_four_div_choose`,
  `Papers.arxiv_2212_14850.inv_four_factorial_mul_alternating_sum_genHarmonic_order_four`:
  order-$5$ binomial inversion identities (Theorem 2.5).
- `Papers.arxiv_2212_14850.tsum_alternating_sum_order_four_eq_hurwitzZetaReal`,
  `Papers.arxiv_2212_14850.tsum_alternating_sum_order_four_zero_x_eq_riemannZeta`,
  `Papers.arxiv_2212_14850.tsum_pnat_genHarmonic_four_comb_div_mul_succ`: Hurwitz/Riemann zeta
  and $5!$-factorial series evaluations for order $r = 5$.

## Source correspondence

- `main.tex`, Section 2:
  - `\eqref{24}`–`\eqref{29}` (lines 275–306):
    `Papers.arxiv_2212_14850.iteratedDeriv_four_betaSeq_eq_mul_betaSeq`,
    `Papers.arxiv_2212_14850.iteratedDeriv_four_betaSeq_eq_div_choose`,
    `Papers.arxiv_2212_14850.iteratedDeriv_four_betaSeq_zero`,
    `Papers.arxiv_2212_14850.iteratedDeriv_four_betaSeq_eq_sum_zpow`,
    `Papers.arxiv_2212_14850.iteratedDeriv_four_betaSeq_eq_integral`,
    `Papers.arxiv_2212_14850.iteratedDeriv_four_betaSeq_zero_eq_sum_zpow`,
    `Papers.arxiv_2212_14850.iteratedDeriv_four_betaSeq_zero_eq_integral`,
    `Papers.arxiv_2212_14850.alternating_sum_inv_pow_five_eq_integral`,
    `Papers.arxiv_2212_14850.alternating_sum_inv_pow_five_eq_div_choose`,
    `Papers.arxiv_2212_14850.alternating_sum_inv_pow_five_zero_x_eq_integral`,
    `Papers.arxiv_2212_14850.alternating_sum_inv_pow_five_zero_x_eq_div_succ`.
  - Theorem 2.5 and lines 319–337:
    `Papers.arxiv_2212_14850.alternating_sum_genHarmonicFun_order_four_div_choose`,
    `Papers.arxiv_2212_14850.inv_four_factorial_mul_alternating_sum_genHarmonic_order_four`,
    `Papers.arxiv_2212_14850.hasSum_alternating_sum_order_four`,
    `Papers.arxiv_2212_14850.tsum_alternating_sum_order_four_eq_hurwitzZetaReal`,
    `Papers.arxiv_2212_14850.tsum_alternating_sum_order_four_zero_x_eq_riemannZeta`,
    `Papers.arxiv_2212_14850.tsum_pnat_genHarmonic_four_comb_div_mul_succ_div_twentyfour`,
    `Papers.arxiv_2212_14850.summable_pnat_genHarmonic_four_comb_div_mul_succ`,
    `Papers.arxiv_2212_14850.tsum_pnat_genHarmonic_four_comb_div_mul_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_14850

open scoped Nat Topology

/-! ### Order $r = 5$: `\eqref{24}`–`\eqref{29}`, Theorem 2.5, and Zeta/Factorial Identities -/

/-- Fourth derivative of `betaSeq n` for $x > -1$ in terms of `betaSeq n x`:
$F_n^{(4)}(x) = (-1)^4 (6 H_n(x, 4) + 8 H_n(x, 3) H_n(x, 1) + 3 H_n(x, 2)^2 +
6 H_n(x, 1)^2 H_n(x, 2) + H_n(x, 1)^4) F_n(x)$. -/
theorem iteratedDeriv_four_betaSeq_eq_mul_betaSeq (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 4 (betaSeq n) x =
      (-1 : ℝ) ^ 4 *
        (6 * genHarmonicFun n x 4 + 8 * genHarmonicFun n x 3 * genHarmonicFun n x 1 +
          3 * genHarmonicFun n x 2 ^ 2 +
          6 * genHarmonicFun n x 1 ^ 2 * genHarmonicFun n x 2 +
          genHarmonicFun n x 1 ^ 4) * betaSeq n x := by
  have h := iteratedDeriv_succ_mul_betaSeq (k := 3) (n := n)
    (P := fun t ↦
      -(2 * genHarmonicFun n t 3 + 3 * genHarmonicFun n t 1 * genHarmonicFun n t 2 +
        genHarmonicFun n t 1 ^ 3))
    (P' := fun t ↦
      -(2 * (-(3 : ℝ) * genHarmonicFun n t 4) +
        3 * ((-(1 : ℝ) * genHarmonicFun n t 2) * genHarmonicFun n t 2 +
          genHarmonicFun n t 1 * (-(2 : ℝ) * genHarmonicFun n t 3)) +
        3 * genHarmonicFun n t 1 ^ 2 * (-(1 : ℝ) * genHarmonicFun n t 2)))
    (fun {t} ht ↦ by
      have h3 := iteratedDeriv_three_betaSeq_eq_mul_betaSeq n ht
      rw [show (-1 : ℝ) ^ 3 = -1 by norm_num] at h3
      rw [h3]
      ring)
    (fun {t} ht ↦ by
      have hd3 := (hasDerivAt_genHarmonicFun n ht 3).const_mul (2 : ℝ)
      have hd12 := ((hasDerivAt_genHarmonicFun n ht 1).fun_mul
        (hasDerivAt_genHarmonicFun n ht 2)).const_mul (3 : ℝ)
      have hd1_3 := (hasDerivAt_genHarmonicFun n ht 1).fun_pow 3
      have hsum := ((hd3.fun_add hd12).fun_add hd1_3).fun_neg
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv
        ?_
      simp only [Nat.cast_ofNat, Nat.cast_one, show (3 : ℕ) - 1 = 2 by rfl])
    hx
  rw [h]
  ring

/-- Fourth derivative of `betaSeq n` for $n \in \mathbb{N}$ and $x > -1$ in terms of
generalized binomial coefficients:
$F_n^{(4)}(x) = (-1)^4 \frac{6 H_n(x, 4) + 8 H_n(x, 3) H_n(x, 1) + 3 H_n(x, 2)^2 +
6 H_n(x, 1)^2 H_n(x, 2) + H_n(x, 1)^4}{\binom{x + n + 1}{n}(x + 1)}$. -/
theorem iteratedDeriv_four_betaSeq_eq_div_choose (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 4 (betaSeq n) x =
      (-1 : ℝ) ^ 4 *
        (6 * genHarmonicFun n x 4 + 8 * genHarmonicFun n x 3 * genHarmonicFun n x 1 +
          3 * genHarmonicFun n x 2 ^ 2 +
          6 * genHarmonicFun n x 1 ^ 2 * genHarmonicFun n x 2 +
          genHarmonicFun n x 1 ^ 4) / (Ring.choose (x + (n : ℝ) + 1) n * (x + 1)) := by
  rw [iteratedDeriv_four_betaSeq_eq_mul_betaSeq n hx, betaSeq_eq_one_div_choose n hx, mul_one_div]

/-- Fourth derivative of `betaSeq n` at $x = 0$ for $n \in \mathbb{N}$:
$F_n^{(4)}(0) = (-1)^4 \frac{6 H_{n+1}^{(4)} + 8 H_{n+1}^{(3)} H_{n+1} + 3 (H_{n+1}^{(2)})^2 +
6 H_{n+1}^2 H_{n+1}^{(2)} + H_{n+1}^4}{n + 1}$. -/
theorem iteratedDeriv_four_betaSeq_zero (n : ℕ) :
    iteratedDeriv 4 (betaSeq n) 0 =
      (-1 : ℝ) ^ 4 *
        (6 * Harmonic.genHarmonic (n + 1) 4 +
          8 * Harmonic.genHarmonic (n + 1) 3 * (harmonic (n + 1) : ℝ) +
          3 * Harmonic.genHarmonic (n + 1) 2 ^ 2 +
          6 * (harmonic (n + 1) : ℝ) ^ 2 * Harmonic.genHarmonic (n + 1) 2 +
          (harmonic (n + 1) : ℝ) ^ 4) / ((n : ℝ) + 1) := by
  have h := iteratedDeriv_four_betaSeq_eq_div_choose n (by norm_num : (-1 : ℝ) < 0)
  simpa only [zero_add, genHarmonicFun_zero_x, genHarmonicFun_zero_x_one,
    ringChoose_nat_add_one, mul_one, Nat.cast_ofNat, Nat.cast_one,
    Harmonic.genHarmonic_one] using h

/-- Alternating binomial sum representation of $F_n^{(4)}(x)$ for $n \in \mathbb{N}$ and $x > -1$:
$F_n^{(4)}(x) = 4! \sum_{k=0}^n \binom{n}{k} (-1)^{k - 4} \frac{1}{(k + x + 1)^5}$. -/
theorem iteratedDeriv_four_betaSeq_eq_sum_zpow (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 4 (betaSeq n) x =
      (4 ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 4) / ((k : ℝ) + x + 1) ^ 5 := by
  rw [iteratedDeriv_betaSeq_eq_sum_zpow n 4 hx]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm (k : ℝ) x]
  norm_num

/-- Integral representation of $F_n^{(4)}(x)$ for $n \in \mathbb{N}$ and $x > -1$:
$F_n^{(4)}(x) = \int_0^1 (1 - t)^n (\log t)^4 t^x \, dt$. -/
theorem iteratedDeriv_four_betaSeq_eq_integral (n : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv 4 (betaSeq n) x =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ 4 * t ^ x :=
  iteratedDeriv_betaSeq_eq_integral n 4 hx

/-- Alternating binomial sum representation of $F_n^{(4)}(0)$ for $n \in \mathbb{N}$:
$F_n^{(4)}(0) = 4! \sum_{k=0}^n \binom{n}{k} (-1)^{k - 4} \frac{1}{(k + 1)^5}$. -/
theorem iteratedDeriv_four_betaSeq_zero_eq_sum_zpow (n : ℕ) :
    iteratedDeriv 4 (betaSeq n) 0 =
      (4 ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - 4) / ((k : ℝ) + 1) ^ 5 := by
  simpa only [add_zero] using
    iteratedDeriv_four_betaSeq_eq_sum_zpow n (by norm_num : (-1 : ℝ) < 0)

/-- Integral representation of $F_n^{(4)}(0)$ for $n \in \mathbb{N}$:
$F_n^{(4)}(0) = \int_0^1 (1 - t)^n (\log t)^4 \, dt$. -/
theorem iteratedDeriv_four_betaSeq_zero_eq_integral (n : ℕ) :
    iteratedDeriv 4 (betaSeq n) 0 =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ 4 :=
  iteratedDeriv_betaSeq_zero_eq_integral n 4

/-- Order-$5$ alternating binomial sum as a log-power beta integral for $n \in \mathbb{N}$ and
$x > -1$:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + x + 1)^5} =
\frac{1}{4!} \int_0^1 (1 - t)^n (\log t)^4 t^x \, dt$. -/
theorem alternating_sum_inv_pow_five_eq_integral (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + x + 1) ^ 5) =
      (1 / (4 ! : ℝ)) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ 4 * t ^ x := by
  have hint := integral_one_sub_pow_mul_log_pow_mul_rpow n 4 hx
  have h4 : (4 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)
  rw [hint]
  simp only [show (-1 : ℝ) ^ 4 = 1 by norm_num, mul_one]
  rw [← mul_assoc, one_div_mul_cancel h4, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_comm (k : ℝ) x]

/-- Order-$5$ alternating binomial sum for $n \in \mathbb{N}$ and $x > -1$ in terms of
generalized harmonic functions:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + x + 1)^5} =
\frac{6 H_n(x, 4) + 8 H_n(x, 3) H_n(x, 1) + 3 H_n(x, 2)^2 +
6 H_n(x, 1)^2 H_n(x, 2) + H_n(x, 1)^4}{4! \binom{x + n + 1}{n}(x + 1)}$. -/
theorem alternating_sum_inv_pow_five_eq_div_choose (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + x + 1) ^ 5) =
      (6 * genHarmonicFun n x 4 + 8 * genHarmonicFun n x 3 * genHarmonicFun n x 1 +
          3 * genHarmonicFun n x 2 ^ 2 +
          6 * genHarmonicFun n x 1 ^ 2 * genHarmonicFun n x 2 +
          genHarmonicFun n x 1 ^ 4) /
        ((4 ! : ℝ) * (Ring.choose (x + (n : ℝ) + 1) n * (x + 1))) := by
  have h := alternating_sum_eq_div_choose_of_iteratedDeriv
    (P := fun t ↦ 6 * genHarmonicFun n t 4 + 8 * genHarmonicFun n t 3 * genHarmonicFun n t 1 +
      3 * genHarmonicFun n t 2 ^ 2 + 6 * genHarmonicFun n t 1 ^ 2 * genHarmonicFun n t 2 +
      genHarmonicFun n t 1 ^ 4) hx
    (iteratedDeriv_four_betaSeq_eq_mul_betaSeq n hx)
  have h4 : (4 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)
  have hC : Ring.choose (x + (n : ℝ) + 1) n * (x + 1) ≠ 0 :=
    (ringChoose_mul_add_one_pos n hx).ne'
  calc
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + x + 1) ^ 5) =
        (1 / (4 ! : ℝ)) * ((4 ! : ℝ) * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k / (x + (k : ℝ) + 1) ^ 5) := by
          rw [← mul_assoc, one_div_mul_cancel h4, one_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [add_comm (k : ℝ) x]
    _ = (1 / (4 ! : ℝ)) * ((6 * genHarmonicFun n x 4 +
          8 * genHarmonicFun n x 3 * genHarmonicFun n x 1 + 3 * genHarmonicFun n x 2 ^ 2 +
          6 * genHarmonicFun n x 1 ^ 2 * genHarmonicFun n x 2 + genHarmonicFun n x 1 ^ 4) /
          (Ring.choose (x + (n : ℝ) + 1) n * (x + 1))) := by rw [h]
    _ = _ := by field_simp [h4, hC]

/-- Order-$5$ alternating binomial sum at $x = 0$ for $n \in \mathbb{N}$ as a log-power beta
integral:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^5} =
\frac{1}{4!} \int_0^1 (1 - t)^n (\log t)^4 \, dt$. -/
theorem alternating_sum_inv_pow_five_zero_x_eq_integral (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 5) =
      (1 / (4 ! : ℝ)) * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ 4 := by
  have h := alternating_sum_inv_pow_five_eq_integral n (by norm_num : (-1 : ℝ) < 0)
  simpa only [add_zero, Real.rpow_zero, mul_one] using h

/-- Order-$5$ alternating binomial sum at $x = 0$ for $n \in \mathbb{N}$ in terms of generalized
harmonic numbers:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^5} =
\frac{6 H_{n+1}^{(4)} + 8 H_{n+1}^{(3)} H_{n+1} + 3 (H_{n+1}^{(2)})^2 +
6 H_{n+1}^2 H_{n+1}^{(2)} + H_{n+1}^4}{4!(n + 1)}$. -/
theorem alternating_sum_inv_pow_five_zero_x_eq_div_succ (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 5) =
      (6 * Harmonic.genHarmonic (n + 1) 4 +
          8 * Harmonic.genHarmonic (n + 1) 3 * (harmonic (n + 1) : ℝ) +
          3 * Harmonic.genHarmonic (n + 1) 2 ^ 2 +
          6 * (harmonic (n + 1) : ℝ) ^ 2 * Harmonic.genHarmonic (n + 1) 2 +
          (harmonic (n + 1) : ℝ) ^ 4) / ((4 ! : ℝ) * ((n : ℝ) + 1)) := by
  have h := alternating_sum_inv_pow_five_eq_div_choose n (by norm_num : (-1 : ℝ) < 0)
  simpa only [zero_add, add_zero, genHarmonicFun_zero_x, genHarmonicFun_zero_x_one,
    ringChoose_nat_add_one, mul_one, Nat.cast_ofNat, Nat.cast_one,
    Harmonic.genHarmonic_one] using h

/-- Binomial inversion identity for $r = 5$, $n \in \mathbb{N}$, and $x > -1$:
$\sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{6 H_k(x, 4) + 8 H_k(x, 3) H_k(x, 1) + 3 H_k(x, 2)^2 +
6 H_k(x, 1)^2 H_k(x, 2) + H_k(x, 1)^4}{4! \binom{x + k + 1}{k}(x + 1)} =
\frac{1}{(n + x + 1)^5}$. -/
theorem alternating_sum_genHarmonicFun_order_four_div_choose (n : ℕ) {x : ℝ} (hx : -1 < x) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((6 * genHarmonicFun k x 4 + 8 * genHarmonicFun k x 3 * genHarmonicFun k x 1 +
              3 * genHarmonicFun k x 2 ^ 2 +
              6 * genHarmonicFun k x 1 ^ 2 * genHarmonicFun k x 2 +
              genHarmonicFun k x 1 ^ 4) /
            ((4 ! : ℝ) * (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))))) =
      1 / ((n : ℝ) + x + 1) ^ 5 := by
  have h4 : (4 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)
  have h := binomial_inversion_div_factorial (n := n) (r := 4) (x := x)
    (fun k ↦ (6 * genHarmonicFun k x 4 + 8 * genHarmonicFun k x 3 * genHarmonicFun k x 1 +
      3 * genHarmonicFun k x 2 ^ 2 + 6 * genHarmonicFun k x 1 ^ 2 * genHarmonicFun k x 2 +
      genHarmonicFun k x 1 ^ 4) / (Ring.choose (x + (k : ℝ) + 1) k * (x + 1)))
    fun k ↦ by
      have hk := alternating_sum_inv_pow_five_eq_div_choose k hx
      have hsum : (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (-1 : ℝ) ^ j / (x + (j : ℝ) + 1) ^ (4 + 1)) =
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (-1 : ℝ) ^ j / ((j : ℝ) + x + 1) ^ 5 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_comm (j : ℝ) x]
      rw [hsum, hk]
      field_simp [h4]
  calc
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((6 * genHarmonicFun k x 4 + 8 * genHarmonicFun k x 3 * genHarmonicFun k x 1 +
              3 * genHarmonicFun k x 2 ^ 2 +
              6 * genHarmonicFun k x 1 ^ 2 * genHarmonicFun k x 2 +
              genHarmonicFun k x 1 ^ 4) /
            ((4 ! : ℝ) * (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))))) =
        (1 / (4 ! : ℝ)) * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k *
            ((6 * genHarmonicFun k x 4 + 8 * genHarmonicFun k x 3 * genHarmonicFun k x 1 +
                3 * genHarmonicFun k x 2 ^ 2 +
                6 * genHarmonicFun k x 1 ^ 2 * genHarmonicFun k x 2 +
                genHarmonicFun k x 1 ^ 4) /
              (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [h4]
    _ = 1 / (x + (n : ℝ) + 1) ^ (4 + 1) := h
    _ = 1 / ((n : ℝ) + x + 1) ^ 5 := by rw [add_comm (n : ℝ) x]

/-- Specialization at $x = 0$ of the order-$5$ binomial inversion identity for $n \in \mathbb{N}$:
$\frac{1}{4!} \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{6 H_{k+1}^{(4)} + 8 H_{k+1}^{(3)} H_{k+1} + 3 (H_{k+1}^{(2)})^2 +
6 H_{k+1}^2 H_{k+1}^{(2)} + H_{k+1}^4}{k + 1} = \frac{1}{(n + 1)^5}$. -/
theorem inv_four_factorial_mul_alternating_sum_genHarmonic_order_four (n : ℕ) :
    (1 / (4 ! : ℝ)) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((6 * Harmonic.genHarmonic (k + 1) 4 +
              8 * Harmonic.genHarmonic (k + 1) 3 * (harmonic (k + 1) : ℝ) +
              3 * Harmonic.genHarmonic (k + 1) 2 ^ 2 +
              6 * (harmonic (k + 1) : ℝ) ^ 2 * Harmonic.genHarmonic (k + 1) 2 +
              (harmonic (k + 1) : ℝ) ^ 4) / ((k : ℝ) + 1)) =
      1 / ((n : ℝ) + 1) ^ 5 := by
  have h := alternating_sum_genHarmonicFun_order_four_div_choose n (by norm_num : (-1 : ℝ) < 0)
  rw [add_zero] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h4 : (4 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [zero_add, genHarmonicFun_zero_x, Nat.cast_one, Harmonic.genHarmonic_one,
    ringChoose_nat_add_one, mul_one, Nat.cast_ofNat]
  field_simp [h4, hk1]

/-- Hurwitz zeta series representation for order $r = 5$ and $x > -1$:
$\sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{6 H_k(x, 4) + 8 H_k(x, 3) H_k(x, 1) + 3 H_k(x, 2)^2 +
6 H_k(x, 1)^2 H_k(x, 2) + H_k(x, 1)^4}{4! \binom{x + k + 1}{k}(x + 1)} =
\zeta(x + 1, 5)$. -/
theorem hasSum_alternating_sum_order_four {x : ℝ} (hx : -1 < x) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((6 * genHarmonicFun k x 4 + 8 * genHarmonicFun k x 3 * genHarmonicFun k x 1 +
              3 * genHarmonicFun k x 2 ^ 2 +
              6 * genHarmonicFun k x 1 ^ 2 * genHarmonicFun k x 2 +
              genHarmonicFun k x 1 ^ 4) /
            ((4 ! : ℝ) * (Ring.choose (x + (k : ℝ) + 1) k * (x + 1)))))
      (hurwitzZetaReal (x + 1) 5) :=
  hasSum_of_pointwise_inv_pow hx (by decide) fun n ↦ by
    rw [alternating_sum_genHarmonicFun_order_four_div_choose n hx]
    congr 2
    ring

/-- Evaluation of the order-$5$ alternating Hurwitz zeta series for $x > -1$:
$\sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{6 H_k(x, 4) + 8 H_k(x, 3) H_k(x, 1) + 3 H_k(x, 2)^2 +
6 H_k(x, 1)^2 H_k(x, 2) + H_k(x, 1)^4}{4! \binom{x + k + 1}{k}(x + 1)} =
\zeta(x + 1, 5)$. -/
theorem tsum_alternating_sum_order_four_eq_hurwitzZetaReal {x : ℝ} (hx : -1 < x) :
    (∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((6 * genHarmonicFun k x 4 + 8 * genHarmonicFun k x 3 * genHarmonicFun k x 1 +
              3 * genHarmonicFun k x 2 ^ 2 +
              6 * genHarmonicFun k x 1 ^ 2 * genHarmonicFun k x 2 +
              genHarmonicFun k x 1 ^ 4) /
            ((4 ! : ℝ) * (Ring.choose (x + (k : ℝ) + 1) k * (x + 1))))) =
      hurwitzZetaReal (x + 1) 5 :=
  (hasSum_alternating_sum_order_four hx).tsum_eq

/-- Evaluation at $x = 0$ of the order-$5$ alternating series in terms of $\zeta(5)$:
$\frac{1}{4!} \sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\frac{6 H_{k+1}^{(4)} + 8 H_{k+1}^{(3)} H_{k+1} + 3 (H_{k+1}^{(2)})^2 +
6 H_{k+1}^2 H_{k+1}^{(2)} + H_{k+1}^4}{k + 1} = \mathrm{Re}\,\zeta(5)$. -/
theorem tsum_alternating_sum_order_four_zero_x_eq_riemannZeta :
    (1 / (4 ! : ℝ)) * ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          ((6 * Harmonic.genHarmonic (k + 1) 4 +
              8 * Harmonic.genHarmonic (k + 1) 3 * (harmonic (k + 1) : ℝ) +
              3 * Harmonic.genHarmonic (k + 1) 2 ^ 2 +
              6 * (harmonic (k + 1) : ℝ) ^ 2 * Harmonic.genHarmonic (k + 1) 2 +
              (harmonic (k + 1) : ℝ) ^ 4) / ((k : ℝ) + 1)) =
      (riemannZeta 5).re := by
  have h := tsum_alternating_sum_order_four_eq_hurwitzZetaReal (by norm_num : (-1 : ℝ) < 0)
  rw [zero_add, hurwitzZetaReal_one_eq_re_riemannZeta (by decide), Nat.cast_ofNat] at h
  rw [← h, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h4 : (4 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [zero_add, genHarmonicFun_zero_x, Nat.cast_one, Harmonic.genHarmonic_one,
    ringChoose_nat_add_one, mul_one, Nat.cast_ofNat]
  field_simp [h4, hk1]

private lemma hasSum_pnat_order_four_scaled :
    HasSum (fun n : ℕ+ ↦ (1 / (4 ! : ℝ)) *
        ((6 * Harmonic.genHarmonic ((n : ℕ) + 1) 4 +
            8 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 * (harmonic ((n : ℕ) + 1) : ℝ) +
            3 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 ^ 2 +
            6 * (harmonic ((n : ℕ) + 1) : ℝ) ^ 2 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
            (harmonic ((n : ℕ) + 1) : ℝ) ^ 4) / ((n : ℝ) * ((n : ℝ) + 1)))) 5 ∧
      HasSum (fun n : ℕ+ ↦
        (6 * Harmonic.genHarmonic ((n : ℕ) + 1) 4 +
            8 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 * (harmonic ((n : ℕ) + 1) : ℝ) +
            3 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 ^ 2 +
            6 * (harmonic ((n : ℕ) + 1) : ℝ) ^ 2 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
            (harmonic ((n : ℕ) + 1) : ℝ) ^ 4) / ((n : ℝ) * ((n : ℝ) + 1))) (5 ! : ℝ) := by
  have h := hasSum_pnat_scaled_of_alternating (r := 5) (4 ! : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4))
    (fun n ↦ 6 * Harmonic.genHarmonic (n + 1) 4 +
      8 * Harmonic.genHarmonic (n + 1) 3 * (harmonic (n + 1) : ℝ) +
      3 * Harmonic.genHarmonic (n + 1) 2 ^ 2 +
      6 * (harmonic (n + 1) : ℝ) ^ 2 * Harmonic.genHarmonic (n + 1) 2 +
      (harmonic (n + 1) : ℝ) ^ 4) fun n ↦ by
      have h4 : (4 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [alternating_sum_inv_pow_five_zero_x_eq_div_succ n]
      field_simp [h4, hn1]
  refine ⟨by simpa only [Nat.cast_ofNat] using h.1, ?_⟩
  convert h.2 using 2
  norm_num [Nat.factorial]

/-- Evaluation
$\frac{1}{4!} \sum_{n=1}^\infty
\frac{6 H_{n+1}^{(4)} + 8 H_{n+1}^{(3)} H_{n+1} + 3 (H_{n+1}^{(2)})^2 +
6 H_{n+1}^2 H_{n+1}^{(2)} + H_{n+1}^4}{n(n+1)} = 5$. -/
theorem tsum_pnat_genHarmonic_four_comb_div_mul_succ_div_twentyfour :
    (1 / (4 ! : ℝ)) * ∑' n : ℕ+,
        (6 * Harmonic.genHarmonic ((n : ℕ) + 1) 4 +
            8 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 * (harmonic ((n : ℕ) + 1) : ℝ) +
            3 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 ^ 2 +
            6 * (harmonic ((n : ℕ) + 1) : ℝ) ^ 2 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
            (harmonic ((n : ℕ) + 1) : ℝ) ^ 4) / ((n : ℝ) * ((n : ℝ) + 1)) = 5 := by
  rw [← tsum_mul_left]
  exact hasSum_pnat_order_four_scaled.1.tsum_eq

/-- Summability of the order-$5$ harmonic-combination series over `ℕ+`. -/
theorem summable_pnat_genHarmonic_four_comb_div_mul_succ :
    Summable (fun n : ℕ+ ↦
      (6 * Harmonic.genHarmonic ((n : ℕ) + 1) 4 +
          8 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 * (harmonic ((n : ℕ) + 1) : ℝ) +
          3 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 ^ 2 +
          6 * (harmonic ((n : ℕ) + 1) : ℝ) ^ 2 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
          (harmonic ((n : ℕ) + 1) : ℝ) ^ 4) / ((n : ℝ) * ((n : ℝ) + 1))) :=
  hasSum_pnat_order_four_scaled.2.summable

/-- Evaluation
$\sum_{n=1}^\infty
\frac{6 H_{n+1}^{(4)} + 8 H_{n+1}^{(3)} H_{n+1} + 3 (H_{n+1}^{(2)})^2 +
6 H_{n+1}^2 H_{n+1}^{(2)} + H_{n+1}^4}{n(n+1)} = 5!$. -/
theorem tsum_pnat_genHarmonic_four_comb_div_mul_succ :
    (∑' n : ℕ+,
        (6 * Harmonic.genHarmonic ((n : ℕ) + 1) 4 +
            8 * Harmonic.genHarmonic ((n : ℕ) + 1) 3 * (harmonic ((n : ℕ) + 1) : ℝ) +
            3 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 ^ 2 +
            6 * (harmonic ((n : ℕ) + 1) : ℝ) ^ 2 * Harmonic.genHarmonic ((n : ℕ) + 1) 2 +
            (harmonic ((n : ℕ) + 1) : ℝ) ^ 4) / ((n : ℝ) * ((n : ℝ) + 1))) = (5 ! : ℝ) :=
  hasSum_pnat_order_four_scaled.2.tsum_eq

end Papers.arxiv_2212_14850
