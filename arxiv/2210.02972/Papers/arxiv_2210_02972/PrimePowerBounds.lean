module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Spiga, "An explicit upper bound on
   the number of subgroups of a finite group", arXiv:2210.02972,
   https://arxiv.org/abs/2210.02972, DOI: https://doi.org/10.1016/j.jpaa.2022.107312. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02972.GaussianSumBounds

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.IntervalCases

/-!
# Prime-Power Subgroup Bounds and Logarithmic Step Inequalities

This module formalizes Subsection 3.1 ("Dealing with one prime") and the arithmetic-logarithmic
estimates of Section 4 of Pablo Spiga, *An explicit upper bound on the number of subgroups of a
finite group* (`arXiv:2210.02972`).

Using rational Padé/Artanh series bounds for $\log((1 + x) / (1 - x))$ around powers of $2$, we
establish tight two-sided rational bounds on $\log_2 p$ for all odd primes $p \le 23$, prove the
six prime-power threshold lemmas comparing $r \cdot S(p, a)$ against $p^{a \log_2(r) / 4}$ across
$a = 1, 2, 3, 4, 5$ and $a \ge 6$, refute the literal $a^2 / 2$ version of the $a \ge 6$ lemma at
$(p, a, r) = (5, 6, 5^6)$, and prove the prime-sum and Burnside-complement inductive step bounds
used in the proof of Spiga's main theorem.

## Main declarations

- `Papers.arxiv_2210_02972.logb_two_prime_bounds`: explicit two-sided rational bounds on
  $\log_2 p$ for every odd prime $p \in \{3, 5, 7, 11, 13, 17, 19, 23\}$.
- `Papers.arxiv_2210_02972.mul_subgroupBoundS_one_le_or`: for prime $p$ and positive multiple
  $r$ of $p$, $r \cdot S(p, 1) \le p^{\log_2(r) / 4}$ unless $(p = 23 \wedge 1 \le r / p \le 8)$,
  $(p = 19 \wedge 1 \le r / p \le 3784)$, or $p \le 17$.
- `Papers.arxiv_2210_02972.mul_subgroupBoundS_two_le_or`: for prime $p$ and positive multiple
  $r$ of $p^2$, $r \cdot S(p, 2) \le p^{2 \log_2(r) / 4}$ unless
  $(p = 7 \wedge 1 \le r / p^2 \le 6)$, $(p = 5 \wedge 1 \le r / p^2 \le 16314)$, or
  $p \in \{2, 3\}$.
- `Papers.arxiv_2210_02972.mul_subgroupBoundS_three_le_or`: for prime $p$ and positive multiple
  $r$ of $p^3$, $r \cdot S(p, 3) \le p^{3 \log_2(r) / 4}$ unless
  $(p = 5 \wedge 1 \le r / p^3 \le 2)$ or $p \in \{2, 3\}$.
- `Papers.arxiv_2210_02972.mul_subgroupBoundS_four_le_or`: for prime $p$ and positive multiple
  $r$ of $p^4$ with $\gcd(p, r / p^4) = 1$, $r \cdot S(p, 4) \le p^{4 \log_2(r) / 4}$ unless
  $(p = 3 \wedge 1 \le r / p^4 \le 116)$ or $p = 2$.
- `Papers.arxiv_2210_02972.mul_subgroupBoundS_five_le_or`: for prime $p$ and positive multiple
  $r$ of $p^5$ with $\gcd(p, r / p^5) = 1$, $r \cdot S(p, 5) \le p^{5 \log_2(r) / 4}$ unless
  $(p = 3 \wedge 1 \le r / p^5 \le 11)$ or $p = 2$.
- `Papers.arxiv_2210_02972.mul_subgroupBoundS_of_six_le_or`: for prime $p$, $a \ge 6$, and
  positive multiple $r$ of $p^a$, $r \cdot S(p, a) \le p^{a \log_2(r) / 4}$ unless
  $(p = 3 \wedge r \in \{729, 1458, 2187, 2916\})$ or $p = 2$.
- `Papers.arxiv_2210_02972.not_mul_literalSubgroupBoundS_of_six_le_or`: counterexample at
  $(p, a, r) = (5, 6, 5^6)$ refuting the $a \ge 6$ prime-power lemma under the literal exponent
  $a^2 / 2$.
- `Papers.arxiv_2210_02972.sum_one_sub_logb_div_four_le`,
  `Papers.arxiv_2210_02972.sum_one_sub_logb_div_four_le_three_free`,
  `Papers.arxiv_2210_02972.sum_one_sub_logb_div_four_le_09278`: upper bounds $1.5315$,
  $0.92772$, and $0.9278$ on $\sum_{p \in s} (1 - \log_2(p) / 4)$ over subsets of
  $\{3, 5, 7, 11, 13, 17\}$ and $\{5, 7, 11, 13, 17\}$.
- `Papers.arxiv_2210_02972.burnside_step_rpow_le`,
  `Papers.arxiv_2210_02972.burnside_step_nine_rpow_le`,
  `Papers.arxiv_2210_02972.burnside_step_three_rpow_le`: inductive exponent inequalities for
  Burnside $p$-complement semidirect decompositions at $p \in \{5, 7, 11, 13, 17\}$, $p^a = 9$,
  and $p = 3$.
- `Papers.arxiv_2210_02972.half_mul_subgroupBoundS_three_two_le`,
  `Papers.arxiv_2210_02972.mul_subgroupBoundS_three_three_le`: refined $p = 3$ factor bounds
  for $a = 2$ ($r \ge 16$) and $a = 3$ ($r \ge 68$).

## Source correspondence

- `main.tex`:
  - Subsection 3.1 (`\label{sub1}`, lines 185–279):
    - Lemma `\label{lemma1}` (lines 187–204): `mul_subgroupBoundS_one_le_or`.
    - Lemma `\label{lemma2}` (lines 207–223): `mul_subgroupBoundS_two_le_or`.
    - Lemma `\label{lemma3}` (lines 227–236): `mul_subgroupBoundS_three_le_or`.
    - Lemma `\label{lemma4}` (lines 239–248): `mul_subgroupBoundS_four_le_or`.
    - Lemma `\label{lemma5}` (lines 251–260): `mul_subgroupBoundS_five_le_or`.
    - Lemma `\label{lemma6}` (lines 267–276): `mul_subgroupBoundS_of_six_le_or`,
      `not_mul_literalSubgroupBoundS_of_six_le_or`.
  - Corollary `\label{corollary1}` and Section 4 (`\label{final}`, lines 280–395):
    `logb_two_prime_bounds`, `sum_one_sub_logb_div_four_le`,
    `sum_one_sub_logb_div_four_le_three_free`, `sum_one_sub_logb_div_four_le_09278`,
    `burnside_step_rpow_le`, `burnside_step_nine_rpow_le`, `burnside_step_three_rpow_le`,
    `half_mul_subgroupBoundS_three_two_le`, `mul_subgroupBoundS_three_three_le`.

## Formalization Notes

1. **Erratum 1 on Lemma `\label{lemma6}` (`main.tex` lines 139, 267–273)**: With the literal
   printed formula $S(p, a) = c(p) p^{a^2 / 2}$ for $a \ge 6$, Lemma `\label{lemma6}` fails at
   $(p, a, r) = (5, 6, 5^6)$, where $\gcd(5, 1) = 1$ yet
   $5^6 \cdot c(5) \cdot 5^{18} > 5^{24} > 5^{9 \log_2 5}$, proved in
   `not_mul_literalSubgroupBoundS_of_six_le_or`. Using the repaired function `subgroupBoundS`
   ($c(p) p^{a^2 / 4}$ for $a \ge 6$), Lemma `\label{lemma6}` holds as stated (and in fact without
   the coprimality hypothesis $\gcd(p, r / p^a) = 1$, just as in Lemmas
   `\label{lemma1}`–`\label{lemma3}`; Lemma `\label{lemma3}` also holds without its redundant
   hypothesis $r / p^3 > 1$, whereas Lemmas `\label{lemma4}` and `\label{lemma5}` genuinely use
   coprimality to exclude $r / 3^4 = 117$ and $r / 3^5 = 12$).
-/

public section

namespace Papers.arxiv_2210_02972

/-! ### Rational series bounds for $\log 2$ and $\log_2$ -/

private lemma log_div_bounds {x : ℝ} (hx : |x| < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 - |x| ^ 9 / (1 - x ^ 2)) ≤
        Real.log ((1 + x) / (1 - x)) ∧
      Real.log ((1 + x) / (1 - x)) ≤
        2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + |x| ^ 9 / (1 - x ^ 2)) := by
  have h := Real.sum_range_sub_log_div_le hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.mul_zero, zero_add, pow_one,
    Nat.cast_one, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [abs_le] at h
  constructor <;> linarith

private lemma log_two_bounds : 0.693147 < Real.log 2 ∧ Real.log 2 < 0.6931473 := by
  have h98_eq : ((1 : ℝ) + 1 / 17) / (1 - 1 / 17) = 9 / 8 := by norm_num
  have h43_eq : ((1 : ℝ) + 1 / 7) / (1 - 1 / 7) = 4 / 3 := by norm_num
  have h17 := log_div_bounds (x := 1 / 17) (by norm_num)
  have h7 := log_div_bounds (x := 1 / 7) (by norm_num)
  rw [h98_eq] at h17
  rw [h43_eq] at h7
  have hdecomp : Real.log 2 = Real.log (9 / 8) + 2 * Real.log (4 / 3) := by
    have h2 : (2 : ℝ) = (9 / 8) * ((4 / 3) * (4 / 3)) := by norm_num
    rw [h2, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  norm_num at h17 h7
  obtain ⟨h17_lo, h17_hi⟩ := h17
  obtain ⟨h7_lo, h7_hi⟩ := h7
  rw [hdecomp]
  constructor
  · calc (0.693147 : ℝ)
        < (243587910109 : ℝ) / 2068106911920 + 2 * ((66337183 : ℝ) / 230592040) := by norm_num
      _ ≤ Real.log (9 / 8) + 2 * Real.log (4 / 3) := by linarith
  · calc Real.log (9 / 8) + 2 * Real.log (4 / 3)
        ≤ (243587910179 : ℝ) / 2068106911920 + 2 * ((199011619 : ℝ) / 691776120) := by linarith
      _ < 0.6931473 := by norm_num

private lemma mul_log_two_bounds (d : ℝ) :
    min (d * 0.693147) (d * 0.6931473) ≤ d * Real.log 2 ∧
      d * Real.log 2 ≤ max (d * 0.693147) (d * 0.6931473) := by
  obtain ⟨hlo, hhi⟩ := log_two_bounds
  rcases le_or_gt 0 d with hd | hd
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo.le hd),
      (mul_le_mul_of_nonneg_left hhi.le hd).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi.le hd.le),
      (mul_le_mul_of_nonpos_left hlo.le hd.le).trans (le_max_left _ _)⟩

private lemma logb_two_eq_add_div {m : ℝ} (hm : 0 < m) (k : ℕ) :
    Real.logb 2 m =
      (k : ℝ) + Real.log ((1 + (m - 2 ^ k) / (m + 2 ^ k)) /
        (1 - (m - 2 ^ k) / (m + 2 ^ k))) / Real.log 2 := by
  set x : ℝ := (m - 2 ^ k) / (m + 2 ^ k)
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hden : m + (2 : ℝ) ^ k ≠ 0 := by positivity
  have hratio : (1 + x) / (1 - x) = m / (2 : ℝ) ^ k := by
    dsimp [x]
    field_simp
    ring
  have hm_eq : m = (2 : ℝ) ^ k * ((1 + x) / (1 - x)) := by
    rw [hratio, mul_div_cancel₀ _ hp2.ne']
  have hratio_pos : 0 < (1 + x) / (1 - x) := by
    rw [hratio]
    positivity
  rw [hm_eq, Real.logb_mul hp2.ne' hratio_pos.ne', Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, Real.logb]

private lemma abs_sub_div_add_lt_one {m : ℝ} (hm : 0 < m) (k : ℕ) :
    |(m - (2 : ℝ) ^ k) / (m + (2 : ℝ) ^ k)| < 1 := by
  have hp2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hden : 0 < m + (2 : ℝ) ^ k := by linarith
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

private lemma lt_logb_two_of_pow {m c : ℝ} (k : ℕ) (hm : 0 < m)
    (hc : max ((c - k) * 0.693147) ((c - k) * 0.6931473) <
      2 * (((m - 2 ^ k) / (m + 2 ^ k)) + ((m - 2 ^ k) / (m + 2 ^ k)) ^ 3 / 3 +
        ((m - 2 ^ k) / (m + 2 ^ k)) ^ 5 / 5 + ((m - 2 ^ k) / (m + 2 ^ k)) ^ 7 / 7 -
        |(m - 2 ^ k) / (m + 2 ^ k)| ^ 9 / (1 - ((m - 2 ^ k) / (m + 2 ^ k)) ^ 2))) :
    c < Real.logb 2 m := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hser := (log_div_bounds (abs_sub_div_add_lt_one hm k)).1
  have hmul := (mul_log_two_bounds (c - k)).2
  have hlt : (c - k) * Real.log 2 <
      Real.log ((1 + (m - 2 ^ k) / (m + 2 ^ k)) / (1 - (m - 2 ^ k) / (m + 2 ^ k))) :=
    hmul.trans_lt (hc.trans_le hser)
  rw [logb_two_eq_add_div hm k, ← sub_lt_iff_lt_add', lt_div_iff₀ hlog2_pos]
  exact hlt

private lemma logb_two_lt_of_pow {m c : ℝ} (k : ℕ) (hm : 0 < m)
    (hc : 2 * (((m - 2 ^ k) / (m + 2 ^ k)) + ((m - 2 ^ k) / (m + 2 ^ k)) ^ 3 / 3 +
        ((m - 2 ^ k) / (m + 2 ^ k)) ^ 5 / 5 + ((m - 2 ^ k) / (m + 2 ^ k)) ^ 7 / 7 +
        |(m - 2 ^ k) / (m + 2 ^ k)| ^ 9 / (1 - ((m - 2 ^ k) / (m + 2 ^ k)) ^ 2)) <
      min ((c - k) * 0.693147) ((c - k) * 0.6931473)) :
    Real.logb 2 m < c := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hser := (log_div_bounds (abs_sub_div_add_lt_one hm k)).2
  have hmul := (mul_log_two_bounds (c - k)).1
  have hlt : Real.log ((1 + (m - 2 ^ k) / (m + 2 ^ k)) / (1 - (m - 2 ^ k) / (m + 2 ^ k))) <
      (c - k) * Real.log 2 :=
    hser.trans_lt (hc.trans_le hmul)
  rw [logb_two_eq_add_div hm k, ← lt_sub_iff_add_lt', div_lt_iff₀ hlog2_pos]
  exact hlt

/-- Explicit two-sided rational bounds on $\log_2 p$ for all odd primes
$p \in \{3, 5, 7, 11, 13, 17, 19, 23\}$. -/
theorem logb_two_prime_bounds :
    (1.58495 < Real.logb 2 3 ∧ Real.logb 2 3 < 1.58497) ∧
    (2.32192 < Real.logb 2 5 ∧ Real.logb 2 5 < 2.32194) ∧
    (2.80734 < Real.logb 2 7 ∧ Real.logb 2 7 < 2.80736) ∧
    (3.45943 < Real.logb 2 11 ∧ Real.logb 2 11 < 3.45944) ∧
    (3.70043 < Real.logb 2 13 ∧ Real.logb 2 13 < 3.70045) ∧
    (4.08746 < Real.logb 2 17 ∧ Real.logb 2 17 < 4.08747) ∧
    (4.24792 < Real.logb 2 19 ∧ Real.logb 2 19 < 4.24793) ∧
    (4.52356 < Real.logb 2 23 ∧ Real.logb 2 23 < 4.52357) :=
  ⟨⟨lt_logb_two_of_pow 1 (by norm_num) (by norm_num),
      logb_two_lt_of_pow 1 (by norm_num) (by norm_num)⟩,
    ⟨lt_logb_two_of_pow 2 (by norm_num) (by norm_num),
      logb_two_lt_of_pow 2 (by norm_num) (by norm_num)⟩,
    ⟨lt_logb_two_of_pow 3 (by norm_num) (by norm_num),
      logb_two_lt_of_pow 3 (by norm_num) (by norm_num)⟩,
    ⟨lt_logb_two_of_pow 3 (by norm_num) (by norm_num),
      logb_two_lt_of_pow 3 (by norm_num) (by norm_num)⟩,
    ⟨lt_logb_two_of_pow 4 (by norm_num) (by norm_num),
      logb_two_lt_of_pow 4 (by norm_num) (by norm_num)⟩,
    ⟨lt_logb_two_of_pow 4 (by norm_num) (by norm_num),
      logb_two_lt_of_pow 4 (by norm_num) (by norm_num)⟩,
    ⟨lt_logb_two_of_pow 4 (by norm_num) (by norm_num),
      logb_two_lt_of_pow 4 (by norm_num) (by norm_num)⟩,
    ⟨lt_logb_two_of_pow 4 (by norm_num) (by norm_num),
      logb_two_lt_of_pow 4 (by norm_num) (by norm_num)⟩⟩

/-! ### Reusable threshold-monotonicity and rational-power helpers -/

private lemma mul_le_rpow_of_logb_le {p a S r₀ r : ℝ} (hp : 2 ≤ p) (hS : 0 < S) (hr₀ : 0 < r₀)
    (hr : r₀ ≤ r) (hslope : 1 ≤ a * Real.logb 2 p / 4)
    (hlog : Real.logb 2 S ≤ Real.logb 2 r₀ * (a * Real.logb 2 p / 4 - 1)) :
    r * S ≤ p ^ (a * Real.logb 2 r / 4) := by
  have hp0 : 0 < p := by linarith
  have hr0_pos : 0 < r := hr₀.trans_le hr
  rw [← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (mul_pos hr0_pos hS)
    (Real.rpow_pos_of_pos hp0 _)]
  rw [Real.logb_mul hr0_pos.ne' hS.ne', Real.logb_rpow_eq_mul_logb_of_pos hp0]
  have hlog_r : Real.logb 2 r₀ ≤ Real.logb 2 r :=
    Real.logb_le_logb_of_le (by norm_num) hr₀ hr
  have hmul : Real.logb 2 r₀ * (a * Real.logb 2 p / 4 - 1) ≤
      Real.logb 2 r * (a * Real.logb 2 p / 4 - 1) :=
    mul_le_mul_of_nonneg_right hlog_r (by linarith)
  linarith

private lemma mul_le_rpow_of_threshold {p a S r₀ r : ℝ} (hp : 2 ≤ p) (hS : 0 < S) (hr₀ : 0 < r₀)
    (hr : r₀ ≤ r) (hslope : 1 ≤ a * Real.logb 2 p / 4)
    (hbase : r₀ * S ≤ p ^ (a * Real.logb 2 r₀ / 4)) :
    r * S ≤ p ^ (a * Real.logb 2 r / 4) := by
  have hp0 : 0 < p := by linarith
  refine mul_le_rpow_of_logb_le hp hS hr₀ hr hslope ?_
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (mul_pos hr₀ hS)
    (Real.rpow_pos_of_pos hp0 _)).mpr hbase
  rw [Real.logb_mul hr₀.ne' hS.ne', Real.logb_rpow_eq_mul_logb_of_pos hp0] at hlog
  linarith

private lemma div_le_logb_two_of_pow_le {p : ℝ} {m n : ℕ} (hn : 0 < n)
    (hpow : (2 : ℝ) ^ m ≤ p ^ n) :
    (m : ℝ) / (n : ℝ) ≤ Real.logb 2 p := by
  have hn_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog
  rwa [div_le_iff₀ hn_real, mul_comm]

private lemma one_le_div_of_dvd {q r : ℕ} (hr : 0 < r) (hdvd : q ∣ r) :
    1 ≤ r / q ∧ q * (r / q) = r := by
  have hmul : q * (r / q) = r := Nat.mul_div_cancel' hdvd
  refine ⟨?_, hmul⟩
  rcases Nat.eq_zero_or_pos (r / q) with hzero | hpos
  · rw [hzero, mul_zero] at hmul
    omega
  · exact hpos

/-! ### Prime-power subgroup bounds ($a = 1, 2, 3, 4, 5$ and $a \ge 6$) -/

/-- For every prime $p$ and positive multiple $r$ of $p$, $r \cdot S(p, 1) \le p^{\log_2(r) / 4}$
unless $(p = 23 \wedge 1 \le r / p \le 8)$, $(p = 19 \wedge 1 \le r / p \le 3784)$, or
$p \le 17$. -/
theorem mul_subgroupBoundS_one_le_or {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hdvd : p ∣ r) :
    (r : ℝ) * subgroupBoundS p 1 ≤ (p : ℝ) ^ (Real.logb 2 (r : ℝ) / 4) ∨
      (p = 23 ∧ 1 ≤ r / p ∧ r / p ≤ 8) ∨
      (p = 19 ∧ 1 ≤ r / p ∧ r / p ≤ 3784) ∨
      p ≤ 17 := by
  rcases le_or_gt p 17 with hp17 | hp17
  · exact Or.inr (Or.inr (Or.inr hp17))
  obtain ⟨hm1, hmul⟩ := one_le_div_of_dvd hr hdvd
  rcases le_or_gt p 28 with hp28 | hp28
  · interval_cases p
    · exact absurd hp (by decide)
    · rcases le_or_gt (r / 19) 3784 with hm | hm
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hm1, hm⟩))
      · left
        rw [subgroupBoundS_one, Nat.cast_ofNat]
        have hr0 : (71915 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 71915 ≤ r)
        have hp19 : 4.247927 < Real.logb 2 (19 : ℝ) :=
          lt_logb_two_of_pow 4 (by norm_num) (by norm_num)
        have hr_lb : 16.134005 < Real.logb 2 (71915 : ℝ) :=
          lt_logb_two_of_pow 16 (by norm_num) (by norm_num)
        simpa only [one_mul] using mul_le_rpow_of_logb_le (p := 19) (a := 1) (S := 2)
          (r₀ := 71915) (by norm_num) (by norm_num) (by norm_num) hr0 (by linarith)
          (by rw [Real.logb_self_eq_one (by norm_num)]; nlinarith)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rcases le_or_gt (r / 23) 8 with hm | hm
      · exact Or.inr (Or.inl ⟨rfl, hm1, hm⟩)
      · left
        rw [subgroupBoundS_one, Nat.cast_ofNat]
        have hr0 : (207 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 207 ≤ r)
        have hp23 := logb_two_prime_bounds.2.2.2.2.2.2.2.1
        have hr_lb : 7.693 < Real.logb 2 (207 : ℝ) :=
          lt_logb_two_of_pow 8 (by norm_num) (by norm_num)
        simpa only [one_mul] using mul_le_rpow_of_logb_le (p := 23) (a := 1) (S := 2)
          (r₀ := 207) (by norm_num) (by norm_num) (by norm_num) hr0 (by linarith)
          (by rw [Real.logb_self_eq_one (by norm_num)]; nlinarith)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  · left
    rw [subgroupBoundS_one]
    have hp29 : (29 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp28
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpr : (p : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr hdvd
    have hlogp : (34 : ℝ) / 7 ≤ Real.logb 2 (p : ℝ) := by
      refine div_le_logb_two_of_pow_le (by decide) ?_
      calc (2 : ℝ) ^ 34 ≤ (29 : ℝ) ^ 7 := by norm_num
        _ ≤ (p : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hp29 7
    have hbase : (p : ℝ) * 2 ≤ (p : ℝ) ^ (1 * Real.logb 2 (p : ℝ) / 4) := by
      have h14 : ((p : ℝ) * 2) ^ 14 ≤ ((p : ℝ) ^ ((17 : ℝ) / 14)) ^ 14 := by
        rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((17 : ℝ) / 14)) 14, ← Real.rpow_mul hp0.le]
        have hexp : (17 : ℝ) / 14 * (14 : ℕ) = (17 : ℕ) := by norm_num
        rw [hexp, Real.rpow_natCast]
        have h2_14 : (2 : ℝ) ^ 14 ≤ (p : ℝ) ^ 3 := by
          calc (2 : ℝ) ^ 14 ≤ (29 : ℝ) ^ 3 := by norm_num
            _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp29 3
        calc (p : ℝ) ^ 14 * 2 ^ 14 ≤ (p : ℝ) ^ 14 * (p : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left h2_14 (by positivity)
          _ = (p : ℝ) ^ 17 := by ring
      have hle1 : (p : ℝ) * 2 ≤ (p : ℝ) ^ ((17 : ℝ) / 14) :=
        le_of_pow_le_pow_left₀ (by decide : 14 ≠ 0) (by positivity) h14
      exact hle1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    simpa only [one_mul] using mul_le_rpow_of_threshold (by linarith) (by norm_num) hp0 hpr
      (by linarith) hbase

/-- For every prime $p$ and positive multiple $r$ of $p^2$,
$r \cdot S(p, 2) \le p^{2 \log_2(r) / 4}$ unless $(p = 7 \wedge 1 \le r / p^2 \le 6)$,
$(p = 5 \wedge 1 \le r / p^2 \le 16314)$, or $p \in \{2, 3\}$. -/
theorem mul_subgroupBoundS_two_le_or {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hdvd : p ^ 2 ∣ r) :
    (r : ℝ) * subgroupBoundS p 2 ≤ (p : ℝ) ^ (2 * Real.logb 2 (r : ℝ) / 4) ∨
      (p = 7 ∧ 1 ≤ r / p ^ 2 ∧ r / p ^ 2 ≤ 6) ∨
      (p = 5 ∧ 1 ≤ r / p ^ 2 ∧ r / p ^ 2 ≤ 16314) ∨
      p ∈ ({2, 3} : Finset ℕ) := by
  have hp2 := hp.two_le
  rcases le_or_gt p 3 with hp3 | hp3
  · right; right; right
    interval_cases p <;> decide
  obtain ⟨hm1, hmul⟩ := one_le_div_of_dvd hr hdvd
  rcases le_or_gt p 10 with hp10 | hp10
  · interval_cases p
    · exact absurd hp (by decide)
    · rcases le_or_gt (r / 5 ^ 2) 16314 with hm | hm
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hm1, hm⟩))
      · left
        rw [subgroupBoundS_two, Nat.cast_ofNat]
        have hr0 : (407875 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 407875 ≤ r)
        have hp5 : 2.321928 < Real.logb 2 (5 : ℝ) :=
          lt_logb_two_of_pow 2 (by norm_num) (by norm_num)
        have hr_lb : 18.637767 < Real.logb 2 (407875 : ℝ) :=
          lt_logb_two_of_pow 19 (by norm_num) (by norm_num)
        have hS : ((5 : ℝ) + 3) = 8 := by norm_num
        rw [hS]
        refine mul_le_rpow_of_logb_le (a := 2) (by norm_num) (by norm_num) (by norm_num) hr0
          (by linarith) ?_
        have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
          have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
        rw [hlog8]
        nlinarith
    · exact absurd hp (by decide)
    · rcases le_or_gt (r / 7 ^ 2) 6 with hm | hm
      · exact Or.inr (Or.inl ⟨rfl, hm1, hm⟩)
      · left
        rw [subgroupBoundS_two, Nat.cast_ofNat]
        have hr0 : (343 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 343 ≤ r)
        have hp7 := logb_two_prime_bounds.2.2.1.1
        have hr_lb : 8.422 < Real.logb 2 (343 : ℝ) :=
          lt_logb_two_of_pow 8 (by norm_num) (by norm_num)
        have hS : ((7 : ℝ) + 3) = 10 := by norm_num
        have hlog10 : Real.logb 2 (10 : ℝ) < 3.322 :=
          logb_two_lt_of_pow 3 (by norm_num) (by norm_num)
        rw [hS]
        refine mul_le_rpow_of_logb_le (a := 2) (by norm_num) (by norm_num) (by norm_num) hr0
          (by linarith) ?_
        nlinarith
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
  · left
    rw [subgroupBoundS_two]
    have hp11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp10
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpr : ((p : ℝ) ^ 2) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr hdvd
    have hlogp : (10 : ℝ) / 3 ≤ Real.logb 2 (p : ℝ) := by
      refine div_le_logb_two_of_pow_le (by decide) ?_
      calc (2 : ℝ) ^ 10 ≤ (11 : ℝ) ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp11 3
    refine mul_le_rpow_of_threshold (a := 2) (by linarith) (by positivity) (by positivity) hpr
      (by linarith) ?_
    have h3 : ((p : ℝ) ^ 2 * ((p : ℝ) + 3)) ^ 3 ≤ ((p : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((10 : ℝ) / 3)) 3, ← Real.rpow_mul hp0.le]
      have hexp : (10 : ℝ) / 3 * (3 : ℕ) = (10 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      let d : ℝ := (p : ℝ) - 11
      have hd : 0 ≤ d := by dsimp [d]; linarith
      have hp_eq : (p : ℝ) = d + 11 := by dsimp [d]; ring
      have hpoly : ((p : ℝ) + 3) ^ 3 ≤ (p : ℝ) ^ 4 := by
        rw [hp_eq]
        have hdiff : (d + 11) ^ 4 - (d + 11 + 3) ^ 3 =
            d ^ 4 + 43 * d ^ 3 + 684 * d ^ 2 + 4736 * d + 11897 := by ring
        linarith [show 0 ≤ d ^ 4 + 43 * d ^ 3 + 684 * d ^ 2 + 4736 * d + 11897 by positivity]
      calc ((p : ℝ) ^ 2) ^ 3 * ((p : ℝ) + 3) ^ 3
          ≤ ((p : ℝ) ^ 2) ^ 3 * (p : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = (p : ℝ) ^ 10 := by ring
    have hle1 : (p : ℝ) ^ 2 * ((p : ℝ) + 3) ≤ (p : ℝ) ^ ((10 : ℝ) / 3) :=
      le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h3
    refine hle1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
    rw [Real.logb_pow]
    linarith

/-- For every prime $p$ and positive multiple $r$ of $p^3$,
$r \cdot S(p, 3) \le p^{3 \log_2(r) / 4}$ unless $(p = 5 \wedge 1 \le r / p^3 \le 2)$ or
$p \in \{2, 3\}$. -/
theorem mul_subgroupBoundS_three_le_or {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hdvd : p ^ 3 ∣ r) :
    (r : ℝ) * subgroupBoundS p 3 ≤ (p : ℝ) ^ (3 * Real.logb 2 (r : ℝ) / 4) ∨
      (p = 5 ∧ 1 ≤ r / p ^ 3 ∧ r / p ^ 3 ≤ 2) ∨
      p ∈ ({2, 3} : Finset ℕ) := by
  have hp2 := hp.two_le
  rcases le_or_gt p 3 with hp3 | hp3
  · right; right
    interval_cases p <;> decide
  obtain ⟨hm1, hmul⟩ := one_le_div_of_dvd hr hdvd
  rcases le_or_gt p 6 with hp6 | hp6
  · interval_cases p
    · exact absurd hp (by decide)
    · rcases le_or_gt (r / 5 ^ 3) 2 with hm | hm
      · exact Or.inr (Or.inl ⟨rfl, hm1, hm⟩)
      · left
        rw [subgroupBoundS_three, Nat.cast_ofNat]
        have hr0 : (375 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 375 ≤ r)
        have hp5 := logb_two_prime_bounds.2.1.1
        have hr_lb : 8.55 < Real.logb 2 (375 : ℝ) :=
          lt_logb_two_of_pow 8 (by norm_num) (by norm_num)
        have hS : (2 * (5 : ℝ) ^ 2 + 2 * (5 : ℝ) + 4) = 64 := by norm_num
        rw [hS]
        refine mul_le_rpow_of_logb_le (a := 3) (by norm_num) (by norm_num) (by norm_num) hr0
          (by linarith) ?_
        have hlog64 : Real.logb 2 (64 : ℝ) = 6 := by
          have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
          rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
        rw [hlog64]
        nlinarith
    · exact absurd hp (by decide)
  · left
    rw [subgroupBoundS_three]
    have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp6
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpr : ((p : ℝ) ^ 3) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr hdvd
    have hlogp : (8 : ℝ) / 3 ≤ Real.logb 2 (p : ℝ) := by
      refine div_le_logb_two_of_pow_le (by decide) ?_
      calc (2 : ℝ) ^ 8 ≤ (7 : ℝ) ^ 3 := by norm_num
        _ ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp7 3
    refine mul_le_rpow_of_threshold (a := 3) (by linarith) (by positivity) (by positivity) hpr
      (by linarith) ?_
    let d : ℝ := (p : ℝ) - 7
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have hp_eq : (p : ℝ) = d + 7 := by dsimp [d]; ring
    have hpoly : 2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) + 4 ≤ (p : ℝ) ^ 3 := by
      rw [hp_eq]
      have hdiff : (d + 7) ^ 3 - (2 * (d + 7) ^ 2 + 2 * (d + 7) + 4) =
          d ^ 3 + 19 * d ^ 2 + 117 * d + 227 := by ring
      linarith [show 0 ≤ d ^ 3 + 19 * d ^ 2 + 117 * d + 227 by positivity]
    calc (p : ℝ) ^ 3 * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) + 4)
        ≤ (p : ℝ) ^ 3 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (p : ℝ) ^ ((6 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
      _ ≤ (p : ℝ) ^ (3 * Real.logb 2 ((p : ℝ) ^ 3) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          rw [Real.logb_pow]
          norm_num at *
          linarith

/-- For every prime $p$ and positive multiple $r$ of $p^4$ with $\gcd(p, r / p^4) = 1$,
$r \cdot S(p, 4) \le p^{4 \log_2(r) / 4}$ unless $(p = 3 \wedge 1 \le r / p^4 \le 116)$ or
$p = 2$. -/
theorem mul_subgroupBoundS_four_le_or {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hdvd : p ^ 4 ∣ r)
    (hcop : p.Coprime (r / p ^ 4)) :
    (r : ℝ) * subgroupBoundS p 4 ≤ (p : ℝ) ^ (4 * Real.logb 2 (r : ℝ) / 4) ∨
      (p = 3 ∧ 1 ≤ r / p ^ 4 ∧ r / p ^ 4 ≤ 116) ∨
      p = 2 := by
  have hp2 := hp.two_le
  obtain ⟨hm1, hmul⟩ := one_le_div_of_dvd hr hdvd
  rcases le_or_gt p 4 with hp4 | hp4
  · interval_cases p
    · exact Or.inr (Or.inr rfl)
    · rcases le_or_gt (r / 3 ^ 4) 116 with hm | hm
      · exact Or.inr (Or.inl ⟨rfl, hm1, hm⟩)
      · have hm' : 117 ≤ r / 3 ^ 4 := hm
        rcases eq_or_lt_of_le hm' with heq | hgt
        · rw [← heq] at hcop
          exact absurd hcop (by decide)
        · left
          rw [subgroupBoundS_four, Nat.cast_ofNat]
          have hr0 : (9558 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 9558 ≤ r)
          have hp3 := logb_two_prime_bounds.1.1
          have hr_lb : 13.222 < Real.logb 2 (9558 : ℝ) :=
            lt_logb_two_of_pow 13 (by norm_num) (by norm_num)
          have hS :
              ((3 : ℝ) ^ 4 + 3 * (3 : ℝ) ^ 3 + 4 * (3 : ℝ) ^ 2 + 3 * (3 : ℝ) + 5) = 212 := by
            norm_num
          have hlog212 : Real.logb 2 (212 : ℝ) < 7.728 :=
            logb_two_lt_of_pow 8 (by norm_num) (by norm_num)
          rw [hS]
          refine mul_le_rpow_of_logb_le (a := 4) (by norm_num) (by norm_num) (by norm_num) hr0
            (by linarith) ?_
          nlinarith
    · exact absurd hp (by decide)
  · left
    rw [subgroupBoundS_four]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpr : ((p : ℝ) ^ 4) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr hdvd
    have hlogp : (9 : ℝ) / 4 ≤ Real.logb 2 (p : ℝ) := by
      refine div_le_logb_two_of_pow_le (by decide) ?_
      calc (2 : ℝ) ^ 9 ≤ (5 : ℝ) ^ 4 := by norm_num
        _ ≤ (p : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hp5 4
    refine mul_le_rpow_of_threshold (a := 4) (by linarith) (by positivity) (by positivity) hpr
      (by linarith) ?_
    let d : ℝ := (p : ℝ) - 5
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have hp_eq : (p : ℝ) = d + 5 := by dsimp [d]; ring
    have hpoly : (p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 3 * (p : ℝ) + 5 ≤
        (p : ℝ) ^ 5 := by
      rw [hp_eq]
      have hdiff : (d + 5) ^ 5 -
            ((d + 5) ^ 4 + 3 * (d + 5) ^ 3 + 4 * (d + 5) ^ 2 + 3 * (d + 5) + 5) =
          d ^ 5 + 24 * d ^ 4 + 227 * d ^ 3 + 1051 * d ^ 2 + 2357 * d + 2005 := by ring
      linarith [show 0 ≤ d ^ 5 + 24 * d ^ 4 + 227 * d ^ 3 + 1051 * d ^ 2 + 2357 * d + 2005 by
        positivity]
    calc (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 + 3 * (p : ℝ) ^ 3 + 4 * (p : ℝ) ^ 2 + 3 * (p : ℝ) + 5)
        ≤ (p : ℝ) ^ 4 * (p : ℝ) ^ 5 := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (p : ℝ) ^ ((9 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
      _ ≤ (p : ℝ) ^ (4 * Real.logb 2 ((p : ℝ) ^ 4) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          rw [Real.logb_pow]
          norm_num at *
          linarith

/-- For every prime $p$ and positive multiple $r$ of $p^5$ with $\gcd(p, r / p^5) = 1$,
$r \cdot S(p, 5) \le p^{5 \log_2(r) / 4}$ unless $(p = 3 \wedge 1 \le r / p^5 \le 11)$ or
$p = 2$. -/
theorem mul_subgroupBoundS_five_le_or {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hdvd : p ^ 5 ∣ r)
    (hcop : p.Coprime (r / p ^ 5)) :
    (r : ℝ) * subgroupBoundS p 5 ≤ (p : ℝ) ^ (5 * Real.logb 2 (r : ℝ) / 4) ∨
      (p = 3 ∧ 1 ≤ r / p ^ 5 ∧ r / p ^ 5 ≤ 11) ∨
      p = 2 := by
  have hp2 := hp.two_le
  obtain ⟨hm1, hmul⟩ := one_le_div_of_dvd hr hdvd
  rcases le_or_gt p 4 with hp4 | hp4
  · interval_cases p
    · exact Or.inr (Or.inr rfl)
    · rcases le_or_gt (r / 3 ^ 5) 11 with hm | hm
      · exact Or.inr (Or.inl ⟨rfl, hm1, hm⟩)
      · have hm' : 12 ≤ r / 3 ^ 5 := hm
        rcases eq_or_lt_of_le hm' with heq | hgt
        · rw [← heq] at hcop
          exact absurd hcop (by decide)
        · left
          rw [subgroupBoundS_five, Nat.cast_ofNat]
          have hr0 : (3159 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 3159 ≤ r)
          have hp3 := logb_two_prime_bounds.1.1
          have hr_lb : 11.625 < Real.logb 2 (3159 : ℝ) :=
            lt_logb_two_of_pow 12 (by norm_num) (by norm_num)
          have hS : (2 * (3 : ℝ) ^ 6 + 2 * (3 : ℝ) ^ 5 + 6 * (3 : ℝ) ^ 4 + 6 * (3 : ℝ) ^ 3 +
              6 * (3 : ℝ) ^ 2 + 4 * (3 : ℝ) + 6) = 2664 := by norm_num
          have hlog2664 : Real.logb 2 (2664 : ℝ) < 11.38 :=
            logb_two_lt_of_pow 11 (by norm_num) (by norm_num)
          rw [hS]
          refine mul_le_rpow_of_logb_le (a := 5) (by norm_num) (by norm_num) (by norm_num) hr0
            (by linarith) ?_
          nlinarith
    · exact absurd hp (by decide)
  · left
    rw [subgroupBoundS_five]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hpr : ((p : ℝ) ^ 5) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr hdvd
    have hlogp : (2 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
      have h := div_le_logb_two_of_pow_le (p := (p : ℝ)) (n := 1) (m := 2) (by decide)
        (by linarith)
      norm_num at h
      exact h
    refine mul_le_rpow_of_threshold (a := 5) (by linarith) (by positivity) (by positivity) hpr
      (by linarith) ?_
    let d : ℝ := (p : ℝ) - 5
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have hp_eq : (p : ℝ) = d + 5 := by dsimp [d]; ring
    have hpoly : 2 * (p : ℝ) ^ 6 + 2 * (p : ℝ) ^ 5 + 6 * (p : ℝ) ^ 4 + 6 * (p : ℝ) ^ 3 +
        6 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 6 ≤ (p : ℝ) ^ 7 := by
      rw [hp_eq]
      have hdiff : (d + 5) ^ 7 -
            (2 * (d + 5) ^ 6 + 2 * (d + 5) ^ 5 + 6 * (d + 5) ^ 4 + 6 * (d + 5) ^ 3 +
              6 * (d + 5) ^ 2 + 4 * (d + 5) + 6) =
          d ^ 7 + 33 * d ^ 6 + 463 * d ^ 5 + 3569 * d ^ 4 + 16249 * d ^ 3 +
            43379 * d ^ 2 + 62111 * d + 35949 := by ring
      linarith [show 0 ≤ d ^ 7 + 33 * d ^ 6 + 463 * d ^ 5 + 3569 * d ^ 4 + 16249 * d ^ 3 +
        43379 * d ^ 2 + 62111 * d + 35949 by positivity]
    calc (p : ℝ) ^ 5 * (2 * (p : ℝ) ^ 6 + 2 * (p : ℝ) ^ 5 + 6 * (p : ℝ) ^ 4 +
          6 * (p : ℝ) ^ 3 + 6 * (p : ℝ) ^ 2 + 4 * (p : ℝ) + 6)
        ≤ (p : ℝ) ^ 5 * (p : ℝ) ^ 7 := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (p : ℝ) ^ ((12 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
      _ ≤ (p : ℝ) ^ (5 * Real.logb 2 ((p : ℝ) ^ 5) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          rw [Real.logb_pow]
          norm_num at *
          linarith

/-- For every prime $p$, integer $a \ge 6$, and positive multiple $r$ of $p^a$,
$r \cdot S(p, a) \le p^{a \log_2(r) / 4}$ unless $(p = 3 \wedge r \in \{729, 1458, 2187, 2916\})$
or $p = 2$. -/
theorem mul_subgroupBoundS_of_six_le_or {p a r : ℕ} (hp : p.Prime) (ha : 6 ≤ a) (hr : 0 < r)
    (hdvd : p ^ a ∣ r) :
    (r : ℝ) * subgroupBoundS p a ≤ (p : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) ∨
      (p = 3 ∧ r ∈ ({729, 1458, 2187, 2916} : Finset ℕ)) ∨
      p = 2 := by
  have hp2 := hp.two_le
  obtain ⟨hm1, hmul⟩ := one_le_div_of_dvd hr hdvd
  rcases le_or_gt p 4 with hp4 | hp4
  · interval_cases p
    · exact Or.inr (Or.inr rfl)
    · have hc3 : subgroupBoundConst 3 ≤ 4 := subgroupBoundConst_three_lt_four.le
      have hS_le : subgroupBoundS 3 a ≤ 4 * (3 : ℝ) ^ ((a : ℝ) ^ 2 / 4) := by
        rw [subgroupBoundS_of_six_le ha, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right hc3 (by positivity)
      have hlogS : ∀ b : ℝ, Real.logb 2 (4 * (3 : ℝ) ^ (b ^ 2 / 4)) =
          2 + (b ^ 2 / 4) * Real.logb 2 3 := by
        intro b
        have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          norm_num
        rw [Real.logb_mul (by norm_num) (by positivity), hlog4,
          Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]
      obtain ⟨hp3_lo, hp3_hi⟩ := logb_two_prime_bounds.1
      rcases le_or_gt a 7 with ha7 | ha7
      · interval_cases a
        · rcases le_or_gt (r / 3 ^ 6) 4 with hm4 | hm4
          · right; left
            refine ⟨rfl, ?_⟩
            have hm_cases : r / 3 ^ 6 = 1 ∨ r / 3 ^ 6 = 2 ∨ r / 3 ^ 6 = 3 ∨ r / 3 ^ 6 = 4 := by
              omega
            rcases hm_cases with h | h | h | h <;>
              · have hr_eq : r = 729 * (r / 3 ^ 6) := by omega
                rw [h] at hr_eq
                subst hr_eq
                decide
          · left
            refine (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans ?_
            rw [Nat.cast_ofNat, Nat.cast_ofNat]
            have hr0 : (3645 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 3645 ≤ r)
            have hr_lb : 11.83 < Real.logb 2 (3645 : ℝ) :=
              lt_logb_two_of_pow 12 (by norm_num) (by norm_num)
            refine mul_le_rpow_of_logb_le (a := 6) (by norm_num) (by positivity) (by norm_num) hr0
              (by linarith) ?_
            rw [hlogS 6]
            nlinarith
        · rcases le_or_gt (r / 3 ^ 7) 1 with hm1' | hm1'
          · right; left
            have hr_eq : r = 2187 := by omega
            subst hr_eq
            exact ⟨rfl, by decide⟩
          · left
            refine (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans ?_
            rw [Nat.cast_ofNat, Nat.cast_ofNat]
            have hr0 : (4374 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 4374 ≤ r)
            have hr_lb : 12.09 < Real.logb 2 (4374 : ℝ) :=
              lt_logb_two_of_pow 12 (by norm_num) (by norm_num)
            refine mul_le_rpow_of_logb_le (a := 7) (by norm_num) (by positivity) (by norm_num) hr0
              (by linarith) ?_
            rw [hlogS 7]
            nlinarith
      · left
        refine (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans ?_
        rw [Nat.cast_ofNat]
        have ha8 : (8 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha7
        have hpr : ((3 : ℝ) ^ a) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr hdvd
        refine mul_le_rpow_of_logb_le (a := (a : ℝ)) (by norm_num) (by positivity) (by positivity)
          hpr (by nlinarith) ?_
        rw [hlogS (a : ℝ), Real.logb_pow]
        have hquad : 4 * (a : ℝ) + 5.4 ≤ (a : ℝ) ^ 2 * (Real.logb 2 3 - 1) := by
          have ha_sq : 16 * (a : ℝ) - 64 ≤ (a : ℝ) ^ 2 := by
            nlinarith [sq_nonneg ((a : ℝ) - 8)]
          have hstep1 : 0.58495 * (a : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 * (Real.logb 2 3 - 1) := by nlinarith
          linarith
        nlinarith
    · exact absurd hp (by decide)
  · left
    rw [subgroupBoundS_of_six_le ha]
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have ha6 : (6 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hc_le : subgroupBoundConst p ≤ 4 :=
      (subgroupBoundConst_anti (by decide : 2 ≤ 3) (by omega : 3 ≤ p)).trans
        subgroupBoundConst_three_lt_four.le
    have hS_le : subgroupBoundConst p * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4) ≤
        4 * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right hc_le (by positivity)
    refine (mul_le_mul_of_nonneg_left hS_le (by positivity)).trans ?_
    have hpr : ((p : ℝ) ^ a) ≤ (r : ℝ) := by exact_mod_cast Nat.le_of_dvd hr hdvd
    have hlogp : (2 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
      have h := div_le_logb_two_of_pow_le (p := (p : ℝ)) (n := 1) (m := 2) (by decide)
        (by linarith)
      norm_num at h
      exact h
    refine mul_le_rpow_of_threshold (a := (a : ℝ)) (by linarith) (by positivity) (by positivity)
      hpr (by nlinarith) ?_
    have h4_le : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    calc (p : ℝ) ^ a * (4 * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4))
        ≤ (p : ℝ) ^ a * ((p : ℝ) ^ 2 * (p : ℝ) ^ ((a : ℝ) ^ 2 / 4)) := by
          gcongr
      _ = (p : ℝ) ^ ((a : ℝ) + 2 + (a : ℝ) ^ 2 / 4) := by
          rw [← mul_assoc, ← pow_add, ← Real.rpow_natCast (p : ℝ) (a + 2), ← Real.rpow_add hp0]
          push_cast
          ring_nf
      _ ≤ (p : ℝ) ^ ((a : ℝ) * Real.logb 2 ((p : ℝ) ^ a) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          rw [Real.logb_pow]
          nlinarith

/-- Counterexample refuting the $a \ge 6$ prime-power upper bound when `subgroupBoundS` is replaced
by the literally printed formula `literalSubgroupBoundS` ($c(p) p^{a^2 / 2}$): at
$(p, a, r) = (5, 6, 5^6)$, $p$ is prime, $a \ge 6$, $r > 0$, $p^a \mid r$, and
$\gcd(p, r / p^a) = 1$, yet none of the three disjuncts holds. -/
theorem not_mul_literalSubgroupBoundS_of_six_le_or :
    ∃ p a r : ℕ, p.Prime ∧ 6 ≤ a ∧ 0 < r ∧ p ^ a ∣ r ∧ p.Coprime (r / p ^ a) ∧
      ¬ ((r : ℝ) * literalSubgroupBoundS p a ≤ (p : ℝ) ^ ((a : ℝ) * Real.logb 2 (r : ℝ) / 4) ∨
        (p = 3 ∧ r ∈ ({729, 1458, 2187, 2916} : Finset ℕ)) ∨
        p = 2) := by
  refine ⟨5, 6, 5 ^ 6, by decide, by decide, by decide, dvd_rfl, by decide, ?_⟩
  rintro (hle | ⟨h3, -⟩ | h2)
  · rw [literalSubgroupBoundS_of_six_le (by decide), subgroupBoundConst_def] at hle
    have hc5 : 1 < qBinomConst (5 : ℝ) := one_lt_qBinomConst (by norm_num)
    have hexp_lhs : ((6 : ℕ) : ℝ) ^ 2 / 2 = ((18 : ℕ) : ℝ) := by norm_num
    rw [hexp_lhs, Real.rpow_natCast] at hle
    have hlhs_gt : (5 : ℝ) ^ 24 <
        ((5 ^ 6 : ℕ) : ℝ) * (2.129 * qBinomConst (5 : ℝ) * ((5 : ℕ) : ℝ) ^ 18) := by
      push_cast
      nlinarith [show (0 : ℝ) < (5 : ℝ) ^ 24 by positivity]
    have hlog5_lt : Real.logb 2 (5 : ℝ) < 2.5 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
      have hsq : (5 : ℝ) ^ 2 < ((2 : ℝ) ^ (2.5 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hrhs_le : ((5 : ℕ) : ℝ) ^ (((6 : ℕ) : ℝ) * Real.logb 2 ((5 ^ 6 : ℕ) : ℝ) / 4) ≤
        (5 : ℝ) ^ ((24 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Real.logb_pow]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      norm_num at *
      linarith
    rw [Real.rpow_natCast] at hrhs_le
    linarith
  · omega
  · omega

/-! ### Prime-sum and Burnside-complement step inequalities -/

private lemma sum_one_sub_logb_div_four_le_erase_seventeen {s t : Finset ℕ}
    (hsub : s.erase 17 ⊆ t) (ht : ∀ p ∈ t, 1 ≤ p ∧ p ≤ 16) :
    ∑ p ∈ s, (1 - Real.logb 2 (p : ℝ) / 4) ≤ ∑ p ∈ t, (1 - Real.logb 2 (p : ℝ) / 4) := by
  have h17 : 4 < Real.logb 2 17 := by linarith [logb_two_prime_bounds.2.2.2.2.2.1.1]
  have herase_le :
      ∑ p ∈ s, (1 - Real.logb 2 (p : ℝ) / 4) ≤
        ∑ p ∈ s.erase 17, (1 - Real.logb 2 (p : ℝ) / 4) := by
    by_cases hmem : 17 ∈ s
    · rw [← Finset.add_sum_erase s _ hmem, Nat.cast_ofNat]
      linarith
    · rw [Finset.erase_eq_of_notMem hmem]
  refine herase_le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ ?_)
  obtain ⟨hp1, hp16⟩ := ht p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_le : (p : ℝ) ≤ 16 := by exact_mod_cast hp16
  have hlog_le : Real.logb 2 (p : ℝ) ≤ 4 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    calc Real.logb 2 (p : ℝ) ≤ Real.logb 2 16 :=
        Real.logb_le_logb_of_le (by norm_num) hp_pos hp_le
      _ = 4 := by rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  linarith

/-- For every subset $s \subseteq \{3, 5, 7, 11, 13, 17\}$,
$\sum_{p \in s} (1 - \log_2(p) / 4) \le 1.5315$. -/
theorem sum_one_sub_logb_div_four_le {s : Finset ℕ} (hs : s ⊆ {3, 5, 7, 11, 13, 17}) :
    ∑ p ∈ s, (1 - Real.logb 2 (p : ℝ) / 4) ≤ 1.5315 := by
  obtain ⟨⟨h3, -⟩, ⟨h5, -⟩, ⟨h7, -⟩, ⟨h11, -⟩, ⟨h13, -⟩, -⟩ := logb_two_prime_bounds
  have hsub : s.erase 17 ⊆ ({3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    have hp_ne : p ≠ 17 := (Finset.mem_erase.mp hp).1
    have hp_in := hs (Finset.mem_erase.mp hp).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in ⊢
    omega
  refine (sum_one_sub_logb_div_four_le_erase_seventeen hsub ?_).trans ?_
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · simp only [Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 7, 11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (11 : ℕ) ∉ ({13} : Finset ℕ)),
      Finset.sum_singleton, Nat.cast_ofNat]
    linarith

/-- Sharp $3$-free prime-sum bound: for every subset $s \subseteq \{5, 7, 11, 13, 17\}$,
$\sum_{p \in s} (1 - \log_2(p) / 4) \le 0.92772$. -/
theorem sum_one_sub_logb_div_four_le_three_free {s : Finset ℕ} (hs : s ⊆ {5, 7, 11, 13, 17}) :
    ∑ p ∈ s, (1 - Real.logb 2 (p : ℝ) / 4) ≤ 0.92772 := by
  obtain ⟨-, ⟨h5, -⟩, ⟨h7, -⟩, ⟨h11, -⟩, ⟨h13, -⟩, -⟩ := logb_two_prime_bounds
  have hsub : s.erase 17 ⊆ ({5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    have hp_ne : p ≠ 17 := (Finset.mem_erase.mp hp).1
    have hp_in := hs (Finset.mem_erase.mp hp).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in ⊢
    omega
  refine (sum_one_sub_logb_div_four_le_erase_seventeen hsub ?_).trans ?_
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  · simp only [Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({11, 13} : Finset ℕ)),
      Finset.sum_insert (by decide : (11 : ℕ) ∉ ({13} : Finset ℕ)),
      Finset.sum_singleton, Nat.cast_ofNat]
    linarith

/-- Rounded $3$-free prime-sum bound: for every subset $s \subseteq \{5, 7, 11, 13, 17\}$,
$\sum_{p \in s} (1 - \log_2(p) / 4) \le 0.9278$. -/
theorem sum_one_sub_logb_div_four_le_09278 {s : Finset ℕ} (hs : s ⊆ {5, 7, 11, 13, 17}) :
    ∑ p ∈ s, (1 - Real.logb 2 (p : ℝ) / 4) ≤ 0.9278 :=
  (sum_one_sub_logb_div_four_le_three_free hs).trans (by norm_num)

private lemma burnside_step_general {q m : ℕ} {c ε₁ ε₂ : ℝ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (hc : 1 ≤ c) (hslope : 1 ≤ Real.logb 2 (q : ℝ) / 2 + ε₂ - ε₁)
    (hinter : Real.logb 2 (1 + c) ≤ Real.logb 2 (q : ℝ) * (Real.logb 2 (q : ℝ) / 4 + ε₂)) :
    (m : ℝ) ^ (Real.logb 2 (m : ℝ) / 4 + ε₁) * (1 + c * (m : ℝ)) ≤
      ((q * m : ℕ) : ℝ) ^ (Real.logb 2 ((q * m : ℕ) : ℝ) / 4 + ε₂) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have h1cm_le : 1 + c * (m : ℝ) ≤ (1 + c) * (m : ℝ) := by nlinarith
  have hlhs_step : (m : ℝ) ^ (Real.logb 2 (m : ℝ) / 4 + ε₁) * (1 + c * (m : ℝ)) ≤
      (m : ℝ) ^ (Real.logb 2 (m : ℝ) / 4 + ε₁) * ((1 + c) * (m : ℝ)) :=
    mul_le_mul_of_nonneg_left h1cm_le (Real.rpow_nonneg hm0.le _)
  refine hlhs_step.trans ?_
  push_cast
  rw [← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
    (Real.rpow_pos_of_pos (mul_pos hq0 hm0) _)]
  rw [Real.logb_mul (Real.rpow_pos_of_pos hm0 _).ne' (by positivity),
    Real.logb_mul (by positivity) hm0.ne', Real.logb_rpow_eq_mul_logb_of_pos hm0,
    Real.logb_rpow_eq_mul_logb_of_pos (mul_pos hq0 hm0), Real.logb_mul hq0.ne' hm0.ne']
  have hlogm_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hm_real
  nlinarith

/-- Burnside $p$-complement inductive step inequality for $p \in \{5, 7, 11, 13, 17\}$, $m \ge 1$,
and $\varepsilon \ge 0.9278$:
$m^{\log_2(m) / 4 + \varepsilon} (1 + m) \le (p m)^{\log_2(p m) / 4 + \varepsilon}$. -/
theorem burnside_step_rpow_le {p m : ℕ} (hp : p ∈ ({5, 7, 11, 13, 17} : Finset ℕ)) (hm : 1 ≤ m)
    {ε : ℝ} (hε : 0.9278 ≤ ε) :
    (m : ℝ) ^ (Real.logb 2 (m : ℝ) / 4 + ε) * (1 + (m : ℝ)) ≤
      ((p * m : ℕ) : ℝ) ^ (Real.logb 2 ((p * m : ℕ) : ℝ) / 4 + ε) := by
  have hp4 : 4 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  have hp_real : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp4
  have hlogp : (2 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    calc (2 : ℝ) = Real.logb 2 4 := by
          rw [h4, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (p : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hp_real
  simpa only [one_mul] using burnside_step_general (c := 1) (by omega) hm le_rfl (by linarith)
    (by
      have h12 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h12, Real.logb_self_eq_one (by norm_num)]
      nlinarith)

/-- Burnside $3$-complement inductive step inequality for an elementary/abelian Sylow $3$-subgroup
of order $9$ ($m \ge 1$):
$m^{\log_2(m) / 4 + 1.5315} (1 + 5 m) \le (9 m)^{\log_2(9 m) / 4 + 1.5315}$. -/
theorem burnside_step_nine_rpow_le {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (Real.logb 2 (m : ℝ) / 4 + 1.5315) * (1 + 5 * (m : ℝ)) ≤
      ((9 * m : ℕ) : ℝ) ^ (Real.logb 2 ((9 * m : ℕ) : ℝ) / 4 + 1.5315) := by
  have hlog9 : (3 : ℝ) ≤ Real.logb 2 9 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    calc (3 : ℝ) = Real.logb 2 8 := by
          rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 9 := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hlog6 : Real.logb 2 6 ≤ 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    calc Real.logb 2 6 ≤ Real.logb 2 8 :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 3 := by rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  refine burnside_step_general (q := 9) (by decide) hm (by norm_num) ?_ ?_
  · rw [Nat.cast_ofNat]
    linarith
  · have h15 : (1 : ℝ) + 5 = 6 := by norm_num
    rw [Nat.cast_ofNat, h15]
    nlinarith

/-- Burnside $3$-complement inductive step inequality transitioning from the $3$-free exponent
$0.9278$ to $1.5315$ ($m \ge 1$):
$m^{\log_2(m) / 4 + 0.9278} (1 + m) \le (3 m)^{\log_2(3 m) / 4 + 1.5315}$. -/
theorem burnside_step_three_rpow_le {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (Real.logb 2 (m : ℝ) / 4 + 0.9278) * (1 + (m : ℝ)) ≤
      ((3 * m : ℕ) : ℝ) ^ (Real.logb 2 ((3 * m : ℕ) : ℝ) / 4 + 1.5315) := by
  have hp3 : 1.58495 < Real.logb 2 ((3 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat]
    exact logb_two_prime_bounds.1.1
  simpa only [one_mul] using burnside_step_general (q := 3) (c := 1) (by decide) hm le_rfl
    (by linarith) (by
      have h12 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [h12, Real.logb_self_eq_one (by norm_num)]
      nlinarith)

/-- Refined $p = 3$, $a = 2$ factor bound for $r \ge 16$:
$(r / 2) \cdot S(3, 2) \le r^{1 - \log_2(3) / 4} \cdot 3^{2 \log_2(r) / 4}$. -/
theorem half_mul_subgroupBoundS_three_two_le {r : ℕ} (hr : 16 ≤ r) :
    ((r : ℝ) / 2) * subgroupBoundS 3 2 ≤
      (r : ℝ) ^ (1 - Real.logb 2 3 / 4) * (3 : ℝ) ^ (2 * Real.logb 2 (r : ℝ) / 4) := by
  rw [subgroupBoundS_two, Nat.cast_ofNat]
  have hr_real : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hlhs : ((r : ℝ) / 2) * (3 + 3) = 3 * (r : ℝ) := by ring
  rw [hlhs, ← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)]
  rw [Real.logb_mul (by norm_num) hr0.ne',
    Real.logb_mul (Real.rpow_pos_of_pos hr0 _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hr0, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]
  have hlogr : 4 ≤ Real.logb 2 (r : ℝ) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    calc (4 : ℝ) = Real.logb 2 16 := by
          rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 (r : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr_real
  have hlog3_nn : 0 ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  nlinarith

/-- Refined $p = 3$, $a = 3$ factor bound for $r \ge 68$:
$r \cdot S(3, 3) \le r^{1.5315 - 0.9278} \cdot 3^{3 \log_2(r) / 4}$. -/
theorem mul_subgroupBoundS_three_three_le {r : ℕ} (hr : 68 ≤ r) :
    (r : ℝ) * subgroupBoundS 3 3 ≤
      (r : ℝ) ^ ((1.5315 : ℝ) - 0.9278) * (3 : ℝ) ^ (3 * Real.logb 2 (r : ℝ) / 4) := by
  rw [subgroupBoundS_three, Nat.cast_ofNat]
  have hr_real : (68 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hS : (2 * (3 : ℝ) ^ 2 + 2 * (3 : ℝ) + 4) = 28 := by norm_num
  rw [hS, ← Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)]
  rw [Real.logb_mul hr0.ne' (by norm_num),
    Real.logb_mul (Real.rpow_pos_of_pos hr0 _).ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hr0, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)]
  have hp3 := logb_two_prime_bounds.1.1
  have hlog28 : Real.logb 2 (28 : ℝ) < 4.81 :=
    logb_two_lt_of_pow 5 (by norm_num) (by norm_num)
  have hlog68 : 6.08 < Real.logb 2 (68 : ℝ) :=
    lt_logb_two_of_pow 6 (by norm_num) (by norm_num)
  have hlogr : Real.logb 2 (68 : ℝ) ≤ Real.logb 2 (r : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr_real
  nlinarith

end Papers.arxiv_2210_02972
