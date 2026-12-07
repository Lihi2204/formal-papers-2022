module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Onnis, "On the general Smarandache's
   sigma product of digits", arXiv:2203.07227 (v2), https://arxiv.org/abs/2203.07227. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2203_07227.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_07227.EvenSequence
import Papers.arxiv_2203_07227.OddSequence

/-!
# Analytic Upper Bounds for the Even and Odd Sequences

This module establishes the sharp analytic upper bounds and exact equality characterizations for
the even and odd Smarandache sigma-product-of-digits sequences `evenSigmaProd` ($a(n)$) and
`oddSigmaProd` ($b(n)$), proved under standard Lean axioms via rational bounds on
$\alpha = \log_{10}(45)$, strict concavity of a normalized gap function `concaveGap`, and
induction on the decimal digit length.

## Main declarations

- `Papers.arxiv_2203_07227.log10FortyFive_gt_thirtyThree_div_twenty`,
  `Papers.arxiv_2203_07227.log10FortyFive_lt_five_div_three`,
  `Papers.arxiv_2203_07227.one_lt_log10FortyFive`,
  `Papers.arxiv_2203_07227.log10FortyFive_lt_two`:
  explicit rational enclosures $33/20 < \log_{10}(45) < 5/3$ (hence $1 < \log_{10}(45) < 2$).
- `Papers.arxiv_2203_07227.lt_rpow_log10FortyFive_of_pow_lt`:
  rational-power criterion for verifying $r < x^{\log_{10}(45)}$.
- `Papers.arxiv_2203_07227.concaveGap`, `Papers.arxiv_2203_07227.strictConcaveOn_concaveGap`,
  `Papers.arxiv_2203_07227.concaveGap_nonneg`,
  `Papers.arxiv_2203_07227.concaveGap_pos_of_ne`,
  `Papers.arxiv_2203_07227.concaveGap_eq_zero_iff`:
  normalized concavity gap $F_d(y)$ on $[1/10, 1]$ for leading decimal digits $1 \le d \le 9$,
  which is strictly concave and strictly positive except at $(d, y) = (9, 1)$ where it vanishes.
- `Papers.arxiv_2203_07227.evenSigmaProd_le_upperBound`,
  `Papers.arxiv_2203_07227.evenSigmaProd_eq_upperBound_iff`,
  `Papers.arxiv_2203_07227.evenSigmaProd_upperBound_theorem`:
  $a(n) \le f(n)$ for all $n \in \mathbb{N}$, with equality if and only if
  $n = 5 \cdot 10^k - 1$ for some $k \in \mathbb{N}$.
- `Papers.arxiv_2203_07227.oddSigmaProd_le_upperBound`,
  `Papers.arxiv_2203_07227.oddSigmaProd_eq_upperBound_iff`,
  `Papers.arxiv_2203_07227.oddSigmaProd_upperBound_theorem`:
  $b(n) \le g(n)$ for all $n \ge 1$, with equality if and only if $n = 5 \cdot 10^k$ for some
  $k \in \mathbb{N}$.

## Source correspondence

Formalizes Theorem 3 (, Section 2.3) and Theorem 5 (, Section 3.3)
of Luca Onnis, *On the general Smarandache's sigma product of digits*, `arXiv:2203.07227v2`,
`main.tex`.

## Formalization Notes

The source proofs of Theorems 3 and 5 argue by contradiction from monotonicity and the discrete
equality locus alone (and Theorem 5 is stated for $n \in \mathbb{N}$ where $n = 0$ is excluded
from $\log_{10}(n/5)$, with line 542 asserting $b(5 \cdot 10^k + 1) = b(5 \cdot 10^k)$ without
noting $k \ge 1$). Here the statements are proved for all $n \in \mathbb{N}$ (Theorem 3) and all
$n \ge 1$ (Theorem 5) by induction on the decimal digit length using the leading-digit recursions
and strict concavity of `concaveGap`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_07227

/-! ### Part 1: Rational bounds on `log10FortyFive` and `rpow` helpers -/

/-- The growth exponent satisfies `33 / 20 < log10FortyFive`. -/
theorem log10FortyFive_gt_thirtyThree_div_twenty : (33 / 20 : ℝ) < log10FortyFive := by
  have hpow : ((10 : ℝ) ^ (33 / 20 : ℝ)) ^ (20 : ℕ) < ((10 : ℝ) ^ log10FortyFive) ^ (20 : ℕ) := by
    rw [ten_rpow_log10FortyFive, ← Real.rpow_natCast ((10 : ℝ) ^ (33 / 20 : ℝ)) 20,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 10)]
    norm_num
  have hrpow : (10 : ℝ) ^ (33 / 20 : ℝ) < (10 : ℝ) ^ log10FortyFive := by
    by_contra hle
    push Not at hle
    have hge : ((10 : ℝ) ^ log10FortyFive) ^ (20 : ℕ) ≤ ((10 : ℝ) ^ (33 / 20 : ℝ)) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hle 20
    linarith
  exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 10)).mp hrpow

/-- The growth exponent satisfies `log10FortyFive < 5 / 3`. -/
theorem log10FortyFive_lt_five_div_three : log10FortyFive < (5 / 3 : ℝ) := by
  have hpow : ((10 : ℝ) ^ log10FortyFive) ^ (3 : ℕ) < ((10 : ℝ) ^ (5 / 3 : ℝ)) ^ (3 : ℕ) := by
    rw [ten_rpow_log10FortyFive, ← Real.rpow_natCast ((10 : ℝ) ^ (5 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 10)]
    norm_num
  have hrpow : (10 : ℝ) ^ log10FortyFive < (10 : ℝ) ^ (5 / 3 : ℝ) := by
    by_contra hle
    push Not at hle
    have hge : ((10 : ℝ) ^ (5 / 3 : ℝ)) ^ (3 : ℕ) ≤ ((10 : ℝ) ^ log10FortyFive) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hle 3
    linarith
  exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 10)).mp hrpow

/-- The growth exponent strictly exceeds `1`. -/
theorem one_lt_log10FortyFive : 1 < log10FortyFive := by
  linarith [log10FortyFive_gt_thirtyThree_div_twenty]

/-- The growth exponent is strictly less than `2`. -/
theorem log10FortyFive_lt_two : log10FortyFive < 2 := by
  linarith [log10FortyFive_lt_five_div_three]

/-- Raising `10 ^ m` to the power `log10FortyFive` yields `45 ^ m`. -/
theorem ten_pow_rpow_log10FortyFive (m : ℕ) :
    ((10 : ℝ) ^ m) ^ log10FortyFive = (45 : ℝ) ^ m := by
  rw [← Real.rpow_natCast (10 : ℝ) m, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 10),
    mul_comm, Real.rpow_mul (by positivity : (0 : ℝ) ≤ 10), ten_rpow_log10FortyFive,
    Real.rpow_natCast]

/-- Raising `1 / 10` to the power `log10FortyFive` yields `1 / 45`. -/
theorem one_div_ten_rpow_log10FortyFive : (1 / 10 : ℝ) ^ log10FortyFive = 1 / 45 := by
  rw [one_div, Real.inv_rpow (by positivity : (0 : ℝ) ≤ 10), ten_rpow_log10FortyFive, one_div]

private lemma lt_rpow_thirtyThree_div_twenty_of_pow_lt {r x : ℝ} (hx : 0 < x)
    (h : r ^ (20 : ℕ) < x ^ (33 : ℕ)) : r < x ^ (33 / 20 : ℝ) := by
  have hpow : (x ^ (33 / 20 : ℝ)) ^ (20 : ℕ) = x ^ (33 : ℕ) := by
    rw [← Real.rpow_natCast (x ^ (33 / 20 : ℝ)) 20, ← Real.rpow_mul hx.le]
    norm_num
  by_contra hle
  push Not at hle
  have hge : (x ^ (33 / 20 : ℝ)) ^ (20 : ℕ) ≤ r ^ (20 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hle 20
  linarith

/-- Rational 20th-power test for `r < x ^ log10FortyFive` when `1 ≤ x`. -/
theorem lt_rpow_log10FortyFive_of_pow_lt {r x : ℝ} (hx : 1 ≤ x)
    (h : r ^ (20 : ℕ) < x ^ (33 : ℕ)) : r < x ^ log10FortyFive := by
  have h1 : r < x ^ (33 / 20 : ℝ) :=
    lt_rpow_thirtyThree_div_twenty_of_pow_lt (by linarith) h
  have h2 : x ^ (33 / 20 : ℝ) ≤ x ^ log10FortyFive :=
    Real.rpow_le_rpow_of_exponent_le hx log10FortyFive_gt_thirtyThree_div_twenty.le
  exact lt_of_lt_of_le h1 h2

/-! ### Part 2: Normalized concavity gap `concaveGap` -/

/-- Normalized concavity gap `F_d(y)` governing the inductive upper bounds for `a(n)`, `b(n)`,
and `c(n)`. -/
noncomputable def concaveGap (d : ℕ) (y : ℝ) : ℝ :=
  (5 / 11 : ℝ) * ((d : ℝ) + y) ^ log10FortyFive -
    ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) +
      (5 / 11 : ℝ) * (d : ℝ) * (y ^ log10FortyFive - 1 / 45))

/-- Definitional unfolding of `concaveGap`. -/
theorem concaveGap_def (d : ℕ) (y : ℝ) :
    concaveGap d y =
      (5 / 11 : ℝ) * ((d : ℝ) + y) ^ log10FortyFive -
        ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) +
          (5 / 11 : ℝ) * (d : ℝ) * (y ^ log10FortyFive - 1 / 45)) := by
  rfl

private lemma concaveGap_one_eq (d : ℕ) :
    concaveGap d 1 =
      (5 / 11 : ℝ) * ((d : ℝ) + 1) ^ log10FortyFive -
        ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) + 1)) := by
  rw [concaveGap_def, Real.one_rpow]
  ring

/-- At the extremal corner `(d, y) = (9, 1)`, the concavity gap vanishes identically. -/
theorem concaveGap_nine_one : concaveGap 9 1 = 0 := by
  rw [concaveGap_one_eq]
  norm_num [ten_rpow_log10FortyFive]

/-- At `y = 1`, the concavity gap is strictly positive for every leading digit `1 ≤ d ≤ 8`. -/
theorem concaveGap_one_pos {d : ℕ} (hd1 : 1 ≤ d) (hd8 : d ≤ 8) : 0 < concaveGap d 1 := by
  rw [concaveGap_one_eq]
  have hmain : 1 + (22 / 45 : ℝ) * (d : ℝ) * ((d : ℝ) + 1) < ((d : ℝ) + 1) ^ log10FortyFive := by
    refine lt_rpow_log10FortyFive_of_pow_lt (by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      linarith) ?_
    interval_cases d <;> norm_num
  linarith

/-- Endpoint bound at `y = 0`: for `1 ≤ d ≤ 9`,
`5 / 11 + (2 / 9) * d * (d - 1) ≤ (5 / 11) * d ^ log10FortyFive`. -/
theorem concaveGap_zero_nonneg {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    (5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) ≤
      (5 / 11 : ℝ) * (d : ℝ) ^ log10FortyFive := by
  rcases eq_or_lt_of_le hd1 with rfl | hd2
  · norm_num
  · have hpos := concaveGap_one_pos (d := d - 1) (by omega) (by omega)
    rw [concaveGap_one_eq] at hpos
    have hdcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hd1]
      norm_num
    rw [hdcast] at hpos
    have hadd : ((d : ℝ) - 1) + 1 = (d : ℝ) := by ring
    rw [hadd] at hpos
    linarith

/-- At the left endpoint `y = 1 / 10`, the concavity gap is strictly positive for `1 ≤ d ≤ 9`. -/
theorem concaveGap_tenth_pos {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    0 < concaveGap d (1 / 10) := by
  rw [concaveGap_def, one_div_ten_rpow_log10FortyFive]
  have hzero := concaveGap_zero_nonneg hd1 hd9
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hα_pos : (0 : ℝ) < log10FortyFive := by linarith [one_lt_log10FortyFive]
  have hrpow : (d : ℝ) ^ log10FortyFive < ((d : ℝ) + 1 / 10) ^ log10FortyFive :=
    Real.rpow_lt_rpow hd_pos.le (by linarith) hα_pos
  linarith

private noncomputable def concaveGapDeriv (d : ℕ) (y : ℝ) : ℝ :=
  (5 / 11 : ℝ) * log10FortyFive *
    (((d : ℝ) + y) ^ (log10FortyFive - 1) - (d : ℝ) * y ^ (log10FortyFive - 1))

private lemma hasDerivAt_concaveGap {d : ℕ} (hd1 : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (concaveGap d) (concaveGapDeriv d y) y := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hdy_ne : (d : ℝ) + y ≠ 0 := by linarith
  have hy_ne : y ≠ 0 := hy.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ (5 / 11 : ℝ) * ((d : ℝ) + t) ^ log10FortyFive)
      ((5 / 11 : ℝ) * (1 * log10FortyFive * ((d : ℝ) + y) ^ (log10FortyFive - 1))) y :=
    (((hasDerivAt_id y).const_add (d : ℝ)).rpow_const (Or.inl hdy_ne)).const_mul (5 / 11 : ℝ)
  have h2 : HasDerivAt
      (fun t : ℝ ↦
        (5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) +
          (5 / 11 : ℝ) * (d : ℝ) * (t ^ log10FortyFive - 1 / 45))
      ((5 / 11 : ℝ) * (d : ℝ) * (1 * log10FortyFive * y ^ (log10FortyFive - 1))) y := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ log10FortyFive - 1 / 45)
        (1 * log10FortyFive * y ^ (log10FortyFive - 1)) y :=
      ((hasDerivAt_id y).rpow_const (Or.inl hy_ne)).sub_const (1 / 45 : ℝ)
    exact (hpow.const_mul ((5 / 11 : ℝ) * (d : ℝ))).const_add
      ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1))
  have hsub := h1.fun_sub h2
  have hfun : (fun t : ℝ ↦
      (5 / 11 : ℝ) * ((d : ℝ) + t) ^ log10FortyFive -
        ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1) +
          (5 / 11 : ℝ) * (d : ℝ) * (t ^ log10FortyFive - 1 / 45))) = concaveGap d := by
    funext t
    exact (concaveGap_def d t).symm
  rw [hfun] at hsub
  convert hsub using 1
  unfold concaveGapDeriv
  ring

private lemma hasDerivAt_concaveGapDeriv {d : ℕ} (hd1 : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (concaveGapDeriv d)
      ((5 / 11 : ℝ) * log10FortyFive * (log10FortyFive - 1) *
        (((d : ℝ) + y) ^ (log10FortyFive - 2) - (d : ℝ) * y ^ (log10FortyFive - 2))) y := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hdy_ne : (d : ℝ) + y ≠ 0 := by linarith
  have hy_ne : y ≠ 0 := hy.ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ ((d : ℝ) + t) ^ (log10FortyFive - 1))
      (1 * (log10FortyFive - 1) * ((d : ℝ) + y) ^ (log10FortyFive - 1 - 1)) y :=
    ((hasDerivAt_id y).const_add (d : ℝ)).rpow_const (Or.inl hdy_ne)
  have h2 : HasDerivAt (fun t : ℝ ↦ (d : ℝ) * t ^ (log10FortyFive - 1))
      ((d : ℝ) * (1 * (log10FortyFive - 1) * y ^ (log10FortyFive - 1 - 1))) y :=
    ((hasDerivAt_id y).rpow_const (Or.inl hy_ne)).const_mul (d : ℝ)
  have h3 := (h1.fun_sub h2).const_mul ((5 / 11 : ℝ) * log10FortyFive)
  have hexp : log10FortyFive - 1 - 1 = log10FortyFive - 2 := by ring
  rw [hexp] at h3
  have hfun : (fun t : ℝ ↦ (5 / 11 : ℝ) * log10FortyFive *
      (((d : ℝ) + t) ^ (log10FortyFive - 1) - (d : ℝ) * t ^ (log10FortyFive - 1))) =
      concaveGapDeriv d := by
    funext t
    rfl
  rw [hfun] at h3
  convert h3 using 1
  ring

private lemma deriv2_concaveGap_neg {d : ℕ} (hd1 : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    deriv^[2] (concaveGap d) y < 0 := by
  have hEq : deriv (concaveGap d) =ᶠ[nhds y] concaveGapDeriv d := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with t ht
    exact (hasDerivAt_concaveGap hd1 ht).deriv
  have hd2 : deriv (deriv (concaveGap d)) y =
      (5 / 11 : ℝ) * log10FortyFive * (log10FortyFive - 1) *
        (((d : ℝ) + y) ^ (log10FortyFive - 2) - (d : ℝ) * y ^ (log10FortyFive - 2)) :=
    ((hasDerivAt_concaveGapDeriv hd1 hy).congr_of_eventuallyEq hEq).deriv
  change deriv (deriv (concaveGap d)) y < 0
  rw [hd2]
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hα1 : 1 < log10FortyFive := one_lt_log10FortyFive
  have hα2 : log10FortyFive < 2 := log10FortyFive_lt_two
  have hpos_coeff : 0 < (5 / 11 : ℝ) * log10FortyFive * (log10FortyFive - 1) := by
    have : 0 < log10FortyFive := by linarith
    have : 0 < log10FortyFive - 1 := by linarith
    positivity
  have hlt_inv : ((d : ℝ) + y) ^ (log10FortyFive - 2) < y ^ (log10FortyFive - 2) := by
    have hneg : log10FortyFive - 2 = -(2 - log10FortyFive) := by ring
    rw [hneg, Real.rpow_neg (by linarith : (0 : ℝ) ≤ (d : ℝ) + y), Real.rpow_neg hy.le]
    have hpos_y : 0 < y ^ (2 - log10FortyFive) := Real.rpow_pos_of_pos hy _
    have hlt_pos : y ^ (2 - log10FortyFive) < ((d : ℝ) + y) ^ (2 - log10FortyFive) :=
      Real.rpow_lt_rpow hy.le (by linarith) (by linarith)
    exact inv_strictAnti₀ hpos_y hlt_pos
  have hmul : y ^ (log10FortyFive - 2) ≤ (d : ℝ) * y ^ (log10FortyFive - 2) := by
    have hpos_rpow : 0 < y ^ (log10FortyFive - 2) := Real.rpow_pos_of_pos hy _
    nlinarith
  have hdiff_neg :
      ((d : ℝ) + y) ^ (log10FortyFive - 2) - (d : ℝ) * y ^ (log10FortyFive - 2) < 0 := by
    linarith
  nlinarith

/-- For every leading digit `d ≥ 1`, `concaveGap d` is strictly concave on `[1 / 10, 1]`. -/
theorem strictConcaveOn_concaveGap {d : ℕ} (hd1 : 1 ≤ d) :
    StrictConcaveOn ℝ (Set.Icc (1 / 10 : ℝ) 1) (concaveGap d) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Icc (1 / 10 : ℝ) 1) ?_ ?_
  · intro y hy
    exact (hasDerivAt_concaveGap hd1 (by linarith [hy.1])).continuousAt.continuousWithinAt
  · intro y hy
    exact deriv2_concaveGap_neg hd1 (by linarith [hy.1])

/-- For `1 ≤ d ≤ 9` and `y ∈ [1 / 10, 1]`, `concaveGap d y` is strictly positive unless
`(d, y) = (9, 1)`. -/
theorem concaveGap_pos_of_ne {d : ℕ} {y : ℝ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hy1 : 1 / 10 ≤ y) (hy2 : y ≤ 1) (hne : ¬ (d = 9 ∧ y = 1)) : 0 < concaveGap d y := by
  rcases eq_or_lt_of_le hy1 with rfl | hy1_lt
  · exact concaveGap_tenth_pos hd1 hd9
  · rcases eq_or_lt_of_le hy2 with rfl | hy2_lt
    · have hd8 : d ≤ 8 := by
        by_contra hgt
        exact hne ⟨by omega, rfl⟩
      exact concaveGap_one_pos hd1 hd8
    · have hsc := strictConcaveOn_concaveGap hd1
      set a : ℝ := (10 / 9 : ℝ) * (1 - y)
      set b : ℝ := (10 / 9 : ℝ) * (y - 1 / 10)
      have ha : 0 < a := by simp only [a]; linarith
      have hb : 0 < b := by simp only [b]; linarith
      have hab : a + b = 1 := by simp only [a, b]; ring
      have hcomb : a • (1 / 10 : ℝ) + b • (1 : ℝ) = y := by
        simp only [smul_eq_mul, a, b]
        ring
      have hstrict := hsc.2 (Set.left_mem_Icc.mpr (by norm_num : (1 / 10 : ℝ) ≤ 1))
        (Set.right_mem_Icc.mpr (by norm_num : (1 / 10 : ℝ) ≤ 1))
        (by norm_num : (1 / 10 : ℝ) ≠ 1) ha hb hab
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hstrict
      have hleft : 0 < concaveGap d (1 / 10) := concaveGap_tenth_pos hd1 hd9
      have hright : 0 ≤ concaveGap d 1 := by
        rcases eq_or_lt_of_le hd9 with rfl | hdlt
        · rw [concaveGap_nine_one]
        · exact (concaveGap_one_pos hd1 (by omega)).le
      have hpos_comb : 0 < a * concaveGap d (1 / 10) + b * concaveGap d 1 := by
        have h1 : 0 < a * concaveGap d (1 / 10) := mul_pos ha hleft
        have h2 : 0 ≤ b * concaveGap d 1 := mul_nonneg hb.le hright
        linarith
      exact lt_trans hpos_comb hstrict

/-- For `1 ≤ d ≤ 9` and `y ∈ [1 / 10, 1]`, the concavity gap is nonnegative. -/
theorem concaveGap_nonneg {d : ℕ} {y : ℝ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hy1 : 1 / 10 ≤ y) (hy2 : y ≤ 1) : 0 ≤ concaveGap d y := by
  by_cases h : d = 9 ∧ y = 1
  · rcases h with ⟨rfl, rfl⟩
    rw [concaveGap_nine_one]
  · exact (concaveGap_pos_of_ne hd1 hd9 hy1 hy2 h).le

/-- For `1 ≤ d ≤ 9` and `y ∈ [1 / 10, 1]`, `concaveGap d y = 0` if and only if
`d = 9` and `y = 1`. -/
theorem concaveGap_eq_zero_iff {d : ℕ} {y : ℝ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    (hy1 : 1 / 10 ≤ y) (hy2 : y ≤ 1) : concaveGap d y = 0 ↔ d = 9 ∧ y = 1 := by
  constructor
  · intro h0
    by_contra hne
    linarith [concaveGap_pos_of_ne hd1 hd9 hy1 hy2 hne]
  · rintro ⟨rfl, rfl⟩
    exact concaveGap_nine_one

/-! ### Part 3: Upper bound for the even sequence `a(n)` -/

private lemma exists_pow_ten_bounds {k : ℕ} (hk : 1 ≤ k) :
    ∃ m : ℕ, 10 ^ m ≤ k ∧ k < 10 ^ (m + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hlt : k < 10
    · exact ⟨0, by simpa using hk, by simpa using hlt⟩
    · obtain ⟨m, hm1, hm2⟩ := ih (k / 10) (by omega) (by omega)
      refine ⟨m + 1, ?_, ?_⟩
      · rw [pow_succ']
        omega
      · rw [pow_succ' 10 (m + 1)]
        omega

private lemma evenSigmaProd_five_mul_pow_sub_one_eq_upperBound (k : ℕ) :
    (evenSigmaProd (5 * 10 ^ k - 1) : ℝ) = evenUpperBound (5 * 10 ^ k - 1) := by
  rw [evenSigmaProd_five_mul_pow_sub_one_real, evenUpperBound_eq_rpow]
  have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
  have h2 : 2 * (5 * 10 ^ k - 1) + 2 = 10 ^ (k + 1) := by rw [pow_succ']; omega
  rw [h2]
  push_cast
  rw [ten_pow_rpow_log10FortyFive]

private lemma evenSigmaProd_upperBound_base {n : ℕ} (h1 : 1 ≤ 2 * n) (h2 : 2 * n < 10) :
    (evenSigmaProd n : ℝ) ≤ evenUpperBound n ∧
      ((evenSigmaProd n : ℝ) = evenUpperBound n → n = 4) := by
  have hn4 : n ≤ 4 := by omega
  have hval : evenSigmaProd n = n * (n + 1) := evenSigmaProd_of_le_four hn4
  rw [hval, evenUpperBound_eq_rpow]
  have hstrict_of_lt : ∀ k : ℕ, k = 1 ∨ k = 2 ∨ k = 3 →
      ((k * (k + 1) : ℕ) : ℝ) < (5 / 11 : ℝ) * (((2 * k + 2 : ℕ) : ℝ) ^ log10FortyFive - 1) := by
    intro k hk
    have hpow : 1 + (11 / 5 : ℝ) * ((k * (k + 1) : ℕ) : ℝ) <
        ((2 * k + 2 : ℕ) : ℝ) ^ log10FortyFive := by
      rcases hk with rfl | rfl | rfl <;>
        exact lt_rpow_log10FortyFive_of_pow_lt (by norm_num) (by norm_num)
    linarith
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · have hlt := hstrict_of_lt 1 (Or.inl rfl)
    exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
  · have hlt := hstrict_of_lt 2 (Or.inr (Or.inl rfl))
    exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
  · have hlt := hstrict_of_lt 3 (Or.inr (Or.inr rfl))
    exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
  · have heq : ((4 * (4 + 1) : ℕ) : ℝ) =
        (5 / 11 : ℝ) * (((2 * 4 + 2 : ℕ) : ℝ) ^ log10FortyFive - 1) := by
      norm_num [ten_rpow_log10FortyFive]
    exact ⟨heq.le, fun _ ↦ rfl⟩

private lemma evenSigmaProd_upperBound_by_digits (m : ℕ) :
    ∀ n : ℕ, 10 ^ m ≤ 2 * n → 2 * n < 10 ^ (m + 1) →
      (evenSigmaProd n : ℝ) ≤ evenUpperBound n ∧
        ((evenSigmaProd n : ℝ) = evenUpperBound n → n = 5 * 10 ^ m - 1) := by
  induction m with
  | zero =>
    intro n h1 h2
    simpa using evenSigmaProd_upperBound_base h1 h2
  | succ m ih =>
    intro n h1 h2
    set P : ℕ := 10 ^ (m + 1)
    set d : ℕ := (2 * n) / P
    set r : ℕ := (2 * n) % P
    have hP_pos : 0 < P := by positivity
    have hdiv : 2 * n = d * P + r := by
      rw [mul_comm d P]
      exact (Nat.div_add_mod (2 * n) P).symm
    have hr_lt : r < P := Nat.mod_lt (2 * n) hP_pos
    have hd1 : 1 ≤ d := Nat.div_pos h1 hP_pos
    have hd9 : d ≤ 9 := by
      have hP10 : 10 ^ (m + 2) = 10 * P := by simp only [P, pow_succ']
      have : d * P < 10 * P := by omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right hP_pos).mp this)
    have hP_even : Even P := ⟨5 * 10 ^ m, by simp only [P, pow_succ']; ring⟩
    have hrev : Even r := by
      rcases hP_even with ⟨q, hq⟩
      have hmul : d * P = 2 * (d * q) := by rw [hq]; ring
      exact ⟨n - d * q, by omega⟩
    have hn_eq : n = (d * P + r) / 2 := by omega
    have hr_add_le : r + 2 ≤ P := by
      rcases hP_even with ⟨q, hq⟩
      rcases hrev with ⟨t, ht⟩
      omega
    set y : ℝ := ((r + 2 : ℕ) : ℝ) / (P : ℝ)
    have hP_real : (P : ℝ) = (10 : ℝ) ^ (m + 1) := by simp [P]
    have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast hP_pos.ne'
    have hdy_pos : 0 < (d : ℝ) + y := by positivity
    have hf_n : evenUpperBound n =
        (5 / 11 : ℝ) * (((d : ℝ) + y) ^ log10FortyFive * (45 : ℝ) ^ (m + 1) - 1) := by
      rw [evenUpperBound_eq_rpow]
      have h2n2 : ((2 * n + 2 : ℕ) : ℝ) = ((d : ℝ) + y) * (10 : ℝ) ^ (m + 1) := by
        have hnat : 2 * n + 2 = d * P + (r + 2) := by omega
        rw [hnat, ← hP_real, add_mul]
        simp only [y, div_mul_cancel₀ _ hP_ne]
        push_cast
        ring
      rw [h2n2, Real.mul_rpow hdy_pos.le (by positivity), ten_pow_rpow_log10FortyFive]
    have ha_n := evenSigmaProd_mul_pow_ten_add (m := m + 1) (d := d) (r := r)
      (Nat.succ_pos m) hd1 (by omega) hr_lt hrev
    simp only [Nat.add_sub_cancel] at ha_n
    rw [← hn_eq] at ha_n
    by_cases hrm : r < 10 ^ m
    · simp only [hrm, ↓reduceIte, mul_zero, add_zero] at ha_n
      have hzero := concaveGap_zero_nonneg hd1 hd9
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hy_pos : (0 : ℝ) < y := by positivity
      have hα_pos : (0 : ℝ) < log10FortyFive := by linarith [one_lt_log10FortyFive]
      have hrpow_lt : (d : ℝ) ^ log10FortyFive < ((d : ℝ) + y) ^ log10FortyFive :=
        Real.rpow_lt_rpow hd_pos.le (by linarith) hα_pos
      have h45_pos : (0 : ℝ) < (45 : ℝ) ^ (m + 1) := by positivity
      have hdiff : evenUpperBound n - (evenSigmaProd n : ℝ) =
          (45 : ℝ) ^ (m + 1) *
            ((5 / 11 : ℝ) * ((d : ℝ) + y) ^ log10FortyFive -
              ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) := by
        rw [hf_n, ha_n]
        ring
      have hstrict : (evenSigmaProd n : ℝ) < evenUpperBound n := by
        have hinner : 0 < (5 / 11 : ℝ) * ((d : ℝ) + y) ^ log10FortyFive -
            ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by linarith
        nlinarith
      exact ⟨hstrict.le, fun h ↦ absurd h hstrict.ne⟩
    · simp only [hrm, ↓reduceIte] at ha_n
      have h2r : 2 * (r / 2) = r := by
        rcases hrev with ⟨t, ht⟩
        omega
      have hih_le : (evenSigmaProd (r / 2) : ℝ) ≤ evenUpperBound (r / 2) :=
        (ih (r / 2) (by omega) (by omega)).1
      have hy_pos : (0 : ℝ) < y := by positivity
      have hf_r : evenUpperBound (r / 2) =
          (5 / 11 : ℝ) * (y ^ log10FortyFive * (45 : ℝ) ^ (m + 1) - 1) := by
        rw [evenUpperBound_eq_rpow]
        have hr2 : ((2 * (r / 2) + 2 : ℕ) : ℝ) = y * (10 : ℝ) ^ (m + 1) := by
          rw [h2r, ← hP_real]
          simp only [y, div_mul_cancel₀ _ hP_ne]
        rw [hr2, Real.mul_rpow hy_pos.le (by positivity), ten_pow_rpow_log10FortyFive]
      have h45_step : (45 : ℝ) ^ (m + 1) = (45 : ℝ) ^ m * 45 := pow_succ (45 : ℝ) m
      have hdiff : evenUpperBound n - (evenSigmaProd n : ℝ) =
          (45 : ℝ) ^ (m + 1) * concaveGap d y +
            (d : ℝ) * (evenUpperBound (r / 2) - (evenSigmaProd (r / 2) : ℝ)) := by
        rw [hf_n, ha_n, concaveGap_def, hf_r, h45_step]
        ring
      have hy1 : 1 / 10 ≤ y := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by exact_mod_cast hP_pos)]
        have hnat : P ≤ 10 * (r + 2) := by
          have : P = 10 * 10 ^ m := by simp only [P, pow_succ']
          omega
        have hcast : (P : ℝ) ≤ 10 * ((r + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hy2 : y ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hP_pos)]
        exact_mod_cast hr_add_le
      have hgap : 0 ≤ concaveGap d y := concaveGap_nonneg hd1 hd9 hy1 hy2
      have h45_pos : (0 : ℝ) < (45 : ℝ) ^ (m + 1) := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hle : (evenSigmaProd n : ℝ) ≤ evenUpperBound n := by nlinarith
      refine ⟨hle, fun heq ↦ ?_⟩
      have hterm1 : (45 : ℝ) ^ (m + 1) * concaveGap d y = 0 := by nlinarith
      have hgap0 : concaveGap d y = 0 := by
        rcases mul_eq_zero.mp hterm1 with h45z | hgz
        · exact absurd h45z h45_pos.ne'
        · exact hgz
      obtain ⟨hd_eq9, hy_eq1⟩ := (concaveGap_eq_zero_iff hd1 hd9 hy1 hy2).mp hgap0
      have hr_eq : r + 2 = P := by
        have hcast : ((r + 2 : ℕ) : ℝ) = (P : ℝ) := (div_eq_one_iff_eq hP_ne).mp hy_eq1
        exact_mod_cast hcast
      rw [hd_eq9] at hdiv
      omega

/-- Sharp analytic upper bound `a(n) ≤ f(n)` for every `n : ℕ`. -/
theorem evenSigmaProd_le_upperBound (n : ℕ) : (evenSigmaProd n : ℝ) ≤ evenUpperBound n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [evenSigmaProd_zero, evenUpperBound_eq_rpow]
    have h2 : (1 : ℝ) < ((2 * 0 + 2 : ℕ) : ℝ) ^ log10FortyFive := by
      have hα : (0 : ℝ) < log10FortyFive := by linarith [one_lt_log10FortyFive]
      simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
    norm_num at h2 ⊢
    linarith
  · obtain ⟨m, hm1, hm2⟩ := exists_pow_ten_bounds (k := 2 * n) (by omega)
    exact (evenSigmaProd_upperBound_by_digits m n hm1 hm2).1

/-- Exact equality characterization `a(n) = f(n) ↔ ∃ k, n = 5 * 10 ^ k - 1`. -/
theorem evenSigmaProd_eq_upperBound_iff (n : ℕ) :
    (evenSigmaProd n : ℝ) = evenUpperBound n ↔ ∃ k : ℕ, n = 5 * 10 ^ k - 1 := by
  constructor
  · intro heq
    rcases eq_or_ne n 0 with rfl | hn
    · rw [evenSigmaProd_zero, evenUpperBound_eq_rpow] at heq
      have h2 : (1 : ℝ) < ((2 * 0 + 2 : ℕ) : ℝ) ^ log10FortyFive := by
        have hα : (0 : ℝ) < log10FortyFive := by linarith [one_lt_log10FortyFive]
        simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα
      norm_num at heq h2
      linarith
    · obtain ⟨m, hm1, hm2⟩ := exists_pow_ten_bounds (k := 2 * n) (by omega)
      exact ⟨m, (evenSigmaProd_upperBound_by_digits m n hm1 hm2).2 heq⟩
  · rintro ⟨k, rfl⟩
    exact evenSigmaProd_five_mul_pow_sub_one_eq_upperBound k

/-- Combined upper bound and equality characterization for `evenSigmaProd`. -/
theorem evenSigmaProd_upperBound_theorem (n : ℕ) :
    (evenSigmaProd n : ℝ) ≤ evenUpperBound n ∧
      ((evenSigmaProd n : ℝ) = evenUpperBound n ↔ ∃ k : ℕ, n = 5 * 10 ^ k - 1) :=
  ⟨evenSigmaProd_le_upperBound n, evenSigmaProd_eq_upperBound_iff n⟩

/-! ### Part 4: Upper bound for the odd sequence `b(n)` -/

private lemma oddSigmaProd_of_le_five_aux {n : ℕ} (hn : n ≤ 5) : oddSigmaProd n = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddSigmaProd_succ, ih (by omega), digitProd_of_lt_ten (by omega)]
    ring

private lemma oddSigmaProd_five_mul_pow_eq_upperBound (k : ℕ) :
    (oddSigmaProd (5 * 10 ^ k) : ℝ) = oddUpperBound (5 * 10 ^ k) := by
  have hpos : 1 ≤ 5 * 10 ^ k := by
    have : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by norm_num)
    omega
  rw [oddSigmaProd_five_mul_pow_real, oddUpperBound_eq_rpow hpos]
  have h2 : 2 * (5 * 10 ^ k) = 10 ^ (k + 1) := by rw [pow_succ']; ring
  rw [h2]
  push_cast
  rw [ten_pow_rpow_log10FortyFive]

private lemma oddSigmaProd_upperBound_base {n : ℕ} (hn : 1 ≤ n)
    (h2 : 2 * n - 1 < 10) :
    (oddSigmaProd n : ℝ) ≤ oddUpperBound n ∧
      ((oddSigmaProd n : ℝ) = oddUpperBound n → n = 5) := by
  have hn5 : n ≤ 5 := by omega
  have hval : oddSigmaProd n = n ^ 2 := oddSigmaProd_of_le_five_aux hn5
  rw [hval, oddUpperBound_eq_rpow hn]
  have hstrict_of_lt : ∀ k : ℕ, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 →
      ((k ^ 2 : ℕ) : ℝ) < (25 / 44 : ℝ) * (((2 * k : ℕ) : ℝ) ^ log10FortyFive - 1) := by
    intro k hk
    have hpow : 1 + (44 / 25 : ℝ) * ((k ^ 2 : ℕ) : ℝ) <
        ((2 * k : ℕ) : ℝ) ^ log10FortyFive := by
      rcases hk with rfl | rfl | rfl | rfl <;>
        exact lt_rpow_log10FortyFive_of_pow_lt (by norm_num) (by norm_num)
    linarith
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl
  · have hlt := hstrict_of_lt 1 (Or.inl rfl)
    exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
  · have hlt := hstrict_of_lt 2 (Or.inr (Or.inl rfl))
    exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
  · have hlt := hstrict_of_lt 3 (Or.inr (Or.inr (Or.inl rfl)))
    exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
  · have hlt := hstrict_of_lt 4 (Or.inr (Or.inr (Or.inr rfl)))
    exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
  · have heq : ((5 ^ 2 : ℕ) : ℝ) =
        (25 / 44 : ℝ) * (((2 * 5 : ℕ) : ℝ) ^ log10FortyFive - 1) := by
      norm_num [ten_rpow_log10FortyFive]
    exact ⟨heq.le, fun _ ↦ rfl⟩

private lemma oddSigmaProd_upperBound_by_digits (m : ℕ) :
    ∀ n : ℕ, 1 ≤ n → 10 ^ m ≤ 2 * n - 1 → 2 * n - 1 < 10 ^ (m + 1) →
      (oddSigmaProd n : ℝ) ≤ oddUpperBound n ∧
        ((oddSigmaProd n : ℝ) = oddUpperBound n → n = 5 * 10 ^ m) := by
  induction m with
  | zero =>
    intro n hn _ h2
    simpa using oddSigmaProd_upperBound_base hn h2
  | succ m ih =>
    intro n hn h1 h2
    set P : ℕ := 10 ^ (m + 1)
    set d : ℕ := (2 * n - 1) / P
    set r : ℕ := (2 * n - 1) % P
    have hP_pos : 0 < P := by positivity
    have hdiv : 2 * n - 1 = d * P + r := by
      rw [mul_comm d P]
      exact (Nat.div_add_mod (2 * n - 1) P).symm
    have hr_lt : r < P := Nat.mod_lt (2 * n - 1) hP_pos
    have hd1 : 1 ≤ d := Nat.div_pos h1 hP_pos
    have hd9 : d ≤ 9 := by
      have hP10 : 10 ^ (m + 2) = 10 * P := by simp only [P, pow_succ']
      have : d * P < 10 * P := by omega
      exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right hP_pos).mp this)
    have hP_even : Even P := ⟨5 * 10 ^ m, by simp only [P, pow_succ']; ring⟩
    have hrodd : Odd r := by
      rcases hP_even with ⟨q, hq⟩
      have hmul : d * P = 2 * (d * q) := by rw [hq]; ring
      exact ⟨n - 1 - d * q, by omega⟩
    have hn_eq : n = (d * P + r + 1) / 2 := by omega
    have hr_add_le : r + 1 ≤ P := by omega
    set y : ℝ := ((r + 1 : ℕ) : ℝ) / (P : ℝ)
    have hP_real : (P : ℝ) = (10 : ℝ) ^ (m + 1) := by simp [P]
    have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast hP_pos.ne'
    have hdy_pos : 0 < (d : ℝ) + y := by positivity
    have hg_n : oddUpperBound n =
        (25 / 44 : ℝ) * (((d : ℝ) + y) ^ log10FortyFive * (45 : ℝ) ^ (m + 1) - 1) := by
      rw [oddUpperBound_eq_rpow hn]
      have h2n : ((2 * n : ℕ) : ℝ) = ((d : ℝ) + y) * (10 : ℝ) ^ (m + 1) := by
        have hnat : 2 * n = d * P + (r + 1) := by omega
        rw [hnat, ← hP_real, add_mul]
        simp only [y, div_mul_cancel₀ _ hP_ne]
        push_cast
        ring
      rw [h2n, Real.mul_rpow hdy_pos.le (by positivity), ten_pow_rpow_log10FortyFive]
    have hb_n := oddSigmaProd_mul_pow_ten_add (m := m + 1) (d := d) (r := r)
      (Nat.succ_pos m) hd1 (by omega) hr_lt hrodd
    simp only [Nat.add_sub_cancel] at hb_n
    rw [← hn_eq] at hb_n
    by_cases hrm : r < 10 ^ m
    · simp only [hrm, ↓reduceIte, mul_zero, add_zero] at hb_n
      have hzero := concaveGap_zero_nonneg hd1 hd9
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hy_pos : (0 : ℝ) < y := by positivity
      have hα_pos : (0 : ℝ) < log10FortyFive := by linarith [one_lt_log10FortyFive]
      have hrpow_lt : (d : ℝ) ^ log10FortyFive < ((d : ℝ) + y) ^ log10FortyFive :=
        Real.rpow_lt_rpow hd_pos.le (by linarith) hα_pos
      have h45_pos : (0 : ℝ) < (45 : ℝ) ^ (m + 1) := by positivity
      have hdiff : oddUpperBound n - (oddSigmaProd n : ℝ) =
          (5 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) *
            ((5 / 11 : ℝ) * ((d : ℝ) + y) ^ log10FortyFive -
              ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1))) := by
        rw [hg_n, hb_n]
        ring
      have hstrict : (oddSigmaProd n : ℝ) < oddUpperBound n := by
        have hinner : 0 < (5 / 11 : ℝ) * ((d : ℝ) + y) ^ log10FortyFive -
            ((5 / 11 : ℝ) + (2 / 9 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) := by linarith
        nlinarith
      exact ⟨hstrict.le, fun h ↦ absurd h hstrict.ne⟩
    · simp only [hrm, ↓reduceIte] at hb_n
      have hr_half_pos : 1 ≤ (r + 1) / 2 := by
        rcases hrodd with ⟨t, ht⟩
        omega
      have h2r_sub : 2 * ((r + 1) / 2) - 1 = r := by
        rcases hrodd with ⟨t, ht⟩
        omega
      have h2r_eq : 2 * ((r + 1) / 2) = r + 1 := by
        rcases hrodd with ⟨t, ht⟩
        omega
      have hih_le : (oddSigmaProd ((r + 1) / 2) : ℝ) ≤ oddUpperBound ((r + 1) / 2) :=
        (ih ((r + 1) / 2) hr_half_pos (by omega) (by omega)).1
      have hy_pos : (0 : ℝ) < y := by positivity
      have hg_r : oddUpperBound ((r + 1) / 2) =
          (25 / 44 : ℝ) * (y ^ log10FortyFive * (45 : ℝ) ^ (m + 1) - 1) := by
        rw [oddUpperBound_eq_rpow hr_half_pos]
        have hr1 : ((2 * ((r + 1) / 2) : ℕ) : ℝ) = y * (10 : ℝ) ^ (m + 1) := by
          rw [h2r_eq, ← hP_real]
          simp only [y, div_mul_cancel₀ _ hP_ne]
        rw [hr1, Real.mul_rpow hy_pos.le (by positivity), ten_pow_rpow_log10FortyFive]
      have h45_step : (45 : ℝ) ^ (m + 1) = (45 : ℝ) ^ m * 45 := pow_succ (45 : ℝ) m
      have hdiff : oddUpperBound n - (oddSigmaProd n : ℝ) =
          (5 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) * concaveGap d y +
            (d : ℝ) * (oddUpperBound ((r + 1) / 2) - (oddSigmaProd ((r + 1) / 2) : ℝ)) := by
        rw [hg_n, hb_n, concaveGap_def, hg_r, h45_step]
        ring
      have hy1 : 1 / 10 ≤ y := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by exact_mod_cast hP_pos)]
        have hnat : P ≤ 10 * (r + 1) := by
          have : P = 10 * 10 ^ m := by simp only [P, pow_succ']
          omega
        have hcast : (P : ℝ) ≤ 10 * ((r + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hy2 : y ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hP_pos)]
        exact_mod_cast hr_add_le
      have hgap : 0 ≤ concaveGap d y := concaveGap_nonneg hd1 hd9 hy1 hy2
      have h45_pos : (0 : ℝ) < (45 : ℝ) ^ (m + 1) := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hle : (oddSigmaProd n : ℝ) ≤ oddUpperBound n := by nlinarith
      refine ⟨hle, fun heq ↦ ?_⟩
      have hterm1 : (5 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) * concaveGap d y = 0 := by nlinarith
      have hgap0 : concaveGap d y = 0 := by
        rcases mul_eq_zero.mp hterm1 with hcoeff | hgz
        · exfalso
          have : 0 < (5 / 4 : ℝ) * (45 : ℝ) ^ (m + 1) := by positivity
          linarith
        · exact hgz
      obtain ⟨hd_eq9, hy_eq1⟩ := (concaveGap_eq_zero_iff hd1 hd9 hy1 hy2).mp hgap0
      have hr_eq : r + 1 = P := by
        have hcast : ((r + 1 : ℕ) : ℝ) = (P : ℝ) := (div_eq_one_iff_eq hP_ne).mp hy_eq1
        exact_mod_cast hcast
      rw [hd_eq9] at hdiv
      omega

/-- Sharp analytic upper bound `b(n) ≤ g(n)` for every `n ≥ 1`. -/
theorem oddSigmaProd_le_upperBound {n : ℕ} (hn : 1 ≤ n) :
    (oddSigmaProd n : ℝ) ≤ oddUpperBound n := by
  obtain ⟨m, hm1, hm2⟩ := exists_pow_ten_bounds (k := 2 * n - 1) (by omega)
  exact (oddSigmaProd_upperBound_by_digits m n hn hm1 hm2).1

/-- Exact equality characterization `b(n) = g(n) ↔ ∃ k, n = 5 * 10 ^ k` for `n ≥ 1`. -/
theorem oddSigmaProd_eq_upperBound_iff {n : ℕ} (hn : 1 ≤ n) :
    (oddSigmaProd n : ℝ) = oddUpperBound n ↔ ∃ k : ℕ, n = 5 * 10 ^ k := by
  constructor
  · intro heq
    obtain ⟨m, hm1, hm2⟩ := exists_pow_ten_bounds (k := 2 * n - 1) (by omega)
    exact ⟨m, (oddSigmaProd_upperBound_by_digits m n hn hm1 hm2).2 heq⟩
  · rintro ⟨k, rfl⟩
    exact oddSigmaProd_five_mul_pow_eq_upperBound k

/-- Combined upper bound and equality characterization for `oddSigmaProd`. -/
theorem oddSigmaProd_upperBound_theorem {n : ℕ} (hn : 1 ≤ n) :
    (oddSigmaProd n : ℝ) ≤ oddUpperBound n ∧
      ((oddSigmaProd n : ℝ) = oddUpperBound n ↔ ∃ k : ℕ, n = 5 * 10 ^ k) :=
  ⟨oddSigmaProd_le_upperBound hn, oddSigmaProd_eq_upperBound_iff hn⟩

end Papers.arxiv_2203_07227

end
