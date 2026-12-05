module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized Kneser graphs", arXiv:2203.14036 (v1), https://arxiv.org/abs/2203.14036.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2203_14036.UpperBound

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_14036.SeparatorLowerBound

/-!
# Constant-Gap Treewidth Thresholds for Generalized Kneser Graphs

This module formalizes under standard Lean axioms Metsch's explicit threshold function $K(c)$ and
refined threshold condition for generalized Kneser graphs $K(n, k, k - c)$ of fixed difference
$c = k - t \ge 1$. Whenever $k$ is at least the threshold and $n \ge (t + 1)(k + 1 - t)$, the
treewidth equals $\binom{n}{k} - \binom{n - t}{k - t} - 1$; combined with strict non-tightness
below Wilson's threshold, this characterizes equality for all $n > 2k - t$. We also determine the
sharp refined integer thresholds $K'(1) = 12$, $K'(2) = 54$, $K'(3) = 195$, and $K'(4) = 626$.

## Main declarations

* `Papers.arxiv_2203_14036.metschKRat`,
  `Papers.arxiv_2203_14036.metschK`,
  `Papers.arxiv_2203_14036.cast_metschKRat`,
  `Papers.arxiv_2203_14036.quadratic_le_metschK`,
  `Papers.arxiv_2203_14036.two_mul_lt_metschK`,
  `Papers.arxiv_2203_14036.metschK_one`,
  `Papers.arxiv_2203_14036.metschK_two`,
  `Papers.arxiv_2203_14036.metschK_three`,
  `Papers.arxiv_2203_14036.metschK_four`: Metsch's explicit rational/real constant-gap threshold
  $K(c) = c - 1 + 3\sum_{s = 1}^{c} \binom{c - 1}{s - 1}\binom{c + 1}{s}\binom{c + s}{s}
  \frac{1}{c^{s - 1}}$, lower bound $2c < K(c)$ for $c \ge 1$, and exact values for
  $c \in \{1, 2, 3, 4\}$.
* `Papers.arxiv_2203_14036.metschRefinedRHS`,
  `Papers.arxiv_2203_14036.metschRefinedBound`,
  `Papers.arxiv_2203_14036.metschRefinedRHS_denom_pos`,
  `Papers.arxiv_2203_14036.metschRefinedRHS_mono`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_metschRefinedBound`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_metschRefinedBound'`,
  `Papers.arxiv_2203_14036.metschRefinedBound_of_metschK_le`: refined product-sum threshold
  predicate at $n_{\min} = (t + 1)(c + 1)$, denominator positivity guard, monotonicity in $k$ for
  $2c \le k$, sufficiency for exact treewidth, and implication from $K(c) \le k$.
* `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_metschK_le`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_metschK_le'`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_iff_of_metschK_le`,
  `Papers.arxiv_2203_14036.exists_threshold_treewidth_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.exists_threshold_treewidth_generalizedKneserGraph_eq`,
  `Papers.arxiv_2203_14036.exists_threshold_treewidth_generalizedKneserGraph_iff`: exact
  constant-gap treewidth formula for $k \ge K(c)$, biconditional characterization for $n > 2k - t$,
  and existence of an integer threshold $K(c) \ge 2c$.
* `Papers.arxiv_2203_14036.metschRefinedBound_one_iff`,
  `Papers.arxiv_2203_14036.metschRefinedBound_two_iff`,
  `Papers.arxiv_2203_14036.metschRefinedBound_three_iff`,
  `Papers.arxiv_2203_14036.metschRefinedBound_four_iff`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_sub_eq_one`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_sub_eq_two`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_sub_eq_three`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_sub_eq_four`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_twentyFour_twelve_eleven`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_oneFiftyNine_fiftyFour_fiftyTwo`:
  exact characterizations of the sharp refined thresholds $K'(1) = 12$, $K'(2) = 54$,
  $K'(3) = 195$, and $K'(4) = 626$, corresponding treewidth formulas, and concrete non-vacuity
  evaluations on $K(24, 12, 11)$ and $K(159, 54, 52)$.

## Source correspondence

Corresponds to Klaus Metsch, *On the treewidth of generalized Kneser graphs*, arXiv:2203.14036v1
(`main.tex`):

* Abstract (lines 42–45) and Section 2 (line 311): existence of $K(c) \ge 2c$ such that for
  $k \ge K(c)$ and $t = k - c$, $\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$
  if and only if $n \ge (t + 1)(k + 1 - t)$
  (`treewidth_generalizedKneserGraph_eq_iff_of_metschK_le`,
  `exists_threshold_treewidth_generalizedKneserGraph_iff`).
* Section 1, Theorem  (lines 90–96): existence of an integer $K(c)$ for each
  $c \ge 1$ ensuring the exact treewidth formula for all $k \ge K(c)$, $t = k - c$, and
  $n \ge (t + 1)(k + 1 - t)$ (`exists_threshold_treewidth_generalizedKneserGraph`,
  `exists_threshold_treewidth_generalizedKneserGraph_eq`).
* Section 2, Corollary  (lines 272–309): definition of $K(c)$ and proof of
  the exact treewidth formula for $k \ge K(c)$ (`metschKRat`, `metschK`, `two_mul_lt_metschK`,
  `treewidth_generalizedKneserGraph_eq_of_metschK_le`,
  `treewidth_generalizedKneserGraph_eq_of_metschK_le'`).
* Section 2, equation `\eqref{eqnfinal1}` (line 296) and Remark (lines 313–315): refined inequality
  criterion and explicit sharp thresholds $K'(1) = 12$, $K'(2) = 54$, $K'(3) = 195$, and
  $K'(4) = 626$ (`metschRefinedRHS`, `metschRefinedBound`,
  `treewidth_generalizedKneserGraph_eq_of_metschRefinedBound`,
  `metschRefinedBound_one_iff`, `metschRefinedBound_two_iff`, `metschRefinedBound_three_iff`,
  `metschRefinedBound_four_iff`, `treewidth_generalizedKneserGraph_eq_of_sub_eq_one`,
  `treewidth_generalizedKneserGraph_eq_of_sub_eq_two`,
  `treewidth_generalizedKneserGraph_eq_of_sub_eq_three`,
  `treewidth_generalizedKneserGraph_eq_of_sub_eq_four`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_14036

/-! ### 1. Metsch's constant-gap threshold function `metschK` -/

private lemma sum_Icc_one_one {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ s ∈ Finset.Icc 1 1, f s = f 1 := by
  simp

private lemma sum_Icc_one_two {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ s ∈ Finset.Icc 1 2, f s = f 1 + f 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_Icc_succ_top (by decide), sum_Icc_one_one]

private lemma sum_Icc_one_three {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ s ∈ Finset.Icc 1 3, f s = f 1 + f 2 + f 3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_Icc_succ_top (by decide), sum_Icc_one_two]

private lemma sum_Icc_one_four {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ s ∈ Finset.Icc 1 4, f s = f 1 + f 2 + f 3 + f 4 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, Finset.sum_Icc_succ_top (by decide), sum_Icc_one_three]

private lemma prod_Icc_one_zero {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ∏ i ∈ Finset.Icc 1 0, f i = 1 := by
  simp

private lemma prod_Icc_one_one {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ∏ i ∈ Finset.Icc 1 1, f i = f 1 := by
  simp

private lemma prod_Icc_one_two {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ∏ i ∈ Finset.Icc 1 2, f i = f 1 * f 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, Finset.prod_Icc_succ_top (by decide), prod_Icc_one_one]

private lemma prod_Icc_one_three {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ∏ i ∈ Finset.Icc 1 3, f i = f 1 * f 2 * f 3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Finset.prod_Icc_succ_top (by decide), prod_Icc_one_two]

/-- Rational-valued counterpart of Metsch's constant-gap threshold function
$K(c) = c - 1 + 3\sum_{s = 1}^{c} \binom{c - 1}{s - 1}\binom{c + 1}{s}\binom{c + s}{s}
\frac{1}{c^{s - 1}}$. -/
def metschKRat (c : ℕ) : ℚ :=
  (c : ℚ) - 1 + 3 * ∑ s ∈ Finset.Icc 1 c,
    ((c - 1).choose (s - 1) : ℚ) * ((c + 1).choose s : ℚ) * ((c + s).choose s : ℚ) *
      (1 / (c : ℚ) ^ (s - 1))

/-- Definitional unfolding of `metschKRat`. -/
theorem metschKRat_def (c : ℕ) :
    metschKRat c =
      (c : ℚ) - 1 + 3 * ∑ s ∈ Finset.Icc 1 c,
        ((c - 1).choose (s - 1) : ℚ) * ((c + 1).choose s : ℚ) * ((c + s).choose s : ℚ) *
          (1 / (c : ℚ) ^ (s - 1)) := by
  rfl

/-- **Metsch's constant-gap threshold function**: for a positive integer $c \ge 1$,
$K(c) = c - 1 + 3\sum_{s = 1}^{c} \binom{c - 1}{s - 1}\binom{c + 1}{s}\binom{c + s}{s}
\frac{1}{c^{s - 1}}$ in $\mathbb{R}$. -/
noncomputable def metschK (c : ℕ) : ℝ :=
  (c : ℝ) - 1 + 3 * ∑ s ∈ Finset.Icc 1 c,
    ((c - 1).choose (s - 1) : ℝ) * ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
      (1 / (c : ℝ) ^ (s - 1))

/-- Definitional unfolding of `metschK`. -/
theorem metschK_def (c : ℕ) :
    metschK c =
      (c : ℝ) - 1 + 3 * ∑ s ∈ Finset.Icc 1 c,
        ((c - 1).choose (s - 1) : ℝ) * ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
          (1 / (c : ℝ) ^ (s - 1)) := by
  rfl

/-- Casting `metschKRat c` from $\mathbb{Q}$ to $\mathbb{R}$ recovers `metschK c`. -/
@[simp, grind =]
theorem cast_metschKRat (c : ℕ) : (metschKRat c : ℝ) = metschK c := by
  rw [metschKRat_def, metschK_def, ← Rat.coe_castHom, map_add, map_sub, map_mul, map_sum]
  simp [Rat.cast_pow]

/-- Lower bound from the $s = 1$ summand: for $c \ge 1$,
$c - 1 + 3(c + 1)^2 \le K(c)$. -/
theorem quadratic_le_metschK {c : ℕ} (hc : 1 ≤ c) :
    (c : ℝ) - 1 + 3 * ((c : ℝ) + 1) ^ 2 ≤ metschK c := by
  rw [metschK_def]
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 c := Finset.mem_Icc.mpr ⟨le_refl 1, hc⟩
  have hsingle := Finset.single_le_sum
    (f := fun s ↦ ((c - 1).choose (s - 1) : ℝ) * ((c + 1).choose s : ℝ) *
      ((c + s).choose s : ℝ) * (1 / (c : ℝ) ^ (s - 1)))
    (fun s _ ↦ by positivity) hmem
  have h1 :
      ((c - 1).choose (1 - 1) : ℝ) * ((c + 1).choose 1 : ℝ) *
        ((c + 1).choose 1 : ℝ) * (1 / (c : ℝ) ^ (1 - 1)) = ((c : ℝ) + 1) ^ 2 := by
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
      Nat.cast_add, pow_zero, div_one, one_mul, mul_one, sq]
  linarith

/-- For every $c \ge 1$, the threshold $K(c)$ strictly exceeds $2c$. -/
theorem two_mul_lt_metschK {c : ℕ} (hc : 1 ≤ c) : (2 * c : ℝ) < metschK c := by
  have hquad := quadratic_le_metschK hc
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  nlinarith

/-- For $c \ge 1$, `metschK c` is strictly positive. -/
theorem metschK_pos {c : ℕ} (hc : 1 ≤ c) : 0 < metschK c := by
  have hlt := two_mul_lt_metschK hc
  have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  linarith

/-- Exact evaluation $K(1) = 12$. -/
theorem metschK_one : metschK 1 = 12 := by
  rw [metschK_def, sum_Icc_one_one]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- Exact evaluation $K(2) = 55$. -/
theorem metschK_two : metschK 2 = 55 := by
  rw [metschK_def, sum_Icc_one_two]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- Exact evaluation $K(3) = \frac{590}{3}$. -/
theorem metschK_three : metschK 3 = 590 / 3 := by
  rw [metschK_def, sum_Icc_one_three]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-- Exact evaluation $K(4) = \frac{20121}{32}$. -/
theorem metschK_four : metschK 4 = 20121 / 32 := by
  rw [metschK_def, sum_Icc_one_four]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

/-! ### 2. Refined product-sum threshold condition and telescoping binomial identities -/

/-- Right-hand side of Metsch's refined constant-gap sum evaluated at the minimal ground-set size
$n_{\min} = (t + 1)(c + 1)$ (where $t = k - c$ and $n_{\min} - t = (k - c)c + c + 1$):
$\sum_{s = 1}^{c} \frac{3c!}{(c - s)!(s - 1)!}\binom{c + 1}{s}\binom{c + s}{s}
\prod_{i = 1}^{s - 1} \frac{k - c - i}{(k - c)c + c + 1 - i}$. -/
noncomputable def metschRefinedRHS (c k : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 c,
    (3 * (c.factorial : ℝ) / (((c - s).factorial : ℝ) * ((s - 1).factorial : ℝ))) *
      ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
      ∏ i ∈ Finset.Icc 1 (s - 1),
        (((k : ℝ) - (c : ℝ) - (i : ℝ)) /
          (((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 - (i : ℝ)))

/-- Definitional unfolding of `metschRefinedRHS`. -/
theorem metschRefinedRHS_def (c k : ℕ) :
    metschRefinedRHS c k =
      ∑ s ∈ Finset.Icc 1 c,
        (3 * (c.factorial : ℝ) / (((c - s).factorial : ℝ) * ((s - 1).factorial : ℝ))) *
          ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
          ∏ i ∈ Finset.Icc 1 (s - 1),
            (((k : ℝ) - (c : ℝ) - (i : ℝ)) /
              (((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 - (i : ℝ))) := by
  rfl

/-- **Refined constant-gap threshold condition**: for fixed $c \ge 1$ and vertex size $k$,
`metschRefinedBound c k` asserts that $(k - c)c + c + 1$ strictly exceeds `metschRefinedRHS c k`,
so that the scaled separator ratio inequality fails at $n_{\min} = (t + 1)(c + 1)$ and hence at
every $n \ge (t + 1)(c + 1)$. -/
def metschRefinedBound (c k : ℕ) : Prop :=
  metschRefinedRHS c k < ((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1

/-- Definitional unfolding of `metschRefinedBound` in terms of `metschRefinedRHS`. -/
theorem metschRefinedBound_def (c k : ℕ) :
    metschRefinedBound c k ↔
      metschRefinedRHS c k < ((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 := by
  rfl

/-- Expanded characterization of `metschRefinedBound` directly in terms of the factorial-binomial
product sum. -/
theorem metschRefinedBound_iff (c k : ℕ) :
    metschRefinedBound c k ↔
      (∑ s ∈ Finset.Icc 1 c,
        (3 * (c.factorial : ℝ) / (((c - s).factorial : ℝ) * ((s - 1).factorial : ℝ))) *
          ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
          ∏ i ∈ Finset.Icc 1 (s - 1),
            (((k : ℝ) - (c : ℝ) - (i : ℝ)) /
              (((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 - (i : ℝ)))) <
        ((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 := by
  rfl

/-- Totalization guard: whenever $1 \le c \le k$ and $i \le c - 1$, every denominator
$(k - c)c + c + 1 - i$ appearing in `metschRefinedRHS c k` is at least $2 > 0$. -/
theorem metschRefinedRHS_denom_pos {c k i : ℕ} (hc : 1 ≤ c) (hck : c ≤ k) (hi : i ≤ c - 1) :
    0 < ((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 - (i : ℝ) := by
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hck_real : (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast hck
  have hi_real : (i : ℝ) ≤ (c : ℝ) - 1 := by
    have h1 : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub hc, Nat.cast_one]
    rw [← h1]
    exact_mod_cast hi
  have hprod : 0 ≤ ((k : ℝ) - (c : ℝ)) * (c : ℝ) :=
    mul_nonneg (sub_nonneg.mpr hck_real) (by linarith)
  linarith

/-- Rewrites $\frac{3c!}{(c - s)!(s - 1)!}$ as $3c\binom{c - 1}{s - 1}$ for $1 \le s \le c$. -/
private lemma factorial_coeff_eq_mul_choose {c s : ℕ} (hc : 1 ≤ c) (hs1 : 1 ≤ s) (hsc : s ≤ c) :
    3 * (c.factorial : ℝ) / (((c - s).factorial : ℝ) * ((s - 1).factorial : ℝ)) =
      3 * (c : ℝ) * ((c - 1).choose (s - 1) : ℝ) := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  have hcs_eq : c' + 1 - s = c' - (s - 1) := by omega
  have hs_le : s - 1 ≤ c' := by omega
  have hcfac : (c' + 1).factorial = (c' + 1) * c'.factorial := Nat.factorial_succ c'
  have hchoose := Nat.choose_mul_factorial_mul_factorial hs_le
  rw [← hcs_eq] at hchoose
  have hden_ne : (((c' + 1 - s).factorial : ℝ) * ((s - 1).factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  simp only [Nat.add_sub_cancel]
  rw [div_eq_iff hden_ne, hcfac]
  have hchoose_real :
      (c'.factorial : ℝ) =
        (c'.choose (s - 1) : ℝ) * ((s - 1).factorial : ℝ) * ((c' + 1 - s).factorial : ℝ) := by
    exact_mod_cast hchoose.symm
  push_cast
  rw [hchoose_real]
  ring

/-- Falling-product identity $\binom{a - 1}{r} r! = \prod_{i = 1}^{r} (a - i)$ in $\mathbb{R}$ for
every $a \ge 1$ and $r \in \mathbb{N}$. -/
private lemma choose_sub_one_mul_factorial_eq_prod {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    ((a - 1).choose r : ℝ) * (r.factorial : ℝ) = ∏ i ∈ Finset.Icc 1 r, ((a : ℝ) - (i : ℝ)) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos r), ← ih, Nat.factorial_succ]
    rcases le_or_gt (r + 1) (a - 1) with hrle | hrgt
    · have hstep : (a - 1).choose (r + 1) * (r + 1) = (a - 1).choose r * (a - 1 - r) :=
        Nat.choose_succ_right_eq (a - 1) r
      have hstep_real :
          (((a - 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1)) =
            ((a - 1).choose r : ℝ) * ((a : ℝ) - ((r : ℝ) + 1)) := by
        have hsub : ((a - 1 - r : ℕ) : ℝ) = (a : ℝ) - ((r : ℝ) + 1) := by
          have h1 : a - 1 - r = a - (r + 1) := by omega
          have h2 : r + 1 ≤ a := by omega
          rw [h1, Nat.cast_sub h2, Nat.cast_add, Nat.cast_one]
        rw [← hsub]
        exact_mod_cast hstep
      push_cast
      calc ((a - 1).choose (r + 1) : ℝ) * (((r : ℝ) + 1) * (r.factorial : ℝ))
          = (((a - 1).choose (r + 1) : ℝ) * ((r : ℝ) + 1)) * (r.factorial : ℝ) := by ring
        _ = (((a - 1).choose r : ℝ) * ((a : ℝ) - ((r : ℝ) + 1))) * (r.factorial : ℝ) := by
            rw [hstep_real]
        _ = ((a - 1).choose r : ℝ) * (r.factorial : ℝ) * ((a : ℝ) - ((r : ℝ) + 1)) := by ring
    · have hzero : (a - 1).choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt hrgt
      rw [hzero, Nat.cast_zero, zero_mul]
      have ha_le : a ≤ r + 1 := by omega
      rcases eq_or_lt_of_le ha_le with rfl | hlt
      · push_cast
        ring
      · have hzero_prev : (a - 1).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hzero_prev, Nat.cast_zero, zero_mul, zero_mul]

/-- Falling-product identity $\binom{a}{s} s! = a \prod_{i = 1}^{s - 1} (a - i)$ in $\mathbb{R}$ for
$a \ge 1$ and $s \ge 1$. -/
private lemma choose_mul_factorial_eq_mul_prod {a : ℕ} (ha : 1 ≤ a) {s : ℕ} (hs : 1 ≤ s) :
    (a.choose s : ℝ) * (s.factorial : ℝ) =
      (a : ℝ) * ∏ i ∈ Finset.Icc 1 (s - 1), ((a : ℝ) - (i : ℝ)) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have habs : (a' + 1) * a'.choose r = (a' + 1).choose (r + 1) * (r + 1) :=
    Nat.add_one_mul_choose_eq a' r
  have habs_real :
      (((a' + 1 : ℕ) : ℝ) * (a'.choose r : ℝ)) =
        ((a' + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
    exact_mod_cast habs
  have hfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hprod := choose_sub_one_mul_factorial_eq_prod (Nat.le_add_left 1 a') r
  simp only [Nat.add_sub_cancel] at hprod ⊢
  rw [hfac, ← mul_assoc, ← habs_real, mul_assoc, hprod]

/-- Exact termwise algebraic identity relating each summand of the separator binomial sum
(multiplied by $3$) to the corresponding product-ratio summand of `metschRefinedRHS`. -/
private lemma separator_term_eq_refined_term {c t m s : ℕ} (hc : 1 ≤ c) (ht : 1 ≤ t)
    (hcm : c < m) (hs1 : 1 ≤ s) (hsc : s ≤ c) :
    3 * (((t - 1).choose (s - 1) * (c + 1).choose s *
        (c + s).choose s * (m - s).choose (c - s) : ℕ) : ℝ) =
      ((m.choose c : ℝ) / (m : ℝ)) *
        ((3 * (c.factorial : ℝ) / (((c - s).factorial : ℝ) * ((s - 1).factorial : ℝ))) *
          ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
          ∏ i ∈ Finset.Icc 1 (s - 1), (((t : ℝ) - (i : ℝ)) / ((m : ℝ) - (i : ℝ)))) := by
  rw [factorial_coeff_eq_mul_choose hc hs1 hsc]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := Nat.zero_lt_of_lt hcm
    exact_mod_cast this
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 (s - 1), ((m : ℝ) - (i : ℝ)) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi_le : i ≤ s - 1 := (Finset.mem_Icc.mp hi).2
    have him : (i : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : i < m)
    linarith
  have hm_prod := choose_mul_factorial_eq_mul_prod (by omega : 1 ≤ m) hs1
  have ht_prod := choose_sub_one_mul_factorial_eq_prod ht (s - 1)
  have hcmul : (m.choose c : ℝ) * (c.choose s : ℝ) =
      (m.choose s : ℝ) * ((m - s).choose (c - s) : ℝ) := by
    exact_mod_cast Nat.choose_mul hsc
  have hc_abs : (c.choose s : ℝ) * (s.factorial : ℝ) =
      (c : ℝ) * ((c - 1).choose (s - 1) : ℝ) * ((s - 1).factorial : ℝ) := by
    obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hs1
    have h1 : (c' + 1) * c'.choose r = (c' + 1).choose (r + 1) * (r + 1) :=
      Nat.add_one_mul_choose_eq c' r
    have h1_real :
        (((c' + 1 : ℕ) : ℝ) * (c'.choose r : ℝ)) =
          ((c' + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    have hsfac : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    simp only [Nat.add_sub_cancel]
    rw [hsfac, ← mul_assoc, ← h1_real]
  have hrel :
      ((m - s).choose (c - s) : ℝ) * ((s - 1).factorial : ℝ) *
        ((m : ℝ) * ∏ i ∈ Finset.Icc 1 (s - 1), ((m : ℝ) - (i : ℝ))) =
        (m.choose c : ℝ) * (c : ℝ) * ((c - 1).choose (s - 1) : ℝ) *
          ((s - 1).factorial : ℝ) ^ 2 := by
    calc ((m - s).choose (c - s) : ℝ) * ((s - 1).factorial : ℝ) *
          ((m : ℝ) * ∏ i ∈ Finset.Icc 1 (s - 1), ((m : ℝ) - (i : ℝ)))
        = ((m - s).choose (c - s) : ℝ) * ((s - 1).factorial : ℝ) *
            ((m.choose s : ℝ) * (s.factorial : ℝ)) := by rw [← hm_prod]
      _ = ((m.choose s : ℝ) * ((m - s).choose (c - s) : ℝ)) * (s.factorial : ℝ) *
            ((s - 1).factorial : ℝ) := by ring
      _ = ((m.choose c : ℝ) * (c.choose s : ℝ)) * (s.factorial : ℝ) *
            ((s - 1).factorial : ℝ) := by rw [← hcmul]
      _ = (m.choose c : ℝ) * ((c.choose s : ℝ) * (s.factorial : ℝ)) *
            ((s - 1).factorial : ℝ) := by ring
      _ = (m.choose c : ℝ) * ((c : ℝ) * ((c - 1).choose (s - 1) : ℝ) *
            ((s - 1).factorial : ℝ)) * ((s - 1).factorial : ℝ) := by rw [hc_abs]
      _ = (m.choose c : ℝ) * (c : ℝ) * ((c - 1).choose (s - 1) : ℝ) *
            ((s - 1).factorial : ℝ) ^ 2 := by ring
  have hsfac_ne : ((s - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Finset.prod_div_distrib, ← ht_prod]
  push_cast
  have hden_ne : (m : ℝ) * (∏ i ∈ Finset.Icc 1 (s - 1), ((m : ℝ) - (i : ℝ))) *
      ((s - 1).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm_pos.ne' hprod_pos.ne') hsfac_ne
  apply mul_right_cancel₀ hden_ne
  have hcancel1 :
      ((m.choose c : ℝ) / (m : ℝ)) *
        (3 * (c : ℝ) * ((c - 1).choose (s - 1) : ℝ) *
          ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
          ((((t - 1).choose (s - 1) : ℝ) * ((s - 1).factorial : ℝ)) /
            (∏ i ∈ Finset.Icc 1 (s - 1), ((m : ℝ) - (i : ℝ))))) *
        ((m : ℝ) * (∏ i ∈ Finset.Icc 1 (s - 1), ((m : ℝ) - (i : ℝ))) *
          ((s - 1).factorial : ℝ)) =
      3 * ((t - 1).choose (s - 1) : ℝ) * ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
        ((m.choose c : ℝ) * (c : ℝ) * ((c - 1).choose (s - 1) : ℝ) *
          ((s - 1).factorial : ℝ) ^ 2) := by
    field_simp [hm_pos.ne', hprod_pos.ne']
  rw [hcancel1, ← hrel]
  ring

/-- **Exact treewidth from the refined constant-gap bound**: for $c \ge 1$, $k > 2c$, $t = k - c$,
and $n \ge (t + 1)(k + 1 - t)$, if `metschRefinedBound c k` holds, then
$\mathrm{tw}(K(n, k, k - c)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_metschRefinedBound {c k t n : ℕ} (hc : 1 ≤ c)
    (hk : 2 * c < k) (hbound : metschRefinedBound c k) (ht : t = k - c)
    (hn : (t + 1) * (k + 1 - t) ≤ n) :
    (generalizedKneserGraph n k (k - c)).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  rw [← ht]
  have ht_pos : 0 < t := by omega
  have htk : t < k := by omega
  have hkt : k - t = c := by omega
  have hk1t : k + 1 - t = c + 1 := by omega
  have hmin : min t (k - t) = c := by omega
  have hn₂_nat : 2 * t + (k + 1 - t) * (k - t) ≤ 2 * n := by
    rw [hkt, hk1t]
    have hn' : (t + 1) * (c + 1) ≤ n := by rwa [hk1t] at hn
    have hct : c + 1 ≤ t := by omega
    nlinarith
  have hn₂ : (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ) := by
    have hcast : ((2 * t + (k + 1 - t) * (k - t) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hn₂_nat
    push_cast at hcast
    linarith
  refine treewidth_generalizedKneserGraph_eq_of_sum_le ht_pos htk hn hn₂ ?_
  rw [hmin, hkt]
  set m := n - t
  set m₀ := t * c + c + 1
  have hm₀_le_m : m₀ ≤ m := by
    have hn' : t + m₀ ≤ n := by
      have hid : t + m₀ = (t + 1) * (c + 1) := by dsimp only [m₀]; ring
      rw [hid, ← hk1t]
      exact hn
    dsimp only [m]
    omega
  have hcm₀ : c < m₀ := by
    dsimp only [m₀]
    omega
  have hcm : c < m := hcm₀.trans_le hm₀_le_m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hcm)
  have ht_cast : (t : ℝ) = (k : ℝ) - (c : ℝ) := by
    rw [ht, Nat.cast_sub (by omega : c ≤ k)]
  have hm₀_cast_t : (m₀ : ℝ) = (t : ℝ) * (c : ℝ) + (c : ℝ) + 1 := by
    dsimp only [m₀]
    push_cast
    ring
  have hm₀_cast : (m₀ : ℝ) = ((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 := by
    rw [hm₀_cast_t, ht_cast]
  have hsum_le :
      3 * (∑ s ∈ Finset.Icc 1 c,
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (c + s).choose s * (m - s).choose (c - s) : ℝ)) ≤
        ((m.choose c : ℝ) / (m : ℝ)) * metschRefinedRHS c k := by
    rw [Finset.mul_sum, metschRefinedRHS_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hsc⟩
    rw [hk1t]
    have hterm := separator_term_eq_refined_term hc (by omega : 1 ≤ t) hcm hs1 hsc
    push_cast at hterm
    rw [hterm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← ht_cast, ← hm₀_cast_t]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · have hi_le : i ≤ s - 1 := (Finset.mem_Icc.mp hi).2
      have hit : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : i ≤ t)
      have him : (i : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : i < m)
      exact div_nonneg (by linarith) (by linarith)
    · have hi_le : i ≤ s - 1 := (Finset.mem_Icc.mp hi).2
      have hit : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : i ≤ t)
      have him₀ : (i : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : i < m₀)
      have hm₀m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₀_le_m
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hrhs_lt : metschRefinedRHS c k < (m : ℝ) := by
    have hm₀m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm₀_le_m
    have hb : metschRefinedRHS c k < (m₀ : ℝ) := by
      rw [hm₀_cast]
      exact hbound
    exact hb.trans_le hm₀m
  have hprod_le : ((m.choose c : ℝ) / (m : ℝ)) * metschRefinedRHS c k ≤ (m.choose c : ℝ) := by
    calc ((m.choose c : ℝ) / (m : ℝ)) * metschRefinedRHS c k
        ≤ ((m.choose c : ℝ) / (m : ℝ)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hrhs_lt.le (by positivity)
      _ = (m.choose c : ℝ) := div_mul_cancel₀ _ hm_pos.ne'
  linarith

/-- Variant of `treewidth_generalizedKneserGraph_eq_of_metschRefinedBound` written directly on
`generalizedKneserGraph n k t`. -/
theorem treewidth_generalizedKneserGraph_eq_of_metschRefinedBound' {c k t n : ℕ} (hc : 1 ≤ c)
    (hk : 2 * c < k) (hbound : metschRefinedBound c k) (ht : t = k - c)
    (hn : (t + 1) * (k + 1 - t) ≤ n) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  conv_lhs => rw [ht]
  exact treewidth_generalizedKneserGraph_eq_of_metschRefinedBound hc hk hbound ht hn

/-- Whenever $c \ge 1$ and $K(c) \le k$, the refined threshold bound `metschRefinedBound c k`
holds. -/
theorem metschRefinedBound_of_metschK_le {c k : ℕ} (hc : 1 ≤ c) (hk : metschK c ≤ (k : ℝ)) :
    metschRefinedBound c k := by
  rw [metschRefinedBound_def, metschRefinedRHS_def]
  have h2c : (2 * c : ℝ) < (k : ℝ) := (two_mul_lt_metschK hc).trans_le hk
  have hk_gt : 2 * c < k := by
    have : ((2 * c : ℕ) : ℝ) < (k : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp this
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hsum_le :
      (∑ s ∈ Finset.Icc 1 c,
        (3 * (c.factorial : ℝ) / (((c - s).factorial : ℝ) * ((s - 1).factorial : ℝ))) *
          ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
          ∏ i ∈ Finset.Icc 1 (s - 1),
            (((k : ℝ) - (c : ℝ) - (i : ℝ)) /
              (((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 - (i : ℝ)))) ≤
        (c : ℝ) * (3 * ∑ s ∈ Finset.Icc 1 c,
          ((c - 1).choose (s - 1) : ℝ) * ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
            (1 / (c : ℝ) ^ (s - 1))) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hsc⟩
    rw [factorial_coeff_eq_mul_choose hc hs1 hsc]
    have hprod :
        (∏ i ∈ Finset.Icc 1 (s - 1),
            (((k : ℝ) - (c : ℝ) - (i : ℝ)) /
              (((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 - (i : ℝ)))) ≤
          1 / (c : ℝ) ^ (s - 1) := by
      have hpow : (1 / (c : ℝ) ^ (s - 1)) = ∏ _i ∈ Finset.Icc 1 (s - 1), (1 / (c : ℝ)) := by
        rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, one_div_pow]
      rw [hpow]
      refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · rcases Finset.mem_Icc.mp hi with ⟨_, hi_le⟩
        have hden := metschRefinedRHS_denom_pos hc (by omega : c ≤ k) (by omega : i ≤ c - 1)
        have hnum : 0 ≤ (k : ℝ) - (c : ℝ) - (i : ℝ) := by
          have : (i : ℝ) + (c : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : i + c ≤ k)
          linarith
        exact div_nonneg hnum hden.le
      · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi_le⟩
        have hden := metschRefinedRHS_denom_pos hc (by omega : c ≤ k) (by omega : i ≤ c - 1)
        rw [div_le_div_iff₀ hden hc_pos]
        have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
        have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        nlinarith
    have hcoeff_nonneg :
        0 ≤ 3 * (c : ℝ) * ((c - 1).choose (s - 1) : ℝ) *
          ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) := by positivity
    calc 3 * (c : ℝ) * ((c - 1).choose (s - 1) : ℝ) *
          ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
          ∏ i ∈ Finset.Icc 1 (s - 1),
            (((k : ℝ) - (c : ℝ) - (i : ℝ)) /
              (((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 - (i : ℝ)))
        ≤ 3 * (c : ℝ) * ((c - 1).choose (s - 1) : ℝ) *
            ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
            (1 / (c : ℝ) ^ (s - 1)) :=
          mul_le_mul_of_nonneg_left hprod hcoeff_nonneg
      _ = (c : ℝ) * 3 * (((c - 1).choose (s - 1) : ℝ) *
            ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
            (1 / (c : ℝ) ^ (s - 1))) := by ring
  have hk_eq :
      (c : ℝ) * (3 * ∑ s ∈ Finset.Icc 1 c,
        ((c - 1).choose (s - 1) : ℝ) * ((c + 1).choose s : ℝ) * ((c + s).choose s : ℝ) *
          (1 / (c : ℝ) ^ (s - 1))) =
        (c : ℝ) * (metschK c - (c : ℝ) + 1) := by
    rw [metschK_def]
    ring
  have h1 :
      (c : ℝ) * (metschK c - (c : ℝ) + 1) ≤ ((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) := by
    nlinarith
  linarith

/-! ### 3. Constant-gap treewidth formula and existence of threshold `K(c)` -/

/-- **Constant-gap treewidth theorem for `metschK`**: for $c \ge 1$, $k \ge K(c)$, $t = k - c$,
and $n \ge (t + 1)(k + 1 - t)$,
$\mathrm{tw}(K(n, k, k - c)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_metschK_le {c k t n : ℕ} (hc : 1 ≤ c)
    (hk : metschK c ≤ (k : ℝ)) (ht : t = k - c) (hn : (t + 1) * (k + 1 - t) ≤ n) :
    (generalizedKneserGraph n k (k - c)).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have h2c : 2 * c < k := by
    have hlt : ((2 * c : ℕ) : ℝ) < (k : ℝ) := by
      push_cast
      exact (two_mul_lt_metschK hc).trans_le hk
    exact Nat.cast_lt.mp hlt
  exact treewidth_generalizedKneserGraph_eq_of_metschRefinedBound hc h2c
    (metschRefinedBound_of_metschK_le hc hk) ht hn

/-- Variant of `treewidth_generalizedKneserGraph_eq_of_metschK_le` written directly on
`generalizedKneserGraph n k t`. -/
theorem treewidth_generalizedKneserGraph_eq_of_metschK_le' {c k t n : ℕ} (hc : 1 ≤ c)
    (hk : metschK c ≤ (k : ℝ)) (ht : t = k - c) (hn : (t + 1) * (k + 1 - t) ≤ n) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  conv_lhs => rw [ht]
  exact treewidth_generalizedKneserGraph_eq_of_metschK_le hc hk ht hn

/-- **Biconditional treewidth characterization above `metschK`**: for $c \ge 1$, $k \ge K(c)$,
$t = k - c$, and $n > 2k - t$, the treewidth of $K(n, k, t)$ equals
$\binom{n}{k} - \binom{n - t}{k - t} - 1$ if and only if $n \ge (t + 1)(k + 1 - t)$. -/
theorem treewidth_generalizedKneserGraph_eq_iff_of_metschK_le {c k t n : ℕ} (hc : 1 ≤ c)
    (hk : metschK c ≤ (k : ℝ)) (ht : t = k - c) (hn : 2 * k - t < n) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 ↔
      (t + 1) * (k + 1 - t) ≤ n := by
  refine ⟨fun heq ↦ ?_, treewidth_generalizedKneserGraph_eq_of_metschK_le' hc hk ht⟩
  have h2c : 2 * c < k := by
    have hlt : ((2 * c : ℕ) : ℝ) < (k : ℝ) := by
      push_cast
      exact (two_mul_lt_metschK hc).trans_le hk
    exact Nat.cast_lt.mp hlt
  have ht_pos : 0 < t := by omega
  have htk : t < k := by omega
  by_contra hnotle
  exact treewidth_generalizedKneserGraph_ne_of_lt ht_pos htk hn (not_le.mp hnotle) heq

/-- **Existence of a constant-gap threshold (with lower bound $2c \le K$)**: for each $c \ge 1$,
there exists a natural number $K \ge 2c$ such that for all $k \ge K$, $t = k - c$, and
$n \ge (t + 1)(k + 1 - t)$,
$\mathrm{tw}(K(n, k, k - c)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem exists_threshold_treewidth_generalizedKneserGraph_eq (c : ℕ) (hc : 1 ≤ c) :
    ∃ K : ℕ, 2 * c ≤ K ∧ ∀ ⦃k t n : ℕ⦄, K ≤ k → t = k - c → (t + 1) * (k + 1 - t) ≤ n →
      (generalizedKneserGraph n k (k - c)).treewidth =
        n.choose k - (n - t).choose (k - t) - 1 := by
  refine ⟨⌈metschK c⌉₊, ?_, fun k t n hk ht hn ↦ ?_⟩
  · have hlt : ((2 * c : ℕ) : ℝ) < (⌈metschK c⌉₊ : ℝ) := by
      push_cast
      exact (two_mul_lt_metschK hc).trans_le (Nat.le_ceil (metschK c))
    exact (Nat.cast_lt.mp hlt).le
  · have hk_real : metschK c ≤ (k : ℝ) :=
      (Nat.le_ceil (metschK c)).trans (by exact_mod_cast hk)
    exact treewidth_generalizedKneserGraph_eq_of_metschK_le hc hk_real ht hn

/-- **Existence of a constant-gap threshold**: for each $c \ge 1$, there exists a natural number
$K$ such that for all $k \ge K$, $t = k - c$, and $n \ge (t + 1)(k + 1 - t)$,
$\mathrm{tw}(K(n, k, k - c)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem exists_threshold_treewidth_generalizedKneserGraph (c : ℕ) (hc : 1 ≤ c) :
    ∃ K : ℕ, ∀ ⦃k t n : ℕ⦄, K ≤ k → t = k - c → (t + 1) * (k + 1 - t) ≤ n →
      (generalizedKneserGraph n k (k - c)).treewidth =
        n.choose k - (n - t).choose (k - t) - 1 := by
  obtain ⟨K, _, hK⟩ := exists_threshold_treewidth_generalizedKneserGraph_eq c hc
  exact ⟨K, hK⟩

/-- **Biconditional threshold theorem**: for each $c \ge 1$, there exists $K \ge 2c$ such that for
all $k \ge K$, $t = k - c$, and $n > 2k - t$,
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$ if and only if
$n \ge (t + 1)(k + 1 - t)$. -/
theorem exists_threshold_treewidth_generalizedKneserGraph_iff (c : ℕ) (hc : 1 ≤ c) :
    ∃ K : ℕ, 2 * c ≤ K ∧ ∀ ⦃k t n : ℕ⦄, K ≤ k → t = k - c → 2 * k - t < n →
      ((generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 ↔
        (t + 1) * (k + 1 - t) ≤ n) := by
  refine ⟨⌈metschK c⌉₊, ?_, fun k t n hk ht hn ↦ ?_⟩
  · have hlt : ((2 * c : ℕ) : ℝ) < (⌈metschK c⌉₊ : ℝ) := by
      push_cast
      exact (two_mul_lt_metschK hc).trans_le (Nat.le_ceil (metschK c))
    exact (Nat.cast_lt.mp hlt).le
  · have hk_real : metschK c ≤ (k : ℝ) :=
      (Nat.le_ceil (metschK c)).trans (by exact_mod_cast hk)
    exact treewidth_generalizedKneserGraph_eq_iff_of_metschK_le hc hk_real ht hn

/-! ### 4. Sharp refined thresholds $K'(c)$ for $c \in \{1, 2, 3, 4\}$ and concrete witnesses -/

/-- Monotonicity of `metschRefinedRHS c k` in $k$ on the valid parameter range $2c \le k_1 \le k_2$
($c \ge 1$). -/
theorem metschRefinedRHS_mono {c k₁ k₂ : ℕ} (hc : 1 ≤ c) (hk₁ : 2 * c ≤ k₁) (hk : k₁ ≤ k₂) :
    metschRefinedRHS c k₁ ≤ metschRefinedRHS c k₂ := by
  rw [metschRefinedRHS_def, metschRefinedRHS_def]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  rcases Finset.mem_Icc.mp hs with ⟨_, hsc⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rcases Finset.mem_Icc.mp hi with ⟨_, hi_le⟩
    have hden := metschRefinedRHS_denom_pos hc (by omega : c ≤ k₁) (by omega : i ≤ c - 1)
    have hnum : 0 ≤ (k₁ : ℝ) - (c : ℝ) - (i : ℝ) := by
      have : (i : ℝ) + (c : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast (by omega : i + c ≤ k₁)
      linarith
    exact div_nonneg hnum hden.le
  · rcases Finset.mem_Icc.mp hi with ⟨hi1, hi_le⟩
    have hden₁ := metschRefinedRHS_denom_pos hc (by omega : c ≤ k₁) (by omega : i ≤ c - 1)
    have hden₂ := metschRefinedRHS_denom_pos hc (by omega : c ≤ k₂) (by omega : i ≤ c - 1)
    rw [div_le_div_iff₀ hden₁ hden₂]
    have hk_real : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
    have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hdiff :
        ((k₂ : ℝ) - (c : ℝ) - (i : ℝ)) *
          (((k₁ : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 - (i : ℝ)) -
        ((k₁ : ℝ) - (c : ℝ) - (i : ℝ)) *
          (((k₂ : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 - (i : ℝ)) =
        ((k₂ : ℝ) - (k₁ : ℝ)) * ((c : ℝ) + 1 + ((c : ℝ) - 1) * (i : ℝ)) := by
      ring
    have hnonneg : 0 ≤ ((k₂ : ℝ) - (k₁ : ℝ)) * ((c : ℝ) + 1 + ((c : ℝ) - 1) * (i : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr hk_real) (by nlinarith)
    linarith

/-- Computable rational evaluator for `metschRefinedRHS c k` when $c \ge 1$. -/
private def metschRefinedRHSRat (c k : ℕ) : ℚ :=
  ∑ s ∈ Finset.Icc 1 c,
    3 * (c : ℚ) * ((c - 1).choose (s - 1) : ℚ) *
      ((c + 1).choose s : ℚ) * ((c + s).choose s : ℚ) *
      ∏ i ∈ Finset.Icc 1 (s - 1),
        (((k : ℚ) - (c : ℚ) - (i : ℚ)) /
          (((k : ℚ) - (c : ℚ)) * (c : ℚ) + (c : ℚ) + 1 - (i : ℚ)))

private lemma cast_metschRefinedRHSRat {c : ℕ} (hc : 1 ≤ c) (k : ℕ) :
    (metschRefinedRHSRat c k : ℝ) = metschRefinedRHS c k := by
  unfold metschRefinedRHSRat
  rw [metschRefinedRHS_def, ← Rat.coe_castHom, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rcases Finset.mem_Icc.mp hs with ⟨hs1, hsc⟩
  rw [factorial_coeff_eq_mul_choose hc hs1 hsc]
  simp only [map_mul, map_prod, Rat.coe_castHom, Rat.cast_div, Rat.cast_sub, Rat.cast_add,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]

/-- Interval refutation helper: if $2c \le a \le k \le b$ and `metschRefinedRHSRat c a` is at least
$(b - c)c + c + 1$, then `metschRefinedBound c k` fails by monotonicity. -/
private lemma not_metschRefinedBound_of_rat_ge {c a b k : ℕ} (hc : 1 ≤ c) (ha : 2 * c ≤ a)
    (hab : a ≤ k) (hkb : k ≤ b)
    (hrat : ((b : ℚ) - (c : ℚ)) * (c : ℚ) + (c : ℚ) + 1 ≤ metschRefinedRHSRat c a) :
    ¬ metschRefinedBound c k := by
  rw [metschRefinedBound_def, not_lt]
  have hmono := metschRefinedRHS_mono hc ha hab
  have hrat_real : ((b : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 ≤ metschRefinedRHS c a := by
    rw [← cast_metschRefinedRHSRat hc a]
    exact_mod_cast hrat
  have hkb_real : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
  have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hlhs : ((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 ≤
      ((b : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 := by
    nlinarith
  exact hlhs.trans (hrat_real.trans hmono)

/-- Interval verification helper: if $2c \le a \le k \le b$ and `metschRefinedRHSRat c b` is
strictly below $(a - c)c + c + 1$, then `metschRefinedBound c k` holds by monotonicity. -/
private lemma metschRefinedBound_of_rat_lt {c a b k : ℕ} (hc : 1 ≤ c) (ha : 2 * c ≤ a)
    (hab : a ≤ k) (hkb : k ≤ b)
    (hrat : metschRefinedRHSRat c b < ((a : ℚ) - (c : ℚ)) * (c : ℚ) + (c : ℚ) + 1) :
    metschRefinedBound c k := by
  rw [metschRefinedBound_def]
  have hmono := metschRefinedRHS_mono hc (ha.trans hab) hkb
  have hrat_real : metschRefinedRHS c b < ((a : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 := by
    rw [← cast_metschRefinedRHSRat hc b]
    exact_mod_cast hrat
  have hak_real : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hab
  have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hrhs : ((a : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 ≤
      ((k : ℝ) - (c : ℝ)) * (c : ℝ) + (c : ℝ) + 1 := by
    nlinarith
  exact (hmono.trans_lt hrat_real).trans_le hrhs

/-- Sharp refined threshold at $c = 1$: `metschRefinedBound 1 k` holds if and only if $12 \le k$. -/
theorem metschRefinedBound_one_iff (k : ℕ) : metschRefinedBound 1 k ↔ 12 ≤ k := by
  rw [metschRefinedBound_def, ← cast_metschRefinedRHSRat (by decide : 1 ≤ 1) k]
  have hrhs : metschRefinedRHSRat 1 k = 12 := by
    unfold metschRefinedRHSRat
    rw [sum_Icc_one_one, prod_Icc_one_zero]
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  rw [hrhs]
  constructor
  · intro hlt
    have hk_lt : (11 : ℝ) < (k : ℝ) := by norm_num at hlt; linarith
    have hk_nat : 11 < k := by exact_mod_cast hk_lt
    omega
  · intro hge
    have hk_ge : (12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    norm_num
    linarith

/-- Sharp refined threshold at $c = 2$: for $4 < k$, `metschRefinedBound 2 k` holds if and only if
$54 \le k$. -/
theorem metschRefinedBound_two_iff {k : ℕ} (hk : 4 < k) : metschRefinedBound 2 k ↔ 54 ≤ k := by
  constructor
  · intro hbound
    by_contra hlt
    rcases le_or_gt k 41 with hk41 | hk41
    · exact not_metschRefinedBound_of_rat_ge (c := 2) (a := 5) (b := 41)
        (by decide) (by decide) (Nat.succ_le_of_lt hk) hk41
        (by
          unfold metschRefinedRHSRat
          rw [sum_Icc_one_two, prod_Icc_one_zero, prod_Icc_one_one]
          norm_num [Nat.choose_eq_descFactorial_div_factorial])
        hbound
    · exact not_metschRefinedBound_of_rat_ge (c := 2) (a := 42) (b := 53)
        (by decide) (by decide) (Nat.succ_le_of_lt hk41) (by omega)
        (by
          unfold metschRefinedRHSRat
          rw [sum_Icc_one_two, prod_Icc_one_zero, prod_Icc_one_one]
          norm_num [Nat.choose_eq_descFactorial_div_factorial])
        hbound
  · intro hge
    rcases le_or_gt k 54 with hk54 | hk54
    · exact metschRefinedBound_of_rat_lt (c := 2) (a := 54) (b := 54)
        (by decide) (by decide) hge hk54
        (by
          unfold metschRefinedRHSRat
          rw [sum_Icc_one_two, prod_Icc_one_zero, prod_Icc_one_one]
          norm_num [Nat.choose_eq_descFactorial_div_factorial])
    · refine metschRefinedBound_of_metschK_le (by decide : 1 ≤ 2) ?_
      rw [metschK_two]
      exact_mod_cast (Nat.succ_le_of_lt hk54)

/-- Sharp refined threshold at $c = 3$: for $6 < k$, `metschRefinedBound 3 k` holds if and only if
$195 \le k$. -/
theorem metschRefinedBound_three_iff {k : ℕ} (hk : 6 < k) : metschRefinedBound 3 k ↔ 195 ≤ k := by
  constructor
  · intro hbound
    by_contra hlt
    rcases le_or_gt k 128 with hk128 | hk128
    · exact not_metschRefinedBound_of_rat_ge (c := 3) (a := 7) (b := 128)
        (by decide) (by decide) (Nat.succ_le_of_lt hk) hk128
        (by
          unfold metschRefinedRHSRat
          rw [sum_Icc_one_three, prod_Icc_one_zero, prod_Icc_one_one, prod_Icc_one_two]
          norm_num [Nat.choose_eq_descFactorial_div_factorial])
        hbound
    · rcases le_or_gt k 193 with hk193 | hk193
      · exact not_metschRefinedBound_of_rat_ge (c := 3) (a := 129) (b := 193)
          (by decide) (by decide) (Nat.succ_le_of_lt hk128) hk193
          (by
            unfold metschRefinedRHSRat
            rw [sum_Icc_one_three, prod_Icc_one_zero, prod_Icc_one_one, prod_Icc_one_two]
            norm_num [Nat.choose_eq_descFactorial_div_factorial])
          hbound
      · exact not_metschRefinedBound_of_rat_ge (c := 3) (a := 194) (b := 194)
          (by decide) (by decide) (Nat.succ_le_of_lt hk193) (by omega)
          (by
            unfold metschRefinedRHSRat
            rw [sum_Icc_one_three, prod_Icc_one_zero, prod_Icc_one_one, prod_Icc_one_two]
            norm_num [Nat.choose_eq_descFactorial_div_factorial])
          hbound
  · intro hge
    rcases le_or_gt k 196 with hk196 | hk196
    · exact metschRefinedBound_of_rat_lt (c := 3) (a := 195) (b := 196)
        (by decide) (by decide) hge hk196
        (by
          unfold metschRefinedRHSRat
          rw [sum_Icc_one_three, prod_Icc_one_zero, prod_Icc_one_one, prod_Icc_one_two]
          norm_num [Nat.choose_eq_descFactorial_div_factorial])
    · refine metschRefinedBound_of_metschK_le (by decide : 1 ≤ 3) ?_
      rw [metschK_three]
      have hk_real : (197 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk196)
      linarith

/-- Sharp refined threshold at $c = 4$: for $8 < k$, `metschRefinedBound 4 k` holds if and only if
$626 \le k$. -/
theorem metschRefinedBound_four_iff {k : ℕ} (hk : 8 < k) : metschRefinedBound 4 k ↔ 626 ≤ k := by
  constructor
  · intro hbound
    by_contra hlt
    rcases le_or_gt k 373 with hk373 | hk373
    · exact not_metschRefinedBound_of_rat_ge (c := 4) (a := 9) (b := 373)
        (by decide) (by decide) (Nat.succ_le_of_lt hk) hk373
        (by
          unfold metschRefinedRHSRat
          rw [sum_Icc_one_four, prod_Icc_one_zero, prod_Icc_one_one, prod_Icc_one_two,
            prod_Icc_one_three]
          norm_num [Nat.choose_eq_descFactorial_div_factorial])
        hbound
    · rcases le_or_gt k 623 with hk623 | hk623
      · exact not_metschRefinedBound_of_rat_ge (c := 4) (a := 374) (b := 623)
          (by decide) (by decide) (Nat.succ_le_of_lt hk373) hk623
          (by
            unfold metschRefinedRHSRat
            rw [sum_Icc_one_four, prod_Icc_one_zero, prod_Icc_one_one, prod_Icc_one_two,
              prod_Icc_one_three]
            norm_num [Nat.choose_eq_descFactorial_div_factorial])
          hbound
      · exact not_metschRefinedBound_of_rat_ge (c := 4) (a := 624) (b := 625)
          (by decide) (by decide) (Nat.succ_le_of_lt hk623) (by omega)
          (by
            unfold metschRefinedRHSRat
            rw [sum_Icc_one_four, prod_Icc_one_zero, prod_Icc_one_one, prod_Icc_one_two,
              prod_Icc_one_three]
            norm_num [Nat.choose_eq_descFactorial_div_factorial])
          hbound
  · intro hge
    rcases le_or_gt k 628 with hk628 | hk628
    · exact metschRefinedBound_of_rat_lt (c := 4) (a := 626) (b := 628)
        (by decide) (by decide) hge hk628
        (by
          unfold metschRefinedRHSRat
          rw [sum_Icc_one_four, prod_Icc_one_zero, prod_Icc_one_one, prod_Icc_one_two,
            prod_Icc_one_three]
          norm_num [Nat.choose_eq_descFactorial_div_factorial])
    · refine metschRefinedBound_of_metschK_le (by decide : 1 ≤ 4) ?_
      rw [metschK_four]
      have hk_real : (629 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk628)
      linarith

/-- **Sharp $c = 1$ treewidth formula**: for $12 \le k$, $t = k - 1$, and $2(t + 1) \le n$,
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_sub_eq_one {k t n : ℕ} (hk : 12 ≤ k)
    (ht : t = k - 1) (hn : 2 * (t + 1) ≤ n) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have hk_gt : 2 * 1 < k := Nat.lt_of_lt_of_le (by decide : 2 < 12) hk
  have hk1t : k + 1 - t = 2 := by omega
  have hn' : (t + 1) * (k + 1 - t) ≤ n := by rw [hk1t]; omega
  exact treewidth_generalizedKneserGraph_eq_of_metschRefinedBound' (by decide : 1 ≤ 1) hk_gt
    ((metschRefinedBound_one_iff k).mpr hk) ht hn'

/-- **Sharp $c = 2$ treewidth formula**: for $54 \le k$, $t = k - 2$, and $3(t + 1) \le n$,
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_sub_eq_two {k t n : ℕ} (hk : 54 ≤ k)
    (ht : t = k - 2) (hn : 3 * (t + 1) ≤ n) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have hk_gt : 4 < k := Nat.lt_of_lt_of_le (by decide : 4 < 54) hk
  have hk1t : k + 1 - t = 3 := by omega
  have hn' : (t + 1) * (k + 1 - t) ≤ n := by rw [hk1t]; omega
  exact treewidth_generalizedKneserGraph_eq_of_metschRefinedBound' (by decide : 1 ≤ 2) hk_gt
    ((metschRefinedBound_two_iff hk_gt).mpr hk) ht hn'

/-- **Sharp $c = 3$ treewidth formula**: for $195 \le k$, $t = k - 3$, and $4(t + 1) \le n$,
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_sub_eq_three {k t n : ℕ} (hk : 195 ≤ k)
    (ht : t = k - 3) (hn : 4 * (t + 1) ≤ n) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have hk_gt : 6 < k := Nat.lt_of_lt_of_le (by decide : 6 < 195) hk
  have hk1t : k + 1 - t = 4 := by omega
  have hn' : (t + 1) * (k + 1 - t) ≤ n := by rw [hk1t]; omega
  exact treewidth_generalizedKneserGraph_eq_of_metschRefinedBound' (by decide : 1 ≤ 3) hk_gt
    ((metschRefinedBound_three_iff hk_gt).mpr hk) ht hn'

/-- **Sharp $c = 4$ treewidth formula**: for $626 \le k$, $t = k - 4$, and $5(t + 1) \le n$,
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_sub_eq_four {k t n : ℕ} (hk : 626 ≤ k)
    (ht : t = k - 4) (hn : 5 * (t + 1) ≤ n) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have hk_gt : 8 < k := Nat.lt_of_lt_of_le (by decide : 8 < 626) hk
  have hk1t : k + 1 - t = 5 := by omega
  have hn' : (t + 1) * (k + 1 - t) ≤ n := by rw [hk1t]; omega
  exact treewidth_generalizedKneserGraph_eq_of_metschRefinedBound' (by decide : 1 ≤ 4) hk_gt
    ((metschRefinedBound_four_iff hk_gt).mpr hk) ht hn'

/-- Concrete non-vacuity witness at the minimal $c = 1$ threshold parameters $(n, k, t) =
(24, 12, 11)$ (where $k = K(1) = K'(1) = 12$ and $n = 2(t + 1) = 24$):
$\mathrm{tw}(K(24, 12, 11)) = \binom{24}{12} - 13 - 1 = 2704142$. -/
theorem treewidth_generalizedKneserGraph_twentyFour_twelve_eleven :
    (generalizedKneserGraph 24 12 11).treewidth = (24 : ℕ).choose 12 - 13 - 1 ∧
      (generalizedKneserGraph 24 12 11).treewidth = 2704142 := by
  have h := treewidth_generalizedKneserGraph_eq_of_sub_eq_one
    (k := 12) (t := 11) (n := 24) (by decide) rfl (by decide)
  have h13 : (24 - 11).choose (12 - 11) = 13 := by decide
  have hval : (24 : ℕ).choose 12 - 13 - 1 = 2704142 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial]
  rw [h13] at h
  exact ⟨h, h.trans hval⟩

/-- Concrete non-vacuity witness strictly between the refined and unrefined $c = 2$ thresholds at
$(n, k, t) = (159, 54, 52)$ (where $K'(2) = 54 = k < 55 = K(2)$ and $n = 3(t + 1) = 159$):
$\mathrm{tw}(K(159, 54, 52)) = \binom{159}{54} - \binom{107}{2} - 1$. -/
theorem treewidth_generalizedKneserGraph_oneFiftyNine_fiftyFour_fiftyTwo :
    (generalizedKneserGraph 159 54 52).treewidth =
      (159 : ℕ).choose 54 - (107 : ℕ).choose 2 - 1 := by
  have h := treewidth_generalizedKneserGraph_eq_of_sub_eq_two
    (k := 54) (t := 52) (n := 159) (by decide) rfl (by decide)
  have hsub : (159 - 52).choose (54 - 52) = (107 : ℕ).choose 2 := by decide
  rwa [hsub] at h

end Papers.arxiv_2203_14036
end
