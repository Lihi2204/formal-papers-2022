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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2203_14036.UpperBound

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_14036.SeparatorLowerBound

/-!
# General Cubic Treewidth Bound for Generalized Kneser Graphs

This module formalizes under standard Lean axioms Metsch's general cubic lower threshold on $n$
under which the generalized Kneser graph $K(n, k, t)$ ($1 < t < k$) has exact treewidth
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$.

Starting from the separator binomial sum criterion, each summand is bounded via factorial power
estimates $\binom{a}{b} \le a^b / b!$ and falling-ratio estimates
$\binom{n - t - s}{k - t - s} \le \left(\frac{k - t}{n - t}\right)^s \binom{n - t}{k - t}$,
reducing the separator sum to the auxiliary series
$\sum_{s = 1}^{t} \frac{c^s}{(s - 1)! (s!)^2}$. Both the small-$t$ regime ($2 \le t \le 16$,
with constant factor $6$) and the large-$t$ regime ($t \ge 17$, with factor $(t - 1) / \ln t$) are
established unconditionally, yielding both the shifted bound with additive term $t$ and the
unshifted main bound of the paper.

## Main declarations

* `Papers.arxiv_2203_14036.choose_mul_factorial_le_pow`,
  `Papers.arxiv_2203_14036.choose_le_pow_div_factorial`,
  `Papers.arxiv_2203_14036.choose_sub_mul_pow_le`,
  `Papers.arxiv_2203_14036.choose_sub_le_div_pow_mul_choose`: elementary binomial-factorial and
  shifted binomial ratio bounds.
* `Papers.arxiv_2203_14036.metschSeries`,
  `Papers.arxiv_2203_14036.metschSeries_def`,
  `Papers.arxiv_2203_14036.metschSeries_mono`,
  `Papers.arxiv_2203_14036.metschSeries_le_quad_add_exp`,
  `Papers.arxiv_2203_14036.metschSeries_lt_of_le_six_div_thirtyFive`,
  `Papers.arxiv_2203_14036.metschSeries_lt_of_le_div_six`,
  `Papers.arxiv_2203_14036.metschSeries_lt_of_le_log`,
  `Papers.arxiv_2203_14036.four_mul_log_add_sq_lt_sub_one`: Metsch's auxiliary series
  $\sum_{s = 1}^{t} \frac{c^s}{(s - 1)! (s!)^2}$, its quadratic-plus-exponential upper bound,
  and strict upper bounds by $(t - 1) / 3$ in both the $2 \le t \le 16$ and $t \ge 17$ regimes.
* `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_add_bound`: exact treewidth
  formula $\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$ under the additive-$t$
  cubic bound on $n$.
* `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_succ_eq`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_bound`: exact treewidth formula
  at $k = t + 1$ for $n \ge \max(2(t + 1), t + 12)$ and under the unshifted general cubic bound on
  $n$ for all $1 < t < k$.
* `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_thirtySix_three_two`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_thirtyEight_three_two`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_sixHundred_eighteen_seventeen`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eightHundred_nineteen_seventeen`:
  concrete non-degenerate evaluations in both the $2 \le t \le 16$ and $t \ge 17$ regimes.

## Source correspondence

Corresponds to Klaus Metsch, *On the treewidth of generalized Kneser graphs*, arXiv:2203.14036v1
(`main.tex`):

* Section 2, lines 336–356, equations  and : binomial-factorial
  estimates and reduction of the separator sum to $\sum_{s = 1}^{t} \frac{c^s}{(s - 1)! (s!)^2}$
  (`choose_le_pow_div_factorial`, `choose_sub_le_div_pow_mul_choose`, `metschSeries`).
* Section 2, lines 358–376, Case 1 and Case 2 of Corollary : small-$t$ and
  large-$t$ series bounds (`metschSeries_le_quad_add_exp`, `metschSeries_lt_of_le_div_six`,
  `metschSeries_lt_of_le_log`, `four_mul_log_add_sq_lt_sub_one`) and Corollary
  (`treewidth_generalizedKneserGraph_eq_of_add_bound`).
* Section 1, lines 100–113, Theorem , and Section 2, line 378: unshifted cubic
  bound on $n$ (`treewidth_generalizedKneserGraph_eq_of_bound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_14036

/-- Distributivity of division over a finite sum on `ℝ`. -/
private lemma finset_sum_div (S : Finset ℕ) (f : ℕ → ℝ) (a : ℝ) :
    (∑ s ∈ S, f s) / a = ∑ s ∈ S, f s / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-! ### 1. Elementary binomial and factorial inequalities -/

/-- Natural-number form of the binomial-factorial bound: $\binom{a}{b} b! \le a^b$ for all
$a, b \in \mathbb{N}$. -/
theorem choose_mul_factorial_le_pow (a b : ℕ) : a.choose b * b.factorial ≤ a ^ b := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    cases a with
    | zero => simp
    | succ m =>
      have hid : (m + 1).choose (b + 1) * (b + 1).factorial =
          (m + 1) * (m.choose b * b.factorial) := by
        calc (m + 1).choose (b + 1) * (b + 1).factorial
            = ((m + 1).choose (b + 1) * (b + 1)) * b.factorial := by
              rw [Nat.factorial_succ]
              ring
          _ = ((m + 1) * m.choose b) * b.factorial := by
              rw [← Nat.add_one_mul_choose_eq m b]
          _ = (m + 1) * (m.choose b * b.factorial) := by ring
      rw [hid, pow_succ']
      refine Nat.mul_le_mul_left (m + 1) ?_
      exact (ih m).trans (Nat.pow_le_pow_left (Nat.le_succ m) b)

/-- Real-valued binomial upper bound $\binom{a}{b} \le \frac{a^b}{b!}$ for all
$a, b \in \mathbb{N}$. -/
theorem choose_le_pow_div_factorial (a b : ℕ) :
    (a.choose b : ℝ) ≤ (a : ℝ) ^ b / (b.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  rw [le_div_iff₀ hfac]
  exact_mod_cast choose_mul_factorial_le_pow a b

/-- Clearing-denominators form of the shifted binomial ratio inequality: for $s \le d \le m$,
$\binom{m - s}{d - s} m^s \le d^s \binom{m}{d}$. -/
theorem choose_sub_mul_pow_le {m d s : ℕ} (hdm : d ≤ m) (hs : s ≤ d) :
    (m - s).choose (d - s) * m ^ s ≤ d ^ s * m.choose d := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs_lt : s < d := Nat.lt_of_succ_le hs
    have hms_pos : 0 < m - s := by omega
    refine Nat.le_of_mul_le_mul_right ?_ hms_pos
    have hstep : (m - (s + 1)).choose (d - (s + 1)) * (m - s) =
        (m - s).choose (d - s) * (d - s) := by
      set m' := m - (s + 1)
      set d' := d - (s + 1)
      have hm' : m - s = m' + 1 := by omega
      have hd' : d - s = d' + 1 := by omega
      rw [hm', hd', mul_comm (m'.choose d') (m' + 1), Nat.add_one_mul_choose_eq m' d']
    have hcross : (d - s) * m ≤ d * (m - s) := by
      have h1 : d * (m - s) = d * m - d * s := Nat.mul_sub_left_distrib d m s
      have h2 : (d - s) * m = d * m - s * m := Nat.sub_mul d s m
      have h3 : s * m ≥ d * s := by
        rw [mul_comm d s]
        exact Nat.mul_le_mul_left s hdm
      omega
    calc (m - (s + 1)).choose (d - (s + 1)) * m ^ (s + 1) * (m - s)
        = ((m - (s + 1)).choose (d - (s + 1)) * (m - s)) * m ^ s * m := by
          rw [pow_succ]
          ring
      _ = ((m - s).choose (d - s) * m ^ s) * ((d - s) * m) := by
          rw [hstep]
          ring
      _ ≤ (d ^ s * m.choose d) * (d * (m - s)) :=
          Nat.mul_le_mul (ih hs_lt.le) hcross
      _ = d ^ (s + 1) * m.choose d * (m - s) := by
          rw [pow_succ]
          ring

/-- Real-valued shifted binomial ratio bound: whenever $s \le d \le m$ and $0 < m$,
$\binom{m - s}{d - s} \le \left(\frac{d}{m}\right)^s \binom{m}{d}$. -/
theorem choose_sub_le_div_pow_mul_choose {m d s : ℕ} (hm : 0 < m) (hdm : d ≤ m) (hs : s ≤ d) :
    ((m - s).choose (d - s) : ℝ) ≤ ((d : ℝ) / (m : ℝ)) ^ s * (m.choose d : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hms_pos : (0 : ℝ) < (m : ℝ) ^ s := pow_pos hm_pos s
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hms_pos]
  exact_mod_cast choose_sub_mul_pow_le hdm hs

/-! ### 2. Metsch's auxiliary power series and small-$t$ geometric bound -/

/-- Metsch's auxiliary series $\sum_{s = 1}^{t} \frac{c^s}{(s - 1)! (s!)^2}$ controlling the
normalized separator binomial sum. -/
noncomputable def metschSeries (t : ℕ) (c : ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)

/-- Definitional unfolding of `metschSeries`. -/
theorem metschSeries_def (t : ℕ) (c : ℝ) :
    metschSeries t c =
      ∑ s ∈ Finset.Icc 1 t, c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) := by
  rfl

/-- At $t = 0$, `metschSeries 0 c` vanishes. -/
@[simp, grind =]
theorem metschSeries_zero (c : ℝ) : metschSeries 0 c = 0 := by
  simp [metschSeries_def]

/-- `metschSeries t c` is nonnegative whenever $0 \le c$. -/
theorem metschSeries_nonneg (t : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ metschSeries t c := by
  rw [metschSeries_def]
  exact Finset.sum_nonneg fun s _ ↦ by positivity

/-- `metschSeries t` is monotone nondecreasing on $[0, \infty)$. -/
theorem metschSeries_mono (t : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    metschSeries t c₁ ≤ metschSeries t c₂ := by
  rw [metschSeries_def, metschSeries_def]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hc₁ hc s) (by positivity)

/-- Termwise geometric bound for $s = j + 2 \ge 2$:
$\frac{(18 / 7)^{j + 1}}{(j + 1)! ((j + 2)!)^2} \le \frac{9}{14} \left(\frac{1}{7}\right)^j$. -/
private lemma term_eighteen_div_seven_le (j : ℕ) :
    ((18 : ℝ) / 7) ^ (j + 1) / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2) ≤
      ((9 : ℝ) / 14) * ((1 : ℝ) / 7) ^ j := by
  induction j with
  | zero => norm_num [Nat.factorial]
  | succ j ih =>
    have hden_ge : (18 : ℝ) * (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2) ≤
        ((j + 2).factorial : ℝ) * ((j + 3).factorial : ℝ) ^ 2 := by
      have hfac1 : ((j + 2).factorial : ℝ) = ((j + 2 : ℕ) : ℝ) * ((j + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (j + 1)
      have hfac2 : ((j + 3).factorial : ℝ) = ((j + 3 : ℕ) : ℝ) * ((j + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (j + 2)
      have hj2 : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 j
      have hj3 : (3 : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 j
      have hmul18 : (18 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ^ 2 := by nlinarith
      rw [hfac2]
      calc (18 : ℝ) * (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2)
          ≤ (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) ^ 2) *
              (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hmul18 (by positivity)
        _ = (((j + 2 : ℕ) : ℝ) * ((j + 1).factorial : ℝ)) *
              (((j + 3 : ℕ) : ℝ) * ((j + 2).factorial : ℝ)) ^ 2 := by ring
        _ = ((j + 2).factorial : ℝ) * (((j + 3 : ℕ) : ℝ) * ((j + 2).factorial : ℝ)) ^ 2 := by
            rw [← hfac1]
    calc ((18 : ℝ) / 7) ^ (j + 2) / (((j + 2).factorial : ℝ) * ((j + 3).factorial : ℝ) ^ 2)
        ≤ ((18 : ℝ) / 7) ^ (j + 2) /
            ((18 : ℝ) * (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (((18 : ℝ) / 7) ^ (j + 1) /
            (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2)) * ((1 : ℝ) / 7) := by
          rw [pow_succ]
          ring
      _ ≤ (((9 : ℝ) / 14) * ((1 : ℝ) / 7) ^ j) * ((1 : ℝ) / 7) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = ((9 : ℝ) / 14) * ((1 : ℝ) / 7) ^ (j + 1) := by
          rw [pow_succ]
          ring

/-- Finite geometric sum bound $\sum_{j = 0}^{m - 1} (1 / 7)^j \le 7 / 6$. -/
private lemma sum_one_div_seven_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 : ℝ) / 7) ^ j ≤ (7 : ℝ) / 6 := by
  have htel : ((6 : ℝ) / 7) * ∑ j ∈ Finset.range m, ((1 : ℝ) / 7) ^ j =
      1 - ((1 : ℝ) / 7) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hpow : (0 : ℝ) ≤ ((1 : ℝ) / 7) ^ m := by positivity
  linarith

/-- Small-$t$ series bound (with slack up to $\frac{6}{35}(t - 1)$): for every integer
$2 \le t \le 16$ and real $0 \le c \le \frac{6}{35}(t - 1)$, we have
`metschSeries t c < (t - 1) / 3`. -/
theorem metschSeries_lt_of_le_six_div_thirtyFive {t : ℕ} {c : ℝ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ 16)
    (hc₀ : 0 ≤ c) (hc : c ≤ ((6 : ℝ) / 35) * ((t - 1 : ℕ) : ℝ)) :
    metschSeries t c < ((t - 1 : ℕ) : ℝ) / 3 := by
  set d : ℝ := ((6 : ℝ) / 35) * ((t - 1 : ℕ) : ℝ)
  have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : 0 < d := by positivity
  have hd_le : d ≤ (18 : ℝ) / 7 := by
    have ht1_le : ((t - 1 : ℕ) : ℝ) ≤ 15 := by
      have : t - 1 ≤ 15 := by omega
      exact_mod_cast this
    dsimp only [d]
    linarith
  have hmono : metschSeries t c ≤ metschSeries t d := metschSeries_mono t hc₀ hc
  have hsplit : metschSeries t d =
      d + ∑ j ∈ Finset.range (t - 1),
        d ^ (j + 2) / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2) := by
    rw [metschSeries_def]
    have hIcc : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext s
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have h1 : d ^ 1 / (((1 - 1).factorial : ℝ) * ((1 : ℕ).factorial : ℝ) ^ 2) = d := by
      norm_num [Nat.factorial]
    rw [h1]
    congr 1
    refine Finset.sum_bij (fun s _ ↦ s - 2) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      have hs2 : s - 2 + 2 = s := by omega
      have hs1 : s - 2 + 1 = s - 1 := by omega
      rw [hs2, hs1]
  have htail : ∑ j ∈ Finset.range (t - 1),
        d ^ (j + 2) / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2) ≤
      d * ((3 : ℝ) / 4) := by
    calc ∑ j ∈ Finset.range (t - 1),
          d ^ (j + 2) / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2)
        = ∑ j ∈ Finset.range (t - 1),
            d * (d ^ (j + 1) / (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ']
          ring
      _ ≤ ∑ j ∈ Finset.range (t - 1),
            d * (((18 : ℝ) / 7) ^ (j + 1) /
              (((j + 1).factorial : ℝ) * ((j + 2).factorial : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hd_pos.le hd_le (j + 1))
            (by positivity)
      _ ≤ ∑ j ∈ Finset.range (t - 1), d * (((9 : ℝ) / 14) * ((1 : ℝ) / 7) ^ j) := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (term_eighteen_div_seven_le j) hd_pos.le
      _ = d * ((9 : ℝ) / 14) * ∑ j ∈ Finset.range (t - 1), ((1 : ℝ) / 7) ^ j := by
          simp only [← mul_assoc]
          rw [← Finset.mul_sum]
      _ ≤ d * ((9 : ℝ) / 14) * ((7 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left (sum_one_div_seven_pow_le (t - 1)) (by positivity)
      _ = d * ((3 : ℝ) / 4) := by ring
  have hbound : metschSeries t d ≤ ((7 : ℝ) / 4) * d := by
    rw [hsplit]
    linarith
  have hd_val : ((7 : ℝ) / 4) * d = ((3 : ℝ) / 10) * ((t - 1 : ℕ) : ℝ) := by
    dsimp only [d]
    ring
  linarith

/-- Specialization of the small-$t$ series bound to $0 \le c \le \frac{1}{6}(t - 1)$ for
$2 \le t \le 16$. -/
theorem metschSeries_lt_of_le_div_six {t : ℕ} {c : ℝ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ 16)
    (hc₀ : 0 ≤ c) (hc : c ≤ ((t - 1 : ℕ) : ℝ) / 6) :
    metschSeries t c < ((t - 1 : ℕ) : ℝ) / 3 := by
  refine metschSeries_lt_of_le_six_div_thirtyFive ht₁ ht₂ hc₀ (hc.trans ?_)
  have ht1_nonneg : (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-! ### 3. Exponential tail inequalities and large-$t$ logarithmic bounds -/

/-- Factorial lower bound $(s - 1)! s! \ge 12$ for $s \ge 3$. -/
private lemma twelve_le_factorial_pred_mul_factorial {s : ℕ} (hs : 3 ≤ s) :
    12 ≤ (s - 1).factorial * s.factorial := by
  have h1 : 2 ≤ (s - 1).factorial := by
    have : (2 : ℕ).factorial ≤ (s - 1).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have h2 : 6 ≤ s.factorial := by
    have : (3 : ℕ).factorial ≤ s.factorial := Nat.factorial_le hs
    simpa [Nat.factorial] using this
  nlinarith

/-- Factorial lower bound $(s - 1)! s! \ge 144$ for $s \ge 4$. -/
private lemma oneHundredFortyFour_le_factorial_pred_mul_factorial {s : ℕ} (hs : 4 ≤ s) :
    144 ≤ (s - 1).factorial * s.factorial := by
  have h1 : 6 ≤ (s - 1).factorial := by
    have : (3 : ℕ).factorial ≤ (s - 1).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have h2 : 24 ≤ s.factorial := by
    have : (4 : ℕ).factorial ≤ s.factorial := Nat.factorial_le hs
    simpa [Nat.factorial] using this
  nlinarith

/-- Tail exponential bound starting at $s = m \ge 1$: for $0 \le c$,
$\sum_{s \in \mathrm{Icc}\, m\, t} \frac{c^s}{s!} \le e^c - 1$. -/
private lemma sum_Icc_pow_div_factorial_le_exp_sub_one {m t : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc : 0 ≤ c) :
    ∑ s ∈ Finset.Icc m t, c ^ s / (s.factorial : ℝ) ≤ Real.exp c - 1 := by
  have hsub : insert 0 (Finset.Icc m t) ⊆ Finset.range (t + 1) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hs ⊢
    omega
  have h0_not_mem : 0 ∉ Finset.Icc m t := by
    simp only [Finset.mem_Icc]
    omega
  have hle_ins := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun s ↦ c ^ s / (s.factorial : ℝ)) hsub fun s _ _ ↦
      div_nonneg (pow_nonneg hc s) (Nat.cast_nonneg s.factorial)
  rw [Finset.sum_insert h0_not_mem] at hle_ins
  have h0_val : c ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
  have hexp := Real.sum_le_exp_of_nonneg hc (t + 1)
  linarith

/-- Quadratic-plus-exponential upper bound on `metschSeries`: for every $t \in \mathbb{N}$ and
$0 \le c$, `metschSeries t c ≤ c + c ^ 2 / 4 + (Real.exp c - 1) / 12`. -/
theorem metschSeries_le_quad_add_exp (t : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    metschSeries t c ≤ c + c ^ 2 / 4 + (Real.exp c - 1) / 12 := by
  rw [metschSeries_def]
  have hsplit : ∑ s ∈ Finset.Icc 1 t, c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) ≤
      c + c ^ 2 / 4 +
        ∑ s ∈ Finset.Icc 3 t, c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) := by
    have hsub : Finset.Icc 1 t ⊆ {1, 2} ∪ Finset.Icc 3 t := by
      intro s hs
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      omega
    have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 t) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs1
      rw [Finset.mem_Icc] at hs2
      omega
    calc ∑ s ∈ Finset.Icc 1 t, c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)
        ≤ ∑ s ∈ {1, 2} ∪ Finset.Icc 3 t,
            c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by positivity
      _ = (∑ s ∈ ({1, 2} : Finset ℕ),
            c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)) +
          ∑ s ∈ Finset.Icc 3 t, c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) :=
          Finset.sum_union hdisj
      _ = c + c ^ 2 / 4 +
          ∑ s ∈ Finset.Icc 3 t, c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) := by
          norm_num [Nat.factorial]
  have htail :
      ∑ s ∈ Finset.Icc 3 t, c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) ≤
        (Real.exp c - 1) / 12 := by
    calc ∑ s ∈ Finset.Icc 3 t, c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)
        ≤ ∑ s ∈ Finset.Icc 3 t, c ^ s / (12 * (s.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [Finset.mem_Icc] at hs
          have h12 : (12 : ℝ) ≤ ((s - 1).factorial : ℝ) * (s.factorial : ℝ) := by
            exact_mod_cast twelve_le_factorial_pred_mul_factorial hs.1
          have hden : (12 : ℝ) * (s.factorial : ℝ) ≤
              ((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2 := by
            calc (12 : ℝ) * (s.factorial : ℝ)
                ≤ (((s - 1).factorial : ℝ) * (s.factorial : ℝ)) * (s.factorial : ℝ) :=
                  mul_le_mul_of_nonneg_right h12 (by positivity)
              _ = ((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2 := by ring
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (∑ s ∈ Finset.Icc 3 t, c ^ s / (s.factorial : ℝ)) / 12 := by
          rw [finset_sum_div]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      _ ≤ (Real.exp c - 1) / 12 :=
          div_le_div_of_nonneg_right (sum_Icc_pow_div_factorial_le_exp_sub_one (by decide) hc)
            (by norm_num)
  linarith

/-- Hybrid cubic-plus-exponential upper bound for a sequence bounded by $c_0^s / ((s - 1)! (s!)^2)$
on $s \in \{1, 2, 3\}$ and by $c^s / ((s - 1)! (s!)^2)$ on $4 \le s \le t$. -/
private lemma sum_Icc_le_cubic_add_exp {t : ℕ} {c₀ c : ℝ} {b : ℕ → ℝ} (hc₀ : 0 ≤ c₀)
    (hc : 0 ≤ c) (hb_nonneg : ∀ s ∈ Finset.Icc 1 t, 0 ≤ b s)
    (hb_small : ∀ s ∈ Finset.Icc 1 t, s ≤ 3 →
      b s ≤ c₀ ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2))
    (hb_large : ∀ s ∈ Finset.Icc 1 t, 4 ≤ s →
      b s ≤ c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)) :
    ∑ s ∈ Finset.Icc 1 t, b s ≤
      c₀ + c₀ ^ 2 / 4 + c₀ ^ 3 / 72 + (Real.exp c - 1) / 144 := by
  let b' : ℕ → ℝ := fun s ↦ if s ∈ Finset.Icc 1 t then b s else 0
  have hb'_eq : ∑ s ∈ Finset.Icc 1 t, b s = ∑ s ∈ Finset.Icc 1 t, b' s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    dsimp only [b']
    rw [ite_eq_left hs]
  have hb'_nonneg : ∀ s, 0 ≤ b' s := fun s ↦ by
    dsimp only [b']
    split_ifs with hs
    · exact hb_nonneg s hs
    · exact le_refl 0
  have hsub : Finset.Icc 1 t ⊆ ({1, 2, 3} : Finset ℕ) ∪ Finset.Icc 4 t := by
    intro s hs
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    omega
  have hdisj : Disjoint ({1, 2, 3} : Finset ℕ) (Finset.Icc 4 t) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs1
    rw [Finset.mem_Icc] at hs2
    omega
  have hb'1 : b' 1 ≤ c₀ := by
    dsimp only [b']
    split_ifs with h1
    · simpa [Nat.factorial] using hb_small 1 h1 (by decide)
    · exact hc₀
  have hb'2 : b' 2 ≤ c₀ ^ 2 / 4 := by
    dsimp only [b']
    split_ifs with h2
    · have h := hb_small 2 h2 (by decide)
      have hfac : (((2 - 1).factorial : ℝ) * ((2 : ℕ).factorial : ℝ) ^ 2) = 4 := by
        norm_num [Nat.factorial]
      rwa [hfac] at h
    · positivity
  have hb'3 : b' 3 ≤ c₀ ^ 3 / 72 := by
    dsimp only [b']
    split_ifs with h3
    · have h := hb_small 3 h3 (by decide)
      have hfac : (((3 - 1).factorial : ℝ) * ((3 : ℕ).factorial : ℝ) ^ 2) = 72 := by
        norm_num [Nat.factorial]
      rwa [hfac] at h
    · positivity
  have hsmall_sum : ∑ s ∈ ({1, 2, 3} : Finset ℕ), b' s ≤ c₀ + c₀ ^ 2 / 4 + c₀ ^ 3 / 72 := by
    have hsum123 : ∑ s ∈ ({1, 2, 3} : Finset ℕ), b' s = b' 1 + b' 2 + b' 3 := by
      norm_num
      ring
    linarith
  have htail : ∑ s ∈ Finset.Icc 4 t, b' s ≤ (Real.exp c - 1) / 144 := by
    calc ∑ s ∈ Finset.Icc 4 t, b' s
        ≤ ∑ s ∈ Finset.Icc 4 t,
            c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [Finset.mem_Icc] at hs
          have hs1 : s ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, hs.2⟩
          dsimp only [b']
          rw [ite_eq_left hs1]
          exact hb_large s hs1 hs.1
      _ ≤ ∑ s ∈ Finset.Icc 4 t, c ^ s / (144 * (s.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [Finset.mem_Icc] at hs
          have h144 : (144 : ℝ) ≤ ((s - 1).factorial : ℝ) * (s.factorial : ℝ) := by
            exact_mod_cast oneHundredFortyFour_le_factorial_pred_mul_factorial hs.1
          have hden : (144 : ℝ) * (s.factorial : ℝ) ≤
              ((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2 := by
            calc (144 : ℝ) * (s.factorial : ℝ)
                ≤ (((s - 1).factorial : ℝ) * (s.factorial : ℝ)) * (s.factorial : ℝ) :=
                  mul_le_mul_of_nonneg_right h144 (by positivity)
              _ = ((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2 := by ring
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (∑ s ∈ Finset.Icc 4 t, c ^ s / (s.factorial : ℝ)) / 144 := by
          rw [finset_sum_div]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
      _ ≤ (Real.exp c - 1) / 144 :=
          div_le_div_of_nonneg_right (sum_Icc_pow_div_factorial_le_exp_sub_one (by decide) hc)
            (by norm_num)
  rw [hb'_eq]
  calc ∑ s ∈ Finset.Icc 1 t, b' s
      ≤ ∑ s ∈ ({1, 2, 3} : Finset ℕ) ∪ Finset.Icc 4 t, b' s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ hb'_nonneg s
    _ = (∑ s ∈ ({1, 2, 3} : Finset ℕ), b' s) + ∑ s ∈ Finset.Icc 4 t, b' s :=
        Finset.sum_union hdisj
    _ ≤ (c₀ + c₀ ^ 2 / 4 + c₀ ^ 3 / 72) + (Real.exp c - 1) / 144 :=
        add_le_add hsmall_sum htail
    _ = c₀ + c₀ ^ 2 / 4 + c₀ ^ 3 / 72 + (Real.exp c - 1) / 144 := by ring

/-- Rational upper bound helper for $\ln t$: if $0 < t$, $0 \le q$, and $t$ is bounded by the
degree-$8$ Taylor polynomial of $e^q$, then $\ln t \le q$. -/
private lemma log_nat_le_of_taylor8_ge {t : ℕ} {q : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    (hpoly : (t : ℝ) ≤ 1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 + q ^ 5 / 120 +
      q ^ 6 / 720 + q ^ 7 / 5040 + q ^ 8 / 40320) :
    Real.log (t : ℝ) ≤ q := by
  have hsum_eq : ∑ i ∈ Finset.range 9, q ^ i / (i.factorial : ℝ) =
      1 + q + q ^ 2 / 2 + q ^ 3 / 6 + q ^ 4 / 24 + q ^ 5 / 120 +
        q ^ 6 / 720 + q ^ 7 / 5040 + q ^ 8 / 40320 := by
    rw [show (9 : ℕ) = 8 + 1 from rfl]
    repeat rw [Finset.sum_range_succ]
    rw [Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hexp : (t : ℝ) ≤ Real.exp q := by
    calc (t : ℝ) ≤ ∑ i ∈ Finset.range 9, q ^ i / (i.factorial : ℝ) := by rwa [hsum_eq]
      _ ≤ Real.exp q := Real.sum_le_exp_of_nonneg hq 9
  simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr ht) hexp

/-- For every integer $t \ge 17$, $\frac{5}{2} < \ln t$. -/
private lemma five_div_two_lt_log_of_seventeen_le {t : ℕ} (ht : 17 ≤ t) :
    (5 : ℝ) / 2 < Real.log (t : ℝ) := by
  have hexp1 : Real.exp 1 < (272 : ℝ) / 100 :=
    Real.exp_one_lt_d9.trans (by norm_num)
  have hexp5 : Real.exp 5 < (17 : ℝ) ^ 2 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
      simpa using Real.exp_nat_mul 1 5
    rw [h5]
    calc Real.exp 1 ^ 5 < ((272 : ℝ) / 100) ^ 5 :=
          pow_lt_pow_left₀ hexp1 (Real.exp_nonneg 1) (by decide)
      _ < (17 : ℝ) ^ 2 := by norm_num
  have hsq : Real.exp ((5 : ℝ) / 2) ^ 2 = Real.exp 5 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hexp_half : Real.exp ((5 : ℝ) / 2) < (t : ℝ) := by
    have hlt17 : Real.exp ((5 : ℝ) / 2) < 17 := by
      nlinarith [Real.exp_pos ((5 : ℝ) / 2)]
    have h17 : (17 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp_half

/-- For every integer $t \ge 21$, $3 < \ln t$. -/
private lemma three_lt_log_of_twentyOne_le {t : ℕ} (ht : 21 ≤ t) :
    (3 : ℝ) < Real.log (t : ℝ) := by
  have hexp1 : Real.exp 1 < (272 : ℝ) / 100 :=
    Real.exp_one_lt_d9.trans (by norm_num)
  have hexp3 : Real.exp 3 < (t : ℝ) := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      simpa using Real.exp_nat_mul 1 3
    have h21 : (21 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    rw [h3]
    calc Real.exp 1 ^ 3 < ((272 : ℝ) / 100) ^ 3 :=
          pow_lt_pow_left₀ hexp1 (Real.exp_nonneg 1) (by decide)
      _ < 21 := by norm_num
      _ ≤ (t : ℝ) := h21
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 3) hexp3

/-- For every integer $t \ge 17$, $\frac{3}{2} (\ln t)^2 \le t - 1$. -/
private lemma three_div_two_mul_log_sq_le_sub_one {t : ℕ} (ht : 17 ≤ t) :
    ((3 : ℝ) / 2) * Real.log (t : ℝ) ^ 2 ≤ (t : ℝ) - 1 := by
  set u : ℝ := Real.log (t : ℝ)
  have hu : (5 : ℝ) / 2 < u := five_div_two_lt_log_of_seventeen_le ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : ∑ i ∈ Finset.range 5, u ^ i / (i.factorial : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by
    repeat rw [Finset.sum_range_succ]
    rw [Finset.sum_range_zero]
    norm_num [Nat.factorial]
  have hexp_le : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ (t : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 5
    rwa [hsum_eq, Real.exp_log ht_pos] at h
  set d : ℝ := u - (5 : ℝ) / 2
  have hd : 0 < d := by dsimp only [d]; linarith
  have hid : (u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) - ((3 : ℝ) / 2) * u ^ 2 =
      (185 : ℝ) / 384 + ((83 : ℝ) / 48) * d + ((29 : ℝ) / 16) * d ^ 2 +
        ((7 : ℝ) / 12) * d ^ 3 + ((1 : ℝ) / 24) * d ^ 4 := by
    dsimp only [d]
    ring
  have hpos_diff : 0 < (u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) - ((3 : ℝ) / 2) * u ^ 2 := by
    rw [hid]
    positivity
  linarith

/-- For every integer $t \ge 17$, $\frac{8}{3} < \frac{t - 1}{\ln t}$. -/
private lemma eight_div_three_lt_sub_one_div_log {t : ℕ} (ht : 17 ≤ t) :
    (8 : ℝ) / 3 < ((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ) := by
  have hu : (5 : ℝ) / 2 < Real.log (t : ℝ) := five_div_two_lt_log_of_seventeen_le ht
  have hsq := three_div_two_mul_log_sq_le_sub_one ht
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  rw [ht1, lt_div_iff₀ (by linarith : 0 < Real.log (t : ℝ))]
  nlinarith

/-- Core large-$t$ cubic-logarithmic inequality: for every integer $t \ge 17$,
$288 \ln t + 73 (\ln t)^2 + 4 (\ln t)^3 < 94 (t - 1)$. -/
private lemma cubic_log_lt_ninetyFour_mul_sub_one {t : ℕ} (ht : 17 ≤ t) :
    288 * Real.log (t : ℝ) + 73 * Real.log (t : ℝ) ^ 2 + 4 * Real.log (t : ℝ) ^ 3 <
      94 * ((t : ℝ) - 1) := by
  set u : ℝ := Real.log (t : ℝ)
  have hu_pos : 0 < u := lt_trans (by norm_num) (five_div_two_lt_log_of_seventeen_le ht)
  rcases lt_or_ge t 21 with ht21 | ht21
  · have hcases : t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hu_le : u ≤ (71 : ℝ) / 25 :=
        log_nat_le_of_taylor8_ge (by decide) (by norm_num) (by norm_num)
      have hpow2 : u ^ 2 ≤ ((71 : ℝ) / 25) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
      have hpow3 : u ^ 3 ≤ ((71 : ℝ) / 25) ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le 3
      norm_num at hpow2 hpow3 ⊢
      linarith
    · have hu_le : u ≤ (29 : ℝ) / 10 :=
        log_nat_le_of_taylor8_ge (by decide) (by norm_num) (by norm_num)
      have hpow2 : u ^ 2 ≤ ((29 : ℝ) / 10) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
      have hpow3 : u ^ 3 ≤ ((29 : ℝ) / 10) ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le 3
      norm_num at hpow2 hpow3 ⊢
      linarith
    · have hu_le : u ≤ (59 : ℝ) / 20 :=
        log_nat_le_of_taylor8_ge (by decide) (by norm_num) (by norm_num)
      have hpow2 : u ^ 2 ≤ ((59 : ℝ) / 20) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
      have hpow3 : u ^ 3 ≤ ((59 : ℝ) / 20) ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le 3
      norm_num at hpow2 hpow3 ⊢
      linarith
    · have hu_le : u ≤ 3 :=
        log_nat_le_of_taylor8_ge (by decide) (by norm_num) (by norm_num)
      have hpow2 : u ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
      have hpow3 : u ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le 3
      norm_num at hpow2 hpow3 ⊢
      linarith
  · have hu3 : 3 < u := three_lt_log_of_twentyOne_le ht21
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_eq : ∑ i ∈ Finset.range 7, u ^ i / (i.factorial : ℝ) =
        1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 := by
      repeat rw [Finset.sum_range_succ]
      rw [Finset.sum_range_zero]
      norm_num [Nat.factorial]
    have hexp_le : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 ≤
        (t : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg hu_pos.le 7
      rwa [hsum_eq, Real.exp_log ht_pos] at h
    set d : ℝ := u - 3
    have hd : 0 < d := by dsimp only [d]; linarith
    have hid : 94 * (u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720) -
          (288 * u + 73 * u ^ 2 + 4 * u ^ 3) =
        (4071 : ℝ) / 40 + ((4478 : ℝ) / 5) * d + ((5285 : ℝ) / 8) * d ^ 2 +
          ((599 : ℝ) / 3) * d ^ 3 + ((799 : ℝ) / 24) * d ^ 4 +
          ((47 : ℝ) / 15) * d ^ 5 + ((47 : ℝ) / 360) * d ^ 6 := by
      dsimp only [d]
      ring
    have hpos_diff : 0 <
        94 * (u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720) -
          (288 * u + 73 * u ^ 2 + 4 * u ^ 3) := by
      rw [hid]
      positivity
    linarith

/-- For every integer $t \ge 24$, $4 \ln t + (\ln t)^2 < t - 1$. -/
theorem four_mul_log_add_sq_lt_sub_one {t : ℕ} (ht : 24 ≤ t) :
    4 * Real.log (t : ℝ) + Real.log (t : ℝ) ^ 2 < (t : ℝ) - 1 := by
  set u : ℝ := Real.log (t : ℝ)
  have hu_pos : 0 < u := lt_trans (by norm_num)
    (five_div_two_lt_log_of_seventeen_le (by omega : 17 ≤ t))
  rcases eq_or_lt_of_le ht with rfl | ht25
  · have hu_le : u ≤ (319 : ℝ) / 100 :=
      log_nat_le_of_taylor8_ge (by decide) (by norm_num) (by norm_num)
    have hpow2 : u ^ 2 ≤ ((319 : ℝ) / 100) ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
    norm_num at hpow2 ⊢
    linarith
  · have hu_gt : (16 : ℝ) / 5 < u := by
      have hexp1 : Real.exp 1 < (27183 : ℝ) / 10000 :=
        Real.exp_one_lt_d9.trans (by norm_num)
      have hexp16 : Real.exp 16 < (25 : ℝ) ^ 5 := by
        have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by
          simpa using Real.exp_nat_mul 1 16
        rw [h16]
        calc Real.exp 1 ^ 16 < ((27183 : ℝ) / 10000) ^ 16 :=
              pow_lt_pow_left₀ hexp1 (Real.exp_nonneg 1) (by decide)
          _ < (25 : ℝ) ^ 5 := by norm_num
      have hpow5 : Real.exp ((16 : ℝ) / 5) ^ 5 = Real.exp 16 := by
        have hmul : Real.exp ((16 : ℝ) / 5) ^ 5 = Real.exp ((5 : ℕ) * ((16 : ℝ) / 5)) :=
          (Real.exp_nat_mul ((16 : ℝ) / 5) 5).symm
        rw [hmul]
        congr 1
        norm_num
      have hlt25 : Real.exp ((16 : ℝ) / 5) < 25 := by
        by_contra! hge
        have h25_pow : (25 : ℝ) ^ 5 ≤ Real.exp ((16 : ℝ) / 5) ^ 5 :=
          pow_le_pow_left₀ (by norm_num) hge 5
        linarith
      have h25_le : (25 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht25
      simpa only [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos _) (hlt25.trans_le h25_le)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_eq : ∑ i ∈ Finset.range 9, u ^ i / (i.factorial : ℝ) =
        1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
          u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 := by
      rw [show (9 : ℕ) = 8 + 1 from rfl]
      repeat rw [Finset.sum_range_succ]
      rw [Finset.sum_range_zero]
      norm_num [Nat.factorial]
    have hexp_le : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
        u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 ≤ (t : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg hu_pos.le 9
      rwa [hsum_eq, Real.exp_log ht_pos] at h
    set d : ℝ := u - (16 : ℝ) / 5
    have hd : 0 < d := by dsimp only [d]; linarith
    have hid : (u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
          u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320) - (4 * u + u ^ 2) =
        (6193616 : ℝ) / 17578125 + ((112544017 : ℝ) / 8203125) * d +
          ((15073531 : ℝ) / 1406250) * d ^ 2 + ((1028747 : ℝ) / 281250) * d ^ 3 +
          ((11969 : ℝ) / 15000) * d ^ 4 + ((5543 : ℝ) / 45000) * d ^ 5 +
          ((233 : ℝ) / 18000) * d ^ 6 + ((1 : ℝ) / 1200) * d ^ 7 +
          ((1 : ℝ) / 40320) * d ^ 8 := by
      dsimp only [d]
      ring
    have hpos_diff : 0 < (u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 +
        u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320) - (4 * u + u ^ 2) := by
      rw [hid]
      positivity
    linarith

/-- Large-$t$ series bound: for every integer $t \ge 17$ and real $0 \le c \le \ln t$,
`metschSeries t c < (t - 1) / 3`. -/
theorem metschSeries_lt_of_le_log {t : ℕ} {c : ℝ} (ht : 17 ≤ t) (hc₀ : 0 ≤ c)
    (hc : c ≤ Real.log (t : ℝ)) :
    metschSeries t c < ((t - 1 : ℕ) : ℝ) / 3 := by
  set u : ℝ := Real.log (t : ℝ)
  have hu_pos : 0 < u := lt_trans (by norm_num) (five_div_two_lt_log_of_seventeen_le ht)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmono : metschSeries t c ≤ metschSeries t u := metschSeries_mono t hc₀ hc
  have hseries : metschSeries t u ≤ u + u ^ 2 / 4 + u ^ 3 / 72 + (Real.exp u - 1) / 144 := by
    rw [metschSeries_def]
    exact sum_Icc_le_cubic_add_exp hu_pos.le hu_pos.le (fun s _ ↦ by positivity)
      (fun s _ _ ↦ le_refl _) (fun s _ _ ↦ le_refl _)
  rw [Real.exp_log ht_pos] at hseries
  have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have hcub := cubic_log_lt_ninetyFour_mul_sub_one ht
  have hu_sq : 0 ≤ u ^ 2 := sq_nonneg u
  rw [ht1]
  linarith

/-! ### 4. Termwise bound on the separator binomial sum and the additive-$t$ bound -/

/-- Pointwise bound on each summand of the separator binomial sum for $1 < t < k \le n$ and
$1 \le s \le \min(t, k - t)$. -/
private lemma separator_term_le {n k t s : ℕ} (ht : 1 < t) (htk : t < k) (hkn : k ≤ n)
    (hs1 : 1 ≤ s) (hs2 : s ≤ min t (k - t)) :
    ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
        (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ) ≤
      (((((t - 1 : ℕ) : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) *
            ((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) ^ s /
          (((t - 1 : ℕ) : ℝ) * ((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)) *
        ((n - t).choose (k - t) : ℝ)) := by
  have hnt : t < n := lt_of_lt_of_le htk hkn
  have hskt : s ≤ k - t := hs2.trans (min_le_right t (k - t))
  have hknt : k - t ≤ n - t := Nat.sub_le_sub_right hkn t
  have hnt_pos : 0 < n - t := Nat.sub_pos_of_lt hnt
  have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1 := choose_le_pow_div_factorial (t - 1) (s - 1)
  have hb2 := choose_le_pow_div_factorial (k + 1 - t) s
  have hb3 := choose_le_pow_div_factorial (k - t + s) s
  have hb4 := choose_sub_le_div_pow_mul_choose hnt_pos hknt hskt
  have hpow_t1 : ((t - 1 : ℕ) : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ) =
      ((t - 1 : ℕ) : ℝ) ^ s / (((t - 1 : ℕ) : ℝ) * ((s - 1).factorial : ℝ)) := by
    have hpow_s : ((t - 1 : ℕ) : ℝ) ^ s = ((t - 1 : ℕ) : ℝ) * ((t - 1 : ℕ) : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    rw [hpow_s, mul_div_mul_left _ _ ht1_pos.ne']
  calc (((t - 1).choose (s - 1) : ℝ) * ((k + 1 - t).choose s : ℝ) *
          ((k - t + s).choose s : ℝ) * ((n - t - s).choose (k - t - s) : ℝ))
      ≤ (((t - 1 : ℕ) : ℝ) ^ (s - 1) / ((s - 1).factorial : ℝ)) *
          (((k + 1 - t : ℕ) : ℝ) ^ s / (s.factorial : ℝ)) *
          (((k - t + s : ℕ) : ℝ) ^ s / (s.factorial : ℝ)) *
          ((((k - t : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) ^ s * ((n - t).choose (k - t) : ℝ)) := by
        gcongr
    _ = (((((t - 1 : ℕ) : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) *
            ((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) ^ s /
          (((t - 1 : ℕ) : ℝ) * ((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)) *
        ((n - t).choose (k - t) : ℝ)) := by
        simp only [div_pow, mul_pow]
        rw [hpow_t1]
        ring

/-- Bound on the entire separator binomial sum in terms of `metschSeries t c` with
$c = \frac{(t - 1) k (k + 1 - t)(k - t)}{n - t}$. -/
private lemma separator_sum_le_metschSeries {n k t : ℕ} (ht : 1 < t) (htk : t < k)
    (hkn : k ≤ n) :
    (∑ s ∈ Finset.Icc 1 (min t (k - t)),
        ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
          (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ)) ≤
      (metschSeries t
          (((t - 1 : ℕ) : ℝ) * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) /
            ((n - t : ℕ) : ℝ)) /
        ((t - 1 : ℕ) : ℝ)) * ((n - t).choose (k - t) : ℝ) := by
  set c : ℝ := ((t - 1 : ℕ) : ℝ) * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) /
    ((n - t : ℕ) : ℝ)
  have hsub : Finset.Icc 1 (min t (k - t)) ⊆ Finset.Icc 1 t :=
    Finset.Icc_subset_Icc_right (min_le_left t (k - t))
  calc (∑ s ∈ Finset.Icc 1 (min t (k - t)),
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ))
      ≤ ∑ s ∈ Finset.Icc 1 (min t (k - t)),
          ((c ^ s / (((t - 1 : ℕ) : ℝ) * ((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)) *
            ((n - t).choose (k - t) : ℝ)) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        rw [Finset.mem_Icc] at hs
        refine (separator_term_le ht htk hkn hs.1 hs.2).trans ?_
        have hst : s ≤ t := hs.2.trans (min_le_left t (k - t))
        have hkts : ((k - t + s : ℕ) : ℝ) ≤ (k : ℝ) := by
          have : k - t + s ≤ k := by omega
          exact_mod_cast this
        have hbase_le :
            ((t - 1 : ℕ) : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) *
              ((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) ≤ c := by
          dsimp only [c]
          have hnum :
              ((t - 1 : ℕ) : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) *
                ((k - t + s : ℕ) : ℝ) ≤
              ((t - 1 : ℕ) : ℝ) * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) := by
            have hprod_nonneg :
                (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) := by
              positivity
            nlinarith
          exact div_le_div_of_nonneg_right hnum (by positivity)
        have hbase_nonneg :
            (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) *
              ((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) := by positivity
        gcongr
    _ = ((∑ s ∈ Finset.Icc 1 (min t (k - t)),
            c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)) /
          ((t - 1 : ℕ) : ℝ)) * ((n - t).choose (k - t) : ℝ) := by
        rw [← Finset.sum_mul, finset_sum_div]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
    _ ≤ (metschSeries t c / ((t - 1 : ℕ) : ℝ)) * ((n - t).choose (k - t) : ℝ) := by
        rw [metschSeries_def]
        have hle_sum :
            ∑ s ∈ Finset.Icc 1 (min t (k - t)),
              c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) ≤
            ∑ s ∈ Finset.Icc 1 t,
              c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by positivity
        gcongr

/-- Verification of $k \le n$ and the two separator side thresholds whenever
$2k(k + 1 - t)(k - t) \le n$ and $1 < t < k$. -/
private lemma thresholds_of_two_mul_cubic_le {n k t : ℕ} (ht : 1 < t) (htk : t < k)
    (hn : 2 * k * (k + 1 - t) * (k - t) ≤ n) :
    k ≤ n ∧ (t + 1) * (k + 1 - t) ≤ n ∧
      (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ) := by
  have hkt1 : 1 ≤ k - t := by omega
  have hk1t : 2 ≤ k + 1 - t := by omega
  have htk1 : t + 1 ≤ k := by omega
  have hprod2 : 2 ≤ (k + 1 - t) * (k - t) := by nlinarith
  have hn_assoc : (2 * k) * ((k + 1 - t) * (k - t)) ≤ n := by
    calc (2 * k) * ((k + 1 - t) * (k - t))
        = 2 * k * (k + 1 - t) * (k - t) := by ring
      _ ≤ n := hn
  have hkn : k ≤ n := by nlinarith
  have hn₁ : (t + 1) * (k + 1 - t) ≤ n := by
    calc (t + 1) * (k + 1 - t)
        ≤ k * (k + 1 - t) := Nat.mul_le_mul_right _ htk1
      _ ≤ (2 * k * (k + 1 - t)) * (k - t) := by
          have h1 : k * (k + 1 - t) ≤ 2 * k * (k + 1 - t) := by nlinarith
          exact h1.trans (Nat.le_mul_of_pos_right _ hkt1)
      _ ≤ n := hn
  have hn₂_nat : 2 * t + (k + 1 - t) * (k - t) ≤ 2 * n := by
    have h2t : 2 * t ≤ n := by nlinarith
    have hquad : (k + 1 - t) * (k - t) ≤ n := by
      have h2k : 1 ≤ 2 * k := by omega
      nlinarith
    omega
  refine ⟨hkn, hn₁, ?_⟩
  have hcast : ((2 * t + (k + 1 - t) * (k - t) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) :=
    Nat.cast_le.mpr hn₂_nat
  push_cast at hcast
  linarith

/-- **Exact treewidth of $K(n, k, t)$ under the additive-$t$ cubic bound**: for integers
$1 < t < k$ satisfying
$n \ge t + \frac{1}{\ln t}(t - 1)k(k + 1 - t)(k - t)$ when $t \ge 17$, and
$n \ge t + 6k(k + 1 - t)(k - t)$ when $2 \le t \le 16$, we have
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_add_bound {n k t : ℕ} (ht : 1 < t)
    (htk : t < k)
    (hn : (if 17 ≤ t then
        (t : ℝ) + (1 / Real.log (t : ℝ)) * ((t - 1 : ℕ) : ℝ) * (k : ℝ) *
          ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)
      else
        (t : ℝ) + 6 * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)) ≤ (n : ℝ)) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have h2cubic : 2 * k * (k + 1 - t) * (k - t) ≤ n := by
    have hreal : ((2 * k * (k + 1 - t) * (k - t) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hprod_nonneg :
          (0 : ℝ) ≤ (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) := by positivity
      split_ifs at hn with ht17
      · have hratio := eight_div_three_lt_sub_one_div_log ht17
        have heq : (1 / Real.log (t : ℝ)) * ((t - 1 : ℕ) : ℝ) =
            ((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ) := one_div_mul_eq_div _ _
        rw [heq] at hn
        have hle : 2 * ((k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)) ≤
            (((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ)) *
              ((k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nonneg
        have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith
      · have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith
    exact Nat.cast_le.mp hreal
  obtain ⟨hkn, hn₁, hn₂⟩ := thresholds_of_two_mul_cubic_le ht htk h2cubic
  have hnt : t < n := lt_of_lt_of_le htk hkn
  have hnt_sub : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub hnt.le
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnt)
  set c : ℝ := ((t - 1 : ℕ) : ℝ) * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) /
    ((n - t : ℕ) : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hseries_lt : metschSeries t c < ((t - 1 : ℕ) : ℝ) / 3 := by
    split_ifs at hn with ht17
    · have hlog_pos : 0 < Real.log (t : ℝ) :=
        lt_trans (by norm_num) (five_div_two_lt_log_of_seventeen_le ht17)
      have hc_le : c ≤ Real.log (t : ℝ) := by
        rw [div_le_iff₀ hnt_pos, hnt_sub]
        have hsub : (1 / Real.log (t : ℝ)) * ((t - 1 : ℕ) : ℝ) * (k : ℝ) *
            ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) ≤ (n : ℝ) - (t : ℝ) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hsub hlog_pos.le
        have hcancel : Real.log (t : ℝ) * ((1 / Real.log (t : ℝ)) * ((t - 1 : ℕ) : ℝ) *
            (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)) =
            ((t - 1 : ℕ) : ℝ) * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) := by
          field_simp [hlog_pos.ne']
        linarith
      exact metschSeries_lt_of_le_log ht17 hc_nonneg hc_le
    · have hc_le : c ≤ ((t - 1 : ℕ) : ℝ) / 6 := by
        rw [div_le_iff₀ hnt_pos, hnt_sub]
        have hsub : 6 * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) ≤
            (n : ℝ) - (t : ℝ) := by linarith
        have ht1_nonneg : (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hsub ht1_nonneg
        linarith
      exact metschSeries_lt_of_le_div_six (by omega) (by omega) hc_nonneg hc_le
  refine treewidth_generalizedKneserGraph_eq_of_sum_le (by omega) htk hn₁ hn₂ ?_
  have hsum_le := separator_sum_le_metschSeries ht htk hkn
  have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_le : metschSeries t c / ((t - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 3 := by
    rw [div_le_iff₀ ht1_pos]
    linarith
  exact hsum_le.trans ((mul_le_mul_of_nonneg_right hratio_le (Nat.cast_nonneg _)).trans_eq
    (by ring))

/-! ### 5. Exact treewidth at $k = t + 1$ and the unshifted general cubic bound -/

/-- Exact treewidth at $k = t + 1$: for $1 < t$, $(t + 1) \cdot 2 \le n$, and $t + 12 \le n$,
$\mathrm{tw}(K(n, t + 1, t)) = \binom{n}{t + 1} - (n - t) - 1$. -/
theorem treewidth_generalizedKneserGraph_succ_eq {n t : ℕ} (ht : 1 < t)
    (hn₁ : 2 * (t + 1) ≤ n) (hn₂ : t + 12 ≤ n) :
    (generalizedKneserGraph n (t + 1) t).treewidth = n.choose (t + 1) - (n - t) - 1 := by
  have hsub1 : t + 1 - t = 1 := by omega
  have hsub2 : t + 1 + 1 - t = 2 := by omega
  have hmin : min t (t + 1 - t) = 1 := by
    rw [hsub1]
    exact Nat.min_eq_right ht.le
  have hn₁' : (t + 1) * (t + 1 + 1 - t) ≤ n := by
    rw [hsub2]
    omega
  have hn₂' : 2 * t + (t + 1 + 1 - t) * (t + 1 - t) ≤ 2 * n := by
    rw [hsub1, hsub2]
    omega
  have hsum : 3 * ∑ s ∈ Finset.Icc 1 (min t (t + 1 - t)),
        (t - 1).choose (s - 1) * (t + 1 + 1 - t).choose s *
          (t + 1 - t + s).choose s * (n - t - s).choose (t + 1 - t - s) ≤
      (n - t).choose (t + 1 - t) := by
    rw [hmin, Finset.Icc_self, Finset.sum_singleton, hsub1, hsub2]
    norm_num [Nat.choose]
    omega
  have htw := treewidth_generalizedKneserGraph_eq_of_nat_sum_le (n := n) (k := t + 1) (t := t)
    (by omega) (by omega) hn₁' hn₂' hsum
  simpa only [hsub1, Nat.choose_one_right] using htw

/-- Exponential bound on $c = \frac{(t - 1) P}{n - t}$ in the unshifted large-$t$ regime
($t \ge 17$, $6 t < P$, $\frac{t - 1}{\ln t} P \le n$):
$e^c - 1 \le (t - 1) + \frac{1}{2} (\ln t)^2$. -/
private lemma exp_sub_one_le_of_unshifted_large_t {n t : ℕ} {P : ℝ} (ht17 : 17 ≤ t)
    (htP : 6 * (t : ℝ) < P) (hnt : t < n)
    (hn : (((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ)) * P ≤ (n : ℝ)) :
    Real.exp (((t - 1 : ℕ) : ℝ) * P / ((n - t : ℕ) : ℝ)) - 1 ≤
      ((t : ℝ) - 1) + Real.log (t : ℝ) ^ 2 / 2 := by
  set u : ℝ := Real.log (t : ℝ)
  have hu_pos : 0 < u := lt_trans (by norm_num) (five_div_two_lt_log_of_seventeen_le ht17)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1_eq : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have hnt_sub : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub hnt.le
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnt)
  have hnum_le : ((t - 1 : ℕ) : ℝ) * P ≤ u * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn hu_pos.le
    have hcancel : u * ((((t - 1 : ℕ) : ℝ) / u) * P) = ((t - 1 : ℕ) : ℝ) * P := by
      field_simp [hu_pos.ne']
    linarith
  have hu_le_sub : u ≤ (t : ℝ) - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hsq_le : ((3 : ℝ) / 2) * u ^ 2 ≤ (t : ℝ) - 1 := three_div_two_mul_log_sq_le_sub_one ht17
  have hden_ge : 5 * ((t : ℝ) - 1) ≤ 6 * ((t : ℝ) - 1) - u := by linarith
  have hden_pos : 0 < 6 * ((t : ℝ) - 1) - u := by linarith
  set δ : ℝ := u ^ 2 / (6 * ((t : ℝ) - 1) - u)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hδ_le_sub : δ ≤ u ^ 2 / (5 * ((t : ℝ) - 1)) :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by linarith) hden_ge
  have hδ_le_one : δ ≤ 1 := by
    refine hδ_le_sub.trans ?_
    rw [div_le_one (by linarith)]
    linarith
  have hc_le_add : ((t - 1 : ℕ) : ℝ) * P / ((n - t : ℕ) : ℝ) ≤ u + δ := by
    have hstrict : 6 * ((t : ℝ) - 1) * (t : ℝ) < u * (n : ℝ) := by
      have hnum_le' : ((t : ℝ) - 1) * P ≤ u * (n : ℝ) := by rwa [← ht1_eq]
      have ht1_real_pos : 0 < (t : ℝ) - 1 := by
        have : (17 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht17
        linarith
      nlinarith
    have hnt_lower : ((6 * ((t : ℝ) - 1) - u) / (6 * ((t : ℝ) - 1))) * (n : ℝ) ≤
        ((n - t : ℕ) : ℝ) := by
      have ht1_real_pos : 0 < (t : ℝ) - 1 := by
        have : (17 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht17
        linarith
      rw [hnt_sub, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      linarith
    have huδ : u + δ = u * (6 * ((t : ℝ) - 1)) / (6 * ((t : ℝ) - 1) - u) := by
      dsimp only [δ]
      field_simp [hden_pos.ne']
      ring
    rw [huδ, div_le_div_iff₀ hnt_pos hden_pos]
    have hstep1 : (((t - 1 : ℕ) : ℝ) * P) * (6 * ((t : ℝ) - 1) - u) ≤
        (u * (n : ℝ)) * (6 * ((t : ℝ) - 1) - u) :=
      mul_le_mul_of_nonneg_right hnum_le hden_pos.le
    have h6t1_nonneg : 0 ≤ u * (6 * ((t : ℝ) - 1)) := by
      have : (17 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht17
      exact mul_nonneg hu_pos.le (by linarith)
    have hstep2 : (u * (6 * ((t : ℝ) - 1))) *
        (((6 * ((t : ℝ) - 1) - u) / (6 * ((t : ℝ) - 1))) * (n : ℝ)) ≤
        (u * (6 * ((t : ℝ) - 1))) * ((n - t : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hnt_lower h6t1_nonneg
    have hid_eq : (u * (6 * ((t : ℝ) - 1))) *
        (((6 * ((t : ℝ) - 1) - u) / (6 * ((t : ℝ) - 1))) * (n : ℝ)) =
        (u * (n : ℝ)) * (6 * ((t : ℝ) - 1) - u) := by
      have hne : (t : ℝ) - 1 ≠ 0 := by
        have : (17 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht17
        linarith
      field_simp [hne]
    linarith
  have hexp_δ : Real.exp δ ≤ 1 + 2 * δ := by
    have habs : |δ| ≤ 1 := by rwa [abs_of_nonneg hδ_nonneg]
    have h := Real.abs_exp_sub_one_le habs
    rw [abs_of_nonneg hδ_nonneg] at h
    linarith [(abs_le.mp h).2]
  have hexp_le : Real.exp (((t - 1 : ℕ) : ℝ) * P / ((n - t : ℕ) : ℝ)) ≤
      (t : ℝ) * (1 + 2 * δ) := by
    calc Real.exp (((t - 1 : ℕ) : ℝ) * P / ((n - t : ℕ) : ℝ))
        ≤ Real.exp (u + δ) := Real.exp_le_exp.mpr hc_le_add
      _ = Real.exp u * Real.exp δ := Real.exp_add u δ
      _ = (t : ℝ) * Real.exp δ := by rw [Real.exp_log ht_pos]
      _ ≤ (t : ℝ) * (1 + 2 * δ) := mul_le_mul_of_nonneg_left hexp_δ ht_pos.le
  have ht_ratio : (t : ℝ) ≤ ((17 : ℝ) / 16) * ((t : ℝ) - 1) := by
    have : (17 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht17
    linarith
  have h2tδ : 2 * (t : ℝ) * δ ≤ u ^ 2 / 2 := by
    calc 2 * (t : ℝ) * δ
        ≤ 2 * (((17 : ℝ) / 16) * ((t : ℝ) - 1)) * (u ^ 2 / (5 * ((t : ℝ) - 1))) := by
          have h1 : 2 * (t : ℝ) ≤ 2 * (((17 : ℝ) / 16) * ((t : ℝ) - 1)) := by linarith
          exact mul_le_mul h1 hδ_le_sub hδ_nonneg (by linarith)
      _ = ((17 : ℝ) / 40) * u ^ 2 := by
          have hne : (t : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hne]
          ring
      _ ≤ u ^ 2 / 2 := by nlinarith [sq_nonneg u]
  linarith

/-- Separator binomial sum bound in the unshifted large-$t$ regime ($t \ge 17$, $t + 1 < k$,
$\frac{t - 1}{\ln t} k(k + 1 - t)(k - t) \le n$). -/
private lemma separator_sum_le_of_unshifted_large_t {n k t : ℕ} (ht17 : 17 ≤ t)
    (htk2 : t + 1 < k) (h12k : 12 * k ≤ n)
    (hn : (((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ)) * (k : ℝ) *
        ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) ≤ (n : ℝ)) :
    (∑ s ∈ Finset.Icc 1 (min t (k - t)),
        ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
          (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ)) ≤
      ((n - t).choose (k - t) : ℝ) / 3 := by
  have ht : 1 < t := by omega
  have htk : t < k := by omega
  have hkn : k ≤ n := by omega
  have hnt : t < n := lt_of_lt_of_le htk hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnt)
  have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1_eq : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  set u : ℝ := Real.log (t : ℝ)
  have hu_pos : 0 < u := lt_trans (by norm_num) (five_div_two_lt_log_of_seventeen_le ht17)
  set A : ℝ := ((t - 1 : ℕ) : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)
  have hA_nonneg : 0 ≤ A := by positivity
  set P : ℝ := (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)
  have hn_P : (((t - 1 : ℕ) : ℝ) / u) * P ≤ (n : ℝ) := by
    dsimp only [P]
    linarith
  have h6t_lt_P : 6 * (t : ℝ) < P := by
    have h1 : (2 : ℝ) ≤ ((k - t : ℕ) : ℝ) := by
      have : 2 ≤ k - t := by omega
      exact_mod_cast this
    have h2 : (3 : ℝ) ≤ ((k + 1 - t : ℕ) : ℝ) := by
      have : 3 ≤ k + 1 - t := by omega
      exact_mod_cast this
    have h6 : (6 : ℝ) ≤ ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) := by nlinarith
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h6k : 6 * (k : ℝ) ≤ P := by dsimp only [P]; nlinarith
    have htk_real : (t : ℝ) < (k : ℝ) := Nat.cast_lt.mpr htk
    linarith
  have hc₀_le_u : A * (k : ℝ) / (n : ℝ) ≤ u := by
    rw [div_le_iff₀ hn_pos]
    have hmul := mul_le_mul_of_nonneg_left hn_P hu_pos.le
    have hcancel : u * ((((t - 1 : ℕ) : ℝ) / u) * P) = A * (k : ℝ) := by
      dsimp only [A, P]
      field_simp [hu_pos.ne']
    linarith
  set c : ℝ := ((t - 1 : ℕ) : ℝ) * P / ((n - t : ℕ) : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hexp_c : Real.exp c - 1 ≤ ((t : ℝ) - 1) + u ^ 2 / 2 :=
    exp_sub_one_le_of_unshifted_large_t ht17 h6t_lt_P hnt hn_P
  let b : ℕ → ℝ := fun s ↦
    if s ≤ min t (k - t) then
      (A * ((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) ^ s /
        (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2)
    else 0
  have hb_nonneg : ∀ s, 0 ≤ b s := fun s ↦ by
    dsimp only [b]
    split_ifs
    · positivity
    · exact le_refl 0
  have hb_small : ∀ s ∈ Finset.Icc 1 t, s ≤ 3 →
      b s ≤ u ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) := by
    intro s _ hs3
    dsimp only [b]
    split_ifs with hmin
    · have hkts_mul : (k - t + s) * n ≤ k * (n - t) := by
        have htsn : t * k ≤ (t - s) * n := by
          have h1 : t ≤ 12 * (t - s) := by omega
          calc t * k ≤ (12 * (t - s)) * k := Nat.mul_le_mul_right k h1
            _ = (t - s) * (12 * k) := by ring
            _ ≤ (t - s) * n := Nat.mul_le_mul_left (t - s) h12k
        have h1 : (k - t + s) * n + (t - s) * n = k * n := by
          have : (k - t + s) + (t - s) = k := by omega
          rw [← Nat.add_mul, this]
        have h2 : k * (n - t) + t * k = k * n := by
          rw [Nat.mul_sub_left_distrib, mul_comm t k]
          exact Nat.sub_add_cancel (Nat.mul_le_mul_left k hnt.le)
        omega
      have hratio : ((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ hnt_pos hn_pos]
        exact_mod_cast hkts_mul
      have hbase : A * ((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) ≤ u := by
        refine le_trans ?_ hc₀_le_u
        calc A * ((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)
            = A * (((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) := by ring
          _ ≤ A * ((k : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hratio hA_nonneg
          _ = A * (k : ℝ) / (n : ℝ) := by ring
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase s) (by positivity)
    · positivity
  have hb_large : ∀ s ∈ Finset.Icc 1 t, 4 ≤ s →
      b s ≤ c ^ s / (((s - 1).factorial : ℝ) * (s.factorial : ℝ) ^ 2) := by
    intro s _ _
    dsimp only [b]
    split_ifs with hmin
    · have hst : s ≤ t := hmin.trans (min_le_left t (k - t))
      have hkts : ((k - t + s : ℕ) : ℝ) ≤ (k : ℝ) := by
        have : k - t + s ≤ k := by omega
        exact_mod_cast this
      have hbase : A * ((k - t + s : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) ≤ c := by
        have hAK : A * (k : ℝ) = ((t - 1 : ℕ) : ℝ) * P := by dsimp only [A, P]; ring
        dsimp only [c]
        rw [← hAK]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkts hA_nonneg) hnt_pos.le
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase s) (by positivity)
    · positivity
  have hb_sum_exp := sum_Icc_le_cubic_add_exp hu_pos.le hc_nonneg (fun s _ ↦ hb_nonneg s)
    hb_small hb_large
  have hb_lt : ∑ s ∈ Finset.Icc 1 t, b s < ((t - 1 : ℕ) : ℝ) / 3 := by
    have hcub := cubic_log_lt_ninetyFour_mul_sub_one ht17
    rw [ht1_eq]
    linarith
  have hsub_Icc : Finset.Icc 1 (min t (k - t)) ⊆ Finset.Icc 1 t :=
    Finset.Icc_subset_Icc_right (min_le_left t (k - t))
  have hsep_le :
      (∑ s ∈ Finset.Icc 1 (min t (k - t)),
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ)) ≤
        ((∑ s ∈ Finset.Icc 1 t, b s) / ((t - 1 : ℕ) : ℝ)) *
          ((n - t).choose (k - t) : ℝ) := by
    calc (∑ s ∈ Finset.Icc 1 (min t (k - t)),
            ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
              (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ))
        ≤ ∑ s ∈ Finset.Icc 1 (min t (k - t)),
            ((b s / ((t - 1 : ℕ) : ℝ)) * ((n - t).choose (k - t) : ℝ)) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          rw [Finset.mem_Icc] at hs
          refine (separator_term_le ht htk hkn hs.1 hs.2).trans_eq ?_
          dsimp only [b, A]
          rw [ite_eq_left hs.2]
          ring
      _ = ((∑ s ∈ Finset.Icc 1 (min t (k - t)), b s) / ((t - 1 : ℕ) : ℝ)) *
            ((n - t).choose (k - t) : ℝ) := by
          rw [← Finset.sum_mul, finset_sum_div]
      _ ≤ ((∑ s ∈ Finset.Icc 1 t, b s) / ((t - 1 : ℕ) : ℝ)) *
            ((n - t).choose (k - t) : ℝ) := by
          have hle_b : ∑ s ∈ Finset.Icc 1 (min t (k - t)), b s ≤ ∑ s ∈ Finset.Icc 1 t, b s :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun s _ _ ↦ hb_nonneg s
          gcongr
  have hratio_le : (∑ s ∈ Finset.Icc 1 t, b s) / ((t - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 3 := by
    rw [div_le_iff₀ ht1_pos]
    linarith
  exact hsep_le.trans ((mul_le_mul_of_nonneg_right hratio_le (Nat.cast_nonneg _)).trans_eq
    (by ring))

/-- **General cubic bound for the exact treewidth of $K(n, k, t)$**: for integers $1 < t < k$
satisfying $n \ge 6k(k + 1 - t)(k - t)$ when $2 \le t \le 16$, and
$n \ge \frac{t - 1}{\ln t} k(k + 1 - t)(k - t)$ when $t \ge 17$, we have
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_bound {n k t : ℕ} (ht : 1 < t) (htk : t < k)
    (hn : (if t ≤ 16 then
        6 * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)
      else
        (((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ)) * (k : ℝ) *
          ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)) ≤ (n : ℝ)) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have h2cubic : 2 * k * (k + 1 - t) * (k - t) ≤ n := by
    have hreal : ((2 * k * (k + 1 - t) * (k - t) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have hprod_nonneg :
          (0 : ℝ) ≤ (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) := by positivity
      split_ifs at hn with ht16
      · linarith
      · have ht17 : 17 ≤ t := by omega
        have hratio := eight_div_three_lt_sub_one_div_log ht17
        have hle : 2 * ((k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)) ≤
            (((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ)) *
              ((k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hprod_nonneg
        linarith
    exact Nat.cast_le.mp hreal
  rcases eq_or_lt_of_le (by omega : t + 1 ≤ k) with rfl | htk2
  · have hsub1 : t + 1 - t = 1 := by omega
    have hsub2 : t + 1 + 1 - t = 2 := by omega
    have h4t : 4 * (t + 1) ≤ n := by
      rw [hsub1, hsub2] at h2cubic
      omega
    have hn_twelve : t + 12 ≤ n := by
      split_ifs at hn with ht16
      · rw [hsub1, hsub2] at hn
        norm_num at hn
        have hn_nat : 12 * (t + 1) ≤ n := by
          have : ((12 * (t + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
            push_cast
            linarith
          exact Nat.cast_le.mp this
        omega
      · omega
    have htw := treewidth_generalizedKneserGraph_succ_eq ht (by omega) hn_twelve
    have hchoose1 : (n - t).choose (t + 1 - t) = n - t := by
      rw [hsub1, Nat.choose_one_right]
    rwa [hchoose1]
  · obtain ⟨hkn, hn₁, hn₂⟩ := thresholds_of_two_mul_cubic_le ht htk h2cubic
    refine treewidth_generalizedKneserGraph_eq_of_sum_le (by omega) htk hn₁ hn₂ ?_
    split_ifs at hn with ht16
    · have hnt : t < n := lt_of_lt_of_le htk hkn
      have hnt_sub : ((n - t : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := Nat.cast_sub hnt.le
      have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnt)
      set P : ℝ := (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)
      have h6k_le_P : 6 * (k : ℝ) ≤ P := by
        have h1 : (2 : ℝ) ≤ ((k - t : ℕ) : ℝ) := by
          have : 2 ≤ k - t := by omega
          exact_mod_cast this
        have h2 : (3 : ℝ) ≤ ((k + 1 - t : ℕ) : ℝ) := by
          have : 3 ≤ k + 1 - t := by omega
          exact_mod_cast this
        have h6 : (6 : ℝ) ≤ ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) := by nlinarith
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        dsimp only [P]
        nlinarith
      have ht_lt_P6 : (t : ℝ) < P / 6 := by
        have htk_real : (t : ℝ) < (k : ℝ) := Nat.cast_lt.mpr htk
        linarith
      set c : ℝ := ((t - 1 : ℕ) : ℝ) * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) /
        ((n - t : ℕ) : ℝ)
      have hc_le : c ≤ ((6 : ℝ) / 35) * ((t - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hnt_pos, hnt_sub]
        have hn_P : 6 * P ≤ (n : ℝ) := by dsimp only [P]; linarith
        have hnt_P : ((35 : ℝ) / 6) * P ≤ (n : ℝ) - (t : ℝ) := by linarith
        have ht1_nonneg : (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hnt_P ht1_nonneg
        dsimp only [P] at hmul
        linarith
      have hseries_lt := metschSeries_lt_of_le_six_div_thirtyFive (by omega) ht16
        (by positivity) hc_le
      have hsum_le := separator_sum_le_metschSeries ht htk hkn
      have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio_le : metschSeries t c / ((t - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / 3 := by
        rw [div_le_iff₀ ht1_pos]
        linarith
      exact hsum_le.trans ((mul_le_mul_of_nonneg_right hratio_le (Nat.cast_nonneg _)).trans_eq
        (by ring))
    · have h12k : 12 * k ≤ n := by
        have h1 : 2 ≤ k - t := by omega
        have h2 : 3 ≤ k + 1 - t := by omega
        have h6 : 6 ≤ (k + 1 - t) * (k - t) := by nlinarith
        have hassoc : (2 * k) * ((k + 1 - t) * (k - t)) ≤ n := by
          calc (2 * k) * ((k + 1 - t) * (k - t))
              = 2 * k * (k + 1 - t) * (k - t) := by ring
            _ ≤ n := h2cubic
        nlinarith
      exact separator_sum_le_of_unshifted_large_t (by omega) htk2 h12k hn

/-! ### 6. Concrete non-degenerate witnesses across small-$t$ and large-$t$ regimes -/

/-- Small-$t$ witness ($t = 2, k = 3, n = 36$, at the exact threshold $6k(k + 1 - t)(k - t) = 36$):
the generalized Kneser graph $K(36, 3, 2)$ has treewidth $\binom{36}{3} - \binom{34}{1} - 1 = 7105$.
-/
theorem treewidth_generalizedKneserGraph_thirtySix_three_two :
    (generalizedKneserGraph 36 3 2).treewidth = 7105 := by
  have h := treewidth_generalizedKneserGraph_eq_of_bound (n := 36) (k := 3) (t := 2)
    (by decide) (by decide) (by norm_num)
  have hval : (36 : ℕ).choose 3 - (36 - 2).choose (3 - 2) - 1 = 7105 := by decide
  exact h.trans hval

/-- Small-$t$ witness for the additive-$t$ bound ($t = 2, k = 3, n = 38$, at the exact threshold
$t + 6k(k + 1 - t)(k - t) = 38$): $K(38, 3, 2)$ has treewidth
$\binom{38}{3} - \binom{36}{1} - 1 = 8399$. -/
theorem treewidth_generalizedKneserGraph_thirtyEight_three_two :
    (generalizedKneserGraph 38 3 2).treewidth = 8399 := by
  have h := treewidth_generalizedKneserGraph_eq_of_add_bound (n := 38) (k := 3) (t := 2)
    (by decide) (by decide) (by norm_num)
  have hval : (38 : ℕ).choose 3 - (38 - 2).choose (3 - 2) - 1 = 8399 := by decide
  exact h.trans hval

/-- Large-$t$ witness ($t = 17, k = 18, n = 600$, where
$17 + \frac{16}{\ln 17} \cdot 18 \cdot 2 \cdot 1 < 17 + \frac{2}{5} \cdot 576 < 600$):
$\mathrm{tw}(K(600, 18, 17)) = \binom{600}{18} - 584$. -/
theorem treewidth_generalizedKneserGraph_sixHundred_eighteen_seventeen :
    (generalizedKneserGraph 600 18 17).treewidth = (600 : ℕ).choose 18 - 584 := by
  have hlog := five_div_two_lt_log_of_seventeen_le (t := 17) (le_refl 17)
  norm_num at hlog
  have hinv : 1 / Real.log 17 < (2 : ℝ) / 5 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hn : (if 17 ≤ (17 : ℕ) then
        ((17 : ℕ) : ℝ) + (1 / Real.log ((17 : ℕ) : ℝ)) * ((17 - 1 : ℕ) : ℝ) * ((18 : ℕ) : ℝ) *
          ((18 + 1 - 17 : ℕ) : ℝ) * ((18 - 17 : ℕ) : ℝ)
      else
        ((17 : ℕ) : ℝ) + 6 * ((18 : ℕ) : ℝ) * ((18 + 1 - 17 : ℕ) : ℝ) *
          ((18 - 17 : ℕ) : ℝ)) ≤ ((600 : ℕ) : ℝ) := by
    rw [ite_eq_left (le_refl 17)]
    norm_num at hinv ⊢
    linarith
  have h := treewidth_generalizedKneserGraph_eq_of_add_bound (n := 600) (k := 18) (t := 17)
    (by decide) (by decide) hn
  have hsub : (600 - 17).choose (18 - 17) = 583 := by
    rw [show 18 - 17 = 1 from rfl, Nat.choose_one_right]
  rw [h, hsub, Nat.sub_sub]

/-- Large-$t$ witness with gap $k - t = 2$ ($t = 17, k = 19, n = 800$, where
$\frac{16}{\ln 17} \cdot 19 \cdot 3 \cdot 2 < \frac{2}{5} \cdot 1824 < 800$):
$\mathrm{tw}(K(800, 19, 17)) = \binom{800}{19} - \binom{783}{2} - 1$. -/
theorem treewidth_generalizedKneserGraph_eightHundred_nineteen_seventeen :
    (generalizedKneserGraph 800 19 17).treewidth =
      (800 : ℕ).choose 19 - (783 : ℕ).choose 2 - 1 := by
  have hlog := five_div_two_lt_log_of_seventeen_le (t := 17) (le_refl 17)
  norm_num at hlog
  have hratio : (16 : ℝ) / Real.log 17 < (32 : ℝ) / 5 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hn : (if (17 : ℕ) ≤ 16 then
        6 * ((19 : ℕ) : ℝ) * ((19 + 1 - 17 : ℕ) : ℝ) * ((19 - 17 : ℕ) : ℝ)
      else
        (((17 - 1 : ℕ) : ℝ) / Real.log ((17 : ℕ) : ℝ)) * ((19 : ℕ) : ℝ) *
          ((19 + 1 - 17 : ℕ) : ℝ) * ((19 - 17 : ℕ) : ℝ)) ≤ ((800 : ℕ) : ℝ) := by
    rw [ite_eq_right (by decide)]
    norm_num at hratio ⊢
    linarith
  have h := treewidth_generalizedKneserGraph_eq_of_bound (n := 800) (k := 19) (t := 17)
    (by decide) (by decide) hn
  have h1 : (800 : ℕ) - 17 = 783 := by norm_num
  have h2 : (19 : ℕ) - 17 = 2 := by norm_num
  rw [h, h1, h2]

end Papers.arxiv_2203_14036
end
