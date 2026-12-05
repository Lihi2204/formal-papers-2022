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
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2203_14036.Separator
public import Papers.arxiv_2203_14036.UpperBound

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Kneser Separator Lower Bounds and Treewidth Criterion

This module formalizes under standard Lean axioms the integer-indexed binomial auxiliary function
$f(r) = \binom{k - r}{t - r}\binom{n - 2t + r}{k - 2t + r}$, its monotonicity above the quadratic
threshold $n \ge t + \frac{1}{2}(k + 1 - t)(k - t)$, the general lower bound of
$\binom{n}{k} - \binom{n - t}{k - t}$ on the cardinality of every vertex $p$-separator of the
generalized Kneser graph $K(n, k, t)$, and the resulting exact treewidth formula
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$ whenever the separator binomial
sum is bounded by $\frac{1}{3}\binom{n - t}{k - t}$.

## Main declarations

* `Papers.arxiv_2203_14036.intChoose`,
  `Papers.arxiv_2203_14036.intChoose_of_neg_right`,
  `Papers.arxiv_2203_14036.intChoose_of_neg_left_of_nonneg`,
  `Papers.arxiv_2203_14036.intChoose_natCast`: integer-domain binomial coefficient returning `0`
  whenever either argument is negative (guarding against truncated $\mathbb{N}$-subtraction).
* `Papers.arxiv_2203_14036.metschF`,
  `Papers.arxiv_2203_14036.metschFNat`,
  `Papers.arxiv_2203_14036.metschF_eq_zero_of_lt`,
  `Papers.arxiv_2203_14036.metschF_natCast_eq`: Metsch's auxiliary counting function
  $f(r) = \binom{k - r}{t - r}\binom{n - 2t + r}{k - 2t + r}$ on $\mathbb{Z}$ and $\mathbb{N}$.
* `Papers.arxiv_2203_14036.metschF_mono_nat`,
  `Papers.arxiv_2203_14036.monotone_metschF`,
  `Papers.arxiv_2203_14036.monotone_metschF_of_real_le`,
  `Papers.arxiv_2203_14036.metschF_gt_of_lt_threshold_seven_five_two`: monotonicity of $f$ on
  $\{r \in \mathbb{Z} \mid 0 \le r \le t - 1\}$ when $n \ge t + \frac{1}{2}(k + 1 - t)(k - t)$,
  together with a sharpness witness below threshold.
* `Papers.arxiv_2203_14036.sum_Icc_min_eq_sum_Icc_intChoose`,
  `Papers.arxiv_2203_14036.sum_Icc_min_eq_sum_Icc_intChoose_real`,
  `Papers.arxiv_2203_14036.ncard_ge_of_isPSeparator_generalizedKneserGraph`,
  `Papers.arxiv_2203_14036.ncard_ge_of_isPSeparator_generalizedKneserGraph_of_sum_intChoose_le`,
  `Papers.arxiv_2203_14036.card_ge_of_isPSeparator_generalizedKneserGraph`: equivalence of the
  $\min(t, k - t)$ and $t$ upper-limit separator sums and the lower bound
  $|X| \ge \binom{n}{k} - \binom{n - t}{k - t}$ for every $p$-separator $X$ of $K(n, k, t)$.
* `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_sum_le`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_sum_intChoose_le`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_nat_sum_le`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_fourteen_three_two`: exact treewidth
  formula $\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$ under the binomial
  sum bound and concrete evaluation $\mathrm{tw}(K(14, 3, 2)) = 351$.

## Source correspondence

Corresponds to Klaus Metsch, *On the treewidth of generalized Kneser graphs*, arXiv:2203.14036v1
(`main.tex`):

* Section 2, Lemma  (lines 188–202): definition and monotonicity of $f(r)$ on
  $\{r \in \mathbb{Z} \mid 0 \le r \le t - 1\}$ (`intChoose`, `metschF`, `metschFNat`,
  `metschF_mono_nat`, `monotone_metschF`, `monotone_metschF_of_real_le`).
* Section 2, Lemma  (lines 205–253): lower bound
  $\binom{n}{k} - \binom{n - t}{k - t}$ on every $p$-separator of $K(n, k, t)$
  (`sum_Icc_min_eq_sum_Icc_intChoose`, `ncard_ge_of_isPSeparator_generalizedKneserGraph`,
  `ncard_ge_of_isPSeparator_generalizedKneserGraph_of_sum_intChoose_le`,
  `card_ge_of_isPSeparator_generalizedKneserGraph`).
* Section 2, Theorem  (lines 255–268): exact treewidth formula for $K(n, k, t)$ when
  the separator binomial sum is at most $\frac{1}{3}\binom{n - t}{k - t}$
  (`treewidth_generalizedKneserGraph_eq_of_sum_le`,
  `treewidth_generalizedKneserGraph_eq_of_sum_intChoose_le`,
  `treewidth_generalizedKneserGraph_eq_of_nat_sum_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_14036

/-! ### 1. Integer-domain binomial coefficients and Metsch's auxiliary function -/

/-- Subset-counting binomial coefficient $\binom{a}{b}$ for integer arguments $a, b \in \mathbb{Z}$,
returning `0` whenever $a < 0$ or $b < 0$ and `a.toNat.choose b.toNat` when $0 \le a$ and
$0 \le b$. This avoids truncated $\mathbb{N}$-subtraction artifacts such as
`(2 - 5).choose (1 - 5) = 1`. -/
def intChoose (a b : ℤ) : ℕ :=
  if 0 ≤ b then
    if 0 ≤ a then a.toNat.choose b.toNat else 0
  else 0

/-- Definitional unfolding of `intChoose`. -/
theorem intChoose_def (a b : ℤ) :
    intChoose a b =
      if 0 ≤ b then (if 0 ≤ a then a.toNat.choose b.toNat else 0) else 0 := by
  rfl

/-- When the lower index $b$ is negative, `intChoose a b = 0`. -/
@[simp, grind =]
theorem intChoose_of_neg_right {a b : ℤ} (hb : b < 0) : intChoose a b = 0 := by
  rw [intChoose_def, ite_eq_right (not_le.mpr hb)]

/-- When the upper index $a$ is negative, `intChoose a b = 0`. -/
theorem intChoose_of_neg_left {a : ℤ} (ha : a < 0) (b : ℤ) : intChoose a b = 0 := by
  rw [intChoose_def]
  split_ifs with hb
  · exact absurd ‹0 ≤ a› (not_le.mpr ha)
  · rfl
  · rfl

/-- When $a < 0$ and $0 \le b$, `intChoose a b = 0`. -/
@[simp, grind =]
theorem intChoose_of_neg_left_of_nonneg {a b : ℤ} (ha : a < 0) (hb : 0 ≤ b) :
    intChoose a b = 0 := by
  rw [intChoose_def, ite_eq_left hb, ite_eq_right (not_le.mpr ha)]

/-- Whenever $a < b$, `intChoose a b = 0`. -/
theorem intChoose_eq_zero_of_lt {a b : ℤ} (hab : a < b) : intChoose a b = 0 := by
  rw [intChoose_def]
  split_ifs with hb ha
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl
  · rfl

/-- For nonnegative integers $0 \le a$ and $0 \le b$, `intChoose a b` reduces to `Nat.choose`. -/
theorem intChoose_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    intChoose a b = a.toNat.choose b.toNat := by
  rw [intChoose_def, ite_eq_left hb, ite_eq_left ha]

/-- On natural-number casts, `intChoose` agrees with `Nat.choose`. -/
@[simp, grind =]
theorem intChoose_natCast (m j : ℕ) : intChoose (m : ℤ) (j : ℤ) = m.choose j := by
  rw [intChoose_of_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg j),
    Int.toNat_natCast, Int.toNat_natCast]

/-- Reduction of `intChoose` on nonnegative integer differences `m - r` and `j - s` to
`Nat.choose`. -/
theorem intChoose_sub_eq_choose {m r j s : ℕ} (hr : r ≤ m) (hs : s ≤ j) :
    intChoose ((m : ℤ) - r) ((j : ℤ) - s) = (m - r).choose (j - s) := by
  have hm : ((m : ℤ) - r) = ((m - r : ℕ) : ℤ) := (Int.ofNat_sub hr).symm
  have hj : ((j : ℤ) - s) = ((j - s : ℕ) : ℤ) := (Int.ofNat_sub hs).symm
  rw [hm, hj, intChoose_natCast]

/-- Reduction of `intChoose ((m : ℤ) - 2 * t + r) ((k : ℤ) - 2 * t + r)` to `Nat.choose` when
$k \le m$ and $2t \le k + r$. -/
theorem intChoose_sub_two_mul_add_eq_choose {m k t r : ℕ} (hkm : k ≤ m) (h2t : 2 * t ≤ k + r) :
    intChoose ((m : ℤ) - 2 * t + r) ((k : ℤ) - 2 * t + r) =
      (m + r - 2 * t).choose (k + r - 2 * t) := by
  have hm : (m : ℤ) - 2 * t + r = ((m + r - 2 * t : ℕ) : ℤ) := by omega
  have hk : (k : ℤ) - 2 * t + r = ((k + r - 2 * t : ℕ) : ℤ) := by omega
  rw [hm, hk, intChoose_natCast]

/-- Metsch's auxiliary counting function
$f(r) = \binom{k - r}{t - r}\binom{n - 2t + r}{k - 2t + r}$ for $r \in \mathbb{Z}$, valued in
$\mathbb{R}$ and using `intChoose` so that $f(r) = 0$ whenever $k - 2t + r < 0$ or $t - r < 0$. -/
def metschF (n k t : ℕ) (r : ℤ) : ℝ :=
  (intChoose ((k : ℤ) - r) ((t : ℤ) - r) : ℝ) *
    (intChoose ((n : ℤ) - 2 * t + r) ((k : ℤ) - 2 * t + r) : ℝ)

/-- Definitional unfolding of `metschF`. -/
theorem metschF_def (n k t : ℕ) (r : ℤ) :
    metschF n k t r =
      (intChoose ((k : ℤ) - r) ((t : ℤ) - r) : ℝ) *
        (intChoose ((n : ℤ) - 2 * t + r) ((k : ℤ) - 2 * t + r) : ℝ) := by
  rfl

/-- Natural-valued counterpart of `metschF` at a natural index $r \in \mathbb{N}$. -/
def metschFNat (n k t r : ℕ) : ℕ :=
  intChoose ((k : ℤ) - r) ((t : ℤ) - r) *
    intChoose ((n : ℤ) - 2 * t + r) ((k : ℤ) - 2 * t + r)

/-- Definitional unfolding of `metschFNat`. -/
theorem metschFNat_def (n k t r : ℕ) :
    metschFNat n k t r =
      intChoose ((k : ℤ) - r) ((t : ℤ) - r) *
        intChoose ((n : ℤ) - 2 * t + r) ((k : ℤ) - 2 * t + r) := by
  rfl

/-- Casting `metschFNat n k t r` to $\mathbb{R}$ yields `metschF n k t r`. -/
@[simp, grind =]
theorem cast_metschFNat (n k t r : ℕ) : (metschFNat n k t r : ℝ) = metschF n k t r := by
  rw [metschFNat_def, metschF_def, Nat.cast_mul]

/-- `metschF n k t r` is nonnegative for all parameters $n, k, t \in \mathbb{N}$ and
$r \in \mathbb{Z}$. -/
theorem metschF_nonneg (n k t : ℕ) (r : ℤ) : 0 ≤ metschF n k t r :=
  mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Whenever $k < 2t - r$ in $\mathbb{Z}$, the second binomial factor vanishes and
`metschF n k t r = 0`. -/
theorem metschF_eq_zero_of_lt {n k t : ℕ} {r : ℤ} (h : (k : ℤ) < 2 * t - r) :
    metschF n k t r = 0 := by
  rw [metschF_def, intChoose_of_neg_right (by omega : (k : ℤ) - 2 * t + r < 0),
    Nat.cast_zero, mul_zero]

/-- When $r \le t$, $k \le n$, and $2t \le k + r$, `metschF n k t r` equals the product of standard
`Nat.choose` binomial coefficients. -/
theorem metschF_natCast_eq {n k t r : ℕ} (hrt : r ≤ t) (hkn : k ≤ n) (h2t : 2 * t ≤ k + r) :
    metschF n k t r =
      ((k - r).choose (t - r) : ℝ) * ((n + r - 2 * t).choose (k + r - 2 * t) : ℝ) := by
  have hrk : r ≤ k := by omega
  rw [metschF_def, intChoose_sub_eq_choose hrk hrt, intChoose_sub_two_mul_add_eq_choose hkn h2t]

/-! ### 2. Monotonicity of Metsch's auxiliary function -/

/-- One-step monotonicity of `metschFNat` on $\mathbb{N}$: when
$2t + (k + 1 - t)(k - t) \le 2n$ and $r + 1 < t$, `metschFNat n k t r ≤ metschFNat n k t (r + 1)`.
-/
theorem metschFNat_step {n k t r : ℕ} (hn : 2 * t + (k + 1 - t) * (k - t) ≤ 2 * n)
    (hr : r + 1 < t) :
    metschFNat n k t r ≤ metschFNat n k t (r + 1) := by
  by_cases h2t : 2 * t ≤ k + r
  · have htk : t + 2 ≤ k := by omega
    have hkn : k ≤ n := by
      have hprod : 2 * (k - t) ≤ (k + 1 - t) * (k - t) :=
        Nat.mul_le_mul_right (k - t) (by omega)
      omega
    have hrk : r ≤ k := by omega
    have hrk1 : r + 1 ≤ k := by omega
    have hrt : r ≤ t := by omega
    have h2t1 : 2 * t ≤ k + (r + 1) := by omega
    rw [metschFNat_def, metschFNat_def,
      intChoose_sub_eq_choose hrk hrt, intChoose_sub_two_mul_add_eq_choose hkn h2t,
      intChoose_sub_eq_choose hrk1 hr.le, intChoose_sub_two_mul_add_eq_choose hkn h2t1]
    set a := k - (r + 1)
    set b := t - (r + 1)
    set c := n + r - 2 * t
    set d := k + r - 2 * t
    have ha : k - r = a + 1 := by omega
    have hb : t - r = b + 1 := by omega
    have hc : n + (r + 1) - 2 * t = c + 1 := by omega
    have hd : k + (r + 1) - 2 * t = d + 1 := by omega
    rw [ha, hb, hc, hd]
    have hpos : 0 < (b + 1) * (d + 1) := Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos d)
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hid1 : ((a + 1).choose (b + 1) * c.choose d) * ((b + 1) * (d + 1)) =
        (a.choose b * c.choose d) * ((a + 1) * (d + 1)) := by
      calc ((a + 1).choose (b + 1) * c.choose d) * ((b + 1) * (d + 1))
          = ((a + 1).choose (b + 1) * (b + 1)) * c.choose d * (d + 1) := by ring
        _ = ((a + 1) * a.choose b) * c.choose d * (d + 1) := by
          rw [← Nat.add_one_mul_choose_eq a b]
        _ = (a.choose b * c.choose d) * ((a + 1) * (d + 1)) := by ring
    have hid2 : (a.choose b * (c + 1).choose (d + 1)) * ((b + 1) * (d + 1)) =
        (a.choose b * c.choose d) * ((c + 1) * (b + 1)) := by
      calc (a.choose b * (c + 1).choose (d + 1)) * ((b + 1) * (d + 1))
          = a.choose b * ((c + 1).choose (d + 1) * (d + 1)) * (b + 1) := by ring
        _ = a.choose b * ((c + 1) * c.choose d) * (b + 1) := by
          rw [← Nat.add_one_mul_choose_eq c d]
        _ = (a.choose b * c.choose d) * ((c + 1) * (b + 1)) := by ring
    rw [hid1, hid2]
    refine Nat.mul_le_mul_left (a.choose b * c.choose d) ?_
    have halg : ((a + 1 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) ≤
        ((c + 1 : ℕ) : ℤ) * ((b + 1 : ℕ) : ℤ) := by
      have haZ : ((a + 1 : ℕ) : ℤ) = (k : ℤ) - r := by omega
      have hbZ : ((b + 1 : ℕ) : ℤ) = (t : ℤ) - r := by omega
      have hcZ : ((c + 1 : ℕ) : ℤ) = (n : ℤ) - 2 * t + r + 1 := by omega
      have hdZ : ((d + 1 : ℕ) : ℤ) = (k : ℤ) - 2 * t + r + 1 := by omega
      rw [haZ, hbZ, hcZ, hdZ]
      have hdiff : ((n : ℤ) - 2 * t + r + 1) * ((t : ℤ) - r) -
          ((k : ℤ) - r) * ((k : ℤ) - 2 * t + r + 1) =
          ((n : ℤ) - t) * ((t : ℤ) - r) - ((k : ℤ) - t) * ((k : ℤ) + 1 - t) := by
        ring
      have hnZ : ((k : ℤ) + 1 - t) * ((k : ℤ) - t) ≤ 2 * ((n : ℤ) - t) := by
        have h1 : (k : ℤ) + 1 - t = ((k + 1 - t : ℕ) : ℤ) := by omega
        have h2 : (k : ℤ) - t = ((k - t : ℕ) : ℤ) := by omega
        rw [h1, h2]
        omega
      have hnt_nonneg : (0 : ℤ) ≤ (n : ℤ) - t := by omega
      have htr_ge_two : (2 : ℤ) ≤ (t : ℤ) - r := by omega
      have hmul : 2 * ((n : ℤ) - t) ≤ ((t : ℤ) - r) * ((n : ℤ) - t) :=
        mul_le_mul_of_nonneg_right htr_ge_two hnt_nonneg
      linarith
    exact Int.ofNat_le.mp halg
  · have hzero : intChoose ((n : ℤ) - 2 * t + r) ((k : ℤ) - 2 * t + r) = 0 :=
      intChoose_of_neg_right (by omega : (k : ℤ) - 2 * t + r < 0)
    rw [metschFNat_def, hzero, mul_zero]
    exact Nat.zero_le _

/-- Monotonicity of `metschF` on natural arguments $r_1 \le r_2 < t$ when
$2t + (k + 1 - t)(k - t) \le 2n$. -/
theorem metschF_mono_nat {n k t : ℕ} (hn : 2 * t + (k + 1 - t) * (k - t) ≤ 2 * n)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ r₂) (hr₂ : r₂ < t) :
    metschF n k t r₁ ≤ metschF n k t r₂ := by
  have hle : metschFNat n k t r₁ ≤ metschFNat n k t r₂ := by
    induction r₂ with
    | zero =>
      obtain rfl : r₁ = 0 := Nat.eq_zero_of_le_zero hr₁
      exact Nat.le_refl _
    | succ m ih =>
      rcases Nat.of_le_succ hr₁ with hm | rfl
      · exact (ih hm (Nat.lt_of_succ_lt hr₂)).trans (metschFNat_step hn hr₂)
      · exact Nat.le_refl _
  rw [← cast_metschFNat, ← cast_metschFNat]
  exact Nat.cast_le.mpr hle

/-- **Monotonicity of Metsch's auxiliary function** ($\mathbb{N}$-difference threshold form): for
any $n, k, t \in \mathbb{N}$ satisfying $t + \frac{1}{2}(k + 1 - t)(k - t) \le n$, the function
$r \mapsto f(r)$ is monotone nondecreasing on $\{r \in \mathbb{Z} \mid 0 \le r \le t - 1\}$. -/
theorem monotone_metschF {n k t : ℕ}
    (hn : (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ)) :
    Monotone (fun r : {r : ℤ // 0 ≤ r ∧ r ≤ (t : ℤ) - 1} ↦ metschF n k t r.1) := by
  have hn_nat : 2 * t + (k + 1 - t) * (k - t) ≤ 2 * n := by
    have hn_real : ((2 * t + (k + 1 - t) * (k - t) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hn_real
  intro a b hab
  have ha_eq : ((a.1.toNat : ℕ) : ℤ) = a.1 := Int.toNat_of_nonneg a.2.1
  have hb_eq : ((b.1.toNat : ℕ) : ℤ) = b.1 := Int.toNat_of_nonneg b.2.1
  have hab_nat : a.1.toNat ≤ b.1.toNat := by
    have : a.1 ≤ b.1 := hab
    omega
  have hb_lt : b.1.toNat < t := by
    have := b.2.1
    have := b.2.2
    omega
  change metschF n k t a.1 ≤ metschF n k t b.1
  rw [← ha_eq, ← hb_eq]
  exact metschF_mono_nat hn_nat hab_nat hb_lt

/-- **Monotonicity of Metsch's auxiliary function** ($\mathbb{R}$-difference threshold form): for
any $n, k, t \in \mathbb{N}$ satisfying
$(t : \mathbb{R}) + \frac{1}{2}(k + 1 - t)(k - t) \le n$ in $\mathbb{R}$, the function
$r \mapsto f(r)$ is monotone nondecreasing on $\{r \in \mathbb{Z} \mid 0 \le r \le t - 1\}$. -/
theorem monotone_metschF_of_real_le {n k t : ℕ}
    (hn : (t : ℝ) + ((k : ℝ) + 1 - (t : ℝ)) * ((k : ℝ) - (t : ℝ)) / 2 ≤ (n : ℝ)) :
    Monotone (fun r : {r : ℤ // 0 ≤ r ∧ r ≤ (t : ℤ) - 1} ↦ metschF n k t r.1) := by
  refine monotone_metschF (le_trans ?_ hn)
  rcases le_or_gt t k with htk | hkt
  · have h1 : ((k + 1 - t : ℕ) : ℝ) = (k : ℝ) + 1 - (t : ℝ) := by
      rw [Nat.cast_sub (htk.trans (Nat.le_succ k)), Nat.cast_succ]
    have h2 : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := Nat.cast_sub htk
    rw [h1, h2]
  · have hzero : k - t = 0 := Nat.sub_eq_zero_of_le hkt.le
    rw [hzero, Nat.cast_zero, mul_zero, zero_div, add_zero]
    have hk_le : (k : ℝ) + 1 - (t : ℝ) ≤ 0 := by
      have : (k + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hkt
      linarith
    have hk_lt : (k : ℝ) - (t : ℝ) ≤ 0 := by
      have : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast hkt.le
      linarith
    have hprod : 0 ≤ ((k : ℝ) + 1 - (t : ℝ)) * ((k : ℝ) - (t : ℝ)) :=
      mul_nonneg_of_nonpos_of_nonpos hk_le hk_lt
    linarith

/-- Sharpness of the quadratic threshold $n \ge t + \frac{1}{2}(k + 1 - t)(k - t)$: at
$(n, k, t) = (7, 5, 2)$, where $t + \frac{1}{2}(k + 1 - t)(k - t) = 8 > 7$, we have
$f(1) = 24 < 30 = f(0)$, so $f$ fails to be monotone on $\{0, 1\}$. -/
theorem metschF_gt_of_lt_threshold_seven_five_two :
    metschF 7 5 2 1 < metschF 7 5 2 0 := by
  have h0 : metschFNat 7 5 2 0 = 30 := by decide
  have h1 : metschFNat 7 5 2 1 = 24 := by decide
  have hlt : (metschFNat 7 5 2 1 : ℝ) < (metschFNat 7 5 2 0 : ℝ) := by
    rw [h1, h0]
    norm_num
  simpa only [cast_metschFNat, Nat.cast_one, Nat.cast_zero] using hlt

/-! ### 3. Separator binomial sum and lower bound on $p$-separators of $K(n, k, t)$ -/

/-- When $k \le n$, the separator binomial sum truncated at $\min(t, k - t)$ using standard
`Nat.choose` agrees identically with the sum up to $t$ using `intChoose` (since every term with
$s > k - t$ has negative lower index $k - t - s < 0$ in `intChoose`). -/
theorem sum_Icc_min_eq_sum_Icc_intChoose {n k t : ℕ} (hkn : k ≤ n) :
    (∑ s ∈ Finset.Icc 1 (min t (k - t)),
        (t - 1).choose (s - 1) * (k + 1 - t).choose s *
          (k - t + s).choose s * (n - t - s).choose (k - t - s)) =
      ∑ s ∈ Finset.Icc 1 t,
        (t - 1).choose (s - 1) * (k + 1 - t).choose s *
          intChoose ((k : ℤ) - t + s) s * intChoose ((n : ℤ) - t - s) ((k : ℤ) - t - s) := by
  have hcongr :
      (∑ s ∈ Finset.Icc 1 (min t (k - t)),
          (t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (k - t + s).choose s * (n - t - s).choose (k - t - s)) =
        ∑ s ∈ Finset.Icc 1 (min t (k - t)),
          (t - 1).choose (s - 1) * (k + 1 - t).choose s *
            intChoose ((k : ℤ) - t + s) s * intChoose ((n : ℤ) - t - s) ((k : ℤ) - t - s) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    have hst : s ≤ t := hs.2.trans (min_le_left t (k - t))
    have hskt : s ≤ k - t := hs.2.trans (min_le_right t (k - t))
    have htk : t ≤ k := by omega
    have htsn : t + s ≤ n := by omega
    have h1 : (k : ℤ) - t + s = ((k - t + s : ℕ) : ℤ) := by omega
    have h2 : (n : ℤ) - t - s = ((n - t - s : ℕ) : ℤ) := by omega
    have h3 : (k : ℤ) - t - s = ((k - t - s : ℕ) : ℤ) := by omega
    rw [h1, h2, h3, intChoose_natCast, intChoose_natCast]
  rw [hcongr]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left t (k - t))) ?_
  intro s hsIcc hsnot
  rw [Finset.mem_Icc] at hsIcc hsnot
  have hgt : min t (k - t) < s := by omega
  have hkts : k - t < s := by omega
  have hneg : (k : ℤ) - t - s < 0 := by omega
  rw [intChoose_of_neg_right hneg, mul_zero]

/-- Real-cast version of `sum_Icc_min_eq_sum_Icc_intChoose` when $k \le n$. -/
theorem sum_Icc_min_eq_sum_Icc_intChoose_real {n k t : ℕ} (hkn : k ≤ n) :
    (∑ s ∈ Finset.Icc 1 (min t (k - t)),
        ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
          (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ)) =
      ∑ s ∈ Finset.Icc 1 t,
        ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
          intChoose ((k : ℤ) - t + s) s *
          intChoose ((n : ℤ) - t - s) ((k : ℤ) - t - s) : ℝ) := by
  exact_mod_cast sum_Icc_min_eq_sum_Icc_intChoose hkn

/-- Liu–Cao–Lu / Metsch subset-extension bound: if $A_2$ has size $k$, $Y$ has size $t$, and every
$b \in B$ meets $A_2$ in at least $t$ elements, then at most $f(|Y \cap A_2|)$ members of $B$
contain $Y$. -/
private lemma card_filter_subset_le_metschFNat {n k t : ℕ} {A₂ Y : Finset (Fin n)}
    (hA₂ : A₂.card = k) (hY : Y.card = t)
    {B : Finset {s : Finset (Fin n) // s.card = k}}
    (hinter : ∀ b ∈ B, t ≤ (A₂ ∩ b.1).card) :
    (B.filter (fun b ↦ Y ⊆ b.1)).card ≤ metschFNat n k t (Y ∩ A₂).card := by
  let BY := B.filter (fun b ↦ Y ⊆ b.1)
  rcases BY.eq_empty_or_nonempty with hEmpty | ⟨b₀, hb₀⟩
  · change BY.card ≤ _
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _
  · set r := (Y ∩ A₂).card
    have hrt : r ≤ t := hY ▸ Finset.card_le_card Finset.inter_subset_left
    have hrk : r ≤ k := hA₂ ▸ Finset.card_le_card Finset.inter_subset_right
    have hkn : k ≤ n := by
      have hle := b₀.1.card_le_univ
      rwa [b₀.2, Fintype.card_fin] at hle
    have hexistsZ : ∀ b ∈ BY, ∃ Z ∈ (A₂ \ Y).powersetCard (t - r), Z ⊆ b.1 := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbB, hYb⟩
      have hdisj : Disjoint ((A₂ \ Y) ∩ b.1) (Y ∩ A₂) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).1).2 (Finset.mem_inter.mp hx2).1
      have hunion : ((A₂ \ Y) ∩ b.1) ∪ (Y ∩ A₂) = A₂ ∩ b.1 := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun ⟨⟨hxA, _⟩, hxb⟩ ↦ ⟨hxA, hxb⟩)
            (fun ⟨hxY, hxA⟩ ↦ ⟨hxA, hYb hxY⟩),
          fun ⟨hxA, hxb⟩ ↦ by
            by_cases hxY : x ∈ Y
            · exact Or.inr ⟨hxY, hxA⟩
            · exact Or.inl ⟨⟨hxA, hxY⟩, hxb⟩⟩
      have hcard_sum : ((A₂ \ Y) ∩ b.1).card + r = (A₂ ∩ b.1).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hge : t - r ≤ ((A₂ \ Y) ∩ b.1).card := by
        have := hinter b hbB
        omega
      obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hge
      exact ⟨Z, Finset.mem_powersetCard.mpr ⟨hZsub.trans Finset.inter_subset_left, hZcard⟩,
        hZsub.trans Finset.inter_subset_right⟩
    obtain ⟨Z₀, hZ₀mem, hZ₀b₀⟩ := hexistsZ b₀ hb₀
    rcases Finset.mem_powersetCard.mp hZ₀mem with ⟨hZ₀sdiff, hZ₀card⟩
    have hYb₀ : Y ⊆ b₀.1 := (Finset.mem_filter.mp hb₀).2
    have hdisjYZ₀ : Disjoint Y Z₀ := disjoint_sdiff_self_right.mono_right hZ₀sdiff
    have h2t : 2 * t ≤ k + r := by
      have hsub : Y ∪ Z₀ ⊆ b₀.1 := Finset.union_subset hYb₀ hZ₀b₀
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisjYZ₀, hY, hZ₀card, b₀.2] at hle
      omega
    rw [metschFNat_def, intChoose_sub_eq_choose hrk hrt,
      intChoose_sub_two_mul_add_eq_choose hkn h2t]
    let extFam : Finset (Fin n) → Finset (Finset (Fin n)) := fun Z ↦
      ((Finset.univ \ (Y ∪ Z)).powersetCard (k + r - 2 * t)).image (fun W ↦ (Y ∪ Z) ∪ W)
    have hcover : BY.image Subtype.val ⊆
        ((A₂ \ Y).powersetCard (t - r)).biUnion extFam := by
      intro F hF
      rcases Finset.mem_image.mp hF with ⟨b, hbBY, rfl⟩
      obtain ⟨Z, hZmem, hZb⟩ := hexistsZ b hbBY
      have hYb : Y ⊆ b.1 := (Finset.mem_filter.mp hbBY).2
      rcases Finset.mem_powersetCard.mp hZmem with ⟨hZsdiff, hZcard⟩
      have hdisjYZ : Disjoint Y Z := disjoint_sdiff_self_right.mono_right hZsdiff
      have hYZcard : (Y ∪ Z).card = 2 * t - r := by
        rw [Finset.card_union_of_disjoint hdisjYZ, hY, hZcard]
        omega
      have hYZsub : Y ∪ Z ⊆ b.1 := Finset.union_subset hYb hZb
      refine Finset.mem_biUnion.mpr ⟨Z, hZmem, Finset.mem_image.mpr ⟨b.1 \ (Y ∪ Z), ?_, ?_⟩⟩
      · refine Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hYZsub, b.2, hYZcard]
        omega
      · exact Finset.union_sdiff_of_subset hYZsub
    have hcard_BY : BY.card = (BY.image Subtype.val).card :=
      (Finset.card_image_of_injective BY Subtype.val_injective).symm
    have hA₂sdiff : (A₂ \ Y).card = k - r := by
      have hsd := Finset.card_sdiff_add_card_inter A₂ Y
      rw [Finset.inter_comm, hA₂] at hsd
      dsimp only [r]
      omega
    calc BY.card
        = (BY.image Subtype.val).card := hcard_BY
      _ ≤ (((A₂ \ Y).powersetCard (t - r)).biUnion extFam).card := Finset.card_le_card hcover
      _ ≤ ∑ Z ∈ (A₂ \ Y).powersetCard (t - r), (extFam Z).card := Finset.card_biUnion_le
      _ ≤ ∑ _Z ∈ (A₂ \ Y).powersetCard (t - r), (n + r - 2 * t).choose (k + r - 2 * t) := by
          refine Finset.sum_le_sum fun Z hZ ↦ ?_
          rcases Finset.mem_powersetCard.mp hZ with ⟨hZsdiff, hZcard⟩
          have hdisjYZ : Disjoint Y Z := disjoint_sdiff_self_right.mono_right hZsdiff
          have hYZcard : (Y ∪ Z).card = 2 * t - r := by
            rw [Finset.card_union_of_disjoint hdisjYZ, hY, hZcard]
            omega
          have hle_im : (extFam Z).card ≤
              ((Finset.univ \ (Y ∪ Z)).powersetCard (k + r - 2 * t)).card :=
            Finset.card_image_le
          rw [Finset.card_powersetCard,
            Finset.card_sdiff_of_subset (Finset.subset_univ (Y ∪ Z)),
            Finset.card_univ, Fintype.card_fin, hYZcard] at hle_im
          have hn_eq : n - (2 * t - r) = n + r - 2 * t := by omega
          rwa [hn_eq] at hle_im
      _ = (k - r).choose (t - r) * (n + r - 2 * t).choose (k + r - 2 * t) := by
          rw [Finset.sum_const, Finset.card_powersetCard, hA₂sdiff, smul_eq_mul]

/-- Number of $t$-subsets of a $k$-subset $A_1$ intersecting a $(t - 1)$-subset $T \subseteq A_1$
in at most $\binom{t - 1}{r}\binom{k + 1 - t}{t - r}$ elements of size $r$. -/
private lemma card_powersetCard_inter_subset_le {n k t : ℕ} (r : ℕ) {A₁ T : Finset (Fin n)}
    (ht : 0 < t) (hTA₁ : T ⊆ A₁) (hA₁ : A₁.card = k) (hT : T.card = t - 1) :
    ((A₁.powersetCard t).filter (fun Y ↦ (Y ∩ T).card = r)).card ≤
      (t - 1).choose r * (k + 1 - t).choose (t - r) := by
  let P := T.powersetCard r ×ˢ (A₁ \ T).powersetCard (t - r)
  have hsub : (A₁.powersetCard t).filter (fun Y ↦ (Y ∩ T).card = r) ⊆
      P.image (fun p ↦ p.1 ∪ p.2) := by
    intro Y hY
    rcases Finset.mem_filter.mp hY with ⟨hYpow, hYinter⟩
    rcases Finset.mem_powersetCard.mp hYpow with ⟨hYA₁, hYcard⟩
    refine Finset.mem_image.mpr ⟨(Y ∩ T, Y \ T), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hYinter⟩
    · refine Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff hYA₁ Finset.Subset.rfl, ?_⟩
      dsimp only
      have hsd := Finset.card_sdiff_add_card_inter Y T
      rw [hYinter, hYcard] at hsd
      omega
    · ext x
      by_cases hx : x ∈ T <;> simp
  have hT_le_A₁ : t - 1 ≤ k := by
    have hle := Finset.card_le_card hTA₁
    rwa [hT, hA₁] at hle
  have hA₁T : (A₁ \ T).card = k + 1 - t := by
    rw [Finset.card_sdiff_of_subset hTA₁, hA₁, hT]
    omega
  calc ((A₁.powersetCard t).filter (fun Y ↦ (Y ∩ T).card = r)).card
      ≤ (P.image (fun p ↦ p.1 ∪ p.2)).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = (t - 1).choose r * (k + 1 - t).choose (t - r) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hT, hA₁T]

/-- Reindexing $r = t - s$ transforms the `Finset.range t` sum of `metschF` into the `Icc 1 t`
`intChoose` sum (and hence into the `Icc 1 (min t (k - t))` `Nat.choose` sum when $k \le n$). -/
private lemma sum_range_metschF_eq_sum_Icc_min {n k t : ℕ} (hkn : k ≤ n) :
    (∑ r ∈ Finset.range t,
        ((t - 1).choose r * (k + 1 - t).choose (t - r) : ℝ) * metschF n k t r) =
      ∑ s ∈ Finset.Icc 1 (min t (k - t)),
        ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
          (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ) := by
  rw [sum_Icc_min_eq_sum_Icc_intChoose_real hkn]
  refine Finset.sum_bij (fun r _ ↦ t - r) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_range] at hr
    rw [Finset.mem_Icc]
    omega
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.mem_range] at hr₁ hr₂
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    exact ⟨t - s, Finset.mem_range.mpr (by omega), by omega⟩
  · intro r hr
    rw [Finset.mem_range] at hr
    set s := t - r
    have hs1 : 1 ≤ s := by omega
    have hst : s ≤ t := by omega
    have hrs : r = t - s := by omega
    have hsymm : (t - 1).choose r = (t - 1).choose (s - 1) := by
      have hle : s - 1 ≤ t - 1 := by omega
      have hsub : (t - 1) - (s - 1) = r := by omega
      rw [← hsub, Nat.choose_symm hle]
    have hk1 : (k : ℤ) - r = (k : ℤ) - t + s := by omega
    have ht1 : (t : ℤ) - r = (s : ℤ) := by omega
    have hn2 : (n : ℤ) - 2 * t + r = (n : ℤ) - t - s := by omega
    have hk2 : (k : ℤ) - 2 * t + r = (k : ℤ) - t - s := by omega
    rw [hsymm, metschF_def, hk1, ht1, hn2, hk2]
    ring

/-- Symmetric core bound of the separator proof: if no edge of $K(n, k, t)$ crosses between vertex
sets $A$ and $B$, and $A$ contains two adjacent vertices $A_1, A_2$, then $|B|$ is bounded above by
the range-$t$ weighted sum of `metschF`. -/
private lemma card_le_sum_range_of_adj_mem {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn₂ : (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ))
    {A B : Finset {s : Finset (Fin n) // s.card = k}}
    (hnadj : ∀ ⦃a b : {s : Finset (Fin n) // s.card = k}⦄,
      a ∈ A → b ∈ B → ¬ (generalizedKneserGraph n k t).Adj a b)
    {A₁ A₂ : {s : Finset (Fin n) // s.card = k}} (hA₁ : A₁ ∈ A) (hA₂ : A₂ ∈ A)
    (hadj : (generalizedKneserGraph n k t).Adj A₁ A₂) :
    (B.card : ℝ) ≤
      ∑ r ∈ Finset.range t,
        ((t - 1).choose r * (k + 1 - t).choose (t - r) : ℝ) * metschF n k t r := by
  have hinterAB : ∀ ⦃a b : {s : Finset (Fin n) // s.card = k}⦄,
      a ∈ A → b ∈ B → t ≤ (a.1 ∩ b.1).card := fun a b ha hb ↦
    not_lt.mp fun hlt ↦ hnadj ha hb ((generalizedKneserGraph_adj_iff htk.le a b).mpr hlt)
  have hS_lt : (A₁.1 ∩ A₂.1).card < t :=
    (generalizedKneserGraph_adj_iff htk.le A₁ A₂).mp hadj
  let S := A₁.1 ∩ A₂.1
  have hSA₁ : S ⊆ A₁.1 := Finset.inter_subset_left
  have hA₁S_card : (A₁.1 \ S).card = k - S.card := by
    rw [Finset.card_sdiff_of_subset hSA₁, A₁.2]
  have hD_le : (t - 1) - S.card ≤ (A₁.1 \ S).card := by
    rw [hA₁S_card]
    have : S.card < t := hS_lt
    omega
  obtain ⟨D, hDsdiff, hDcard⟩ := Finset.exists_subset_card_eq hD_le
  let T := S ∪ D
  have hST : S ⊆ T := Finset.subset_union_left
  have hTA₁ : T ⊆ A₁.1 := Finset.union_subset hSA₁ (hDsdiff.trans Finset.sdiff_subset)
  have hdisjSD : Disjoint S D := disjoint_sdiff_self_right.mono_right hDsdiff
  have hTcard : T.card = t - 1 := by
    rw [Finset.card_union_of_disjoint hdisjSD, hDcard]
    have : S.card < t := hS_lt
    omega
  have hB_cover : B ⊆ (A₁.1.powersetCard t).biUnion
      (fun Y ↦ B.filter (fun b ↦ Y ⊆ b.1)) := by
    intro b hb
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq (hinterAB hA₁ hb)
    exact Finset.mem_biUnion.mpr
      ⟨Y, Finset.mem_powersetCard.mpr ⟨hYsub.trans Finset.inter_subset_left, hYcard⟩,
        Finset.mem_filter.mpr ⟨hb, hYsub.trans Finset.inter_subset_right⟩⟩
  have hB_nat : B.card ≤ ∑ Y ∈ A₁.1.powersetCard t, (B.filter (fun b ↦ Y ⊆ b.1)).card :=
    (Finset.card_le_card hB_cover).trans Finset.card_biUnion_le
  have hB_real : (B.card : ℝ) ≤
      ∑ Y ∈ A₁.1.powersetCard t, ((B.filter (fun b ↦ Y ⊆ b.1)).card : ℝ) := by
    exact_mod_cast hB_nat
  have hmono := monotone_metschF hn₂
  have hstep_T :
      (∑ Y ∈ A₁.1.powersetCard t, ((B.filter (fun b ↦ Y ⊆ b.1)).card : ℝ)) ≤
        ∑ Y ∈ A₁.1.powersetCard t, metschF n k t ((Y ∩ T).card : ℤ) := by
    refine Finset.sum_le_sum fun Y hY ↦ ?_
    rcases Finset.mem_powersetCard.mp hY with ⟨hYA₁, hYcard⟩
    have hclaim : ((B.filter (fun b ↦ Y ⊆ b.1)).card : ℝ) ≤
        metschF n k t ((Y ∩ A₂.1).card : ℤ) := by
      rw [← cast_metschFNat]
      exact_mod_cast card_filter_subset_le_metschFNat A₂.2 hYcard (fun b hb ↦ hinterAB hA₂ hb)
    have hYS_eq : Y ∩ A₂.1 = Y ∩ S := by
      change Y ∩ A₂.1 = Y ∩ (A₁.1 ∩ A₂.1)
      rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hYA₁]
    have hYS_le_YT : (Y ∩ A₂.1).card ≤ (Y ∩ T).card := by
      rw [hYS_eq]
      exact Finset.card_le_card (Finset.inter_subset_inter_left hST)
    have hYT_le : (Y ∩ T).card ≤ t - 1 :=
      hTcard ▸ Finset.card_le_card Finset.inter_subset_right
    have ha_dom : 0 ≤ ((Y ∩ A₂.1).card : ℤ) ∧ ((Y ∩ A₂.1).card : ℤ) ≤ (t : ℤ) - 1 :=
      ⟨Int.natCast_nonneg _, by have := hYS_le_YT.trans hYT_le; omega⟩
    have hb_dom : 0 ≤ ((Y ∩ T).card : ℤ) ∧ ((Y ∩ T).card : ℤ) ≤ (t : ℤ) - 1 :=
      ⟨Int.natCast_nonneg _, by omega⟩
    exact hclaim.trans (hmono (a := ⟨_, ha_dom⟩) (b := ⟨_, hb_dom⟩)
      (Subtype.mk_le_mk.mpr (Int.ofNat_le.mpr hYS_le_YT)))
  have hmaps : ∀ Y ∈ A₁.1.powersetCard t, (Y ∩ T).card ∈ Finset.range t := fun Y _ ↦ by
    have hle : (Y ∩ T).card ≤ t - 1 := hTcard ▸ Finset.card_le_card Finset.inter_subset_right
    exact Finset.mem_range.mpr (by omega)
  have hfiber :
      (∑ Y ∈ A₁.1.powersetCard t, metschF n k t ((Y ∩ T).card : ℤ)) =
        ∑ r ∈ Finset.range t,
          (((A₁.1.powersetCard t).filter (fun Y ↦ (Y ∩ T).card = r)).card : ℝ) *
            metschF n k t r := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_congr rfl (fun Y hY ↦ by rw [(Finset.mem_filter.mp hY).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hcount_le :
      (∑ r ∈ Finset.range t,
          (((A₁.1.powersetCard t).filter (fun Y ↦ (Y ∩ T).card = r)).card : ℝ) *
            metschF n k t r) ≤
        ∑ r ∈ Finset.range t,
          ((t - 1).choose r * (k + 1 - t).choose (t - r) : ℝ) * metschF n k t r := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hle_nat := card_powersetCard_inter_subset_le r ht hTA₁ A₁.2 hTcard
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle_nat) (metschF_nonneg n k t r)
  exact hB_real.trans (hstep_T.trans (hfiber.trans_le hcount_le))

/-- **Lower bound on $p$-separators of generalized Kneser graphs** (`Set` / $\min(t, k - t)$ form):
for $0 < t < k$, $\frac{2}{3} \le p < 1$, $(t + 1)(k + 1 - t) \le n$,
$t + \frac{1}{2}(k + 1 - t)(k - t) \le n$, and separator binomial sum at most
$(1 - p)\binom{n - t}{k - t}$, every vertex $p$-separator $X$ of $K(n, k, t)$ has cardinality at
least $\binom{n}{k} - \binom{n - t}{k - t}$. -/
theorem ncard_ge_of_isPSeparator_generalizedKneserGraph {n k t : ℕ} {p : ℝ} (ht : 0 < t)
    (htk : t < k) (hp₁ : (2 : ℝ) / 3 ≤ p) (hp₂ : p < 1) (hn₁ : (t + 1) * (k + 1 - t) ≤ n)
    (hn₂ : (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ))
    (hsum :
      (∑ s ∈ Finset.Icc 1 (min t (k - t)),
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ)) ≤
        (1 - p) * ((n - t).choose (k - t) : ℝ))
    {X : Set {s : Finset (Fin n) // s.card = k}}
    (hX : IsPSeparator (generalizedKneserGraph n k t) p X) :
    n.choose k - (n - t).choose (k - t) ≤ X.ncard := by
  classical
  by_contra! hlt
  let U : Finset {s : Finset (Fin n) // s.card = k} := Finset.univ.filter (· ∉ X)
  have hU_coe : (U : Set {s : Finset (Fin n) // s.card = k}) = Xᶜ := by
    ext v
    simp [U]
  have hU_card_compl : U.card = (Xᶜ : Set {s : Finset (Fin n) // s.card = k}).ncard := by
    rw [← Set.ncard_coe_finset, hU_coe]
  have htot : X.ncard + U.card = n.choose k := by
    rw [hU_card_compl, Set.ncard_add_ncard_compl, natCard_vertex_generalizedKneserGraph]
  have hU_gt : (n - t).choose (k - t) < U.card := by omega
  obtain ⟨A, B, -, hunion, hAlo, -, hBlo, -, hnadj⟩ :=
    exists_biPartition_of_isPSeparator (generalizedKneserGraph n k t) hp₁ hX
  change A ∪ B = U at hunion
  change (1 - p) * (U.card : ℝ) ≤ (A.card : ℝ) at hAlo
  change (1 - p) * (U.card : ℝ) ≤ (B.card : ℝ) at hBlo
  have hind_eq := indepNum_generalizedKneserGraph ht htk hn₁
  have hnot_indep : ¬ (generalizedKneserGraph n k t).IsIndepSet
      (U : Set {s : Finset (Fin n) // s.card = k}) := by
    intro hind
    have hle := hind.card_le_indepNum
    rw [hind_eq] at hle
    exact not_lt_of_ge hle hU_gt
  have hexists_adj : ∃ u₁ ∈ U, ∃ u₂ ∈ U, (generalizedKneserGraph n k t).Adj u₁ u₂ := by
    by_contra! hno
    exact hnot_indep fun u₁ hu₁ u₂ hu₂ _ ↦ hno u₁ hu₁ u₂ hu₂
  obtain ⟨u₁, hu₁, u₂, hu₂, hadj⟩ := hexists_adj
  rw [← hunion, Finset.mem_union] at hu₁ hu₂
  have hkn : k ≤ n :=
    (Nat.le_mul_of_pos_left k zero_lt_two).trans (two_mul_le_of_threshold ht htk hn₁)
  have hrange_le : (1 - p) * (U.card : ℝ) ≤
      ∑ r ∈ Finset.range t,
        ((t - 1).choose r * (k + 1 - t).choose (t - r) : ℝ) * metschF n k t r := by
    rcases hu₁ with hu₁A | hu₁B <;> rcases hu₂ with hu₂A | hu₂B
    · exact hBlo.trans (card_le_sum_range_of_adj_mem ht htk hn₂ hnadj hu₁A hu₂A hadj)
    · exact (hnadj hu₁A hu₂B hadj).elim
    · exact (hnadj hu₂A hu₁B hadj.symm).elim
    · exact hAlo.trans (card_le_sum_range_of_adj_mem ht htk hn₂
        (fun b a hb ha hba ↦ hnadj ha hb hba.symm) hu₁B hu₂B hadj)
  rw [sum_range_metschF_eq_sum_Icc_min hkn] at hrange_le
  have hstrict : (1 - p) * ((n - t).choose (k - t) : ℝ) < (1 - p) * (U.card : ℝ) :=
    mul_lt_mul_of_pos_left (by exact_mod_cast hU_gt) (sub_pos.mpr hp₂)
  linarith

/-- **Lower bound on $p$-separators of generalized Kneser graphs** (`Icc 1 t` / `intChoose` form):
equivalent formulation with the sum running from $s = 1$ to $t$ using `intChoose`. -/
theorem ncard_ge_of_isPSeparator_generalizedKneserGraph_of_sum_intChoose_le {n k t : ℕ} {p : ℝ}
    (ht : 0 < t) (htk : t < k) (hp₁ : (2 : ℝ) / 3 ≤ p) (hp₂ : p < 1)
    (hn₁ : (t + 1) * (k + 1 - t) ≤ n)
    (hn₂ : (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ))
    (hsum :
      (∑ s ∈ Finset.Icc 1 t,
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            intChoose ((k : ℤ) - t + s) s *
            intChoose ((n : ℤ) - t - s) ((k : ℤ) - t - s) : ℝ)) ≤
        (1 - p) * ((n - t).choose (k - t) : ℝ))
    {X : Set {s : Finset (Fin n) // s.card = k}}
    (hX : IsPSeparator (generalizedKneserGraph n k t) p X) :
    n.choose k - (n - t).choose (k - t) ≤ X.ncard := by
  have hkn : k ≤ n :=
    (Nat.le_mul_of_pos_left k zero_lt_two).trans (two_mul_le_of_threshold ht htk hn₁)
  exact ncard_ge_of_isPSeparator_generalizedKneserGraph ht htk hp₁ hp₂ hn₁ hn₂
    ((sum_Icc_min_eq_sum_Icc_intChoose_real hkn).trans_le hsum) hX

/-- `Finset` version of the $p$-separator cardinality lower bound for $K(n, k, t)$. -/
theorem card_ge_of_isPSeparator_generalizedKneserGraph {n k t : ℕ} {p : ℝ} (ht : 0 < t)
    (htk : t < k) (hp₁ : (2 : ℝ) / 3 ≤ p) (hp₂ : p < 1) (hn₁ : (t + 1) * (k + 1 - t) ≤ n)
    (hn₂ : (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ))
    (hsum :
      (∑ s ∈ Finset.Icc 1 (min t (k - t)),
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ)) ≤
        (1 - p) * ((n - t).choose (k - t) : ℝ))
    {X : Finset {s : Finset (Fin n) // s.card = k}}
    (hX : IsPSeparator (generalizedKneserGraph n k t) p (X : Set _)) :
    n.choose k - (n - t).choose (k - t) ≤ X.card := by
  rw [← Set.ncard_coe_finset]
  exact ncard_ge_of_isPSeparator_generalizedKneserGraph ht htk hp₁ hp₂ hn₁ hn₂ hsum hX

/-! ### 4. Exact treewidth criterion for generalized Kneser graphs -/

/-- **Exact treewidth criterion for generalized Kneser graphs**: for $0 < t < k$ satisfying
$(t + 1)(k + 1 - t) \le n$, $t + \frac{1}{2}(k + 1 - t)(k - t) \le n$, and
$\sum_{s = 1}^{\min(t, k - t)} \binom{t - 1}{s - 1}\binom{k + 1 - t}{s}\binom{k - t + s}{s}
\binom{n - t - s}{k - t - s} \le \frac{1}{3}\binom{n - t}{k - t}$, we have
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_sum_le {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn₁ : (t + 1) * (k + 1 - t) ≤ n)
    (hn₂ : (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ))
    (hsum :
      (∑ s ∈ Finset.Icc 1 (min t (k - t)),
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ)) ≤
        ((n - t).choose (k - t) : ℝ) / 3) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have hn_gt : 2 * k - t < n := by
    have h2k := two_mul_le_of_threshold ht htk hn₁
    omega
  have hupper := treewidth_generalizedKneserGraph_le ht htk hn_gt
  have hsum' :
      (∑ s ∈ Finset.Icc 1 (min t (k - t)),
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ)) ≤
        (1 - (2 : ℝ) / 3) * ((n - t).choose (k - t) : ℝ) := by
    linarith
  have hlower_add :
      n.choose k - (n - t).choose (k - t) ≤ (generalizedKneserGraph n k t).treewidth + 1 :=
    le_treewidth_add_one_of_forall_isPSeparator (generalizedKneserGraph n k t)
      (le_refl ((2 : ℝ) / 3)) fun X hX ↦
        ncard_ge_of_isPSeparator_generalizedKneserGraph ht htk (le_refl _) (by norm_num) hn₁ hn₂
          hsum' hX
  omega

/-- Equivalent exact treewidth criterion with the separator sum running from $s = 1$ to $t$ using
`intChoose`. -/
theorem treewidth_generalizedKneserGraph_eq_of_sum_intChoose_le {n k t : ℕ} (ht : 0 < t)
    (htk : t < k) (hn₁ : (t + 1) * (k + 1 - t) ≤ n)
    (hn₂ : (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ))
    (hsum :
      (∑ s ∈ Finset.Icc 1 t,
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            intChoose ((k : ℤ) - t + s) s *
            intChoose ((n : ℤ) - t - s) ((k : ℤ) - t - s) : ℝ)) ≤
        ((n - t).choose (k - t) : ℝ) / 3) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have hkn : k ≤ n :=
    (Nat.le_mul_of_pos_left k zero_lt_two).trans (two_mul_le_of_threshold ht htk hn₁)
  exact treewidth_generalizedKneserGraph_eq_of_sum_le ht htk hn₁ hn₂
    ((sum_Icc_min_eq_sum_Icc_intChoose_real hkn).trans_le hsum)

/-- Purely $\mathbb{N}$-valued convenience wrapper for the exact treewidth criterion: when
$0 < t < k$, $(t + 1)(k + 1 - t) \le n$, $2t + (k + 1 - t)(k - t) \le 2n$, and three times the
separator binomial sum is at most $\binom{n - t}{k - t}$, we have
$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$. -/
theorem treewidth_generalizedKneserGraph_eq_of_nat_sum_le {n k t : ℕ} (ht : 0 < t) (htk : t < k)
    (hn₁ : (t + 1) * (k + 1 - t) ≤ n) (hn₂ : 2 * t + (k + 1 - t) * (k - t) ≤ 2 * n)
    (hsum :
      3 * ∑ s ∈ Finset.Icc 1 (min t (k - t)),
          (t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (k - t + s).choose s * (n - t - s).choose (k - t - s) ≤
        (n - t).choose (k - t)) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have hn₂_real : (t : ℝ) + ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) / 2 ≤ (n : ℝ) := by
    have hcast : ((2 * t + (k + 1 - t) * (k - t) : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hn₂
    push_cast at hcast
    linarith
  have hsum_real :
      (∑ s ∈ Finset.Icc 1 (min t (k - t)),
          ((t - 1).choose (s - 1) * (k + 1 - t).choose s *
            (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℝ)) ≤
        ((n - t).choose (k - t) : ℝ) / 3 := by
    have hcast :
        ((3 * ∑ s ∈ Finset.Icc 1 (min t (k - t)),
            (t - 1).choose (s - 1) * (k + 1 - t).choose s *
              (k - t + s).choose s * (n - t - s).choose (k - t - s) : ℕ) : ℝ) ≤
          ((n - t).choose (k - t) : ℝ) :=
      Nat.cast_le.mpr hsum
    push_cast at hcast
    linarith
  exact treewidth_generalizedKneserGraph_eq_of_sum_le ht htk hn₁ hn₂_real hsum_real

/-- Concrete non-vacuity evaluation on $K(14, 3, 2)$ ($n = 14$, $k = 3$, $t = 2$, where
$(2 + 1)(3 + 1 - 2) = 6 \le 14$, $2 + \frac{1}{2}(2)(1) = 3 \le 14$, and the separator sum equals
$4 \le \frac{1}{3}\binom{12}{1} = 4$): the treewidth of $K(14, 3, 2)$ is exactly
$\binom{14}{3} - \binom{12}{1} - 1 = 351$. -/
theorem treewidth_generalizedKneserGraph_fourteen_three_two :
    (generalizedKneserGraph 14 3 2).treewidth = 351 := by
  have h := treewidth_generalizedKneserGraph_eq_of_nat_sum_le
    (n := 14) (k := 3) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hval : (14 : ℕ).choose 3 - (14 - 2).choose (3 - 2) - 1 = 351 := by decide
  exact h.trans hval

end Papers.arxiv_2203_14036
end
