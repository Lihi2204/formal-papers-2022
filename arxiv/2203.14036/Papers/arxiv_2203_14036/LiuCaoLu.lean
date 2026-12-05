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

public import Papers.arxiv_2203_14036.Separator
public import Papers.arxiv_2203_14036.UpperBound

import PaperLib.Combinatorics.SetFamily.Wilson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_14036.GeneralBound
import Papers.arxiv_2203_14036.SeparatorLowerBound

/-!
# Exact Treewidth of Generalized Kneser Graphs under the Liu–Cao–Lu Threshold

This module formalizes under standard Lean axioms the Liu–Cao–Lu treewidth formula for
generalized Kneser graphs: for all integers $2 \le t < k$ and
$n \ge 2(k - t)(t + 1)\binom{k}{t} + k + t + 1$, the generalized Kneser graph $K(n, k, t)$ has
exact treewidth
$$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1.$$

The proof partitions the parameter range $2 \le t < k$ into four regimes:

1. **Gap one ($k = t + 1$)**: the Liu–Cao–Lu lower bound satisfies
   $n \ge 2(t + 1)^2 + 2t + 2 \ge \max(2(t + 1), t + 12)$ for $t \ge 2$, reducing directly to
   `treewidth_generalizedKneserGraph_succ_eq`.
2. **Exceptional triple $(t, k) = (3, 5)$ ($n \ge 169$)**: verified directly via the natural-number
   separator binomial sum criterion `treewidth_generalizedKneserGraph_eq_of_nat_sum_le`.
3. **Higher intersection threshold ($t = 3, k \ge 6$ or $t \ge 4, k \ge t + 2$)**: elementary
   binomial identities and the monotonicity bound $\binom{k}{2} \le \binom{k}{t}$ show that the
   Liu–Cao–Lu bound dominates the cubic bound of `treewidth_generalizedKneserGraph_eq_of_bound`
   in both the $t \le 16$ and $t \ge 17$ regimes.
4. **Two-intersection regime ($t = 2, k \ge 4$, $n \ge 3k(k - 1)(k - 2) + k + 3$)**: proved
   directly from the Robertson–Seymour $(2 / 3)$-separator lower-bound principle and balanced
   bipartition theorem by bounding $3$-star and $4$-star covers of non-crossing $k$-subset pairs.

## Main declarations

* `Papers.arxiv_2203_14036.ncard_ge_of_isPSeparator_generalizedKneserGraph_two`: lower bound
  $\binom{n}{k} - \binom{n - 2}{k - 2} \le |X|$ for every $(2 / 3)$-separator $X$ of $K(n, k, 2)$
  when $4 \le k$ and $3k(k - 1)(k - 2) + k + 3 \le n$.
* `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_two_eq_of_cubic_bound`: exact
  treewidth $\mathrm{tw}(K(n, k, 2)) = \binom{n}{k} - \binom{n - 2}{k - 2} - 1$ for $4 \le k$ and
  $3k(k - 1)(k - 2) + k + 3 \le n$.
* `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_eq_of_liuCaoLu_bound`: exact
  treewidth $\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1$ under the
  Liu–Cao–Lu bound $n \ge 2(k - t)(t + 1)\binom{k}{t} + k + t + 1$ for $2 \le t < k$.
* `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_twentyFour_three_two`,
  `Papers.arxiv_2203_14036.treewidth_generalizedKneserGraph_seventyNine_four_two`: concrete
  non-vacuity witnesses at $(n, k, t) = (24, 3, 2)$ and $(n, k, t) = (79, 4, 2)$.

## Source correspondence

Corresponds to Klaus Metsch, *On the treewidth of generalized Kneser graphs*, arXiv:2203.14036v1
(`main.tex`):

* Section 1, lines 70–76, equation : the Liu–Cao–Lu treewidth theorem for
  $K(n, k, t)$ when $k > t \ge 2$ and $n \ge 2(k - t)(t + 1)\binom{k}{t} + k + t + 1$
  (`treewidth_generalizedKneserGraph_eq_of_liuCaoLu_bound`,
  `treewidth_generalizedKneserGraph_twentyFour_three_two`,
  `treewidth_generalizedKneserGraph_seventyNine_four_two`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_14036

/-! ### 1. Elementary binomial identities and monotonicity bounds -/

/-- Division-free form of $\binom{m}{2}$: $2\binom{m}{2} = m(m - 1)$ for every $m \in \mathbb{N}$.
-/
private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  cases m with
  | zero => rfl
  | succ d =>
    have h := Nat.add_one_mul_choose_eq d 1
    rw [Nat.choose_one_right] at h
    rw [Nat.add_sub_cancel]
    linarith

/-- Division-free form of $\binom{m}{3}$: $6\binom{m}{3} = m(m - 1)(m - 2)$ for every
$m \in \mathbb{N}$. -/
private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  rcases m with _ | _ | d
  · rfl
  · rfl
  · have h1 := Nat.add_one_mul_choose_eq (d + 1) 2
    have h2 := two_mul_choose_two (d + 1)
    change (2 * (d + 1).choose 2 = (d + 1) * d) at h2
    change 6 * (d + 2).choose 3 = (d + 2) * (d + 1) * d
    calc 6 * (d + 2).choose 3
        = 2 * ((d + 2).choose 3 * 3) := by ring
      _ = 2 * ((d + 2) * (d + 1).choose 2) := by rw [← h1]
      _ = (d + 2) * (2 * (d + 1).choose 2) := by ring
      _ = (d + 2) * ((d + 1) * d) := by rw [h2]
      _ = (d + 2) * (d + 1) * d := by ring

/-- Division-free form of $\binom{m}{4}$: $24\binom{m}{4} = m(m - 1)(m - 2)(m - 3)$ for every
$m \in \mathbb{N}$. -/
private lemma twentyFour_mul_choose_four (m : ℕ) :
    24 * m.choose 4 = m * (m - 1) * (m - 2) * (m - 3) := by
  rcases m with _ | _ | _ | d
  · rfl
  · rfl
  · rfl
  · have h1 := Nat.add_one_mul_choose_eq (d + 2) 3
    have h2 := six_mul_choose_three (d + 2)
    change 6 * (d + 2).choose 3 = (d + 2) * (d + 1) * d at h2
    change 24 * (d + 3).choose 4 = (d + 3) * (d + 2) * (d + 1) * d
    calc 24 * (d + 3).choose 4
        = 6 * ((d + 3).choose 4 * 4) := by ring
      _ = 6 * ((d + 3) * (d + 2).choose 3) := by rw [← h1]
      _ = (d + 3) * (6 * (d + 2).choose 3) := by ring
      _ = (d + 3) * ((d + 2) * (d + 1) * d) := by rw [h2]
      _ = (d + 3) * (d + 2) * (d + 1) * d := by ring

/-- For all $x, y \in \mathbb{N}$, $x + y + 2 \le \binom{x + y + 2}{x + 1}$. -/
private lemma add_le_choose_succ : ∀ x y : ℕ, x + y + 2 ≤ (x + y + 2).choose (x + 1)
  | 0, y => by simp
  | x + 1, y => by
    have heq : x + 1 + y + 2 = (x + y + 2) + 1 := by omega
    rw [heq, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have h1 := add_le_choose_succ x y
    have h2 : 1 ≤ (x + y + 2).choose (x + 1 + 1) := Nat.choose_pos (by omega)
    omega

/-- For all $m, r \in \mathbb{N}$, $\binom{m + r + 4}{2} \le \binom{m + r + 4}{m + 2}$. -/
private lemma choose_two_le_choose_add :
    ∀ m r : ℕ, (m + r + 4).choose 2 ≤ (m + r + 4).choose (m + 2)
  | 0, _ => le_rfl
  | m + 1, r => by
    have heq1 : m + 1 + r + 4 = (m + r + 4) + 1 := by omega
    have heq2 : m + 1 + 2 = (m + 2) + 1 := by omega
    rw [heq1, heq2, Nat.choose_succ_succ (m + r + 4) 1,
      Nat.choose_succ_succ (m + r + 4) (m + 2), Nat.choose_one_right]
    simp only [Nat.succ_eq_add_one]
    have h1 := choose_two_le_choose_add m r
    have h2 : m + r + 4 ≤ (m + r + 4).choose (m + 2 + 1) := by
      have hN : m + r + 4 = (m + 2) + r + 2 := by omega
      rw [hN]
      exact add_le_choose_succ (m + 2) r
    change m + r + 4 + (m + r + 4).choose 2 ≤
      (m + r + 4).choose (m + 2) + (m + r + 4).choose (m + 2 + 1)
    omega

/-- Whenever $2 \le t$ and $t + 2 \le k$, $\binom{k}{2} \le \binom{k}{t}$. -/
private lemma choose_two_le_choose_of_two_le {k t : ℕ} (ht : 2 ≤ t) (htk : t + 2 ≤ k) :
    k.choose 2 ≤ k.choose t := by
  set m := t - 2
  set r := k - t - 2
  have hk : k = m + r + 4 := by omega
  have ht' : t = m + 2 := by omega
  rw [hk, ht']
  exact choose_two_le_choose_add m r

/-! ### 2. Regimes 1, 2, and 3: $k = t + 1$, $(t, k) = (3, 5)$, and $t \ge 3$ with $t + 2 \le k$ -/

/-- Regime 1 ($k = t + 1$, $t \ge 2$): the Liu–Cao–Lu lower bound implies both $2(t + 1) \le n$
and $t + 12 \le n$, yielding the exact treewidth via `treewidth_generalizedKneserGraph_succ_eq`. -/
private lemma treewidth_eq_of_liuCaoLu_succ {n t : ℕ} (ht : 2 ≤ t)
    (hn : 2 * (t + 1 - t) * (t + 1) * (t + 1).choose t + (t + 1) + t + 1 ≤ n) :
    (generalizedKneserGraph n (t + 1) t).treewidth =
      n.choose (t + 1) - (n - t).choose (t + 1 - t) - 1 := by
  have hsub : t + 1 - t = 1 := by omega
  have hch : (t + 1).choose t = t + 1 := by
    rw [← Nat.choose_symm (Nat.le_succ t), hsub, Nat.choose_one_right]
  rw [hsub, hch] at hn
  have hn₁ : 2 * (t + 1) ≤ n := by nlinarith
  have hn₂ : t + 12 ≤ n := by nlinarith
  have htw := treewidth_generalizedKneserGraph_succ_eq (by omega : 1 < t) hn₁ hn₂
  rwa [hsub, Nat.choose_one_right]

/-- Regime 2 ($t = 3, k = 5$, so $n \ge 169$): direct verification of the separator binomial sum
inequality $3(9(n - 4) + 36) \le \binom{n - 3}{2}$. -/
private lemma treewidth_eq_of_liuCaoLu_five_three {n : ℕ}
    (hn : 2 * (5 - 3) * (3 + 1) * (5 : ℕ).choose 3 + 5 + 3 + 1 ≤ n) :
    (generalizedKneserGraph n 5 3).treewidth = n.choose 5 - (n - 3).choose (5 - 3) - 1 := by
  have hn169 : 169 ≤ n := by
    have hval : 2 * (5 - 3) * (3 + 1) * (5 : ℕ).choose 3 + 5 + 3 + 1 = 169 := by decide
    omega
  refine treewidth_generalizedKneserGraph_eq_of_nat_sum_le
    (by decide) (by decide) (by omega) (by omega) ?_
  have hIcc : Finset.Icc 1 (min 3 (5 - 3)) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hc1 : (3 - 1).choose (1 - 1) * (5 + 1 - 3).choose 1 * (5 - 3 + 1).choose 1 = 9 := by
    decide
  have hc2 : (3 - 1).choose (2 - 1) * (5 + 1 - 3).choose 2 * (5 - 3 + 2).choose 2 = 36 := by
    decide
  have hsub4 : n - 3 - 1 = n - 4 := by omega
  rw [hc1, hc2, show 5 - 3 - 1 = 1 from rfl, show 5 - 3 - 2 = 0 from rfl,
    Nat.choose_one_right, Nat.choose_zero_right, mul_one, show 5 - 3 = 2 from rfl, hsub4]
  refine Nat.le_of_mul_le_mul_left ?_ zero_lt_two
  rw [two_mul_choose_two (n - 3), hsub4]
  have hm : 165 ≤ n - 4 := by omega
  have hm1 : n - 3 = (n - 4) + 1 := by omega
  rw [hm1]
  nlinarith

/-- For $t = 3$ and $6 \le k$, $6k(k - 2)(k - 3) \le 8(k - 3)\binom{k}{3}$. -/
private lemma six_cubic_le_liuCaoLu_three {k : ℕ} (hk : 6 ≤ k) :
    6 * k * (k + 1 - 3) * (k - 3) ≤ 2 * (k - 3) * (3 + 1) * k.choose 3 := by
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 6)
  have h6 := six_mul_choose_three k
  have hk2 : k + 1 - 3 = k - 2 := by omega
  have hk1 : 5 ≤ k - 1 := by omega
  rw [hk2]
  calc 6 * (6 * k * (k - 2) * (k - 3))
      = 36 * (k * (k - 2) * (k - 3)) := by ring
    _ ≤ (8 * (k - 1)) * (k * (k - 2) * (k - 3)) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 8 * (k - 3) * (k * (k - 1) * (k - 2)) := by ring
    _ = 8 * (k - 3) * (6 * k.choose 3) := by rw [← h6]
    _ = 6 * (2 * (k - 3) * (3 + 1) * k.choose 3) := by ring

/-- For $t = 4$ and $6 \le k$, $6k(k - 3)(k - 4) \le 10(k - 4)\binom{k}{4}$. -/
private lemma six_cubic_le_liuCaoLu_four {k : ℕ} (hk : 6 ≤ k) :
    6 * k * (k + 1 - 4) * (k - 4) ≤ 2 * (k - 4) * (4 + 1) * k.choose 4 := by
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 24)
  have h24 := twentyFour_mul_choose_four k
  have hk3 : k + 1 - 4 = k - 3 := by omega
  have hprod : 20 ≤ (k - 1) * (k - 2) := by
    have h1 : 5 ≤ k - 1 := by omega
    have h2 : 4 ≤ k - 2 := by omega
    nlinarith
  rw [hk3]
  calc 24 * (6 * k * (k - 3) * (k - 4))
      = 144 * (k * (k - 3) * (k - 4)) := by ring
    _ ≤ (10 * ((k - 1) * (k - 2))) * (k * (k - 3) * (k - 4)) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 10 * (k - 4) * (k * (k - 1) * (k - 2) * (k - 3)) := by ring
    _ = 10 * (k - 4) * (24 * k.choose 4) := by rw [← h24]
    _ = 24 * (2 * (k - 4) * (4 + 1) * k.choose 4) := by ring

/-- For $2 \le t$ and $t + 2 \le k$,
$(t + 1)k(k + 1 - t)(k - t) \le 2(k - t)(t + 1)\binom{k}{t}$. -/
private lemma succ_mul_cubic_le_liuCaoLu {k t : ℕ} (ht : 2 ≤ t) (htk : t + 2 ≤ k) :
    (t + 1) * k * (k + 1 - t) * (k - t) ≤ 2 * (k - t) * (t + 1) * k.choose t := by
  have hch := choose_two_le_choose_of_two_le ht htk
  have h2ch := two_mul_choose_two k
  have hk1 : k + 1 - t ≤ k - 1 := by omega
  calc (t + 1) * k * (k + 1 - t) * (k - t)
      = (t + 1) * (k - t) * k * (k + 1 - t) := by ring
    _ ≤ (t + 1) * (k - t) * k * (k - 1) := Nat.mul_le_mul_left _ hk1
    _ = (t + 1) * (k - t) * (k * (k - 1)) := by ring
    _ = (t + 1) * (k - t) * (2 * k.choose 2) := by rw [← h2ch]
    _ ≤ (t + 1) * (k - t) * (2 * k.choose t) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hch)
    _ = 2 * (k - t) * (t + 1) * k.choose t := by ring

/-- For every integer $t \ge 17$, $1 < \ln t$. -/
private lemma one_lt_log_of_seventeen_le {t : ℕ} (ht : 17 ≤ t) :
    (1 : ℝ) < Real.log (t : ℝ) := by
  have hexp : Real.exp 1 < (t : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h17 : (17 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp

/-- Regime 3 ($t = 3$ with $6 \le k$, or $4 \le t$ with $t + 2 \le k$): the Liu–Cao–Lu bound
implies the general cubic bound of `treewidth_generalizedKneserGraph_eq_of_bound`. -/
private lemma treewidth_eq_of_liuCaoLu_general_regime {n k t : ℕ}
    (hreg : (t = 3 ∧ 6 ≤ k) ∨ (4 ≤ t ∧ t + 2 ≤ k))
    (hn : 2 * (k - t) * (t + 1) * k.choose t + k + t + 1 ≤ n) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  have ht1 : 1 < t := by omega
  have htk : t < k := by omega
  refine treewidth_generalizedKneserGraph_eq_of_bound ht1 htk ?_
  split_ifs with ht16
  · have hnat : 6 * k * (k + 1 - t) * (k - t) ≤ n := by
      rcases hreg with ⟨rfl, hk6⟩ | ⟨ht4, htk2⟩
      · exact (six_cubic_le_liuCaoLu_three hk6).trans (by omega)
      · rcases eq_or_lt_of_le ht4 with rfl | ht5
        · exact (six_cubic_le_liuCaoLu_four (by omega)).trans (by omega)
        · have hle6 : 6 * (k * (k + 1 - t) * (k - t)) ≤
              (t + 1) * (k * (k + 1 - t) * (k - t)) :=
            Nat.mul_le_mul_right _ (by omega)
          have hcub := succ_mul_cubic_le_liuCaoLu (by omega) htk2
          calc 6 * k * (k + 1 - t) * (k - t)
              = 6 * (k * (k + 1 - t) * (k - t)) := by ring
            _ ≤ (t + 1) * (k * (k + 1 - t) * (k - t)) := hle6
            _ = (t + 1) * k * (k + 1 - t) * (k - t) := by ring
            _ ≤ 2 * (k - t) * (t + 1) * k.choose t := hcub
            _ ≤ n := by omega
    have hreal : ((6 * k * (k + 1 - t) * (k - t) : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal
  · have ht17 : 17 ≤ t := by omega
    have htk2 : t + 2 ≤ k := by omega
    have hnat : (t + 1) * k * (k + 1 - t) * (k - t) ≤ n :=
      (succ_mul_cubic_le_liuCaoLu (by omega) htk2).trans (by omega)
    have hreal_nat : (((t + 1) * k * (k + 1 - t) * (k - t) : ℕ) : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hreal_nat
    have hlog : (1 : ℝ) < Real.log (t : ℝ) := one_lt_log_of_seventeen_le ht17
    have hdiv : ((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ) ≤ (t : ℝ) + 1 := by
      have h1 : ((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ) ≤ ((t - 1 : ℕ) : ℝ) :=
        div_le_self (Nat.cast_nonneg _) hlog.le
      have h2 : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) + 1 := by
        have hle : t - 1 ≤ t + 1 := by omega
        exact_mod_cast hle
      exact h1.trans h2
    have hprod_nonneg :
        (0 : ℝ) ≤ (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) := by positivity
    calc (((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ)) * (k : ℝ) *
            ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)
        = (((t - 1 : ℕ) : ℝ) / Real.log (t : ℝ)) *
            ((k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)) := by ring
      _ ≤ ((t : ℝ) + 1) *
            ((k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiv hprod_nonneg
      _ = ((t : ℝ) + 1) * (k : ℝ) * ((k + 1 - t : ℕ) : ℝ) * ((k - t : ℕ) : ℝ) := by ring
      _ ≤ (n : ℝ) := hreal_nat

/-! ### 3. Regime 4: direct $(2 / 3)$-separator lower bound at $t = 2$, $4 \le k$ -/

/-- General star-cover bound on $k$-subsets of $\mathrm{Fin}\, n$: if every vertex $b \in F$
contains $T(i)$ for some $i \in \mathcal{I}$, where each $T(i)$ has size $r \le k$, then
$|F| \le |\mathcal{I}| \binom{n - r}{k - r}$. -/
private lemma card_le_mul_choose_of_forall_exists_subset {ι : Type*}
    {n k r : ℕ} (hrk : r ≤ k) (F : Finset {s : Finset (Fin n) // s.card = k})
    (ℐ : Finset ι) (T : ι → Finset (Fin n)) (hcard : ∀ i ∈ ℐ, (T i).card = r)
    (hcov : ∀ b ∈ F, ∃ i ∈ ℐ, T i ⊆ b.1) :
    F.card ≤ ℐ.card * (n - r).choose (k - r) := by
  classical
  have hsub : F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      ℐ.biUnion (fun i ↦ Finset.trivialIntersectingStar (T i) k) := by
    intro s hs
    obtain ⟨b, hbF, rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨i, hi, hTb⟩ := hcov b hbF
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_trivialIntersectingStar.mpr ⟨b.2, hTb⟩⟩
  calc F.card
      = (F.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
    _ ≤ (ℐ.biUnion (fun i ↦ Finset.trivialIntersectingStar (T i) k)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ ℐ, (Finset.trivialIntersectingStar (T i) k).card := Finset.card_biUnion_le
    _ = ∑ _i ∈ ℐ, (n - r).choose (k - r) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.card_trivialIntersectingStar (hcard i hi) hrk, Fintype.card_fin]
    _ = ℐ.card * (n - r).choose (k - r) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- Subset-counting bound $\alpha$: for $3 \le k$ and $x \notin S$, at most
$\binom{|S|}{2}\binom{n - 3}{k - 3}$ vertices $b \in F$ satisfy $x \in b$ and
$2 \le |S \cap b|$. -/
private lemma card_le_of_mem_and_two_le_inter {n k : ℕ} (hk : 3 ≤ k)
    (F : Finset {s : Finset (Fin n) // s.card = k}) (x : Fin n) (S : Finset (Fin n))
    (hxS : x ∉ S) (hF : ∀ b ∈ F, x ∈ b.1 ∧ 2 ≤ (S ∩ b.1).card) :
    F.card ≤ S.card.choose 2 * (n - 3).choose (k - 3) := by
  have hle := card_le_mul_choose_of_forall_exists_subset hk F (S.powersetCard 2)
    (fun W ↦ insert x W)
    (fun W hW ↦ by
      obtain ⟨hWS, hWcard⟩ := Finset.mem_powersetCard.mp hW
      rw [Finset.card_insert_of_notMem (fun hxW ↦ hxS (hWS hxW)), hWcard])
    (fun b hb ↦ by
      obtain ⟨hxb, h2⟩ := hF b hb
      obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq h2
      exact ⟨W, Finset.mem_powersetCard.mpr ⟨hWsub.trans Finset.inter_subset_left, hWcard⟩,
        Finset.insert_subset_iff.mpr ⟨hxb, hWsub.trans Finset.inter_subset_right⟩⟩)
  rwa [Finset.card_powersetCard] at hle

/-- Subset-counting bound $\beta$: for $3 \le k$, disjoint $S_1, S_2$, and
$x \notin S_1, x \notin S_2$, at most $|S_1| \cdot |S_2| \binom{n - 3}{k - 3}$ vertices $b \in F$
satisfy $x \in b$, $1 \le |S_1 \cap b|$, and $1 \le |S_2 \cap b|$. -/
private lemma card_le_of_mem_and_one_le_inter_disjoint {n k : ℕ} (hk : 3 ≤ k)
    (F : Finset {s : Finset (Fin n) // s.card = k}) (x : Fin n) (S₁ S₂ : Finset (Fin n))
    (hx₁ : x ∉ S₁) (hx₂ : x ∉ S₂) (hdisj : Disjoint S₁ S₂)
    (hF : ∀ b ∈ F, x ∈ b.1 ∧ 1 ≤ (S₁ ∩ b.1).card ∧ 1 ≤ (S₂ ∩ b.1).card) :
    F.card ≤ (S₁.card * S₂.card) * (n - 3).choose (k - 3) := by
  have hle := card_le_mul_choose_of_forall_exists_subset hk F (S₁ ×ˢ S₂)
    (fun p ↦ {x, p.1, p.2})
    (fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hxp1 : x ≠ p.1 := fun h ↦ hx₁ (h ▸ hp1)
      have hxp2 : x ≠ p.2 := fun h ↦ hx₂ (h ▸ hp2)
      have hp12 : p.1 ≠ p.2 := fun h ↦ Finset.disjoint_left.mp hdisj hp1 (h ▸ hp2)
      have hx_not : x ∉ ({p.1, p.2} : Finset (Fin n)) := by simp [hxp1, hxp2]
      have hp1_not : p.1 ∉ ({p.2} : Finset (Fin n)) := by simp [hp12]
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hp1_not,
        Finset.card_singleton])
    (fun b hb ↦ by
      obtain ⟨hxb, h1, h2⟩ := hF b hb
      obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
      obtain ⟨v, hv⟩ := Finset.card_pos.mp h2
      obtain ⟨huS₁, hub⟩ := Finset.mem_inter.mp hu
      obtain ⟨hvS₂, hvb⟩ := Finset.mem_inter.mp hv
      refine ⟨(u, v), Finset.mem_product.mpr ⟨huS₁, hvS₂⟩, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption)
  rwa [Finset.card_product] at hle

/-- Subset-counting bound $\gamma$: for $4 \le k$ and disjoint $S_1, S_2$, at most
$\binom{|S_1|}{2}\binom{|S_2|}{2}\binom{n - 4}{k - 4}$ vertices $b \in F$ satisfy
$2 \le |S_1 \cap b|$ and $2 \le |S_2 \cap b|$. -/
private lemma card_le_of_two_le_inter_disjoint {n k : ℕ} (hk : 4 ≤ k)
    (F : Finset {s : Finset (Fin n) // s.card = k}) (S₁ S₂ : Finset (Fin n))
    (hdisj : Disjoint S₁ S₂)
    (hF : ∀ b ∈ F, 2 ≤ (S₁ ∩ b.1).card ∧ 2 ≤ (S₂ ∩ b.1).card) :
    F.card ≤ (S₁.card.choose 2 * S₂.card.choose 2) * (n - 4).choose (k - 4) := by
  have hle := card_le_mul_choose_of_forall_exists_subset hk F
    (S₁.powersetCard 2 ×ˢ S₂.powersetCard 2) (fun p ↦ p.1 ∪ p.2)
    (fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hsub1, hcard1⟩ := Finset.mem_powersetCard.mp hp1
      obtain ⟨hsub2, hcard2⟩ := Finset.mem_powersetCard.mp hp2
      rw [Finset.card_union_of_disjoint (hdisj.mono hsub1 hsub2), hcard1, hcard2])
    (fun b hb ↦ by
      obtain ⟨h1, h2⟩ := hF b hb
      obtain ⟨W₁, hW₁sub, hW₁card⟩ := Finset.exists_subset_card_eq h1
      obtain ⟨W₂, hW₂sub, hW₂card⟩ := Finset.exists_subset_card_eq h2
      refine ⟨(W₁, W₂), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hW₁sub.trans Finset.inter_subset_left, hW₁card⟩,
          Finset.mem_powersetCard.mpr ⟨hW₂sub.trans Finset.inter_subset_left, hW₂card⟩⟩,
        Finset.union_subset (hW₁sub.trans Finset.inter_subset_right)
          (hW₂sub.trans Finset.inter_subset_right)⟩)
  rwa [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard] at hle

/-- For $4 \le k$, $18k \le 3k(k - 1)(k - 2)$. -/
private lemma eighteen_mul_le_cubic {k : ℕ} (hk : 4 ≤ k) :
    18 * k ≤ 3 * k * (k - 1) * (k - 2) := by
  have h1 : 3 ≤ k - 1 := by omega
  have h2 : 2 ≤ k - 2 := by omega
  have h6 : 6 ≤ (k - 1) * (k - 2) := by nlinarith
  calc 18 * k = 3 * k * 6 := by ring
    _ ≤ 3 * k * ((k - 1) * (k - 2)) := Nat.mul_le_mul_left (3 * k) h6
    _ = 3 * k * (k - 1) * (k - 2) := by ring

/-- Falling-binomial ratio comparisons against $M = \binom{n - 2}{k - 2}$ when $4 \le k$ and
$3k(k - 1)(k - 2) + k + 3 \le n$. -/
private lemma choose_ratio_bounds_two {n k : ℕ} (hk : 4 ≤ k)
    (hn : 3 * k * (k - 1) * (k - 2) + k + 3 ≤ n) :
    6 * (k.choose 2 * (n - 3).choose (k - 3)) ≤ (n - 2).choose (k - 2) ∧
      3 * ((k - 1) ^ 2 * (n - 3).choose (k - 3)) ≤ (n - 2).choose (k - 2) ∧
      36 * (k.choose 2 ^ 2 * (n - 4).choose (k - 4)) ≤ (n - 2).choose (k - 2) := by
  have hcub := eighteen_mul_le_cubic hk
  have hstep1 : (n - 2) * (n - 3).choose (k - 3) = (n - 2).choose (k - 2) * (k - 2) := by
    have hn2 : n - 2 = (n - 3) + 1 := by omega
    have hk2_eq : k - 2 = (k - 3) + 1 := by omega
    rw [hn2, hk2_eq]
    exact Nat.add_one_mul_choose_eq (n - 3) (k - 3)
  have hstep2 : (n - 3) * (n - 4).choose (k - 4) = (n - 3).choose (k - 3) * (k - 3) := by
    have hn3 : n - 3 = (n - 4) + 1 := by omega
    have hk3_eq : k - 3 = (k - 4) + 1 := by omega
    rw [hn3, hk3_eq]
    exact Nat.add_one_mul_choose_eq (n - 4) (k - 4)
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n - 2)
    calc (n - 2) * (6 * (k.choose 2 * (n - 3).choose (k - 3)))
        = 3 * (2 * k.choose 2) * ((n - 2) * (n - 3).choose (k - 3)) := by ring
      _ = 3 * (k * (k - 1)) * ((n - 2).choose (k - 2) * (k - 2)) := by
          rw [two_mul_choose_two, hstep1]
      _ = (3 * k * (k - 1) * (k - 2)) * (n - 2).choose (k - 2) := by ring
      _ ≤ (n - 2) * (n - 2).choose (k - 2) := Nat.mul_le_mul_right _ (by omega)
  · refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n - 2)
    have hsq : (k - 1) ^ 2 ≤ k * (k - 1) := by
      rw [sq]
      exact Nat.mul_le_mul_right (k - 1) (Nat.sub_le k 1)
    calc (n - 2) * (3 * ((k - 1) ^ 2 * (n - 3).choose (k - 3)))
        = 3 * (k - 1) ^ 2 * ((n - 2) * (n - 3).choose (k - 3)) := by ring
      _ = 3 * (k - 1) ^ 2 * ((n - 2).choose (k - 2) * (k - 2)) := by rw [hstep1]
      _ = (3 * (k - 1) ^ 2 * (k - 2)) * (n - 2).choose (k - 2) := by ring
      _ ≤ (3 * (k * (k - 1)) * (k - 2)) * (n - 2).choose (k - 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (k - 2) (Nat.mul_le_mul_left 3 hsq))
      _ = (3 * k * (k - 1) * (k - 2)) * (n - 2).choose (k - 2) := by ring
      _ ≤ (n - 2) * (n - 2).choose (k - 2) := Nat.mul_le_mul_right _ (by omega)
  · refine Nat.le_of_mul_le_mul_left ?_
      (Nat.mul_pos (by omega : 0 < n - 2) (by omega : 0 < n - 3))
    set Q := 3 * k * (k - 1) * (k - 2)
    calc ((n - 2) * (n - 3)) * (36 * (k.choose 2 ^ 2 * (n - 4).choose (k - 4)))
        = 9 * (2 * k.choose 2) ^ 2 *
            ((n - 2) * ((n - 3) * (n - 4).choose (k - 4))) := by ring
      _ = 9 * (k * (k - 1)) ^ 2 *
            ((n - 2) * ((n - 3).choose (k - 3) * (k - 3))) := by
          rw [two_mul_choose_two, hstep2]
      _ = 9 * (k * (k - 1)) ^ 2 *
            (((n - 2) * (n - 3).choose (k - 3)) * (k - 3)) := by ring
      _ = 9 * (k * (k - 1)) ^ 2 *
            ((n - 2).choose (k - 2) * (k - 2) * (k - 3)) := by rw [hstep1]
      _ = (9 * k ^ 2 * (k - 1) ^ 2 * (k - 2)) * (k - 3) *
            (n - 2).choose (k - 2) := by ring
      _ ≤ (9 * k ^ 2 * (k - 1) ^ 2 * (k - 2)) * (k - 2) *
            (n - 2).choose (k - 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = (Q * Q) * (n - 2).choose (k - 2) := by dsimp only [Q]; ring
      _ ≤ ((n - 2) * (n - 3)) * (n - 2).choose (k - 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))

/-- Symmetric contradiction step for $K(n, k, 2)$: there cannot exist vertex sets $A, B$ with
$\binom{n - 2}{k - 2} < 3|A|$, $\binom{n - 2}{k - 2} < 3|B|$, no crossing edges between $A$ and
$B$, and an edge of $K(n, k, 2)$ inside $A$. -/
private lemma bipartition_adj_contradiction_two {n k : ℕ} (hk : 4 ≤ k)
    (hn : 3 * k * (k - 1) * (k - 2) + k + 3 ≤ n)
    {A B : Finset {s : Finset (Fin n) // s.card = k}}
    (hMA : (n - 2).choose (k - 2) < 3 * A.card)
    (hMB : (n - 2).choose (k - 2) < 3 * B.card)
    (hnadj : ∀ ⦃a b : {s : Finset (Fin n) // s.card = k}⦄,
      a ∈ A → b ∈ B → ¬ (generalizedKneserGraph n k 2).Adj a b)
    {a₁ a₂ : {s : Finset (Fin n) // s.card = k}} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hadj : (generalizedKneserGraph n k 2).Adj a₁ a₂) :
    False := by
  obtain ⟨hbound_α, hbound_β, hbound_γ⟩ := choose_ratio_bounds_two hk hn
  have hinter_ge : ∀ ⦃a b : {s : Finset (Fin n) // s.card = k}⦄,
      a ∈ A → b ∈ B → 2 ≤ (a.1 ∩ b.1).card := fun a b ha hb ↦ by
    have hnot := (generalizedKneserGraph_adj_iff (by omega : 2 ≤ k) a b).not.mp (hnadj ha hb)
    omega
  have hlt2 : (a₁.1 ∩ a₂.1).card < 2 :=
    (generalizedKneserGraph_adj_iff (by omega : 2 ≤ k) a₁ a₂).mp hadj
  rcases (by omega : (a₁.1 ∩ a₂.1).card = 0 ∨ (a₁.1 ∩ a₂.1).card = 1) with h0 | h1
  · have hdisj : Disjoint a₁.1 a₂.1 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have hB_le := card_le_of_two_le_inter_disjoint hk B a₁.1 a₂.1 hdisj fun b hb ↦
      ⟨hinter_ge ha₁ hb, hinter_ge ha₂ hb⟩
    rw [a₁.2, a₂.2, ← sq] at hB_le
    have h36 : 36 * B.card ≤ (n - 2).choose (k - 2) :=
      (Nat.mul_le_mul_left 36 hB_le).trans hbound_γ
    omega
  · obtain ⟨x, hx_inter⟩ := Finset.card_eq_one.mp h1
    have hx_mem : x ∈ a₁.1 ∩ a₂.1 := hx_inter ▸ Finset.mem_singleton_self x
    obtain ⟨hxa₁, hxa₂⟩ := Finset.mem_inter.mp hx_mem
    let S₁ : Finset (Fin n) := a₁.1.erase x
    let S₂ : Finset (Fin n) := a₂.1.erase x
    have hS₁_card : S₁.card = k - 1 := by rw [Finset.card_erase_of_mem hxa₁, a₁.2]
    have hS₂_card : S₂.card = k - 1 := by rw [Finset.card_erase_of_mem hxa₂, a₂.2]
    have hdisjS : Disjoint S₁ S₂ := by
      refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
      obtain ⟨hyx, hya₁⟩ := Finset.mem_erase.mp hy₁
      have hya₂ : y ∈ a₂.1 := Finset.mem_of_mem_erase hy₂
      have hy_in : y ∈ a₁.1 ∩ a₂.1 := Finset.mem_inter.mpr ⟨hya₁, hya₂⟩
      rw [hx_inter, Finset.mem_singleton] at hy_in
      exact hyx hy_in
    let B_in : Finset {s : Finset (Fin n) // s.card = k} := B.filter (fun b ↦ x ∈ b.1)
    let B_out : Finset {s : Finset (Fin n) // s.card = k} := B.filter (fun b ↦ x ∉ b.1)
    have hB_sum : B_in.card + B_out.card = B.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      congr 1
      ext b
      by_cases hxb : x ∈ b.1 <;> simp [hxb]
    have herase_inter (K : Finset (Fin n)) {b : Finset (Fin n)} (hxb : x ∉ b) :
        K.erase x ∩ b = K ∩ b := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hyK⟩, hyb⟩ ↦ ⟨hyK, hyb⟩,
        fun ⟨hyK, hyb⟩ ↦ ⟨⟨fun hyx ↦ hxb (hyx ▸ hyb), hyK⟩, hyb⟩⟩
    have hBout_le : B_out.card ≤ k.choose 2 ^ 2 * (n - 4).choose (k - 4) := by
      have h1_le := card_le_of_two_le_inter_disjoint hk B_out S₁ S₂ hdisjS fun b hb ↦ by
        obtain ⟨hbB, hxb⟩ := Finset.mem_filter.mp hb
        refine ⟨?_, ?_⟩
        · dsimp only [S₁]
          rw [herase_inter a₁.1 hxb]
          exact hinter_ge ha₁ hbB
        · dsimp only [S₂]
          rw [herase_inter a₂.1 hxb]
          exact hinter_ge ha₂ hbB
      rw [hS₁_card, hS₂_card, ← sq] at h1_le
      have hch_le : (k - 1).choose 2 ^ 2 ≤ k.choose 2 ^ 2 :=
        Nat.pow_le_pow_left (Nat.choose_le_choose 2 (Nat.sub_le k 1)) 2
      exact h1_le.trans (Nat.mul_le_mul_right _ hch_le)
    have h36_out : 36 * B_out.card ≤ (n - 2).choose (k - 2) :=
      (Nat.mul_le_mul_left 36 hBout_le).trans hbound_γ
    by_cases hexA : ∃ a₃ ∈ A, x ∉ a₃.1
    · obtain ⟨a₃, ha₃A, hxa₃⟩ := hexA
      have hBin_le := card_le_of_mem_and_two_le_inter (by omega) B_in x a₃.1 hxa₃ fun b hb ↦ by
        obtain ⟨hbB, hxb⟩ := Finset.mem_filter.mp hb
        exact ⟨hxb, hinter_ge ha₃A hbB⟩
      rw [a₃.2] at hBin_le
      have h6_in : 6 * B_in.card ≤ (n - 2).choose (k - 2) :=
        (Nat.mul_le_mul_left 6 hBin_le).trans hbound_α
      omega
    · push Not at hexA
      by_cases hBout_ne : B_out.Nonempty
      · obtain ⟨b₀, hb₀⟩ := hBout_ne
        obtain ⟨hb₀B, hxb₀⟩ := Finset.mem_filter.mp hb₀
        have hA_le := card_le_of_mem_and_two_le_inter (by omega) A x b₀.1 hxb₀ fun a ha ↦ by
          refine ⟨hexA a ha, ?_⟩
          rw [Finset.inter_comm]
          exact hinter_ge ha hb₀B
        rw [b₀.2] at hA_le
        have h6_A : 6 * A.card ≤ (n - 2).choose (k - 2) :=
          (Nat.mul_le_mul_left 6 hA_le).trans hbound_α
        omega
      · have hBout_zero : B_out.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hBout_ne)
        have hinsert_erase {K b : Finset (Fin n)} (hxK : x ∈ K) (hxb : x ∈ b) :
            K ∩ b = insert x (K.erase x ∩ b) := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx
            simp [hxK, hxb]
          · simp [hyx]
        have hBin_le := card_le_of_mem_and_one_le_inter_disjoint (by omega) B_in x S₁ S₂
          (Finset.notMem_erase x a₁.1) (Finset.notMem_erase x a₂.1) hdisjS fun b hb ↦ by
            obtain ⟨hbB, hxb⟩ := Finset.mem_filter.mp hb
            have h1_card : 1 ≤ (S₁ ∩ b.1).card := by
              have hge := hinter_ge ha₁ hbB
              have heq := hinsert_erase hxa₁ hxb
              have hxnot : x ∉ S₁ ∩ b.1 :=
                fun hx ↦ (Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).1 rfl
              dsimp only [S₁] at hxnot ⊢
              rw [heq, Finset.card_insert_of_notMem hxnot] at hge
              omega
            have h2_card : 1 ≤ (S₂ ∩ b.1).card := by
              have hge := hinter_ge ha₂ hbB
              have heq := hinsert_erase hxa₂ hxb
              have hxnot : x ∉ S₂ ∩ b.1 :=
                fun hx ↦ (Finset.mem_erase.mp (Finset.mem_inter.mp hx).1).1 rfl
              dsimp only [S₂] at hxnot ⊢
              rw [heq, Finset.card_insert_of_notMem hxnot] at hge
              omega
            exact ⟨hxb, h1_card, h2_card⟩
        rw [hS₁_card, hS₂_card, ← sq] at hBin_le
        have h3_in : 3 * B_in.card ≤ (n - 2).choose (k - 2) :=
          (Nat.mul_le_mul_left 3 hBin_le).trans hbound_β
        omega

/-- Every $(2 / 3)$-separator $X$ of $K(n, k, 2)$ ($4 \le k$, $3k(k - 1)(k - 2) + k + 3 \le n$)
has cardinality at least $\binom{n}{k} - \binom{n - 2}{k - 2}$. -/
theorem ncard_ge_of_isPSeparator_generalizedKneserGraph_two {n k : ℕ} (hk : 4 ≤ k)
    (hn : 3 * k * (k - 1) * (k - 2) + k + 3 ≤ n)
    {X : Set {s : Finset (Fin n) // s.card = k}}
    (hX : IsPSeparator (generalizedKneserGraph n k 2) (2 / 3) X) :
    n.choose k - (n - 2).choose (k - 2) ≤ X.ncard := by
  classical
  by_contra! hlt
  let U : Finset {s : Finset (Fin n) // s.card = k} := Finset.univ.filter (· ∉ X)
  have hU_coe : (U : Set {s : Finset (Fin n) // s.card = k}) = Xᶜ := by
    ext v
    simp [U]
  have htot : X.ncard + U.card = n.choose k := by
    rw [← Set.ncard_coe_finset, hU_coe, Set.ncard_add_ncard_compl,
      natCard_vertex_generalizedKneserGraph]
  have hU_gt : (n - 2).choose (k - 2) < U.card := by omega
  obtain ⟨A, B, -, hunion, hAlo, -, hBlo, -, hnadj⟩ :=
    exists_biPartition_of_isPSeparator (generalizedKneserGraph n k 2) (le_refl ((2 : ℝ) / 3)) hX
  change A ∪ B = U at hunion
  change (1 - (2 : ℝ) / 3) * (U.card : ℝ) ≤ (A.card : ℝ) at hAlo
  change (1 - (2 : ℝ) / 3) * (U.card : ℝ) ≤ (B.card : ℝ) at hBlo
  have hUA : U.card ≤ 3 * A.card := by
    have hreal : (U.card : ℝ) ≤ ((3 * A.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hreal
  have hUB : U.card ≤ 3 * B.card := by
    have hreal : (U.card : ℝ) ≤ ((3 * B.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hreal
  have hMA : (n - 2).choose (k - 2) < 3 * A.card := lt_of_lt_of_le hU_gt hUA
  have hMB : (n - 2).choose (k - 2) < 3 * B.card := lt_of_lt_of_le hU_gt hUB
  have hn₁ : (2 + 1) * (k + 1 - 2) ≤ n := by
    have hcub := eighteen_mul_le_cubic hk
    omega
  have hind_eq := indepNum_generalizedKneserGraph (by decide : 1 ≤ 2) (by omega : 2 < k) hn₁
  have hnot_indep : ¬ (generalizedKneserGraph n k 2).IsIndepSet
      (U : Set {s : Finset (Fin n) // s.card = k}) := by
    intro hind
    have hle := hind.card_le_indepNum
    rw [hind_eq] at hle
    exact not_lt_of_ge hle hU_gt
  have hexists_adj : ∃ u₁ ∈ U, ∃ u₂ ∈ U, (generalizedKneserGraph n k 2).Adj u₁ u₂ := by
    by_contra! hno
    exact hnot_indep fun u₁ hu₁ u₂ hu₂ _ ↦ hno u₁ hu₁ u₂ hu₂
  obtain ⟨u₁, hu₁, u₂, hu₂, hadj⟩ := hexists_adj
  rw [← hunion, Finset.mem_union] at hu₁ hu₂
  rcases hu₁ with hu₁A | hu₁B <;> rcases hu₂ with hu₂A | hu₂B
  · exact bipartition_adj_contradiction_two hk hn hMA hMB hnadj hu₁A hu₂A hadj
  · exact hnadj hu₁A hu₂B hadj
  · exact hnadj hu₂A hu₁B hadj.symm
  · exact bipartition_adj_contradiction_two hk hn hMB hMA
      (fun b a hb ha hba ↦ hnadj ha hb hba.symm) hu₁B hu₂B hadj

/-- Exact treewidth of $K(n, k, 2)$ for $4 \le k$ and $n \ge 3k(k - 1)(k - 2) + k + 3$:
$\mathrm{tw}(K(n, k, 2)) = \binom{n}{k} - \binom{n - 2}{k - 2} - 1$. -/
theorem treewidth_generalizedKneserGraph_two_eq_of_cubic_bound {n k : ℕ} (hk : 4 ≤ k)
    (hn : 3 * k * (k - 1) * (k - 2) + k + 3 ≤ n) :
    (generalizedKneserGraph n k 2).treewidth = n.choose k - (n - 2).choose (k - 2) - 1 := by
  have hn_gt : 2 * k - 2 < n := by
    have hcub := eighteen_mul_le_cubic hk
    omega
  have hupper := treewidth_generalizedKneserGraph_le (by decide : 0 < 2) (by omega : 2 < k) hn_gt
  have hlower := le_treewidth_add_one_of_forall_isPSeparator (generalizedKneserGraph n k 2)
    (le_refl ((2 : ℝ) / 3)) fun X hX ↦
      ncard_ge_of_isPSeparator_generalizedKneserGraph_two hk hn hX
  omega

/-! ### 4. Main Liu–Cao–Lu treewidth theorem and concrete non-vacuity witnesses -/

/-- **Liu–Cao–Lu treewidth theorem for generalized Kneser graphs**: for integers $n, k, t$ with
$2 \le t < k$ and $n \ge 2(k - t)(t + 1)\binom{k}{t} + k + t + 1$, the generalized Kneser graph
$K(n, k, t)$ has exact treewidth
$$\mathrm{tw}(K(n, k, t)) = \binom{n}{k} - \binom{n - t}{k - t} - 1.$$ -/
theorem treewidth_generalizedKneserGraph_eq_of_liuCaoLu_bound {n k t : ℕ} (ht : 2 ≤ t)
    (htk : t < k) (hn : 2 * (k - t) * (t + 1) * k.choose t + k + t + 1 ≤ n) :
    (generalizedKneserGraph n k t).treewidth = n.choose k - (n - t).choose (k - t) - 1 := by
  rcases eq_or_lt_of_le (by omega : t + 1 ≤ k) with rfl | htk2
  · exact treewidth_eq_of_liuCaoLu_succ ht hn
  · rcases eq_or_lt_of_le ht with rfl | ht3
    · have hn_two : 3 * k * (k - 1) * (k - 2) + k + 3 ≤ n := by
        have h2 := two_mul_choose_two k
        calc 3 * k * (k - 1) * (k - 2) + k + 3
            = 3 * (k - 2) * (k * (k - 1)) + k + 3 := by ring
          _ = 3 * (k - 2) * (2 * k.choose 2) + k + 3 := by rw [← h2]
          _ = 2 * (k - 2) * (2 + 1) * k.choose 2 + k + 2 + 1 := by ring
          _ ≤ n := hn
      exact treewidth_generalizedKneserGraph_two_eq_of_cubic_bound (by omega) hn_two
    · rcases eq_or_lt_of_le (by omega : 3 ≤ t) with rfl | ht4
      · rcases eq_or_lt_of_le (by omega : 5 ≤ k) with rfl | hk6
        · exact treewidth_eq_of_liuCaoLu_five_three hn
        · exact treewidth_eq_of_liuCaoLu_general_regime (.inl ⟨rfl, hk6⟩) hn
      · exact treewidth_eq_of_liuCaoLu_general_regime (.inr ⟨by omega, htk2⟩) hn

/-- Concrete non-vacuity witness at $(n, k, t) = (24, 3, 2)$ (where
$2(3 - 2)(2 + 1)\binom{3}{2} + 3 + 2 + 1 = 24 \le 24$, strictly below the cubic threshold
$6 \cdot 3 \cdot 2 \cdot 1 = 36$): $\mathrm{tw}(K(24, 3, 2)) = \binom{24}{3} - 22 - 1 = 2001$. -/
theorem treewidth_generalizedKneserGraph_twentyFour_three_two :
    (generalizedKneserGraph 24 3 2).treewidth = Nat.choose 24 3 - 22 - 1 := by
  have h := treewidth_generalizedKneserGraph_eq_of_liuCaoLu_bound (n := 24) (k := 3) (t := 2)
    (by decide) (by decide) (by decide)
  have hch : (24 - 2).choose (3 - 2) = 22 := by decide
  rwa [hch] at h

/-- Concrete non-vacuity witness in the two-intersection regime at $(n, k, t) = (79, 4, 2)$ (where
$2(4 - 2)(2 + 1)\binom{4}{2} + 4 + 2 + 1 = 79 \le 79$, strictly below the cubic threshold
$6 \cdot 4 \cdot 3 \cdot 2 = 144$):
$\mathrm{tw}(K(79, 4, 2)) = \binom{79}{4} - \binom{77}{2} - 1$. -/
theorem treewidth_generalizedKneserGraph_seventyNine_four_two :
    (generalizedKneserGraph 79 4 2).treewidth = Nat.choose 79 4 - Nat.choose 77 2 - 1 :=
  treewidth_generalizedKneserGraph_eq_of_liuCaoLu_bound (n := 79) (k := 4) (t := 2)
    (by decide) (by decide) (by decide)

end Papers.arxiv_2203_14036
end
