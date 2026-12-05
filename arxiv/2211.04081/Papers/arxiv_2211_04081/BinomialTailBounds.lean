module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagannath Bhanja, Sayan Goswami, "A note on
   distinct differences in $t$-intersecting families", arXiv:2211.04081 (v1),
   https://arxiv.org/abs/2211.04081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2211_04081.BlockMatching
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
# Binomial Tail Bounds and Polynomial Ratio Estimates

This module establishes the lower binomial tail inequalities and auxiliary binomial, exponential,
and integer polynomial bounds used in the distinct-difference upper bound for `t`-intersecting
families (Bhanja and Goswami, `arXiv:2211.04081v1`), using only standard Lean axioms:

1. **Lower binomial tail inequalities**:
   `Papers.arxiv_2211_04081.sum_choose_sub_le_mul_choose`,
   `Papers.arxiv_2211_04081.mul_choose_sub_lt_choose`, and
   `Papers.arxiv_2211_04081.sum_choose_sub_lt_inv_mul_choose_real` prove that whenever
   `t + 2 ≤ k` and `distinctDiffThreshold k t ≤ n`, the lower binomial tail sum
   `\sum_{\ell = 0}^{k - t - 2} \binom{n - t}{\ell}` is strictly less than
   `(1 / (k + t + 3)) * \binom{n - t}{k - t}`.
2. **Binomial, Bernoulli, and integer polynomial comparison lemmas**:
   `Papers.arxiv_2211_04081.choose_le_choose_of_two_mul_le`,
   `Papers.arxiv_2211_04081.choose_succ_mul_sub`,
   `Papers.arxiv_2211_04081.choose_mul_pow_le_choose_sub_mul_pow`,
   `Papers.arxiv_2211_04081.pow_le_div_pow_mul_pow_sub`,
   `Papers.arxiv_2211_04081.bernoulli_sub_mul_pow_le`,
   `Papers.arxiv_2211_04081.two_mul_le_three_mul_sub_add_twelve`,
   `Papers.arxiv_2211_04081.int_poly_core_nonneg`, and
   `Papers.arxiv_2211_04081.int_poly_core_lt` provide the algebraic estimates shared by the
   slice-arithmetic comparison across all regimes of the threshold quotient.

## Main declarations

- `Papers.arxiv_2211_04081.sum_choose_sub_le_mul_choose`,
  `Papers.arxiv_2211_04081.mul_choose_sub_lt_choose`,
  `Papers.arxiv_2211_04081.sum_choose_sub_lt_inv_mul_choose_real`.
- `Papers.arxiv_2211_04081.choose_le_choose_of_two_mul_le`,
  `Papers.arxiv_2211_04081.choose_succ_mul_sub`,
  `Papers.arxiv_2211_04081.choose_mul_pow_le_choose_sub_mul_pow`,
  `Papers.arxiv_2211_04081.pow_le_div_pow_mul_pow_sub`,
  `Papers.arxiv_2211_04081.bernoulli_sub_mul_pow_le`,
  `Papers.arxiv_2211_04081.two_mul_le_three_mul_sub_add_twelve`,
  `Papers.arxiv_2211_04081.int_poly_core_nonneg`,
  `Papers.arxiv_2211_04081.int_poly_core_lt`.

## Source correspondence

From `main.tex` (`arXiv:2211.04081v1`):

- : `Papers.arxiv_2211_04081.sum_choose_sub_le_mul_choose`,
  `Papers.arxiv_2211_04081.mul_choose_sub_lt_choose`,
  `Papers.arxiv_2211_04081.sum_choose_sub_lt_inv_mul_choose_real`.
-/

public section

namespace Papers.arxiv_2211_04081

open Finset
open scoped Nat

section BinomialBounds

/-- Monotonicity of binomial coefficients on the lower half: if `a ≤ b` and `2 * b ≤ m`, then
`m.choose a ≤ m.choose b`. -/
theorem choose_le_choose_of_two_mul_le {m a b : ℕ} (hab : a ≤ b) (hbm : 2 * b ≤ m) :
    m.choose a ≤ m.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have hstep : m.choose b * (b + 1) ≤ m.choose (b + 1) * (b + 1) := by
      rw [Nat.choose_succ_right_eq m b]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (ih (by omega)).trans (Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos b))

private lemma mul_le_of_distinctDiffThreshold_le {n k t : ℕ} (hn : distinctDiffThreshold k t ≤ n) :
    (k - t) * (k + t + 3) ≤ n := by
  calc (k - t) * (k + t + 3)
      = (k - t) * (k + t + 3) * 1 := (Nat.mul_one _).symm
    _ ≤ (k - t) * (k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1)) :=
        Nat.mul_le_mul_left _ (one_le_div_pow_threshold k t)
    _ = distinctDiffThreshold k t := (distinctDiffThreshold_def k t).symm
    _ ≤ n := hn

/-- Upper bound on the lower binomial tail sum: for `t + 2 ≤ k` and `distinctDiffThreshold k t ≤ n`,
`∑ ℓ ∈ range (k - t - 1), (n - t).choose ℓ ≤ (k - t - 1) * (n - t).choose (k - t - 2)`. -/
theorem sum_choose_sub_le_mul_choose {n k t : ℕ} (hkt : t + 2 ≤ k)
    (hn : distinctDiffThreshold k t ≤ n) :
    ∑ ℓ ∈ range (k - t - 1), (n - t).choose ℓ ≤ (k - t - 1) * (n - t).choose (k - t - 2) := by
  have hn0 := mul_le_of_distinctDiffThreshold_le hn
  have hn_ge : 2 * (k + t + 3) ≤ n := by
    calc 2 * (k + t + 3) ≤ (k - t) * (k + t + 3) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := hn0
  calc ∑ ℓ ∈ range (k - t - 1), (n - t).choose ℓ
      ≤ ∑ _ℓ ∈ range (k - t - 1), (n - t).choose (k - t - 2) := by
        refine sum_le_sum fun ℓ hℓ ↦ choose_le_choose_of_two_mul_le ?_ ?_
        · have hlt := mem_range.mp hℓ
          omega
        · omega
    _ = (k - t - 1) * (n - t).choose (k - t - 2) := by simp

/-- Strict binomial step inequality: for `t + 2 ≤ k` and `distinctDiffThreshold k t ≤ n`,
`(k + t + 3) * ((k - t - 1) * (n - t).choose (k - t - 2)) < (n - t).choose (k - t)`. -/
theorem mul_choose_sub_lt_choose {n k t : ℕ} (hkt : t + 2 ≤ k)
    (hn : distinctDiffThreshold k t ≤ n) :
    (k + t + 3) * ((k - t - 1) * (n - t).choose (k - t - 2)) < (n - t).choose (k - t) := by
  have hn0 := mul_le_of_distinctDiffThreshold_le hn
  set r := k - t - 2
  have hk_eq : k = t + r + 2 := by omega
  have h1 : k - t - 1 = r + 1 := by omega
  have h2 : k - t = r + 2 := by omega
  rw [h1, h2]
  set m := n - t
  have hn_low : (r + 2) * (k + t + 3) ≤ n := by simpa [h2] using hn0
  have hmr1 : (r + 1) * (k + t + 3) < m - r := by
    have hmul : (r + 2) * (k + t + 3) = (r + 1) * (k + t + 3) + (2 * t + r + 5) := by
      rw [hk_eq]
      ring
    omega
  have hmr2 : (r + 1) * (r + 2) < m - (r + 1) := by
    have hlt_kt : r + 2 < k + t + 3 := by omega
    have hprod : (r + 1) * (r + 2) < (r + 1) * (k + t + 3) :=
      Nat.mul_lt_mul_of_pos_left hlt_kt (Nat.succ_pos r)
    have hmul : (r + 2) * (k + t + 3) = (r + 1) * (k + t + 3) + (2 * t + r + 5) := by
      rw [hk_eq]
      ring
    omega
  have habs1 := Nat.choose_succ_right_eq m r
  have habs2 := Nat.choose_succ_right_eq m (r + 1)
  have hid : m.choose (r + 2) * ((r + 2) * (r + 1)) =
      m.choose r * ((m - r) * (m - (r + 1))) := by
    calc m.choose (r + 2) * ((r + 2) * (r + 1))
        = (m.choose (r + 2) * (r + 2)) * (r + 1) := by ring
      _ = (m.choose (r + 1) * (m - (r + 1))) * (r + 1) := by rw [habs2]
      _ = (m.choose (r + 1) * (r + 1)) * (m - (r + 1)) := by ring
      _ = (m.choose r * (m - r)) * (m - (r + 1)) := by rw [habs1]
      _ = m.choose r * ((m - r) * (m - (r + 1))) := by ring
  have hchoose_pos : 0 < m.choose r := Nat.choose_pos (by omega)
  have hprod_lt : (k + t + 3) * (r + 1) ^ 2 * (r + 2) < (m - r) * (m - (r + 1)) := by
    calc (k + t + 3) * (r + 1) ^ 2 * (r + 2)
        = ((r + 1) * (k + t + 3)) * ((r + 1) * (r + 2)) := by ring
      _ < (m - r) * (m - (r + 1)) := Nat.mul_lt_mul_of_lt_of_lt hmr1 hmr2
  refine Nat.lt_of_mul_lt_mul_right (a := (r + 2) * (r + 1)) ?_
  rw [hid]
  calc (k + t + 3) * ((r + 1) * m.choose r) * ((r + 2) * (r + 1))
      = m.choose r * ((k + t + 3) * (r + 1) ^ 2 * (r + 2)) := by ring
    _ < m.choose r * ((m - r) * (m - (r + 1))) :=
        Nat.mul_lt_mul_of_pos_left hprod_lt hchoose_pos

/-- Real-valued tail bound: for `t + 2 ≤ k` and `distinctDiffThreshold k t ≤ n`,
`∑ ℓ ∈ range (k - t - 1), ((n - t).choose ℓ : ℝ)` is strictly less than
`(1 / (k + t + 3 : ℝ)) * (n - t).choose (k - t)`. -/
theorem sum_choose_sub_lt_inv_mul_choose_real {n k t : ℕ} (hkt : t + 2 ≤ k)
    (hn : distinctDiffThreshold k t ≤ n) :
    (∑ ℓ ∈ range (k - t - 1), ((n - t).choose ℓ : ℝ)) <
      (1 / (k + t + 3 : ℝ)) * (n - t).choose (k - t) := by
  have hnat : (k + t + 3) * ∑ ℓ ∈ range (k - t - 1), (n - t).choose ℓ <
      (n - t).choose (k - t) :=
    (Nat.mul_le_mul_left (k + t + 3) (sum_choose_sub_le_mul_choose hkt hn)).trans_lt
      (mul_choose_sub_lt_choose hkt hn)
  have hreal : ((k + t + 3 : ℝ) * ∑ ℓ ∈ range (k - t - 1), ((n - t).choose ℓ : ℝ)) <
      ((n - t).choose (k - t) : ℝ) := by
    have hnat' : ((k + t + 3 : ℕ) : ℝ) * ((∑ ℓ ∈ range (k - t - 1), (n - t).choose ℓ : ℕ) : ℝ) <
        ((n - t).choose (k - t) : ℝ) := by exact_mod_cast hnat
    have hsum : ∀ m : ℕ, ((∑ ℓ ∈ range m, (n - t).choose ℓ : ℕ) : ℝ) =
        ∑ ℓ ∈ range m, ((n - t).choose ℓ : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, sum_range_succ, Nat.cast_add, ih]
    have hk' : ((k + t + 3 : ℕ) : ℝ) = (k : ℝ) + t + 3 := by push_cast; ring
    rwa [hsum, hk'] at hnat'
  have hpos : (0 : ℝ) < (k + t + 3 : ℝ) := by positivity
  rw [one_div, inv_mul_eq_div, lt_div_iff₀ hpos]
  linarith

/-- One-step upper-index identity for binomial coefficients:
`(r + 1).choose d * (r + 1 - d) = r.choose d * (r + 1)`. -/
theorem choose_succ_mul_sub (r d : ℕ) :
    (r + 1).choose d * (r + 1 - d) = r.choose d * (r + 1) := by
  rcases d with _ | d'
  · simp
  · have h1 := Nat.add_one_mul_choose_eq r d'
    have h2 := Nat.choose_succ_right_eq r d'
    refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos d') ?_
    calc (r + 1).choose (d' + 1) * (r + 1 - (d' + 1)) * (d' + 1)
        = (r + 1).choose (d' + 1) * (d' + 1) * (r - d') := by
            rw [Nat.succ_sub_succ_eq_sub]
            ring
      _ = ((d' + 1) * (r + 1).choose (d' + 1)) * (r - d') := by ring
      _ = ((r + 1) * r.choose d') * (r - d') := by
            rw [Nat.mul_comm (d' + 1) ((r + 1).choose (d' + 1)), ← h1]
      _ = (r.choose d' * (r - d')) * (r + 1) := by ring
      _ = (r.choose (d' + 1) * (d' + 1)) * (r + 1) := by rw [← h2]
      _ = r.choose (d' + 1) * (r + 1) * (d' + 1) := by ring

/-- Power-ratio comparison for shifted binomial coefficients: if `d + m ≤ n` and `j ≤ m`, then
`n.choose d * (n - m + 1 - d) ^ j ≤ (n - j).choose d * (n - m + 1) ^ j`. -/
theorem choose_mul_pow_le_choose_sub_mul_pow {n d m j : ℕ} (hdm : d + m ≤ n) (hj : j ≤ m) :
    n.choose d * (n - m + 1 - d) ^ j ≤ (n - j).choose d * (n - m + 1) ^ j := by
  set b := n - m + 1
  induction j with
  | zero => simp
  | succ j ih =>
    set r' := n - (j + 1)
    have hr' : n - j = r' + 1 := by omega
    have hcross : (r' + 1) * (b - d) ≤ b * (r' + 1 - d) := by
      obtain ⟨c, hc⟩ : ∃ c, b = d + c := ⟨b - d, by omega⟩
      obtain ⟨e, he⟩ : ∃ e, r' + 1 = b + e := ⟨r' + 1 - b, by omega⟩
      rw [show b - d = c by omega, show r' + 1 - d = c + e by omega, he, hc]
      nlinarith
    have hstep := Nat.mul_le_mul (ih (by omega)) hcross
    rw [hr'] at hstep
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos r')
    calc n.choose d * (b - d) ^ (j + 1) * (r' + 1)
        = (n.choose d * (b - d) ^ j) * ((r' + 1) * (b - d)) := by rw [pow_succ]; ring
      _ ≤ ((r' + 1).choose d * b ^ j) * (b * (r' + 1 - d)) := hstep
      _ = ((r' + 1).choose d * (r' + 1 - d)) * b ^ (j + 1) := by rw [pow_succ]; ring
      _ = (r'.choose d * (r' + 1)) * b ^ (j + 1) := by rw [choose_succ_mul_sub]
      _ = (r'.choose d * b ^ (j + 1)) * (r' + 1) := by ring

private lemma pow_succ_le_div_pow_mul_pow {x m : ℕ} (hx : 2 ≤ x)
    (hQ : 2 ≤ (x + 2) ^ m / x ^ m) :
    (x + 1) ^ m ≤ ((x + 2) ^ m / x ^ m) * x ^ m := by
  set Q := (x + 2) ^ m / x ^ m
  have hx5 : (x + 1) ^ 5 ≤ x ^ 2 * (x + 2) ^ 3 := by
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 2 := ⟨x - 2, by omega⟩
    have hid : (x' + 2) ^ 2 * (x' + 2 + 2) ^ 3 =
        (x' + 2 + 1) ^ 5 + (x' ^ 4 + 10 * x' ^ 3 + 34 * x' ^ 2 + 43 * x' + 13) := by ring
    omega
  have hxm_pos : 0 < x ^ m := Nat.pow_pos (by omega)
  have hlt_Q1 : (x + 2) ^ m ≤ (Q + 1) * x ^ m := by
    have hmod := Nat.div_add_mod ((x + 2) ^ m) (x ^ m)
    have hrem := Nat.mod_lt ((x + 2) ^ m) hxm_pos
    change x ^ m * Q + (x + 2) ^ m % x ^ m = (x + 2) ^ m at hmod
    nlinarith
  have hQ5 : (Q + 1) ^ 3 ≤ Q ^ 5 := by
    obtain ⟨q', hq'⟩ : ∃ q', Q = q' + 2 := ⟨Q - 2, by omega⟩
    rw [hq']
    have hid : (q' + 2) ^ 5 =
        (q' + 2 + 1) ^ 3 + (q' ^ 5 + 10 * q' ^ 4 + 39 * q' ^ 3 + 71 * q' ^ 2 + 53 * q' + 5) := by
      ring
    omega
  have hpow5 : ((x + 1) ^ m) ^ 5 ≤ (Q * x ^ m) ^ 5 := by
    calc ((x + 1) ^ m) ^ 5
        = ((x + 1) ^ 5) ^ m := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (x ^ 2 * (x + 2) ^ 3) ^ m := Nat.pow_le_pow_left hx5 m
      _ = x ^ (2 * m) * ((x + 2) ^ m) ^ 3 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 3 m]
      _ ≤ x ^ (2 * m) * ((Q + 1) * x ^ m) ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlt_Q1 3)
      _ = (Q + 1) ^ 3 * (x ^ m) ^ 5 := by rw [mul_pow, show 2 * m = m * 2 by ring, pow_mul]; ring
      _ ≤ Q ^ 5 * (x ^ m) ^ 5 := Nat.mul_le_mul_right _ hQ5
      _ = (Q * x ^ m) ^ 5 := (mul_pow Q (x ^ m) 5).symm
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp hpow5

/-- Exponential quotient bound in the large-quotient regime `Q ≥ 2`:
`(n - m + 1) ^ m ≤ ((d + 2 * m + 5) ^ m / (d + 2 * m + 3) ^ m) * (n - m + 1 - d) ^ m`. -/
theorem pow_le_div_pow_mul_pow_sub {n d m : ℕ} (hd : 1 ≤ d)
    (hQ : 2 ≤ (d + 2 * m + 5) ^ m / (d + 2 * m + 3) ^ m)
    (hn : d * (d + 2 * m + 5) * ((d + 2 * m + 5) ^ m / (d + 2 * m + 3) ^ m) ≤ n) :
    (n - m + 1) ^ m ≤
      ((d + 2 * m + 5) ^ m / (d + 2 * m + 3) ^ m) * (n - m + 1 - d) ^ m := by
  set x := d + 2 * m + 3
  set Q := (x + 2) ^ m / x ^ m
  set b := n - m + 1
  have hn2 : 2 * d * (x + 2) ≤ n := by
    calc 2 * d * (x + 2) = d * (x + 2) * 2 := by ring
      _ ≤ d * (x + 2) * Q := Nat.mul_le_mul_left _ hQ
      _ ≤ n := hn
  have hdx : d * (x + 1) ≤ b := by
    have hgt : m < d * x + 3 * d := by
      have hx_def : x = d + 2 * m + 3 := rfl
      nlinarith
    have hsplit : 2 * d * (x + 2) = d * (x + 1) + (d * x + 3 * d) := by ring
    omega
  have hbx : b * x ≤ (b - d) * (x + 1) := by
    have hdb : d ≤ b := (Nat.le_mul_of_pos_right d (by omega)).trans hdx
    obtain ⟨c, hc⟩ : ∃ c, b = d + c := ⟨b - d, by omega⟩
    rw [show b - d = c by omega, hc]
    nlinarith
  have hpow1 : b ^ m * x ^ m ≤ (b - d) ^ m * (x + 1) ^ m := by
    calc b ^ m * x ^ m = (b * x) ^ m := (mul_pow b x m).symm
      _ ≤ ((b - d) * (x + 1)) ^ m := Nat.pow_le_pow_left hbx m
      _ = (b - d) ^ m * (x + 1) ^ m := mul_pow _ _ m
  have hpow2 := pow_succ_le_div_pow_mul_pow (x := x) (m := m) (by omega) hQ
  have hx_pos : 0 < x ^ m := Nat.pow_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hx_pos
  calc b ^ m * x ^ m
      ≤ (b - d) ^ m * (x + 1) ^ m := hpow1
    _ ≤ (b - d) ^ m * (Q * x ^ m) := Nat.mul_le_mul_left _ hpow2
    _ = (Q * (b - d) ^ m) * x ^ m := by ring

/-- Natural-number Bernoulli inequality: if `m * d ≤ b`, then
`(b - m * d) * b ^ m ≤ b * (b - d) ^ m`. -/
theorem bernoulli_sub_mul_pow_le {b d m : ℕ} (hmd : m * d ≤ b) :
    (b - m * d) * b ^ m ≤ b * (b - d) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmd' : m * d ≤ b := by
      calc m * d ≤ (m + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ m)
        _ ≤ b := hmd
    have hdb : d ≤ b := by
      calc d = 1 * d := (Nat.one_mul d).symm
        _ ≤ (m + 1) * d := Nat.mul_le_mul_right d (by omega)
        _ ≤ b := hmd
    have hquad : (b - (m + 1) * d) * b ≤ (b - m * d) * (b - d) := by
      obtain ⟨c, hc⟩ : ∃ c, b = (m + 1) * d + c := ⟨b - (m + 1) * d, by omega⟩
      have h1 : b - (m + 1) * d = c := by omega
      have h2 : b - m * d = d + c := by
        have hm1 : (m + 1) * d = m * d + d := Nat.add_one_mul m d
        omega
      have h3 : b - d = m * d + c := by
        have hm1 : (m + 1) * d = m * d + d := Nat.add_one_mul m d
        omega
      rw [h1, h2, h3, hc]
      have hm1 : (m + 1) * d = m * d + d := Nat.add_one_mul m d
      rw [hm1]
      have hsum : (d + c) * (m * d + c) = c * (m * d + d + c) + m * d ^ 2 := by ring
      omega
    calc (b - (m + 1) * d) * b ^ (m + 1)
        = ((b - (m + 1) * d) * b) * b ^ m := by
            rw [pow_succ]
            ring
      _ ≤ ((b - m * d) * (b - d)) * b ^ m := Nat.mul_le_mul_right _ hquad
      _ = ((b - m * d) * b ^ m) * (b - d) := by ring
      _ ≤ (b * (b - d) ^ m) * (b - d) := Nat.mul_le_mul_right _ (ih hmd')
      _ = b * (b - d) ^ (m + 1) := by
            rw [pow_succ]
            ring

private lemma six_mul_pow_add_two_ge {x r : ℕ} :
    6 * x ^ (r + 3) + 12 * (r + 3) * x ^ (r + 2) +
      12 * (r + 3) * (r + 2) * x ^ (r + 1) +
      4 * (r + 3) * (r + 2) * (r + 1) * x ^ r ≤ 6 * (x + 2) ^ (r + 3) := by
  induction r with
  | zero =>
    have hid : 6 * (x + 2) ^ (0 + 3) =
        (6 * x ^ (0 + 3) + 12 * (0 + 3) * x ^ (0 + 2) +
          12 * (0 + 3) * (0 + 2) * x ^ (0 + 1) +
          4 * (0 + 3) * (0 + 2) * (0 + 1) * x ^ 0) + 24 := by
      ring
    omega
  | succ r ih =>
    have hmul := Nat.mul_le_mul_left (x + 2) ih
    have hid : (x + 2) * (6 * x ^ (r + 3) + 12 * (r + 3) * x ^ (r + 2) +
          12 * (r + 3) * (r + 2) * x ^ (r + 1) + 4 * (r + 3) * (r + 2) * (r + 1) * x ^ r) =
        (6 * x ^ (r + 1 + 3) + 12 * (r + 1 + 3) * x ^ (r + 1 + 2) +
          12 * (r + 1 + 3) * (r + 1 + 2) * x ^ (r + 1 + 1) +
          4 * (r + 1 + 3) * (r + 1 + 2) * (r + 1 + 1) * x ^ (r + 1)) +
        (12 * (r + 3) * (r + 2) * x ^ (r + 1) +
          8 * (r + 3) * (r + 2) * (r + 1) * x ^ r) := by
      simp only [pow_add]
      ring
    have hrhs : (x + 2) * (6 * (x + 2) ^ (r + 3)) = 6 * (x + 2) ^ (r + 1 + 3) := by
      rw [show r + 1 + 3 = (r + 3) + 1 by ring, pow_succ]
      ring
    omega

/-- Upper bound on `m` in the small-quotient regime: if `2 ≤ d` and
`(d + 2 * m + 5) ^ m < 2 * (d + 2 * m + 3) ^ m`, then `2 * m ≤ 3 * (d - 2) + 12`. -/
theorem two_mul_le_three_mul_sub_add_twelve {d m : ℕ} (hd : 2 ≤ d)
    (hlt : (d + 2 * m + 5) ^ m < 2 * (d + 2 * m + 3) ^ m) :
    2 * m ≤ 3 * (d - 2) + 12 := by
  by_contra hgt
  obtain ⟨u, rfl⟩ : ∃ u, d = u + 2 := ⟨d - 2, by omega⟩
  have hsub : u + 2 - 2 = u := by omega
  rw [hsub] at hgt
  have hm_ge : 3 * u + 13 ≤ 2 * m := by omega
  obtain ⟨v, hv⟩ : ∃ v, 2 * m = 3 * u + 13 + v := ⟨2 * m - (3 * u + 13), by omega⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rcases eq_or_ne v 1 with rfl | hv1
    · have hm7 : m = 7 := by omega
      subst hm7
      norm_num at hlt
    · have hv3 : 3 ≤ v := by omega
      obtain ⟨w, rfl⟩ : ∃ w, v = w + 3 := ⟨v - 3, by omega⟩
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
      set x := 2 + 2 * (r + 3) + 3
      have h6 := six_mul_pow_add_two_ge (x := x) (r := r)
      have hcub : 6 * x ^ 3 ≤ 12 * (r + 3) * x ^ 2 + 12 * (r + 3) * (r + 2) * x +
          4 * (r + 3) * (r + 2) * (r + 1) := by
        obtain ⟨m', hm'⟩ : ∃ m', r + 3 = m' + 8 := ⟨r - 5, by omega⟩
        have hx_eq : x = 2 * m' + 21 := by
          have : x = 2 + 2 * (r + 3) + 3 := rfl
          omega
        have h1 : r + 2 = m' + 7 := by omega
        have h2 : r + 1 = m' + 6 := by omega
        rw [hm', h1, h2, hx_eq]
        have hid : 12 * (m' + 8) * (2 * m' + 21) ^ 2 +
            12 * (m' + 8) * (m' + 7) * (2 * m' + 21) +
            4 * (m' + 8) * (m' + 7) * (m' + 6) =
            6 * (2 * m' + 21) ^ 3 + (28 * m' ^ 3 + 576 * m' ^ 2 + 3188 * m' + 2226) := by
          ring
        omega
      have hmul := Nat.mul_le_mul_right (x ^ r) hcub
      have hexp : (6 * x ^ 3) * x ^ r = 6 * x ^ (r + 3) := by
        rw [pow_add]
        ring
      have hexp2 : (12 * (r + 3) * x ^ 2 + 12 * (r + 3) * (r + 2) * x +
          4 * (r + 3) * (r + 2) * (r + 1)) * x ^ r =
          12 * (r + 3) * x ^ (r + 2) + 12 * (r + 3) * (r + 2) * x ^ (r + 1) +
          4 * (r + 3) * (r + 2) * (r + 1) * x ^ r := by
        simp only [pow_add]
        ring
      have hx2_eq : x + 2 = 0 + 2 + 2 * (r + 3) + 5 := by
        have : x = 2 + 2 * (r + 3) + 3 := rfl
        omega
      rw [← hx2_eq] at hlt
      omega
  · rcases eq_or_ne (u = 1 ∧ v = 0) True with h10 | h10_ne
    · simp only [eq_iff_iff, iff_true] at h10
      rcases h10 with ⟨rfl, rfl⟩
      have hm8 : m = 8 := by omega
      subst hm8
      norm_num at hlt
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
      set x := (u + 2) + 2 * (r + 3) + 3
      have h6 := six_mul_pow_add_two_ge (x := x) (r := r)
      have hcub8 : 8 * (6 * x ^ 3) ≤
          8 * (12 * (r + 3) * x ^ 2 + 12 * (r + 3) * (r + 2) * x +
            4 * (r + 3) * (r + 2) * (r + 1)) := by
        zify
        have hx2 : (2 : ℤ) * x = 2 * (u + 2) + 2 * (3 * u + 13 + v) + 6 := by
          have : x = (u + 2) + 2 * (r + 3) + 3 := rfl
          omega
        have hm2 : (2 : ℤ) * (r + 3) = 3 * u + 13 + v := by exact_mod_cast hv
        have hr2 : (2 : ℤ) * (r + 2) = 3 * u + 11 + v := by omega
        have hr1 : (2 : ℤ) * (r + 1) = 3 * u + 9 + v := by omega
        have hgap : (8 : ℤ) * (12 * (r + 3) * x ^ 2 + 12 * (r + 3) * (r + 2) * x +
              4 * (r + 3) * (r + 2) * (r + 1)) - 8 * (6 * x ^ 3) =
            12 * (2 * ((r : ℤ) + 3)) * (2 * (x : ℤ)) ^ 2 +
            12 * (2 * ((r : ℤ) + 3)) * (2 * ((r : ℤ) + 2)) * (2 * (x : ℤ)) +
            4 * (2 * ((r : ℤ) + 3)) * (2 * ((r : ℤ) + 2)) * (2 * ((r : ℤ) + 1)) -
            6 * (2 * (x : ℤ)) ^ 3 := by ring
        have hpoly : ∀ U V : ℤ,
            12 * (3 * U + 13 + V) * (2 * (U + 2) + 2 * (3 * U + 13 + V) + 6) ^ 2 +
            12 * (3 * U + 13 + V) * (3 * U + 11 + V) *
              (2 * (U + 2) + 2 * (3 * U + 13 + V) + 6) +
            4 * (3 * U + 13 + V) * (3 * U + 11 + V) * (3 * U + 9 + V) -
            6 * (2 * (U + 2) + 2 * (3 * U + 13 + V) + 6) ^ 3 =
            -10836 + 6596 * V + 900 * V ^ 2 + 28 * V ^ 3 - 972 * U + 3768 * U * V +
            228 * U * V ^ 2 + 1236 * U ^ 2 + 516 * U ^ 2 * V + 204 * U ^ 3 := by
          intro U V
          ring
        rw [← sub_nonneg, hgap, hm2, hr2, hr1, hx2, hpoly (u : ℤ) (v : ℤ)]
        set U : ℤ := (u : ℤ)
        set V : ℤ := (v : ℤ)
        rcases eq_or_ne u 1 with rfl | hu1
        · have hv0 : v ≠ 0 := fun h0 ↦ h10_ne (by simp [h0])
          have hv2 : 2 ≤ v := by omega
          have hV2 : (2 : ℤ) ≤ V := Nat.cast_le.mpr hv2
          have hU1 : U = 1 := rfl
          rw [hU1]
          have hidV : -10836 + 6596 * V + 900 * V ^ 2 + 28 * V ^ 3 - 972 * 1 + 3768 * 1 * V +
              228 * 1 * V ^ 2 + 1236 * 1 ^ 2 + 516 * 1 ^ 2 * V + 204 * 1 ^ 3 =
              28 * (V - 2) ^ 3 + 1296 * (V - 2) ^ 2 + 15728 * (V - 2) + 16128 := by ring
          rw [hidV]
          have hV0 : 0 ≤ V - 2 := sub_nonneg.mpr hV2
          positivity
        · rcases eq_or_ne u 2 with rfl | hu2
          · have hv1' : 1 ≤ v := by omega
            have hV1 : (1 : ℤ) ≤ V := Nat.cast_le.mpr hv1'
            have hU2 : U = 2 := rfl
            rw [hU2]
            have hidV2 : -10836 + 6596 * V + 900 * V ^ 2 + 28 * V ^ 3 - 972 * 2 +
                3768 * 2 * V + 228 * 2 * V ^ 2 + 1236 * 2 ^ 2 + 516 * 2 ^ 2 * V + 204 * 2 ^ 3 =
                28 * (V - 1) ^ 3 + 1440 * (V - 1) ^ 2 + 18992 * (V - 1) + 11376 := by ring
            rw [hidV2]
            have hV0 : 0 ≤ V - 1 := sub_nonneg.mpr hV1
            positivity
          · have hu3 : 3 ≤ u := by omega
            have hU3 : (3 : ℤ) ≤ U := Nat.cast_le.mpr hu3
            have hV0 : (0 : ℤ) ≤ V := Nat.cast_nonneg v
            have hidUV : -10836 + 6596 * V + 900 * V ^ 2 + 28 * V ^ 3 - 972 * U +
                3768 * U * V + 228 * U * V ^ 2 + 1236 * U ^ 2 + 516 * U ^ 2 * V + 204 * U ^ 3 =
                204 * (U - 3) ^ 3 + 516 * (U - 3) ^ 2 * V + 228 * (U - 3) * V ^ 2 + 28 * V ^ 3 +
                3072 * (U - 3) ^ 2 + 6864 * (U - 3) * V + 1584 * V ^ 2 +
                11952 * (U - 3) + 22544 * V + 2880 := by ring
            rw [hidUV]
            have hU0 : 0 ≤ U - 3 := sub_nonneg.mpr hU3
            positivity
      have hcub : 6 * x ^ 3 ≤ 12 * (r + 3) * x ^ 2 + 12 * (r + 3) * (r + 2) * x +
          4 * (r + 3) * (r + 2) * (r + 1) := Nat.le_of_mul_le_mul_left hcub8 (by decide)
      have hmul := Nat.mul_le_mul_right (x ^ r) hcub
      have hexp : (6 * x ^ 3) * x ^ r = 6 * x ^ (r + 3) := by rw [pow_add]; ring
      have hexp2 : (12 * (r + 3) * x ^ 2 + 12 * (r + 3) * (r + 2) * x +
          4 * (r + 3) * (r + 2) * (r + 1)) * x ^ r =
          12 * (r + 3) * x ^ (r + 2) + 12 * (r + 3) * (r + 2) * x ^ (r + 1) +
          4 * (r + 3) * (r + 2) * (r + 1) * x ^ r := by simp only [pow_add]; ring
      have hx_eq' : (u + 2) + 2 * (r + 3) + 5 = x + 2 := by
        change (u + 2) + 2 * (r + 3) + 5 = ((u + 2) + 2 * (r + 3) + 3) + 2
        omega
      have hlt' : (x + 2) ^ (r + 3) < 2 * x ^ (r + 3) := by simpa only [hx_eq'] using hlt
      have h6_ge : 2 * x ^ (r + 3) ≤ (x + 2) ^ (r + 3) := by
        have h6_le : 6 * (2 * x ^ (r + 3)) ≤ 6 * (x + 2) ^ (r + 3) := by
          rw [hexp, hexp2] at hmul
          omega
        exact Nat.le_of_mul_le_mul_left h6_le (by decide)
      exact absurd hlt' (Nat.not_lt.mpr h6_ge)

/-- Core polynomial nonnegativity inequality used in the small-quotient regime (`Q = 1`) for the
combined lower-tail and slice comparison. -/
theorem int_poly_core_nonneg (d0 m s u : ℕ) (hu : 3 * d0 + 12 = 2 * m + u) :
    ((d0 + m + 6 : ℕ) * ((d0 + 2) * (d0 + 2 * m + 7) + s - (d0 + 2) + 1) +
        ((d0 + 2) ^ 2 - 1)) * ((d0 + 2) * (d0 + 2 * m + 7) + s - m + 1) ≤
      (d0 + 2 * m + 7) * ((d0 + 2) * (d0 + 2 * m + 7) + s - (d0 + 2) + 1) *
        ((d0 + 2) * (d0 + 2 * m + 7) + s - m + 1 - m * (d0 + 2)) := by
  have h1_le_d2 : 1 ≤ (d0 + 2) ^ 2 := by nlinarith
  have hd_le_n : d0 + 2 ≤ (d0 + 2) * (d0 + 2 * m + 7) + s := by nlinarith
  have hm_le_n : m ≤ (d0 + 2) * (d0 + 2 * m + 7) + s := by nlinarith
  have hmd_le : m * (d0 + 2) ≤ (d0 + 2) * (d0 + 2 * m + 7) + s - m + 1 := by
    have hid : (d0 + 2) * (d0 + 2 * m + 7) =
        (m * (d0 + 2) + m) + (d0 ^ 2 + d0 * m + 9 * d0 + m + 14) := by ring
    omega
  have hle4 : 4 * (((d0 + m + 6 : ℕ) * ((d0 + 2) * (d0 + 2 * m + 7) + s - (d0 + 2) + 1) +
        ((d0 + 2) ^ 2 - 1)) * ((d0 + 2) * (d0 + 2 * m + 7) + s - m + 1)) ≤
      4 * ((d0 + 2 * m + 7) * ((d0 + 2) * (d0 + 2 * m + 7) + s - (d0 + 2) + 1) *
        ((d0 + 2) * (d0 + 2 * m + 7) + s - m + 1 - m * (d0 + 2))) := by
    zify [h1_le_d2, hd_le_n, hm_le_n, hmd_le]
    set D : ℤ := (d0 : ℤ)
    set M : ℤ := (m : ℤ)
    set S : ℤ := (s : ℤ)
    set U : ℤ := (u : ℤ)
    have hU_eq : 3 * D + 12 - 2 * M = U := by omega
    rw [← sub_nonneg]
    have hid : 4 * ((D + 2 * M + 7) * ((D + 2) * (D + 2 * M + 7) + S - (D + 2) + 1) *
          ((D + 2) * (D + 2 * M + 7) + S - M + 1 - M * (D + 2))) -
        4 * (((D + M + 6) * ((D + 2) * (D + 2 * M + 7) + S - (D + 2) + 1) +
          ((D + 2) ^ 2 - 1)) * ((D + 2) * (D + 2 * M + 7) + S - M + 1)) =
        4 * (D + 2) * M ^ 2 * (3 * D + 12 - 2 * M) +
        (20 * D + 42) * M * (3 * D + 12 - 2 * M) + 46 * (3 * D + 12 - 2 * M) +
        (8 * D ^ 3 + 64 * D ^ 2 + 58 * D) * M +
        (16 * D ^ 3 + 184 * D ^ 2 + 462 * D + 48) +
        4 * S * (25 + 21 * M + 3 * M ^ 2 + 13 * D + 12 * D * M + 2 * D * M ^ 2 +
          D ^ 2 + D ^ 2 * M + S + M * S) := by ring
    rw [hid, hU_eq]
    have hD : (0 : ℤ) ≤ D := Nat.cast_nonneg d0
    have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg m
    have hS : (0 : ℤ) ≤ S := Nat.cast_nonneg s
    have hU : (0 : ℤ) ≤ U := Nat.cast_nonneg u
    positivity
  exact Nat.le_of_mul_le_mul_left hle4 (by decide)

/-- Core strict polynomial inequality used in the small-quotient regime (`Q = 1`) for the
strict slice comparison. -/
theorem int_poly_core_lt (d0 mp u : ℕ) (hu : 3 * d0 + 10 = 2 * mp + u) :
    (d0 + mp + 6) * ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 2) + 1) *
        ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 1) + 1) ^ 2 <
      (d0 + 2 * mp + 8) * ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (d0 + mp + 4) + 1) *
        ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 1) + 1 - (d0 + 2)) *
        ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 1) + 1 - mp * (d0 + 2)) := by
  have hm_le : mp + 2 ≤ (d0 + 2) * (d0 + 2 * (mp + 1) + 7) := by nlinarith
  have hk_le : d0 + mp + 4 ≤ (d0 + 2) * (d0 + 2 * (mp + 1) + 7) := by nlinarith
  have hd_le : d0 + 2 ≤ (d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 1) + 1 := by
    have hm1 : mp + 1 ≤ (d0 + 2) * (d0 + 2 * (mp + 1) + 7) := by omega
    have hprod : (d0 + 2) * (d0 + 2 * (mp + 1) + 7) ≥ (d0 + 2) + (mp + 1) := by nlinarith
    omega
  have hmpd_le : mp * (d0 + 2) ≤ (d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 1) + 1 := by
    have hid : (d0 + 2) * (d0 + 2 * (mp + 1) + 7) =
        (mp * (d0 + 2) + (mp + 1)) + (d0 ^ 2 + d0 * mp + 11 * d0 + mp + 17) := by ring
    omega
  have hlt4 : 4 * ((d0 + mp + 6) * ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 2) + 1) *
        ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 1) + 1) ^ 2) <
      4 * ((d0 + 2 * mp + 8) * ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (d0 + mp + 4) + 1) *
        ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 1) + 1 - (d0 + 2)) *
        ((d0 + 2) * (d0 + 2 * (mp + 1) + 7) - (mp + 1) + 1 - mp * (d0 + 2))) := by
    have hm1_le : mp + 1 ≤ (d0 + 2) * (d0 + 2 * (mp + 1) + 7) := by omega
    zify [hm_le, hk_le, hd_le, hmpd_le, hm1_le]
    set D : ℤ := (d0 : ℤ)
    set P : ℤ := (mp : ℤ)
    set U : ℤ := (u : ℤ)
    have hU_eq : 3 * D + 10 - 2 * P = U := by omega
    rw [← sub_pos]
    have hid : 4 * ((D + 2 * P + 8) * ((D + 2) * (D + 2 * (P + 1) + 7) - (D + P + 4) + 1) *
          ((D + 2) * (D + 2 * (P + 1) + 7) - (P + 1) + 1 - (D + 2)) *
          ((D + 2) * (D + 2 * (P + 1) + 7) - (P + 1) + 1 - P * (D + 2))) -
        4 * ((D + P + 6) * ((D + 2) * (D + 2 * (P + 1) + 7) - (P + 2) + 1) *
          ((D + 2) * (D + 2 * (P + 1) + 7) - (P + 1) + 1) ^ 2) =
        6048 + 144 * P + 624 * P * (3 * D + 10 - 2 * P) +
        204 * P ^ 2 * (3 * D + 10 - 2 * P) + 18 * P ^ 3 * (3 * D + 10 - 2 * P) +
        11184 * D + 7506 * D * P + 335 * D * P * (3 * D + 10 - 2 * P) +
        241 * D * P ^ 2 * (3 * D + 10 - 2 * P) + 24 * D * P ^ 3 * (3 * D + 10 - 2 * P) +
        7576 * D ^ 2 + 8051 * D ^ 2 * P + 653 * D ^ 2 * P ^ 2 +
        64 * D ^ 2 * P ^ 2 * (3 * D + 10 - 2 * P) +
        8 * D ^ 2 * P ^ 3 * (3 * D + 10 - 2 * P) +
        2260 * D ^ 3 + 2728 * D ^ 3 * P + 416 * D ^ 3 * P ^ 2 + 8 * D ^ 3 * P ^ 3 +
        280 * D ^ 4 + 316 * D ^ 4 * P + 44 * D ^ 4 * P ^ 2 +
        12 * D ^ 5 + 12 * D ^ 5 * P := by ring
    rw [hid, hU_eq]
    have hD : (0 : ℤ) ≤ D := Nat.cast_nonneg d0
    have hP : (0 : ℤ) ≤ P := Nat.cast_nonneg mp
    have hU : (0 : ℤ) ≤ U := Nat.cast_nonneg u
    positivity
  exact Nat.lt_of_mul_lt_mul_left hlt4

end BinomialBounds

end Papers.arxiv_2211_04081
