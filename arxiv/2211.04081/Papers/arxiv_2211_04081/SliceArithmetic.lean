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
import Papers.arxiv_2211_04081.BinomialTailBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
# Slice-Arithmetic Inequalities for Distinct-Difference Bounds

This module proves the exponential-binomial slice comparison inequalities linking the uniform
block-matching bound on the `(k - t)`-difference layer to the binomial sums over `n - t` for
Bhanja and Goswami (`arXiv:2211.04081v1`), using only standard Lean axioms:

1. **Strict top-slice comparison**:
   `Papers.arxiv_2211_04081.mul_lt_mul_choose_sub_of_mul_le` shows that whenever `1 ≤ t < k`,
   `distinctDiffThreshold k t ≤ n`, and `M₀ * A ≤ (k + 2) * n.choose (k - t)`, one has
   `(k + t + 3) * A < (k + t + 2) * (n - t).choose (k - t)`.
2. **Combined slice-and-tail comparison**:
   `Papers.arxiv_2211_04081.add_sum_choose_le_sum_choose_sub_of_mul_le` shows that for
   `1 ≤ t`, `t + 2 ≤ k`, and `distinctDiffThreshold k t ≤ n`, the same matching bound yields
   `A + ∑ ℓ ∈ range (k - t), n.choose ℓ ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ`.

## Main declarations

- `Papers.arxiv_2211_04081.mul_lt_mul_choose_sub_of_mul_le`
- `Papers.arxiv_2211_04081.add_sum_choose_le_sum_choose_sub_of_mul_le`

## Source correspondence

From `main.tex` (`arXiv:2211.04081v1`):

- : `Papers.arxiv_2211_04081.mul_lt_mul_choose_sub_of_mul_le`.
- : `Papers.arxiv_2211_04081.add_sum_choose_le_sum_choose_sub_of_mul_le`.

## Formalization Notes

In Section 3 of `main.tex` (`arXiv:2211.04081v1`), the intermediate
steps passing from the floor factor to `((k + t + 1) / (k + t + 3)) ^ t` and asserting
`(f(k, t) / (f(k, t) - k + 1)) ^ t ≤ ((k + t + 2) / (k + t + 1)) ^ t` preceding
 do not hold for all `t ≥ 2` (for example at `(k, t) = (3, 2)`, where
`f(3, 2) = 8` gives `8 / 6 = 4 / 3 > 7 / 6`). Using the tighter matching bound `k + 2` available
for non-`t`-star `t`-intersecting families
(`Papers.arxiv_2211_04081.mul_lt_mul_choose_sub_of_mul_le` and
`Papers.arxiv_2211_04081.add_sum_choose_le_sum_choose_sub_of_mul_le`), both
 (for non-`t`-stars) and  hold unconditionally
across all parameters.
-/

public section

namespace Papers.arxiv_2211_04081

open Finset
open scoped Nat

section SliceArithmetic

private lemma num_mul_pow_le_den_mul_pow {n k t : ℕ} (ht : 1 ≤ t) (hkt : t + 2 ≤ k)
    (hn : distinctDiffThreshold k t ≤ n) :
    let d := k - t
    let m := t - 1
    let Q := (k + t + 3) ^ m / (k + t + 1) ^ m
    let M₀ := (k + t + 3) * Q
    let b := n - m + 1
    ((k + 2) * (n - d + 1) * (n - d + 2) + M₀ * d * (n - d + 2) + M₀ * d * (d - 1) ^ 2) *
        b ^ m ≤
      (M₀ * (n - d + 1) * (n - d + 2)) * (b - d) ^ m := by
  intro d m Q M₀ b
  have hQ1 : 1 ≤ Q := one_le_div_pow_threshold k t
  have hnM : d * M₀ ≤ n := by
    have : distinctDiffThreshold k t = d * M₀ := by
      rw [distinctDiffThreshold_def]
      ring
    omega
  have hd2 : 2 ≤ d := by omega
  have hM₀_ge : d + 5 ≤ M₀ := by
    calc d + 5 ≤ k + t + 3 := by omega
      _ = (k + t + 3) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + t + 3) * Q := Nat.mul_le_mul_left _ hQ1
  rcases lt_or_ge Q 2 with hQ_lt | hQ_ge
  · have hQ_eq : Q = 1 := by omega
    have hM₀_eq : M₀ = d + 2 * m + 5 := by
      change (k + t + 3) * Q = d + 2 * m + 5
      rw [hQ_eq, Nat.mul_one]
      omega
    have hlt_pow : (d + 2 * m + 5) ^ m < 2 * (d + 2 * m + 3) ^ m := by
      have hkt3 : k + t + 3 = d + 2 * m + 5 := by omega
      have hkt1 : k + t + 1 = d + 2 * m + 3 := by omega
      by_contra hge
      push Not at hge
      have hpos : 0 < (k + t + 1) ^ m := Nat.pow_pos (by omega)
      have hQ2 : 2 ≤ Q := (Nat.le_div_iff_mul_le hpos).mpr (by rw [hkt3, hkt1]; exact hge)
      omega
    have hm_bound := two_mul_le_three_mul_sub_add_twelve hd2 hlt_pow
    obtain ⟨d0, hd0⟩ : ∃ d0, d = d0 + 2 := ⟨d - 2, by omega⟩
    have hmd_b : m * d ≤ b := by
      have hid : (d0 + 2) * (d0 + 2 * m + 7) =
          (m * (d0 + 2) + m) + (d0 ^ 2 + d0 * m + 9 * d0 + m + 14) := by ring
      have hn0 : d * M₀ = (d0 + 2) * (d0 + 2 * m + 7) := by
        rw [hd0, hM₀_eq]
        have h1 : d + 2 * m + 5 = d0 + 2 * m + 7 := by omega
        rw [h1]
      have hmd_eq : m * d = m * (d0 + 2) := by rw [hd0]
      have hdm_le : m * d + m ≤ d * M₀ := by
        rw [hn0, hmd_eq, hid]
        exact Nat.le_add_right _ _
      have : d * M₀ ≤ n := hnM
      omega
    have hbern := bernoulli_sub_mul_pow_le hmd_b
    have hrem1 : M₀ * d ≤ (n - d + 1) + (d - 1) := by
      have hm_eq : M₀ * d = d * M₀ := Nat.mul_comm M₀ d
      omega
    have hrem2 : M₀ * (d - 1) ≤ n - d + 2 := by
      have : M₀ * (d - 1) + d ≤ d * M₀ + 2 := by
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
        rw [hd', show d' + 2 - 1 = d' + 1 by omega]
        nlinarith
      omega
    have hnum_upper : (k + 2) * (n - d + 1) * (n - d + 2) + M₀ * d * (n - d + 2) +
          M₀ * d * (d - 1) ^ 2 ≤
        ((k + 3) * (n - d + 1) + (d ^ 2 - 1)) * (n - d + 2) := by
      have ht2 : M₀ * d * (n - d + 2) ≤ ((n - d + 1) + (d - 1)) * (n - d + 2) :=
        Nat.mul_le_mul_right _ hrem1
      have ht3 : M₀ * d * (d - 1) ^ 2 ≤ d * (d - 1) * (n - d + 2) := by
        calc M₀ * d * (d - 1) ^ 2 = d * (d - 1) * (M₀ * (d - 1)) := by ring
          _ ≤ d * (d - 1) * (n - d + 2) := Nat.mul_le_mul_left _ hrem2
      have hd2_sub : (d - 1) + d * (d - 1) = d ^ 2 - 1 := by
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
        rw [hd', show d' + 2 - 1 = d' + 1 by omega]
        have : (d' + 2) ^ 2 = (d' + 1) + (d' + 2) * (d' + 1) + 1 := by ring
        omega
      calc (k + 2) * (n - d + 1) * (n - d + 2) + M₀ * d * (n - d + 2) + M₀ * d * (d - 1) ^ 2
          ≤ (k + 2) * (n - d + 1) * (n - d + 2) + ((n - d + 1) + (d - 1)) * (n - d + 2) +
              d * (d - 1) * (n - d + 2) := Nat.add_le_add (Nat.add_le_add le_rfl ht2) ht3
        _ = ((k + 3) * (n - d + 1) + ((d - 1) + d * (d - 1))) * (n - d + 2) := by ring
        _ = ((k + 3) * (n - d + 1) + (d ^ 2 - 1)) * (n - d + 2) := by rw [hd2_sub]
    have hcore : ((k + 3) * (n - d + 1) + (d ^ 2 - 1)) * b ≤
        M₀ * (n - d + 1) * (b - m * d) := by
      obtain ⟨s, hs⟩ : ∃ s, n = d * M₀ + s := ⟨n - d * M₀, by omega⟩
      obtain ⟨u, hu⟩ : ∃ u, 3 * d0 + 12 = 2 * m + u := ⟨3 * d0 + 12 - 2 * m, by omega⟩
      have hcore' := int_poly_core_nonneg d0 m s u hu
      have hk3_eq : d0 + m + 6 = k + 3 := by omega
      have hM0_eq' : d0 + 2 * m + 7 = M₀ := by omega
      have hn_eq : (d0 + 2) * (d0 + 2 * m + 7) + s = n := by
        rw [hs, hd0, hM0_eq']
      have hb_eq : n - m + 1 = b := rfl
      have hcore'' : ((k + 3) * ((d0 + 2) * M₀ + s - (d0 + 2) + 1) + ((d0 + 2) ^ 2 - 1)) *
            ((d0 + 2) * M₀ + s - m + 1) ≤
          M₀ * ((d0 + 2) * M₀ + s - (d0 + 2) + 1) *
            ((d0 + 2) * M₀ + s - m + 1 - m * (d0 + 2)) := by
        rw [← hk3_eq, ← hM0_eq']
        exact hcore'
      rw [← hd0, ← hs, hb_eq] at hcore''
      exact hcore''
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < b)
    calc b * (((k + 2) * (n - d + 1) * (n - d + 2) + M₀ * d * (n - d + 2) +
            M₀ * d * (d - 1) ^ 2) * b ^ m)
        ≤ b * (((k + 3) * (n - d + 1) + (d ^ 2 - 1)) * (n - d + 2) * b ^ m) :=
            Nat.mul_le_mul_left b (Nat.mul_le_mul_right _ hnum_upper)
      _ = (((k + 3) * (n - d + 1) + (d ^ 2 - 1)) * b) * (n - d + 2) * b ^ m := by ring
      _ ≤ (M₀ * (n - d + 1) * (b - m * d)) * (n - d + 2) * b ^ m :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcore)
      _ = M₀ * (n - d + 1) * (n - d + 2) * ((b - m * d) * b ^ m) := by ring
      _ ≤ M₀ * (n - d + 1) * (n - d + 2) * (b * (b - d) ^ m) := Nat.mul_le_mul_left _ hbern
      _ = b * ((M₀ * (n - d + 1) * (n - d + 2)) * (b - d) ^ m) := by ring
  · -- Case `2 ≤ Q`
    have hkt3 : k + t + 3 = d + 2 * m + 5 := by omega
    have hkt1 : k + t + 1 = d + 2 * m + 3 := by omega
    have hQ' : 2 ≤ (d + 2 * m + 5) ^ m / (d + 2 * m + 3) ^ m := by rwa [← hkt3, ← hkt1]
    have hn' : d * (d + 2 * m + 5) * ((d + 2 * m + 5) ^ m / (d + 2 * m + 3) ^ m) ≤ n := by
      rw [← hkt3, ← hkt1]
      exact (distinctDiffThreshold_def k t).symm.trans_le hn
    have hpow := pow_le_div_pow_mul_pow_sub (by omega) hQ' hn'
    rw [← hkt3, ← hkt1] at hpow
    have h1 : d * (d - 1) ≤ M₀ * d - 2 * d + 2 := by
      have : d * (d - 1) + 2 * d ≤ M₀ * d + 2 := by
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
        rw [hd', show d' + 2 - 1 = d' + 1 by omega]; nlinarith
      omega
    have h2 : M₀ * (d - 1) ≤ n - d + 2 := by
      have : M₀ * (d - 1) + d ≤ d * M₀ + 2 := by
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
        rw [hd', show d' + 2 - 1 = d' + 1 by omega]; nlinarith
      omega
    have hnum_le : (k + 2) * (n - d + 1) * (n - d + 2) + M₀ * d * (n - d + 2) +
          M₀ * d * (d - 1) ^ 2 ≤ (k + 4) * (n - d + 1) * (n - d + 2) := by
      have hmul : M₀ * d * (d - 1) ^ 2 ≤ (M₀ * d - 2 * d + 2) * (n - d + 2) := by
        calc M₀ * d * (d - 1) ^ 2 = (d * (d - 1)) * (M₀ * (d - 1)) := by ring
          _ ≤ (M₀ * d - 2 * d + 2) * (n - d + 2) := Nat.mul_le_mul h1 h2
      have hsum : M₀ * d + (M₀ * d - 2 * d + 2) ≤ 2 * (n - d + 1) := by
        have h2d_le : 2 * d ≤ M₀ * d := by nlinarith
        have hm_eq : d * M₀ = M₀ * d := Nat.mul_comm d M₀
        omega
      calc (k + 2) * (n - d + 1) * (n - d + 2) + M₀ * d * (n - d + 2) + M₀ * d * (d - 1) ^ 2
          ≤ (k + 2) * (n - d + 1) * (n - d + 2) + M₀ * d * (n - d + 2) +
              (M₀ * d - 2 * d + 2) * (n - d + 2) := by omega
        _ = (k + 2) * (n - d + 1) * (n - d + 2) +
              (M₀ * d + (M₀ * d - 2 * d + 2)) * (n - d + 2) := by ring
        _ ≤ (k + 2) * (n - d + 1) * (n - d + 2) + 2 * (n - d + 1) * (n - d + 2) := by
              have := Nat.mul_le_mul_right (n - d + 2) hsum; omega
        _ = (k + 4) * (n - d + 1) * (n - d + 2) := by ring
    have hk4_Q : (k + 4) * Q ≤ M₀ := Nat.mul_le_mul_right Q (by omega)
    calc ((k + 2) * (n - d + 1) * (n - d + 2) + M₀ * d * (n - d + 2) + M₀ * d * (d - 1) ^ 2) *
            b ^ m
        ≤ ((k + 4) * (n - d + 1) * (n - d + 2)) * (Q * (b - d) ^ m) :=
          Nat.mul_le_mul hnum_le hpow
      _ = ((k + 4) * Q) * (n - d + 1) * (n - d + 2) * (b - d) ^ m := by ring
      _ ≤ M₀ * (n - d + 1) * (n - d + 2) * (b - d) ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk4_Q))

/-- Strict slice inequality for the `(k - t)`-difference layer: if `1 ≤ t`, `t < k`,
`distinctDiffThreshold k t ≤ n`, and `M₀ * A ≤ (k + 2) * n.choose (k - t)`, then
`(k + t + 3) * A < (k + t + 2) * (n - t).choose (k - t)`. -/
theorem mul_lt_mul_choose_sub_of_mul_le {n k t A : ℕ} (ht : 1 ≤ t) (htk : t < k)
    (hn : distinctDiffThreshold k t ≤ n)
    (hA : ((k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1))) * A ≤
      (k + 2) * n.choose (k - t)) :
    (k + t + 3) * A < (k + t + 2) * (n - t).choose (k - t) := by
  set d := k - t
  set m := t - 1
  set x := k + t + 1
  set Q := (k + t + 3) ^ m / (k + t + 1) ^ m
  set M₀ := (k + t + 3) * Q
  have hQ1 : 1 ≤ Q := one_le_div_pow_threshold k t
  have hnM : d * M₀ ≤ n := by
    have : distinctDiffThreshold k t = d * M₀ := by
      rw [distinctDiffThreshold_def]
      ring
    omega
  suffices hmain : (k + 2) * n.choose d < Q * (k + t + 2) * (n - t).choose d by
    have hQA : Q * ((k + t + 3) * A) ≤ (k + 2) * n.choose d := by
      calc Q * ((k + t + 3) * A) = M₀ * A := by ring
        _ ≤ (k + 2) * n.choose d := hA
    exact Nat.lt_of_mul_lt_mul_left (hQA.trans_lt (by simpa [Nat.mul_assoc] using hmain))
  rcases eq_or_lt_of_le (show 1 ≤ d by omega) with hd1 | hd2
  · have hk_eq : k = t + 1 := by omega
    rw [← hd1, Nat.choose_one_right, Nat.choose_one_right]
    have hn_ge : 2 * t + 4 ≤ n := by
      have : 1 * ((t + 1 + t + 3) * 1) ≤ d * M₀ :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hQ1)
      omega
    calc (k + 2) * n = (t + 3) * n := by rw [hk_eq]
      _ < 1 * (2 * t + 3) * (n - t) := by
          obtain ⟨r, hr⟩ : ∃ r, n = t + r := ⟨n - t, by omega⟩
          rw [hr, Nat.add_sub_cancel_left]
          nlinarith
      _ ≤ Q * (k + t + 2) * (n - t) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hQ1 (by omega))
  · set b := n - m + 1
    have hM₀_ge : d + 5 ≤ M₀ := by
      calc d + 5 ≤ k + t + 3 := by omega
        _ = (k + t + 3) * 1 := (Nat.mul_one _).symm
        _ ≤ (k + t + 3) * Q := Nat.mul_le_mul_left _ hQ1
    have hdmn : d + m ≤ n := by
      have hm_le : m ≤ M₀ := by
        calc m ≤ k + t + 3 := by omega
          _ = (k + t + 3) * 1 := (Nat.mul_one _).symm
          _ ≤ M₀ := Nat.mul_le_mul_left _ hQ1
      have hdM : 2 * M₀ ≤ d * M₀ := Nat.mul_le_mul_right M₀ hd2
      omega
    have htele : n.choose d * (b - d) ^ m ≤ (n - t + 1).choose d * b ^ m := by
      have h := choose_mul_pow_le_choose_sub_mul_pow hdmn (le_refl m)
      have hnm : n - m = n - t + 1 := by omega
      rw [hnm, show (n - t + 1) + 1 - d = b - d by omega, show (n - t + 1) + 1 = b by omega] at h
      exact h
    have hstep_nt : (n - t + 1).choose d * (n - k + 1) = (n - t).choose d * (n - t + 1) := by
      have h1 : n - t + 1 = (n - t) + 1 := rfl
      have hm_le : m ≤ M₀ := (by omega : m ≤ k + t + 3).trans (Nat.le_mul_of_pos_right _ hQ1)
      have hdM : 2 * M₀ ≤ d * M₀ := Nat.mul_le_mul_right M₀ hd2
      have hk_le_n : k ≤ n := by omega
      have h2 : n - t + 1 - d = n - k + 1 := by omega
      rw [← h2, h1]
      exact choose_succ_mul_sub (n - t) d
    suffices hpow_lt : (k + 2) * (n - t + 1) * b ^ m <
        Q * (k + t + 2) * (n - k + 1) * (b - d) ^ m by
      have hm_le : m ≤ M₀ := (by omega : m ≤ k + t + 3).trans (Nat.le_mul_of_pos_right _ hQ1)
      have hdM : 2 * M₀ ≤ d * M₀ := Nat.mul_le_mul_right M₀ hd2
      have hkn : k ≤ n := by omega
      have hdb : d < b := by omega
      have hpos_nk : 0 < (n - k + 1) * (b - d) ^ m :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hpos_nt : 0 < n - t + 1 := by omega
      have hchoose_pos : 0 < (n - t + 1).choose d := Nat.choose_pos (by omega)
      refine Nat.lt_of_mul_lt_mul_right (a := (n - t + 1) * ((n - k + 1) * (b - d) ^ m)) ?_
      calc (k + 2) * n.choose d * ((n - t + 1) * ((n - k + 1) * (b - d) ^ m))
          = (k + 2) * (n - t + 1) * (n - k + 1) * (n.choose d * (b - d) ^ m) := by ring
        _ ≤ (k + 2) * (n - t + 1) * (n - k + 1) * ((n - t + 1).choose d * b ^ m) :=
              Nat.mul_le_mul_left _ htele
        _ = ((n - t + 1).choose d * (n - k + 1)) * ((k + 2) * (n - t + 1) * b ^ m) := by ring
        _ < ((n - t + 1).choose d * (n - k + 1)) *
              (Q * (k + t + 2) * (n - k + 1) * (b - d) ^ m) :=
              Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.mul_pos hchoose_pos (by omega))
        _ = Q * (k + t + 2) * ((n - t + 1).choose d * (n - k + 1)) *
              ((n - k + 1) * (b - d) ^ m) := by ring
        _ = Q * (k + t + 2) * ((n - t).choose d * (n - t + 1)) *
              ((n - k + 1) * (b - d) ^ m) := by rw [hstep_nt]
        _ = Q * (k + t + 2) * (n - t).choose d *
              ((n - t + 1) * ((n - k + 1) * (b - d) ^ m)) := by ring
    rcases lt_or_ge Q 2 with hQ_lt | hQ_ge
    · have hQ_eq : Q = 1 := by omega
      rw [hQ_eq, Nat.one_mul]
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · have ht1 : t = 1 := by omega
        subst ht1
        simp only [hm0, pow_zero, Nat.mul_one]
        have hn_ge : (k - 1) * (k + 4) ≤ n := by simpa using hn
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
        rw [show k' + 3 - 1 = k' + 2 by omega] at hn_ge
        have hk_mul : (k' + 2) * (k' + 3 + 4) =
            (k' + 3) + (k' ^ 2 + 8 * k' + 11) := by ring
        obtain ⟨r, hr⟩ : ∃ r, n = (k' + 3) + r := ⟨n - (k' + 3), by omega⟩
        obtain ⟨s, rfl⟩ : ∃ s, r = (k' ^ 2 + 8 * k' + 11) + s :=
          ⟨r - (k' ^ 2 + 8 * k' + 11), by omega⟩
        have hid : ((k' + 3) + 1 + 2) * ((k' ^ 2 + 8 * k' + 11 + s) + 1) =
            ((k' + 3) + 2) * ((k' + 3) + (k' ^ 2 + 8 * k' + 11 + s)) + (k' + s + 2) := by ring
        have hlt_sub : ((k' + 3) + 2) * ((k' + 3) + (k' ^ 2 + 8 * k' + 11 + s)) <
            ((k' + 3) + 1 + 2) * ((k' ^ 2 + 8 * k' + 11 + s) + 1) := by omega
        rw [hr, show k' + 3 + (k' ^ 2 + 8 * k' + 11 + s) - 1 + 1 =
            k' + 3 + (k' ^ 2 + 8 * k' + 11 + s) by omega,
          show k' + 3 + (k' ^ 2 + 8 * k' + 11 + s) - (k' + 3) + 1 =
            (k' ^ 2 + 8 * k' + 11 + s) + 1 by omega]
        exact hlt_sub
      · set n₀ := d * M₀
        set b₀ := n₀ - m + 1
        have hM₀_eq : M₀ = d + 2 * m + 5 := by
          change (k + t + 3) * Q = d + 2 * m + 5; rw [hQ_eq, Nat.mul_one]; omega
        have hm_le_M : m ≤ M₀ := by rw [hM₀_eq]; omega
        have hdM : 2 * M₀ ≤ d * M₀ := Nat.mul_le_mul_right M₀ hd2
        have hnk0 : k ≤ n₀ := by omega
        have hdb0 : d < b₀ := by omega
        have hmono1 : (n - t + 1) * (n₀ - k + 1) ≤ (n₀ - t + 1) * (n - k + 1) := by
          obtain ⟨s, hs⟩ : ∃ s, n = n₀ + s := ⟨n - n₀, by omega⟩
          obtain ⟨c, hc⟩ : ∃ c, n₀ - k + 1 = c := ⟨n₀ - k + 1, rfl⟩
          rw [hc, show n - k + 1 = c + s by omega, show n₀ - t + 1 = c + d by omega,
            show n - t + 1 = c + d + s by omega]
          have hpoly : (c + d) * (c + s) = (c + d + s) * c + d * s := by ring
          omega
        have hmono2 : b ^ m * (b₀ - d) ^ m ≤ b₀ ^ m * (b - d) ^ m := by
          have hb_step : b * (b₀ - d) ≤ b₀ * (b - d) := by
            obtain ⟨s, hs⟩ : ∃ s, n = n₀ + s := ⟨n - n₀, by omega⟩
            obtain ⟨c, hc⟩ : ∃ c, b₀ - d = c := ⟨b₀ - d, rfl⟩
            rw [hc, show b₀ = c + d by omega,
              show b - d = c + s by change n - m + 1 - d = _; omega,
              show b = c + d + s by change n - m + 1 = _; omega]
            have hpoly : (c + d) * (c + s) = (c + d + s) * c + d * s := by ring
            omega
          calc b ^ m * (b₀ - d) ^ m = (b * (b₀ - d)) ^ m := (mul_pow _ _ m).symm
            _ ≤ (b₀ * (b - d)) ^ m := Nat.pow_le_pow_left hb_step m
            _ = b₀ ^ m * (b - d) ^ m := mul_pow _ _ m
        suffices hn0_lt : (k + 2) * (n₀ - t + 1) * b₀ ^ m <
            (k + t + 2) * (n₀ - k + 1) * (b₀ - d) ^ m by
          have hpos0 : 0 < (n₀ - k + 1) * (b₀ - d) ^ m :=
            Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          refine Nat.lt_of_mul_lt_mul_right (a := (n₀ - k + 1) * (b₀ - d) ^ m) ?_
          calc (k + 2) * (n - t + 1) * b ^ m * ((n₀ - k + 1) * (b₀ - d) ^ m)
              = (k + 2) * ((n - t + 1) * (n₀ - k + 1)) * (b ^ m * (b₀ - d) ^ m) := by ring
            _ ≤ (k + 2) * ((n₀ - t + 1) * (n - k + 1)) * (b₀ ^ m * (b - d) ^ m) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ hmono1) hmono2
            _ = ((k + 2) * (n₀ - t + 1) * b₀ ^ m) * ((n - k + 1) * (b - d) ^ m) := by ring
            _ < ((k + t + 2) * (n₀ - k + 1) * (b₀ - d) ^ m) * ((n - k + 1) * (b - d) ^ m) :=
                  Nat.mul_lt_mul_of_pos_right hn0_lt
                    (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
            _ = (k + t + 2) * (n - k + 1) * (b - d) ^ m * ((n₀ - k + 1) * (b₀ - d) ^ m) := by
                  ring
        have hlt_pow : (d + 2 * m + 5) ^ m < 2 * (d + 2 * m + 3) ^ m := by
          have hkt3 : k + t + 3 = d + 2 * m + 5 := by omega
          have hkt1 : k + t + 1 = d + 2 * m + 3 := by omega
          by_contra hge
          push Not at hge
          have hQ2 : 2 ≤ Q := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr
            (by rw [hkt3, hkt1]; exact hge)
          omega
        have hm_bound := two_mul_le_three_mul_sub_add_twelve hd2 hlt_pow
        obtain ⟨mp, hmp⟩ : ∃ mp, m = mp + 1 := ⟨m - 1, by omega⟩
        obtain ⟨d0, hd0⟩ : ∃ d0, d = d0 + 2 := ⟨d - 2, by omega⟩
        have hmpd_b0 : mp * d ≤ b₀ := by
          have hid : (d0 + 2) * (d0 + 2 * (mp + 1) + 7) =
              (mp * (d0 + 2) + (mp + 1)) + (d0 ^ 2 + d0 * mp + 11 * d0 + mp + 17) := by
            ring
          have hn0_eq : n₀ = (d0 + 2) * (d0 + 2 * (mp + 1) + 7) := by
            rw [show n₀ = d * M₀ from rfl, hd0, hM₀_eq, hmp]
            rw [show d + 2 * (mp + 1) + 5 = d0 + 2 * (mp + 1) + 7 by omega]
          have hmpd_eq : mp * d = mp * (d0 + 2) := by rw [hd0]
          have h1 : mp * d + m ≤ n₀ := by
            rw [hn0_eq, hmpd_eq, hmp, hid]
            exact Nat.le_add_right _ _
          change _ ≤ n₀ - m + 1; omega
        have hbern0 := bernoulli_sub_mul_pow_le hmpd_b0
        have hpow_split : (b₀ - d) * (b₀ - mp * d) * b₀ ^ m ≤ b₀ ^ 2 * (b₀ - d) ^ m := by
          rw [hmp, pow_succ', pow_succ' (b₀ - d) mp]
          calc (b₀ - d) * (b₀ - mp * d) * (b₀ * b₀ ^ mp)
              = ((b₀ - d) * b₀) * ((b₀ - mp * d) * b₀ ^ mp) := by ring
            _ ≤ ((b₀ - d) * b₀) * (b₀ * (b₀ - d) ^ mp) := Nat.mul_le_mul_left _ hbern0
            _ = b₀ ^ 2 * ((b₀ - d) * (b₀ - d) ^ mp) := by ring
        suffices hpoly_lt : (k + 2) * (n₀ - t + 1) * b₀ ^ 2 <
            (k + t + 2) * (n₀ - k + 1) * (b₀ - d) * (b₀ - mp * d) by
          refine Nat.lt_of_mul_lt_mul_left (a := b₀ ^ 2) ?_
          calc b₀ ^ 2 * ((k + 2) * (n₀ - t + 1) * b₀ ^ m)
              = ((k + 2) * (n₀ - t + 1) * b₀ ^ 2) * b₀ ^ m := by ring
            _ < ((k + t + 2) * (n₀ - k + 1) * (b₀ - d) * (b₀ - mp * d)) * b₀ ^ m :=
                  Nat.mul_lt_mul_of_pos_right hpoly_lt (Nat.pow_pos (by omega))
            _ = (k + t + 2) * (n₀ - k + 1) * ((b₀ - d) * (b₀ - mp * d) * b₀ ^ m) := by ring
            _ ≤ (k + t + 2) * (n₀ - k + 1) * (b₀ ^ 2 * (b₀ - d) ^ m) :=
                  Nat.mul_le_mul_left _ hpow_split
            _ = b₀ ^ 2 * ((k + t + 2) * (n₀ - k + 1) * (b₀ - d) ^ m) := by ring
        obtain ⟨u, hu⟩ : ∃ u, 3 * d0 + 10 = 2 * mp + u := ⟨3 * d0 + 10 - 2 * mp, by omega⟩
        have hcore := int_poly_core_lt d0 mp u hu
        have hn0_eq : (d0 + 2) * (d0 + 2 * (mp + 1) + 7) = n₀ := by
          rw [show n₀ = d * M₀ from rfl, hd0, hM₀_eq, hmp]
          rw [show d + 2 * (mp + 1) + 5 = d0 + 2 * (mp + 1) + 7 by omega]
        rw [show d0 + mp + 6 = k + 2 by omega, show d0 + 2 * mp + 8 = k + t + 2 by omega,
          hn0_eq, show mp + 2 = t by omega, show d0 + mp + 4 = k by omega,
          show mp + 1 = m by omega, ← hd0] at hcore
        simpa only [show n₀ - m + 1 = b₀ from rfl] using hcore
    · -- Case `2 ≤ Q`
      have hkt3 : k + t + 3 = d + 2 * m + 5 := by omega
      have hkt1 : k + t + 1 = d + 2 * m + 3 := by omega
      have hQ' : 2 ≤ (d + 2 * m + 5) ^ m / (d + 2 * m + 3) ^ m := by rwa [← hkt3, ← hkt1]
      have hn' : d * (d + 2 * m + 5) * ((d + 2 * m + 5) ^ m / (d + 2 * m + 3) ^ m) ≤ n := by
        rw [← hkt3, ← hkt1, Nat.mul_assoc]
        exact hnM
      have hpow := pow_le_div_pow_mul_pow_sub (by omega) hQ' hn'
      rw [← hkt3, ← hkt1] at hpow
      have hlin : (k + 2) * (n - t + 1) < (k + t + 2) * (n - k + 1) := by
        have hn2 : 2 * d * (k + t + 3) ≤ n := by
          calc 2 * d * (k + t + 3) = d * (k + t + 3) * 2 := by ring
            _ ≤ d * (k + t + 3) * Q := Nat.mul_le_mul_left _ hQ_ge
            _ = d * M₀ := by ring
            _ ≤ n := hnM
        obtain ⟨r, hr⟩ : ∃ r, n = k + r := ⟨n - k, by
          have hdM : 2 * M₀ ≤ d * M₀ := Nat.mul_le_mul_right M₀ hd2
          have h1 : k ≤ k + t + 3 := by omega
          have h2 : k + t + 3 ≤ M₀ := Nat.le_mul_of_pos_right _ hQ1
          omega⟩
        rw [hr, show k + r - k + 1 = r + 1 by omega, show k + r - t + 1 = d + r + 1 by omega]
        have hr_gt : (k + 2) * d < t * (r + 1) := by
          have hk_lt_2d : k + (k + 2) * d < 2 * d * (k + t + 3) := by
            obtain ⟨d0, hd0⟩ : ∃ d0, d = d0 + 2 := ⟨d - 2, by omega⟩
            have hid : 2 * (d0 + 2) * (k + t + 3) =
                (k + (k + 2) * (d0 + 2)) + (d0 * k + (d0 + 2) * (2 * t + 4) + k) := by ring
            rw [hd0]
            omega
          have hgt_r : (k + 2) * d < r := by omega
          exact hgt_r.trans_le ((Nat.le_succ r).trans (Nat.le_mul_of_pos_left (r + 1) ht))
        have hlin_gap : (k + t + 2) * (r + 1) =
            (k + 2) * (d + r + 1) + (t * (r + 1) - (k + 2) * d) := by
          have : (k + 2) * d ≤ t * (r + 1) := hr_gt.le
          zify [this]; ring
        omega
      have hpos_bd : 0 < Q * (b - d) ^ m := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      calc (k + 2) * (n - t + 1) * b ^ m
          ≤ (k + 2) * (n - t + 1) * (Q * (b - d) ^ m) := Nat.mul_le_mul_left _ hpow
        _ < (k + t + 2) * (n - k + 1) * (Q * (b - d) ^ m) :=
              Nat.mul_lt_mul_of_pos_right hlin hpos_bd
        _ = Q * (k + t + 2) * (n - k + 1) * (b - d) ^ m := by ring

/-- Combined slice-and-tail binomial inequality: if `1 ≤ t`, `t + 2 ≤ k`,
`distinctDiffThreshold k t ≤ n`, and `M₀ * A ≤ (k + 2) * n.choose (k - t)`, then
`A + ∑ ℓ ∈ range (k - t), n.choose ℓ ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ`. -/
theorem add_sum_choose_le_sum_choose_sub_of_mul_le {n k t A : ℕ} (ht : 1 ≤ t) (hkt : t + 2 ≤ k)
    (hn : distinctDiffThreshold k t ≤ n)
    (hA : ((k + t + 3) * ((k + t + 3) ^ (t - 1) / (k + t + 1) ^ (t - 1))) * A ≤
      (k + 2) * n.choose (k - t)) :
    A + ∑ ℓ ∈ range (k - t), n.choose ℓ ≤ ∑ ℓ ∈ range (k - t + 1), (n - t).choose ℓ := by
  set d := k - t
  set m := t - 1
  set Q := (k + t + 3) ^ m / (k + t + 1) ^ m
  set M₀ := (k + t + 3) * Q
  set b := n - m + 1
  have hQ1 : 1 ≤ Q := one_le_div_pow_threshold k t
  have hnM : d * M₀ ≤ n := by
    have : distinctDiffThreshold k t = d * M₀ := by
      rw [distinctDiffThreshold_def]
      ring
    omega
  have hd2 : 2 ≤ d := by omega
  have hM₀_ge : d + 5 ≤ M₀ := by
    calc d + 5 ≤ k + t + 3 := by omega
      _ = (k + t + 3) * 1 := (Nat.mul_one _).symm
      _ ≤ (k + t + 3) * Q := Nat.mul_le_mul_left _ hQ1
  have hn_ge : 2 * (d + 5) ≤ n := (Nat.mul_le_mul hd2 hM₀_ge).trans hnM
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hstepA : ∑ ℓ ∈ range d, n.choose ℓ ≤ n.choose (d - 1) + (d - 1) * n.choose (d - 2) := by
    rw [hd', show d' + 2 - 1 = d' + 1 by omega, show d' + 2 - 2 = d' by omega, sum_range_succ]
    have htail : ∑ ℓ ∈ range (d' + 1), n.choose ℓ ≤ (d' + 1) * n.choose d' := by
      calc ∑ ℓ ∈ range (d' + 1), n.choose ℓ
          ≤ ∑ _ℓ ∈ range (d' + 1), n.choose d' := by
            refine sum_le_sum fun ℓ hℓ ↦ choose_le_choose_of_two_mul_le ?_ ?_
            · have := mem_range.mp hℓ
              omega
            · omega
        _ = (d' + 1) * n.choose d' := by simp
    omega
  have hstepB : (n - t + 1).choose d ≤ ∑ ℓ ∈ range (d + 1), (n - t).choose ℓ := by
    rw [hd', sum_range_succ, sum_range_succ]
    have hpascal : (n - t + 1).choose (d' + 2) =
        (n - t).choose (d' + 1) + (n - t).choose (d' + 2) :=
      Nat.choose_succ_succ (n - t) (d' + 1)
    omega
  suffices hmid : A + n.choose (d - 1) + (d - 1) * n.choose (d - 2) ≤ (n - t + 1).choose d by
    omega
  set den := M₀ * (n - d + 1) * (n - d + 2)
  set num := (k + 2) * (n - d + 1) * (n - d + 2) + M₀ * d * (n - d + 2) + M₀ * d * (d - 1) ^ 2
  have habs1 : (n - d + 1) * n.choose (d - 1) = d * n.choose d := by
    rw [hd', show d' + 2 - 1 = d' + 1 by omega, show n - (d' + 2) + 1 = n - (d' + 1) by omega]
    have h := Nat.choose_succ_right_eq n (d' + 1)
    linarith
  have habs2 : (n - d + 2) * (n - d + 1) * n.choose (d - 2) = d * (d - 1) * n.choose d := by
    rw [hd', show d' + 2 - 1 = d' + 1 by omega, show d' + 2 - 2 = d' by omega,
      show n - (d' + 2) + 2 = n - d' by omega, show n - (d' + 2) + 1 = n - (d' + 1) by omega]
    have h1 := Nat.choose_succ_right_eq n d'
    have h2 := Nat.choose_succ_right_eq n (d' + 1)
    calc (n - d') * (n - (d' + 1)) * n.choose d'
        = (n - (d' + 1)) * (n.choose d' * (n - d')) := by ring
      _ = (n - (d' + 1)) * (n.choose (d' + 1) * (d' + 1)) := by rw [← h1]
      _ = (n.choose (d' + 1) * (n - (d' + 1))) * (d' + 1) := by ring
      _ = (n.choose (d' + 2) * (d' + 2)) * (d' + 1) := by rw [← h2]
      _ = (d' + 2) * (d' + 1) * n.choose (d' + 2) := by ring
  have hstepC : den * (A + n.choose (d - 1) + (d - 1) * n.choose (d - 2)) ≤
      num * n.choose d := by
    have htA : den * A ≤ (k + 2) * (n - d + 1) * (n - d + 2) * n.choose d := by
      calc den * A = (M₀ * A) * ((n - d + 1) * (n - d + 2)) := by ring
        _ ≤ ((k + 2) * n.choose d) * ((n - d + 1) * (n - d + 2)) :=
            Nat.mul_le_mul_right _ hA
        _ = (k + 2) * (n - d + 1) * (n - d + 2) * n.choose d := by ring
    have ht1 : den * n.choose (d - 1) = M₀ * d * (n - d + 2) * n.choose d := by
      calc den * n.choose (d - 1) = M₀ * (n - d + 2) * ((n - d + 1) * n.choose (d - 1)) := by ring
        _ = M₀ * (n - d + 2) * (d * n.choose d) := by rw [habs1]
        _ = M₀ * d * (n - d + 2) * n.choose d := by ring
    have ht2 : den * ((d - 1) * n.choose (d - 2)) = M₀ * d * (d - 1) ^ 2 * n.choose d := by
      calc den * ((d - 1) * n.choose (d - 2))
          = M₀ * (d - 1) * ((n - d + 2) * (n - d + 1) * n.choose (d - 2)) := by ring
        _ = M₀ * (d - 1) * (d * (d - 1) * n.choose d) := by rw [habs2]
        _ = M₀ * d * (d - 1) ^ 2 * n.choose d := by ring
    have htA' : den * A ≤ (k + 2) * (n - d + 1) * (n - d + 2) * n.choose d := htA
    have ht1' : den * n.choose (d - 1) = M₀ * d * (n - d + 2) * n.choose d := ht1
    have ht2' : den * ((d - 1) * n.choose (d - 2)) = M₀ * d * (d - 1) ^ 2 * n.choose d := ht2
    calc den * (A + n.choose (d - 1) + (d - 1) * n.choose (d - 2))
        = den * A + den * n.choose (d - 1) + den * ((d - 1) * n.choose (d - 2)) := by ring
      _ ≤ (k + 2) * (n - d + 1) * (n - d + 2) * n.choose d +
            M₀ * d * (n - d + 2) * n.choose d + M₀ * d * (d - 1) ^ 2 * n.choose d :=
          Nat.add_le_add (Nat.add_le_add htA' ht1'.le) ht2'.le
      _ = num * n.choose d := by ring
  have hdmn : d + m ≤ n := by
    have hm_le : m ≤ M₀ := by
      calc m ≤ k + t + 3 := by omega
        _ = (k + t + 3) * 1 := (Nat.mul_one _).symm
        _ ≤ M₀ := Nat.mul_le_mul_left _ hQ1
    have hdM : 2 * M₀ ≤ d * M₀ := Nat.mul_le_mul_right M₀ hd2
    omega
  have hstepD : n.choose d * (b - d) ^ m ≤ (n - t + 1).choose d * b ^ m := by
    have h := choose_mul_pow_le_choose_sub_mul_pow hdmn (le_refl m)
    have hnm : n - m = n - t + 1 := by omega
    have hsub1 : (n - t + 1) + 1 - d = b - d := by omega
    have hsub2 : (n - t + 1) + 1 = b := by omega
    rw [hnm, hsub1, hsub2] at h
    exact h
  have hstepE : num * b ^ m ≤ den * (b - d) ^ m := num_mul_pow_le_den_mul_pow ht hkt hn
  have hpos_den_bd : 0 < den * (b - d) ^ m :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (Nat.pow_pos (by omega))
  refine Nat.le_of_mul_le_mul_left ?_ hpos_den_bd
  calc (den * (b - d) ^ m) * (A + n.choose (d - 1) + (d - 1) * n.choose (d - 2))
      = (den * (A + n.choose (d - 1) + (d - 1) * n.choose (d - 2))) * (b - d) ^ m := by ring
    _ ≤ (num * n.choose d) * (b - d) ^ m := Nat.mul_le_mul_right _ hstepC
    _ = num * (n.choose d * (b - d) ^ m) := by ring
    _ ≤ num * ((n - t + 1).choose d * b ^ m) := Nat.mul_le_mul_left _ hstepD
    _ = (n - t + 1).choose d * (num * b ^ m) := by ring
    _ ≤ (n - t + 1).choose d * (den * (b - d) ^ m) := Nat.mul_le_mul_left _ hstepE
    _ = (den * (b - d) ^ m) * (n - t + 1).choose d := by ring

end SliceArithmetic

end Papers.arxiv_2211_04081
