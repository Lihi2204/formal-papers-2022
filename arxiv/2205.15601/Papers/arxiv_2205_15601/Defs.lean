/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Murakami, Yohei Tachiya, "Linear
   independence of certain numbers in the base-$b$ number system", arXiv:2205.15601,
   https://arxiv.org/abs/2205.15601. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Lacunary Base-$b$ Series and Sparse Digit Functions

This module defines the lacunary power series $f_{i,j}(z) = \sum_{n \in S} a(n) z^{in^j}$ and
their base-$b$ real specializations $\sum_{n \in S} a(n) / b^{in^j}$, together with the sparse
digit sequence $e(m)$ supported on $\{i k^j : k \in S\}$, convergence on $|z| < 1$ for bounded
integer coefficients, and the series-to-digit expansion over $\mathbb{N}$.

## Main declarations

* `Papers.arxiv_2205_15601.lacunaryPowerSeries`,
  `Papers.arxiv_2205_15601.lacunaryPowerSeries_def`,
  `Papers.arxiv_2205_15601.summable_lacunaryPowerSeries`: lacunary power series and absolute
  convergence on the open unit disk.
* `Papers.arxiv_2205_15601.lacunaryDigit`, `Papers.arxiv_2205_15601.lacunaryDigit_def`,
  `Papers.arxiv_2205_15601.lacunaryDigit_mul_pow`,
  `Papers.arxiv_2205_15601.lacunaryDigit_eq_zero_of_forall_ne`,
  `Papers.arxiv_2205_15601.lacunaryDigit_zero`,
  `Papers.arxiv_2205_15601.abs_lacunaryDigit_le`: sparse digit sequence supported on
  `{i * k ^ j | k ∈ S}`.
* `Papers.arxiv_2205_15601.lacunaryBaseSeries`,
  `Papers.arxiv_2205_15601.lacunaryBaseSeries_def`,
  `Papers.arxiv_2205_15601.ofReal_lacunaryBaseSeries`,
  `Papers.arxiv_2205_15601.summable_lacunaryBaseSeries`,
  `Papers.arxiv_2205_15601.summable_lacunaryDigit_div_pow`,
  `Papers.arxiv_2205_15601.lacunaryBaseSeries_eq_tsum_lacunaryDigit`: real base-$b$ lacunary
  series, complex evaluation at `1 / b`, summability, and expansion over `ℕ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_15601

private lemma le_mul_pow_self {i j n : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : n ≤ i * n ^ j := by
  cases n with
  | zero => simp
  | succ m =>
    have hpow : m + 1 ≤ (m + 1) ^ j := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos m) hj
    exact hpow.trans (Nat.le_mul_of_pos_left ((m + 1) ^ j) hi)

private lemma injective_mul_pow {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Function.Injective (fun k : ℕ ↦ i * k ^ j) := by
  intro k₁ k₂ h
  have hkpow : k₁ ^ j = k₂ ^ j := Nat.mul_left_cancel hi h
  exact Nat.pow_left_injective (by omega : j ≠ 0) hkpow

/-- The lacunary power series $\sum_{n \in S} a(n) z^{i n^j}$. -/
@[expose] def lacunaryPowerSeries (S : Set ℕ) (a : ℕ → ℤ) (i j : ℕ) (z : ℂ) : ℂ :=
  ∑' n : S, (a n : ℂ) * z ^ (i * (n : ℕ) ^ j)

/-- Definitional unfolding of `lacunaryPowerSeries`. -/
lemma lacunaryPowerSeries_def (S : Set ℕ) (a : ℕ → ℤ) (i j : ℕ) (z : ℂ) :
    lacunaryPowerSeries S a i j z = ∑' n : S, (a n : ℂ) * z ^ (i * (n : ℕ) ^ j) := rfl

/-- Absolute summability of `lacunaryPowerSeries` on the open unit disk `‖z‖ < 1`
when `1 ≤ i`, `1 ≤ j`, and `a` is bounded on `S`. -/
theorem summable_lacunaryPowerSeries {S : Set ℕ} {a : ℕ → ℤ} {i j C : ℕ} (hi : 1 ≤ i)
    (hj : 1 ≤ j) (ha : ∀ n ∈ S, |a n| ≤ (C : ℤ)) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : S ↦ (a n : ℂ) * z ^ (i * (n : ℕ) ^ j) := by
  have hgeom : Summable fun n : ℕ ↦ (C : ℝ) * ‖z‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (C : ℝ)
  refine Summable.of_norm_bounded (hgeom.subtype (· ∈ S)) fun n ↦ ?_
  have han : (|a n.1| : ℝ) ≤ (C : ℝ) := by exact_mod_cast ha n.1 n.2
  have hexp : n.1 ≤ i * n.1 ^ j := le_mul_pow_self hi hj
  have hpow : ‖z‖ ^ (i * n.1 ^ j) ≤ ‖z‖ ^ n.1 :=
    pow_le_pow_of_le_one (norm_nonneg z) hz.le hexp
  calc ‖(a n.1 : ℂ) * z ^ (i * n.1 ^ j)‖
      = (|(a n.1 : ℤ)| : ℝ) * ‖z‖ ^ (i * n.1 ^ j) := by
        rw [norm_mul, norm_pow, Complex.norm_intCast]
    _ ≤ (C : ℝ) * ‖z‖ ^ n.1 :=
        mul_le_mul han hpow (pow_nonneg (norm_nonneg z) _) (Nat.cast_nonneg C)

/-- The sparse integer coefficient sequence supported on exponents `i * k ^ j` (`k ∈ S`). -/
@[expose] def lacunaryDigit (S : Set ℕ) (a : ℕ → ℤ) (i j n : ℕ) : ℤ :=
  by classical exact if h : ∃ k ∈ S, i * k ^ j = n then a h.choose else 0

/-- Definitional unfolding of `lacunaryDigit`. -/
lemma lacunaryDigit_def (S : Set ℕ) (a : ℕ → ℤ) (i j n : ℕ) :
    lacunaryDigit S a i j n =
      by classical exact if h : ∃ k ∈ S, i * k ^ j = n then a h.choose else 0 := rfl

/-- At an exponent `i * k ^ j` with `k ∈ S` (`1 ≤ i`, `1 ≤ j`), `lacunaryDigit` recovers `a k`. -/
@[simp]
theorem lacunaryDigit_mul_pow {S : Set ℕ} {a : ℕ → ℤ} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {k : ℕ} (hk : k ∈ S) : lacunaryDigit S a i j (i * k ^ j) = a k := by
  classical
  have hex : ∃ k' ∈ S, i * k' ^ j = i * k ^ j := ⟨k, hk, rfl⟩
  simp only [lacunaryDigit_def, hex, ↓reduceDIte]
  congr 1
  exact injective_mul_pow hi hj hex.choose_spec.2

/-- When `n` is not of the form `i * k ^ j` for any `k ∈ S`, `lacunaryDigit` vanishes. -/
theorem lacunaryDigit_eq_zero_of_forall_ne {S : Set ℕ} {a : ℕ → ℤ} {i j n : ℕ}
    (h : ∀ k ∈ S, i * k ^ j ≠ n) : lacunaryDigit S a i j n = 0 := by
  classical
  have hnot : ¬ ∃ k ∈ S, i * k ^ j = n := by
    rintro ⟨k, hk, hEq⟩
    exact h k hk hEq
  simp only [lacunaryDigit_def, hnot, ↓reduceDIte]

/-- When `1 ≤ i` and `S ⊆ Set.Ici 1`, the index-`0` digit vanishes. -/
@[simp]
theorem lacunaryDigit_zero {S : Set ℕ} {a : ℕ → ℤ} {i j : ℕ} (hi : 1 ≤ i)
    (hS : S ⊆ Set.Ici 1) : lacunaryDigit S a i j 0 = 0 := by
  refine lacunaryDigit_eq_zero_of_forall_ne fun k hk ↦ ?_
  have hk1 : 1 ≤ k := hS hk
  have hpow : 1 ≤ k ^ j := Nat.one_le_pow j k hk1
  have hpos : 0 < i * k ^ j := Nat.mul_pos hi hpow
  exact hpos.ne'

/-- Uniform bound on `lacunaryDigit` inherited from a uniform bound on `a` over `S`. -/
theorem abs_lacunaryDigit_le {S : Set ℕ} {a : ℕ → ℤ} {i j n C : ℕ}
    (ha : ∀ k ∈ S, |a k| ≤ (C : ℤ)) : |lacunaryDigit S a i j n| ≤ (C : ℤ) := by
  classical
  rw [lacunaryDigit_def]
  split_ifs with h
  · exact ha h.choose h.choose_spec.1
  · simp

/-- The base-$b$ lacunary real series $\sum_{n \in S} a(n) / b^{i n^j}$. -/
@[expose] def lacunaryBaseSeries (b : ℕ) (S : Set ℕ) (a : ℕ → ℤ) (i j : ℕ) : ℝ :=
  ∑' n : S, (a n : ℝ) / (b : ℝ) ^ (i * (n : ℕ) ^ j)

/-- Definitional unfolding of `lacunaryBaseSeries`. -/
lemma lacunaryBaseSeries_def (b : ℕ) (S : Set ℕ) (a : ℕ → ℤ) (i j : ℕ) :
    lacunaryBaseSeries b S a i j = ∑' n : S, (a n : ℝ) / (b : ℝ) ^ (i * (n : ℕ) ^ j) := rfl

/-- Complex coercion of `lacunaryBaseSeries b S a i j` equals
`lacunaryPowerSeries S a i j ((b : ℂ)⁻¹)`. -/
theorem ofReal_lacunaryBaseSeries (b : ℕ) (S : Set ℕ) (a : ℕ → ℤ) (i j : ℕ) :
    (lacunaryBaseSeries b S a i j : ℂ) = lacunaryPowerSeries S a i j ((b : ℂ)⁻¹) := by
  rw [lacunaryBaseSeries_def, lacunaryPowerSeries_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  rw [inv_pow, div_eq_mul_inv]

/-- Summability of `lacunaryBaseSeries` when `2 ≤ b`, `1 ≤ i`, `1 ≤ j`, and `a` is bounded on
`S`. -/
theorem summable_lacunaryBaseSeries {b : ℕ} {S : Set ℕ} {a : ℕ → ℤ} {i j C : ℕ}
    (hb : 2 ≤ b) (hi : 1 ≤ i) (hj : 1 ≤ j) (ha : ∀ n ∈ S, |a n| ≤ (C : ℤ)) :
    Summable fun n : S ↦ (a n : ℝ) / (b : ℝ) ^ (i * (n : ℕ) ^ j) := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hinv_nn : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb_gt
  have hgeom : Summable fun n : ℕ ↦ (C : ℝ) * ((b : ℝ)⁻¹) ^ n :=
    (summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left (C : ℝ)
  refine Summable.of_norm_bounded (hgeom.subtype (· ∈ S)) fun n ↦ ?_
  have han : (|a n.1| : ℝ) ≤ (C : ℝ) := by exact_mod_cast ha n.1 n.2
  have hexp : n.1 ≤ i * n.1 ^ j := le_mul_pow_self hi hj
  have hpow : ((b : ℝ)⁻¹) ^ (i * n.1 ^ j) ≤ ((b : ℝ)⁻¹) ^ n.1 :=
    pow_le_pow_of_le_one hinv_nn hinv_lt.le hexp
  calc ‖(a n.1 : ℝ) / (b : ℝ) ^ (i * n.1 ^ j)‖
      = (|(a n.1 : ℤ)| : ℝ) * ((b : ℝ)⁻¹) ^ (i * n.1 ^ j) := by
        rw [div_eq_mul_inv, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
          abs_of_nonneg (a := (b : ℝ)) (Nat.cast_nonneg b), ← inv_pow, ← Int.cast_abs]
    _ ≤ (C : ℝ) * ((b : ℝ)⁻¹) ^ n.1 :=
        mul_le_mul han hpow (pow_nonneg hinv_nn _) (Nat.cast_nonneg C)

/-- Summability of the dense digit power series `∑' n, lacunaryDigit S a i j n / b ^ n` when
`2 ≤ b` and `a` is bounded on `S`. -/
theorem summable_lacunaryDigit_div_pow {b : ℕ} {S : Set ℕ} {a : ℕ → ℤ} {i j C : ℕ}
    (hb : 2 ≤ b) (ha : ∀ n ∈ S, |a n| ≤ (C : ℤ)) :
    Summable fun n : ℕ ↦ (lacunaryDigit S a i j n : ℝ) / (b : ℝ) ^ n := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hinv_nn : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb_gt
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hinv_nn hinv_lt).mul_left (C : ℝ)) fun n ↦ ?_
  have hdig : (|lacunaryDigit S a i j n| : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast abs_lacunaryDigit_le ha
  calc ‖(lacunaryDigit S a i j n : ℝ) / (b : ℝ) ^ n‖
      = (|lacunaryDigit S a i j n| : ℝ) * ((b : ℝ)⁻¹) ^ n := by
        rw [div_eq_mul_inv, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow,
          abs_of_nonneg (a := (b : ℝ)) (Nat.cast_nonneg b), ← inv_pow, ← Int.cast_abs]
    _ ≤ (C : ℝ) * ((b : ℝ)⁻¹) ^ n :=
        mul_le_mul_of_nonneg_right hdig (pow_nonneg hinv_nn n)

/-- Rewriting `lacunaryBaseSeries b S a i j` as a dense power series in `1 / b` with
coefficients `lacunaryDigit S a i j n`. -/
theorem lacunaryBaseSeries_eq_tsum_lacunaryDigit (b : ℕ) (S : Set ℕ) (a : ℕ → ℤ) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    lacunaryBaseSeries b S a i j =
      ∑' n : ℕ, (lacunaryDigit S a i j n : ℝ) / (b : ℝ) ^ n := by
  let φ : S → ℕ := fun k ↦ i * k.1 ^ j
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦
    Subtype.ext (injective_mul_pow hi hj h)
  have hsupp :
      Function.support (fun n : ℕ ↦ (lacunaryDigit S a i j n : ℝ) / (b : ℝ) ^ n) ⊆
        Set.range φ := by
    intro n hn
    by_contra hnot
    have hfor : ∀ k ∈ S, i * k ^ j ≠ n := fun k hk hEq ↦ hnot ⟨⟨k, hk⟩, hEq⟩
    simp [Function.mem_support, lacunaryDigit_eq_zero_of_forall_ne hfor] at hn
  rw [lacunaryBaseSeries_def, ← hφ_inj.tsum_eq hsupp]
  refine tsum_congr fun k ↦ ?_
  dsimp only [φ]
  rw [lacunaryDigit_mul_pow hi hj k.2]

end Papers.arxiv_2205_15601

end
