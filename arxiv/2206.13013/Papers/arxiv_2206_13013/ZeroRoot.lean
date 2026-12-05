/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, David A. Ross,
   "Continuity of the roots of a polynomial", arXiv:2206.13013 (v3),
   https://arxiv.org/abs/2206.13013. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13013.Defs

/-!
# Continuity of Roots for Polynomials with Only the Zero Root

This module proves the continuity of roots for polynomials of the form $a z^n$ ($a \neq 0$) over a
normed field: every polynomial of degree at most $n$ whose coefficients are sufficiently close to
those of $a z^n$ still has degree $n$, and all of its roots lie in the open ball of radius
$\varepsilon$ centered at $0$. Over an algebraically closed normed field, any $\delta$-deformation
of $a z^n$ is therefore $\varepsilon$-aligned to $a z^n$.

## Main declarations

* `Papers.arxiv_2206_13013.exists_delta_noNonzeroRoot_of_natDegree_le`: coefficient-perturbation
  root bound for degree-at-most-`n` polynomials near `C a * X ^ n` over an arbitrary normed field.
* `Papers.arxiv_2206_13013.isEpsAligned_of_forall_isRoot_norm_lt`: alignment of a degree-`n`
  polynomial whose roots all have norm strictly less than `ε` to `C a * X ^ n`.
* `Papers.arxiv_2206_13013.exists_delta_noNonzeroRoot`: every sufficiently small polynomial
  $\delta$-deformation of `C a * X ^ n` over an algebraically closed normed field has all roots in
  `Metric.ball 0 ε` and is $\varepsilon$-aligned to `C a * X ^ n`.

## Source correspondence

* `main.tex` (`arXiv:2206.13013v3`, Section 3, lines 430–506):
  *  (lines 434–443):
    `Papers.arxiv_2206_13013.exists_delta_noNonzeroRoot`, proved via
    `Papers.arxiv_2206_13013.exists_delta_noNonzeroRoot_of_natDegree_le`
    (following lines 445–506) and
    `Papers.arxiv_2206_13013.isEpsAligned_of_forall_isRoot_norm_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_13013

open Polynomial

private theorem false_of_one_le_norm_isRoot
    {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) {a : K} (ha_pos : 0 < ‖a‖)
    {δ : ℝ} (hδ_pos : 0 < δ) (h2nδ_lt_a : 2 * (n : ℝ) * δ < ‖a‖)
    {g : K[X]} (hlead_gt : ‖a‖ / 2 < ‖g.coeff n‖)
    (hlower_lt : ∀ i < n, ‖g.coeff i‖ < δ)
    {ω : K} (hω_pos : 0 < ‖ω‖) (hω1 : 1 ≤ ‖ω‖)
    (heval : (∑ i ∈ Finset.range n, g.coeff i * ω ^ i) + g.coeff n * ω ^ n = 0) :
    False := by
  have hne_range : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  have hneg : -(g.coeff n * ω ^ n) = ∑ i ∈ Finset.range n, g.coeff i * ω ^ i :=
    (eq_neg_of_add_eq_zero_left heval).symm
  have hnorm_eq : ‖g.coeff n‖ * ‖ω‖ ^ n = ‖∑ i ∈ Finset.range n, g.coeff i * ω ^ i‖ := by
    rw [← norm_pow, ← norm_mul, ← norm_neg, hneg]
  have hsum_lt : ‖∑ i ∈ Finset.range n, g.coeff i * ω ^ i‖ < (n : ℝ) * δ * ‖ω‖ ^ (n - 1) := by
    calc
      ‖∑ i ∈ Finset.range n, g.coeff i * ω ^ i‖
        ≤ ∑ i ∈ Finset.range n, ‖g.coeff i * ω ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range n, ‖g.coeff i‖ * ‖ω‖ ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_pow]
      _ < ∑ i ∈ Finset.range n, δ * ‖ω‖ ^ i := by
        refine Finset.sum_lt_sum_of_nonempty hne_range fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact mul_lt_mul_of_pos_right (hlower_lt i hi) (pow_pos hω_pos i)
      _ ≤ ∑ _i ∈ Finset.range n, δ * ‖ω‖ ^ (n - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hω1 (Nat.le_sub_one_of_lt hi)) hδ_pos.le
      _ = (n : ℝ) * δ * ‖ω‖ ^ (n - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have hpow_eq : ‖ω‖ ^ n = ‖ω‖ * ‖ω‖ ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, pow_one, mul_comm]
  have hpow_pos : 0 < ‖ω‖ ^ (n - 1) := pow_pos hω_pos (n - 1)
  have hlt_a : (‖a‖ / 2) * ‖ω‖ ^ n < (n : ℝ) * δ * ‖ω‖ ^ (n - 1) :=
    lt_trans (mul_lt_mul_of_pos_right hlead_gt (pow_pos hω_pos n)) (hnorm_eq ▸ hsum_lt)
  rw [hpow_eq, ← mul_assoc] at hlt_a
  have hlt_cancel : (‖a‖ / 2) * ‖ω‖ < (n : ℝ) * δ := lt_of_mul_lt_mul_right hlt_a hpow_pos.le
  have hcontra : ‖a‖ < ‖a‖ := by
    calc
      ‖a‖ = ‖a‖ * 1 := (mul_one _).symm
      _ ≤ ‖a‖ * ‖ω‖ := mul_le_mul_of_nonneg_left hω1 ha_pos.le
      _ < 2 * (n : ℝ) * δ := by linarith
      _ < ‖a‖ := h2nδ_lt_a
  exact lt_irrefl _ hcontra

private theorem norm_lt_of_norm_lt_one_isRoot
    {K : Type*} [NormedField K] {n : ℕ} (hn : 0 < n) {a : K} (ha_pos : 0 < ‖a‖)
    {ε' δ : ℝ} (hε'_pos : 0 < ε') (hδ_pos : 0 < δ) (h2nδ : 2 * (n : ℝ) * δ < ε' ^ n * ‖a‖)
    {g : K[X]} (hlead_gt : ‖a‖ / 2 < ‖g.coeff n‖) (hlead_ne : g.coeff n ≠ 0)
    (hlower_lt : ∀ i < n, ‖g.coeff i‖ < δ)
    {ω : K} (hω0 : ω ≠ 0) (hω1 : ‖ω‖ < 1)
    (heval : (∑ i ∈ Finset.range n, g.coeff i * ω ^ i) + g.coeff n * ω ^ n = 0) :
    ‖ω‖ < ε' := by
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω0
  have hne_range : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  have hdiv : (-1 : K) = ∑ i ∈ Finset.range n, (g.coeff i / g.coeff n) * ω⁻¹ ^ (n - i) := by
    have hmul_ne : g.coeff n * ω ^ n ≠ 0 := mul_ne_zero hlead_ne (pow_ne_zero n hω0)
    have hneg : -(g.coeff n * ω ^ n) = ∑ i ∈ Finset.range n, g.coeff i * ω ^ i :=
      (eq_neg_of_add_eq_zero_left heval).symm
    have h1 : (-1 : K) = (∑ i ∈ Finset.range n, g.coeff i * ω ^ i) / (g.coeff n * ω ^ n) := by
      rw [← hneg, neg_div, div_self hmul_ne]
    rw [h1, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpow : ω ^ n = ω ^ i * ω ^ (n - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi.le]
    rw [hpow, mul_inv, mul_inv, ← inv_pow, ← inv_pow]
    have hωi : ω ^ i * ω⁻¹ ^ i = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hω0, one_pow]
    calc
      g.coeff i * ω ^ i * ((g.coeff n)⁻¹ * (ω⁻¹ ^ i * ω⁻¹ ^ (n - i)))
        = (g.coeff i / g.coeff n) * (ω ^ i * ω⁻¹ ^ i) * ω⁻¹ ^ (n - i) := by
          rw [div_eq_mul_inv]
          ring
      _ = (g.coeff i / g.coeff n) * ω⁻¹ ^ (n - i) := by rw [hωi, mul_one]
  have hω_inv_gt : 1 < ‖ω‖⁻¹ := (one_lt_inv₀ hω_pos).mpr hω1
  have hlead_norm_pos : 0 < ‖g.coeff n‖ := norm_pos_iff.mpr hlead_ne
  have hnorm1 : (1 : ℝ) < (2 * (n : ℝ) * δ / ‖a‖) * ‖ω‖⁻¹ ^ n := by
    calc
      (1 : ℝ) = ‖(-1 : K)‖ := by simp
      _ = ‖∑ i ∈ Finset.range n, (g.coeff i / g.coeff n) * ω⁻¹ ^ (n - i)‖ := by rw [hdiv]
      _ ≤ ∑ i ∈ Finset.range n, ‖(g.coeff i / g.coeff n) * ω⁻¹ ^ (n - i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ Finset.range n, (‖g.coeff i‖ / ‖g.coeff n‖) * ‖ω‖⁻¹ ^ (n - i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_div, norm_pow, norm_inv]
      _ < ∑ i ∈ Finset.range n, (2 * δ / ‖a‖) * ‖ω‖⁻¹ ^ (n - i) := by
        refine Finset.sum_lt_sum_of_nonempty hne_range fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hcoeff_div : ‖g.coeff i‖ / ‖g.coeff n‖ < 2 * δ / ‖a‖ := by
          calc
            ‖g.coeff i‖ / ‖g.coeff n‖ < δ / ‖g.coeff n‖ :=
              div_lt_div_of_pos_right (hlower_lt i hi) hlead_norm_pos
            _ ≤ δ / (‖a‖ / 2) :=
              div_le_div_of_nonneg_left hδ_pos.le (by positivity) hlead_gt.le
            _ = 2 * δ / ‖a‖ := by ring
        exact mul_lt_mul_of_pos_right hcoeff_div (pow_pos (inv_pos.mpr hω_pos) (n - i))
      _ ≤ ∑ _i ∈ Finset.range n, (2 * δ / ‖a‖) * ‖ω‖⁻¹ ^ n := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hω_inv_gt.le (Nat.sub_le n i)) (by positivity)
      _ = (2 * (n : ℝ) * δ / ‖a‖) * ‖ω‖⁻¹ ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have hpow_bound : (1 : ℝ) < (ε' / ‖ω‖) ^ n := by
    have hcoef_lt : 2 * (n : ℝ) * δ / ‖a‖ < ε' ^ n := (div_lt_iff₀ ha_pos).mpr h2nδ
    calc
      (1 : ℝ) < (2 * (n : ℝ) * δ / ‖a‖) * ‖ω‖⁻¹ ^ n := hnorm1
      _ < ε' ^ n * ‖ω‖⁻¹ ^ n :=
        mul_lt_mul_of_pos_right hcoef_lt (pow_pos (inv_pos.mpr hω_pos) n)
      _ = (ε' / ‖ω‖) ^ n := by rw [← mul_pow, div_eq_mul_inv]
  have h_lt_div : 1 < ε' / ‖ω‖ := by
    by_contra hle
    push Not at hle
    have hpow_le : (ε' / ‖ω‖) ^ n ≤ 1 := pow_le_one₀ (by positivity) hle
    linarith
  exact (one_lt_div hω_pos).mp h_lt_div

/-- Given `a ≠ 0` in a normed field `K`, `n : ℕ`, and `ε > 0`, there exists `δ > 0` such that
every polynomial `g : K[X]` of `natDegree ≤ n` whose coefficients up to `n` lie within `δ` of those
of `C a * X ^ n` has degree `(n : WithBot ℕ)` and satisfies `‖ω‖ < ε` for every root `ω` of `g`. -/
theorem exists_delta_noNonzeroRoot_of_natDegree_le
    {K : Type*} [NormedField K] {n : ℕ} {a : K} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], g.natDegree ≤ n →
      (∀ i ≤ n, ‖g.coeff i - (C a * X ^ n).coeff i‖ < δ) →
      g.degree = (n : WithBot ℕ) ∧ ∀ ω : K, g.IsRoot ω → ‖ω‖ < ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨‖a‖ / 2, half_pos (norm_pos_iff.mpr ha), fun g hgdeg hcoeff ↦ ?_⟩
    have hg0 : g.natDegree = 0 := Nat.eq_zero_of_le_zero hgdeg
    have hgC : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hg0
    have hsub : ‖g.coeff 0 - a‖ < ‖a‖ / 2 := by
      simpa using hcoeff 0 le_rfl
    have hne : g.coeff 0 ≠ 0 := by
      intro hz
      rw [hz, zero_sub, norm_neg] at hsub
      linarith [norm_pos_iff.mpr ha]
    refine ⟨by rw [hgC, degree_C hne, Nat.cast_zero], fun ω hω ↦ ?_⟩
    exfalso
    rw [IsRoot, hgC, eval_C] at hω
    exact hne hω
  · let ε' : ℝ := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hε'_lt : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let δ : ℝ := ε' ^ n * ‖a‖ / (4 * n)
    have hδ_pos : 0 < δ := by positivity
    have h2nδ : 2 * (n : ℝ) * δ < ε' ^ n * ‖a‖ := by
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      calc
        2 * (n : ℝ) * δ = ε' ^ n * ‖a‖ / 2 := by
          dsimp [δ]
          field_simp
          norm_num
        _ < ε' ^ n * ‖a‖ := half_lt_self (by positivity)
    have hpow_lt1 : ε' ^ n < 1 := pow_lt_one₀ hε'_pos.le hε'_lt hn.ne'
    have h2nδ_lt_a : 2 * (n : ℝ) * δ < ‖a‖ := by
      calc
        2 * (n : ℝ) * δ < ε' ^ n * ‖a‖ := h2nδ
        _ < 1 * ‖a‖ := mul_lt_mul_of_pos_right hpow_lt1 ha_pos
        _ = ‖a‖ := one_mul _
    have hδ_lt_half : δ < ‖a‖ / 2 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      calc
        δ = (2 * (n : ℝ) * δ) / (2 * (n : ℝ)) := by
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp
        _ < ‖a‖ / (2 * (n : ℝ)) := div_lt_div_of_pos_right h2nδ_lt_a (by positivity)
        _ ≤ ‖a‖ / 2 := div_le_div_of_nonneg_left ha_pos.le (by positivity) (by linarith)
    refine ⟨δ, hδ_pos, fun g hgdeg hcoeff ↦ ?_⟩
    have hlead_sub : ‖g.coeff n - a‖ < δ := by
      simpa [coeff_C_mul_X_pow] using hcoeff n le_rfl
    have hlower_lt : ∀ i < n, ‖g.coeff i‖ < δ := fun i hi ↦ by
      simpa [coeff_C_mul_X_pow, hi.ne] using hcoeff i hi.le
    have hlead_gt : ‖a‖ / 2 < ‖g.coeff n‖ := by
      have htri : ‖a‖ - ‖g.coeff n‖ ≤ ‖g.coeff n - a‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le a (g.coeff n)
      linarith
    have hlead_ne : g.coeff n ≠ 0 := norm_pos_iff.mp (by linarith)
    have hg_ne : g ≠ 0 := fun hz ↦ hlead_ne (by simp [hz])
    have hgnat : g.natDegree = n := le_antisymm hgdeg (le_natDegree_of_ne_zero hlead_ne)
    have hgdeg_eq : g.degree = (n : WithBot ℕ) := by
      rw [degree_eq_natDegree hg_ne, hgnat]
    refine ⟨hgdeg_eq, fun ω hω ↦ ?_⟩
    have heval : (∑ i ∈ Finset.range n, g.coeff i * ω ^ i) + g.coeff n * ω ^ n = 0 := by
      have hsum : g.eval ω = ∑ i ∈ Finset.range (n + 1), g.coeff i * ω ^ i := by
        rw [eval_eq_sum_range, hgnat]
      rw [Finset.sum_range_succ] at hsum
      rw [← hsum]
      exact hω
    rcases eq_or_ne ω 0 with rfl | hω0
    · simpa using hε
    · have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω0
      rcases le_or_gt 1 ‖ω‖ with hω1 | hω1
      · exact (false_of_one_le_norm_isRoot hn ha_pos hδ_pos h2nδ_lt_a hlead_gt hlower_lt
          hω_pos hω1 heval).elim
      · exact (norm_lt_of_norm_lt_one_isRoot hn ha_pos hε'_pos hδ_pos h2nδ hlead_gt hlead_ne
          hlower_lt hω0 hω1 heval).trans_le hε'_le

/-- Over an algebraically closed normed field `K`, a polynomial `g : K[X]` of degree
`(n : WithBot ℕ)` whose roots all satisfy `‖ω‖ < ε` is `ε`-aligned to `C a * X ^ n` for any
`a ≠ 0` and `0 < ε`. -/
theorem isEpsAligned_of_forall_isRoot_norm_lt
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ} {a : K} {ε : ℝ} {g : K[X]}
    (hg : g.degree = (n : WithBot ℕ)) (ha : a ≠ 0) (hε : 0 < ε)
    (hroots : ∀ ω : K, g.IsRoot ω → ‖ω‖ < ε) :
    IsEpsAligned ε (C a * X ^ n) g := by
  classical
  rw [isEpsAligned_iff]
  have hf_ne : C a * X ^ n ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero n X_ne_zero)
  have hf_deg : (C a * X ^ n).degree = (n : WithBot ℕ) := degree_C_mul_X_pow n ha
  refine ⟨hε, hf_ne, hg.trans hf_deg.symm, fun ζ hζ ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp only [pow_zero, mul_one, roots_C, Multiset.notMem_zero] at hζ
  · have hroots_f : (C a * X ^ n).roots = Multiset.replicate n (0 : K) := by
      rw [roots_C_mul_X_pow ha n, Multiset.nsmul_singleton]
    rw [hroots_f] at hζ
    obtain rfl : ζ = 0 := Multiset.eq_of_mem_replicate hζ
    have hmult : (C a * X ^ n).rootMultiplicity 0 = n := by
      rw [← count_roots, hroots_f, Multiset.count_replicate_self]
    have hg_ne : g ≠ 0 := ne_zero_of_coe_le_degree hg.ge
    have hcard : g.roots.card = n := by
      rw [← (IsAlgClosed.splits g).natDegree_eq_card_roots, natDegree_eq_of_degree_eq_some hg]
    have hmem_ball : ∀ ω ∈ g.roots, ω ∈ Metric.ball (0 : K) ε := fun ω hω ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact hroots ω ((mem_roots hg_ne).mp hω)
    rw [hmult, @Multiset.countP_eq_card K (· ∈ Metric.ball (0 : K) ε)
      (fun _ ↦ Classical.propDecidable _) g.roots |>.mpr hmem_ball, hcard]

/-- Over an algebraically closed normed field `K`, for any `n : ℕ`, `a ≠ 0`, and `ε > 0`, there
exists `δ > 0` such that every `δ`-deformation `g` of `C a * X ^ n` has all its roots in the open
ball of radius `ε` centered at `0` and is `ε`-aligned to `C a * X ^ n`. -/
theorem exists_delta_noNonzeroRoot
    {K : Type*} [NormedField K] [IsAlgClosed K] {n : ℕ} {a : K} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : K[X], IsPolyDeltaDeformation n δ (C a * X ^ n) g →
      (∀ ω : K, g.IsRoot ω → ‖ω‖ < ε) ∧ IsEpsAligned ε (C a * X ^ n) g := by
  obtain ⟨δ, hδ, hg⟩ := exists_delta_noNonzeroRoot_of_natDegree_le ha hε
  refine ⟨δ, hδ, fun g hdef ↦ ?_⟩
  obtain ⟨hdeg, hroots⟩ := hg g hdef.natDegree_right.le fun _ hi ↦ hdef.coeff_sub_norm_lt hi
  exact ⟨hroots, isEpsAligned_of_forall_isRoot_norm_lt hdeg ha hε hroots⟩

end Papers.arxiv_2206_13013
