module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjiang Qu, Kangquan Li, "More infinite
   classes of APN-like Power Functions", arXiv:2209.13456 (v1),
   https://arxiv.org/abs/2209.13456. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13456.Defs

import PaperLib.Algebra.CharP.Two
import Papers.arxiv_2209_13456.Preliminaries
import TauCeti.RingTheory.Polynomial.Dickson

/-!
# First Locally-APN Power Family $\mathcal{F}_1(x) = x^{j(2^m - 1)}$ over $\mathbb{F}_{2^{2m}}$

This module formalizes Theorem 2.4, Proposition 2.5, and
the Section 3 (line 620) $0$-APN observation of Longjiang Qu and Kangquan Li, *"More infinite
classes of APN-like Power Functions"* (`arXiv:2209.13456v1`), stated on the canonical shared
carriers `Function.diffTableCount`, `Function.differentialUniformity`, and `Function.IsAPN`:

* Over a finite field $K$ of characteristic $2$ and cardinality $2^{2m}$ with $m$ even, $j > 0$,
  and $\gcd(j, 2^m + 1) = 1$, every nonzero differential fiber
  $(x + 1)^{j(2^m - 1)} + x^{j(2^m - 1)} = b$ ($b \neq 0$) has at most $2$ solutions
  (`diffTableCount_pow_mul_two_pow_sub_one_le_two`), the $b = 1$ fiber consists precisely of
  $\{0, 1\}$ (`diffTableCount_pow_mul_two_pow_sub_one_one`), and the $b = 0$ fiber has size
  $2^m - 2$ (`diffTableCount_pow_mul_two_pow_sub_one_zero`).
* Consequently, $\mathcal{F}_1(x) = x^{j(2^m - 1)}$ is locally-APN
  (`isLocallyAPN_pow_mul_two_pow_sub_one`) and $0$-APN (`isZeroAPN_pow_mul_two_pow_sub_one`), has
  differential uniformity $2^m - 2$ (`differentialUniformity_pow_mul_two_pow_sub_one`), and has
  optimal boomerang uniformity $2$ (`boomerangUniformity_pow_mul_two_pow_sub_one`).
* For $m \ge 4$ even, $\mathcal{F}_1$ has boomerang uniformity strictly smaller than differential
  uniformity (`boomerangUniformity_lt_differentialUniformity_pow_mul_two_pow_sub_one`) and is not
  APN (`not_isAPN_pow_mul_two_pow_sub_one`), illustrated on `GaloisField 2 8` ($m = 4, j = 1$,
  $d = 15$); at $m = 2$, $j = 1$ over `GaloisField 2 4`, both uniformities equal $2$ and
  $\mathcal{F}_1(x) = x^3$ is APN (`isAPN_galoisField_two_four_pow_three`).

## Main declarations

* `pow_mul_two_pow_sub_one_add_eq_zero_iff`
* `diffTableCount_pow_mul_two_pow_sub_one_le_two`
* `diffTableCount_pow_mul_two_pow_sub_one_one`
* `isLocallyAPN_pow_mul_two_pow_sub_one`
* `isZeroAPN_pow_mul_two_pow_sub_one`
* `diffTableCount_pow_mul_two_pow_sub_one_zero`
* `differentialUniformity_pow_mul_two_pow_sub_one`
* `boomerangCount_pow_mul_two_pow_sub_one_eq_diffTableCount`
* `boomerangUniformity_pow_mul_two_pow_sub_one`
* `boomerangUniformity_lt_differentialUniformity_pow_mul_two_pow_sub_one`
* `not_isAPN_pow_mul_two_pow_sub_one`
* `isAPN_galoisField_two_four_pow_three`
* `not_boomerangUniformity_lt_differentialUniformity_galoisField_two_four_pow_three`
* `isLocallyAPN_galoisField_two_eight_pow_fifteen`

## Source correspondence

* Paper: Longjiang Qu and Kangquan Li, *"More infinite classes of APN-like Power Functions"*,
  `arXiv:2209.13456v1` (`More_APN-like_Power_Functions.tex`).
* Theorem 2.4 (`More_APN-like_Power_Functions.tex:261-394`):
  `diffTableCount_pow_mul_two_pow_sub_one_le_two`, `diffTableCount_pow_mul_two_pow_sub_one_one`,
  `isLocallyAPN_pow_mul_two_pow_sub_one`.
* Proposition 2.5 (`More_APN-like_Power_Functions.tex:398-434`):
  `pow_mul_two_pow_sub_one_add_eq_zero_iff`, `diffTableCount_pow_mul_two_pow_sub_one_zero`,
  `differentialUniformity_pow_mul_two_pow_sub_one`,
  `boomerangCount_pow_mul_two_pow_sub_one_eq_diffTableCount`,
  `boomerangUniformity_pow_mul_two_pow_sub_one`,
  `boomerangUniformity_lt_differentialUniformity_pow_mul_two_pow_sub_one`,
  `not_isAPN_pow_mul_two_pow_sub_one`.
* Section 3 (`More_APN-like_Power_Functions.tex:620` observation that $\mathcal{F}_1$ is $0$-APN):
  `isZeroAPN_pow_mul_two_pow_sub_one`.

## Formalization Notes

* The prose corollaries in the abstract (line 97), Section 1 (lines 198–199), and Section 2
  (line 396) state that $\mathcal{F}_1(x) = x^{j(2^m - 1)}$ is not APN and has
  $\Delta_{\mathcal{F}_1} < \delta_{\mathcal{F}_1}$ for even $m$. At $m = 2$, $j = 1$ over
  $\mathbb{F}_{2^4}$ (`GaloisField 2 4`), however, $\delta_{\mathcal{F}_1} = 2^2 - 2 = 2 =
  \Delta_{\mathcal{F}_1}$ and $\mathcal{F}_1(x) = x^3$ is APN
  (`isAPN_galoisField_two_four_pow_three`,
  `not_boomerangUniformity_lt_differentialUniformity_galoisField_two_four_pow_three`). The
  repaired theorems `boomerangUniformity_lt_differentialUniformity_pow_mul_two_pow_sub_one` and
  `not_isAPN_pow_mul_two_pow_sub_one` include the sharp guard $4 \le m$.
-/

public section

namespace Papers.arxiv_2209_13456

open Finset FiniteField Polynomial

section FirstClass

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

private lemma eq_one_of_pow_eq_one_of_coprime_first {M : Type*} [Monoid M] {u : M} {k n : ℕ}
    (hcop : Nat.Coprime k n) (uk : u ^ k = 1) (un : u ^ n = 1) : u = 1 :=
  orderOf_eq_one_iff.mp <| Nat.dvd_one.mp <|
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one uk) (orderOf_dvd_of_pow_eq_one un)

omit [CharP K 2] in
private lemma two_le_of_even_of_card_first {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m))
    (hm : Even m) : 2 ≤ m := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  rw [hcard] at h1
  rcases hm with ⟨k, rfl⟩
  rcases k with _ | k
  · norm_num at h1
  · omega

omit [CharP K 2] in
private lemma one_lt_two_pow_of_card_first {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) :
    1 < 2 ^ m := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  rw [hcard] at h1
  have hm0 : m ≠ 0 := by
    rintro rfl
    norm_num at h1
  exact Nat.one_lt_two_pow hm0

omit [CharP K 2] in
private lemma two_pow_sub_one_pos_of_card_first {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m)) :
    0 < 2 ^ m - 1 := by
  have := one_lt_two_pow_of_card_first hcard
  omega

omit [CharP K 2] in
private lemma pow_two_pow_pow_two_pow_first {m : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m))
    (x : K) :
    (x ^ 2 ^ m) ^ 2 ^ m = x := by
  rw [← pow_mul, ← pow_add, ← two_mul, ← hcard, FiniteField.pow_card]

omit [CharP K 2] in
private lemma pow_two_pow_two_mul_sub_one_eq_one_first {m : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) {x : K} (hx : x ≠ 0) :
    x ^ (2 ^ (2 * m) - 1) = 1 := by
  rw [← hcard]
  exact FiniteField.pow_card_sub_one_eq_one x hx

private lemma two_pow_two_mul_sub_one_eq_first (m : ℕ) :
    2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
  zify [Nat.one_le_two_pow (n := m), Nat.one_le_two_pow (n := 2 * m)]
  rw [two_mul, pow_add]
  ring

omit [Fintype K] [CharP K 2] in
private lemma pow_two_pow_sub_one_eq_div_first {m : ℕ} {x : K} (hx : x ≠ 0) :
    x ^ (2 ^ m - 1) = x ^ 2 ^ m / x := by
  rw [eq_div_iff hx, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]

omit [Fintype K] [CharP K 2] in
private lemma pow_two_pow_sub_one_eq_one_iff_first {m : ℕ} {x : K} (hx : x ≠ 0) :
    x ^ (2 ^ m - 1) = 1 ↔ x ^ 2 ^ m = x := by
  rw [pow_two_pow_sub_one_eq_div_first hx, div_eq_one_iff_eq hx]

omit [Fintype K] in
private lemma frobeniusTrace_one_eq_zero_of_even {m : ℕ} (hm : Even m) :
    ExpChar.frobeniusTrace K 2 m (1 : K) = 0 := by
  rcases hm with ⟨k, rfl⟩
  rw [ExpChar.frobeniusTrace_apply]
  simp only [one_pow, sum_const, card_range, nsmul_one, Nat.cast_add]
  exact TauCeti.add_self_eq_zero_of_charTwo K (k : K)

omit [Fintype K] in
private lemma one_notMem_subfieldTraceOneInvSet_of_even {m : ℕ} (hm : Even m) :
    (1 : K) ∉ subfieldTraceOneInvSet K m := by
  rw [mem_subfieldTraceOneInvSet, inv_one, frobeniusTrace_one_eq_zero_of_even hm]
  exact fun h ↦ zero_ne_one h.2.2

omit [Fintype K] [CharP K 2] in
private lemma pow_mul_two_pow_sub_one_eq_one_of_subfield {m j : ℕ} {x : K}
    (hx_pow : x ^ 2 ^ m = x) (hx0 : x ≠ 0) :
    x ^ (j * (2 ^ m - 1)) = 1 := by
  rw [mul_comm, pow_mul, (pow_two_pow_sub_one_eq_one_iff_first hx0).mpr hx_pow, one_pow]

private lemma diff_pow_mul_two_pow_sub_one_at_zero_or_one {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hj : 0 < j) {x : K} (hx : x = 0 ∨ x = 1) :
    (x + 1) ^ (j * (2 ^ m - 1)) + x ^ (j * (2 ^ m - 1)) = 1 := by
  have hd : j * (2 ^ m - 1) ≠ 0 := (Nat.mul_pos hj (two_pow_sub_one_pos_of_card_first hcard)).ne'
  rcases hx with rfl | rfl
  · rw [zero_add, one_pow, zero_pow hd, add_zero]
  · rw [TauCeti.add_self_eq_zero_of_charTwo K, zero_pow hd, one_pow, zero_add]

/-- Characterization of the $b = 0$ differential fiber for $\mathcal{F}_1(x) = x^{j(2^m - 1)}$:
under $|K| = 2^{2m}$, $j > 0$, and $\gcd(j, 2^m + 1) = 1$, a field element $x \in K$ satisfies
$(x + 1)^{j(2^m - 1)} + x^{j(2^m - 1)} = 0$ if and only if $x^{2^m} = x$, $x \neq 0$, and
$x \neq 1$. -/
theorem pow_mul_two_pow_sub_one_add_eq_zero_iff {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hj : 0 < j) (hcop : Nat.Coprime j (2 ^ m + 1))
    (x : K) :
    (x + 1) ^ (j * (2 ^ m - 1)) + x ^ (j * (2 ^ m - 1)) = 0 ↔
      x ^ 2 ^ m = x ∧ x ≠ 0 ∧ x ≠ 1 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hx_pow, hx0, hx1⟩ ↦ ?_⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      have h1 := diff_pow_mul_two_pow_sub_one_at_zero_or_one hcard hj (Or.inl rfl)
      exact one_ne_zero (h1.symm.trans h0)
    have hx1 : x ≠ 1 := by
      rintro rfl
      have h1 := diff_pow_mul_two_pow_sub_one_at_zero_or_one hcard hj (Or.inr rfl)
      exact one_ne_zero (h1.symm.trans h0)
    have hx1_add : x + 1 ≠ 0 := fun h ↦
      hx1 ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h)
    have heq : (x + 1) ^ (j * (2 ^ m - 1)) = x ^ (j * (2 ^ m - 1)) :=
      (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h0
    have hdiv_ne : (x + 1) / x ≠ 0 := div_ne_zero hx1_add hx0
    have hw_j : (((x + 1) / x) ^ (2 ^ m - 1)) ^ j = 1 := by
      rw [← pow_mul, mul_comm, div_pow, heq, div_self (pow_ne_zero _ hx0)]
    have hw_m : (((x + 1) / x) ^ (2 ^ m - 1)) ^ (2 ^ m + 1) = 1 := by
      rw [← pow_mul, ← two_pow_two_mul_sub_one_eq_first]
      exact pow_two_pow_two_mul_sub_one_eq_one_first hcard hdiv_ne
    have hw1 : ((x + 1) / x) ^ (2 ^ m - 1) = 1 :=
      eq_one_of_pow_eq_one_of_coprime_first hcop hw_j hw_m
    have hpow_div : ((x + 1) / x) ^ 2 ^ m = (x + 1) / x :=
      (pow_two_pow_sub_one_eq_one_iff_first hdiv_ne).mp hw1
    have hinv_eq : (x ^ 2 ^ m)⁻¹ = x⁻¹ := by
      have hsplit : (x + 1) / x = 1 + x⁻¹ := by rw [add_div, div_self hx0, one_div]
      rw [hsplit, add_pow_expChar_pow, one_pow, inv_pow] at hpow_div
      exact add_left_cancel hpow_div
    exact ⟨inv_injective hinv_eq, hx0, hx1⟩
  · have hx1_add : x + 1 ≠ 0 := fun h ↦
      hx1 ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h)
    have hx1_pow : (x + 1) ^ 2 ^ m = x + 1 := by
      rw [add_pow_expChar_pow, hx_pow, one_pow]
    rw [pow_mul_two_pow_sub_one_eq_one_of_subfield hx1_pow hx1_add,
      pow_mul_two_pow_sub_one_eq_one_of_subfield hx_pow hx0,
      TauCeti.add_self_eq_zero_of_charTwo K]

omit [Fintype K] in
private lemma diff_pow_mul_two_pow_sub_one_eq_div {m j : ℕ} {x : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (x + 1) ^ (j * (2 ^ m - 1)) + x ^ (j * (2 ^ m - 1)) =
      ((x ^ (2 ^ m + 1) + x) ^ j + (x ^ (2 ^ m + 1) + x ^ 2 ^ m) ^ j) / (x ^ 2 + x) ^ j := by
  have hx1_add : x + 1 ≠ 0 := fun h ↦
    hx1 ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h)
  have hxx1 : x ^ 2 + x ≠ 0 := by
    have hfac : x ^ 2 + x = x * (x + 1) := by ring
    rw [hfac]
    exact mul_ne_zero hx0 hx1_add
  have h1 : (x + 1) ^ (2 ^ m - 1) = (x ^ (2 ^ m + 1) + x) / (x ^ 2 + x) := by
    rw [pow_two_pow_sub_one_eq_div_first hx1_add, add_pow_expChar_pow, one_pow,
      div_eq_div_iff hx1_add hxx1]
    ring
  have h2 : x ^ (2 ^ m - 1) = (x ^ (2 ^ m + 1) + x ^ 2 ^ m) / (x ^ 2 + x) := by
    rw [pow_two_pow_sub_one_eq_div_first hx0, div_eq_div_iff hx0 hxx1]
    ring
  rw [mul_comm j, pow_mul, pow_mul, h1, h2, div_pow, div_pow, add_div]

omit [Fintype K] in
private lemma ne_zero_ne_one_sq_add_ne_zero_of_not_mem_subfield {m : ℕ} {x : K}
    (hx_not_sub : x ^ 2 ^ m ≠ x) :
    x ≠ 0 ∧ x ≠ 1 ∧ x ^ 2 + x ≠ 0 := by
  have hx0 : x ≠ 0 := fun h ↦ hx_not_sub (by rw [h, zero_pow (Nat.two_pow_pos m).ne'])
  have hx1 : x ≠ 1 := fun h ↦ hx_not_sub (by rw [h, one_pow])
  have hx1_add : x + 1 ≠ 0 := fun h ↦ hx1 ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h)
  have hxx1 : x ^ 2 + x ≠ 0 := by
    have hfac : x ^ 2 + x = x * (x + 1) := by ring
    rw [hfac]
    exact mul_ne_zero hx0 hx1_add
  exact ⟨hx0, hx1, hxx1⟩

private lemma dickson_numerator_package {m j : ℕ} (hcard : Fintype.card K = 2 ^ (2 * m))
    {x : K} (hx_not_sub : x ^ 2 ^ m ≠ x) :
    let α := x + x ^ 2 ^ m
    let β := x ^ (2 ^ m + 1)
    let δ := β ^ 2 + β + α * β
    let N := (x ^ (2 ^ m + 1) + x) ^ j + (x ^ (2 ^ m + 1) + x ^ 2 ^ m) ^ j
    (x ^ 2 + x) + (x ^ 2 + x) ^ 2 ^ m = α ^ 2 + α ∧
      (x ^ 2 + x) * (x ^ 2 + x) ^ 2 ^ m = δ ∧
      N = (Polynomial.dickson 1 δ j).eval α ∧
      (x ^ 2 + x) ^ j + ((x ^ 2 + x) ^ 2 ^ m) ^ j =
        (Polynomial.dickson 1 δ j).eval (α ^ 2 + α) ∧
      N ^ 2 ^ m = N ∧
      δ ^ 2 ^ m = δ ∧
      δ ≠ 0 := by
  dsimp only
  obtain ⟨_, _, hxx1⟩ := ne_zero_ne_one_sq_add_ne_zero_of_not_mem_subfield hx_not_sub
  have hx_2m : (x ^ 2 ^ m) ^ 2 ^ m = x := pow_two_pow_pow_two_pow_first hcard x
  obtain ⟨hα_pow, hβ_pow, -, -, -, -, -⟩ :=
    quadratic_trace_one_of_not_mem_subfield hcard hx_not_sub
  have hβ_eq : x ^ (2 ^ m + 1) = x * x ^ 2 ^ m := by rw [pow_add, pow_one, mul_comm]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hsum_xx : (x ^ 2 + x) + (x ^ 2 + x) ^ 2 ^ m = (x + x ^ 2 ^ m) ^ 2 + (x + x ^ 2 ^ m) := by
    rw [add_pow_expChar_pow, pow_right_comm x 2 (2 ^ m)]
    linear_combination -(x * x ^ 2 ^ m) * h2
  have hprod_xx : (x ^ 2 + x) * (x ^ 2 + x) ^ 2 ^ m =
      (x ^ (2 ^ m + 1)) ^ 2 + x ^ (2 ^ m + 1) + (x + x ^ 2 ^ m) * x ^ (2 ^ m + 1) := by
    rw [add_pow_expChar_pow, pow_right_comm x 2 (2 ^ m), hβ_eq]
    ring
  have hu_sum : (x ^ (2 ^ m + 1) + x) + (x ^ (2 ^ m + 1) + x ^ 2 ^ m) = x + x ^ 2 ^ m := by
    calc (x ^ (2 ^ m + 1) + x) + (x ^ (2 ^ m + 1) + x ^ 2 ^ m) =
        (x ^ (2 ^ m + 1) + x ^ (2 ^ m + 1)) + (x + x ^ 2 ^ m) := by abel
      _ = x + x ^ 2 ^ m := by
        rw [TauCeti.add_self_eq_zero_of_charTwo K, zero_add]
  have hu_prod : (x ^ (2 ^ m + 1) + x) * (x ^ (2 ^ m + 1) + x ^ 2 ^ m) =
      (x ^ (2 ^ m + 1)) ^ 2 + x ^ (2 ^ m + 1) + (x + x ^ 2 ^ m) * x ^ (2 ^ m + 1) := by
    rw [hβ_eq]
    ring
  have hN_dickson :
      (x ^ (2 ^ m + 1) + x) ^ j + (x ^ (2 ^ m + 1) + x ^ 2 ^ m) ^ j =
        (Polynomial.dickson 1
          ((x ^ (2 ^ m + 1)) ^ 2 + x ^ (2 ^ m + 1) + (x + x ^ 2 ^ m) * x ^ (2 ^ m + 1)) j).eval
          (x + x ^ 2 ^ m) := by
    rw [← dickson_one_eval_add_mul, hu_sum, hu_prod]
  have hD_dickson :
      (x ^ 2 + x) ^ j + ((x ^ 2 + x) ^ 2 ^ m) ^ j =
        (Polynomial.dickson 1
          ((x ^ (2 ^ m + 1)) ^ 2 + x ^ (2 ^ m + 1) + (x + x ^ 2 ^ m) * x ^ (2 ^ m + 1)) j).eval
          ((x + x ^ 2 ^ m) ^ 2 + (x + x ^ 2 ^ m)) := by
    rw [← dickson_one_eval_add_mul, hsum_xx, hprod_xx]
  have hN_pow : ((x ^ (2 ^ m + 1) + x) ^ j + (x ^ (2 ^ m + 1) + x ^ 2 ^ m) ^ j) ^ 2 ^ m =
      (x ^ (2 ^ m + 1) + x) ^ j + (x ^ (2 ^ m + 1) + x ^ 2 ^ m) ^ j := by
    rw [add_pow_expChar_pow, ← pow_mul, mul_comm j, pow_mul, add_pow_expChar_pow,
      ← pow_mul (x ^ (2 ^ m + 1) + x ^ 2 ^ m), mul_comm j, pow_mul, add_pow_expChar_pow,
      hβ_pow, hx_2m, add_comm]
  have hδ_pow :
      ((x ^ (2 ^ m + 1)) ^ 2 + x ^ (2 ^ m + 1) + (x + x ^ 2 ^ m) * x ^ (2 ^ m + 1)) ^ 2 ^ m =
        (x ^ (2 ^ m + 1)) ^ 2 + x ^ (2 ^ m + 1) + (x + x ^ 2 ^ m) * x ^ (2 ^ m + 1) := by
    rw [add_pow_expChar_pow, add_pow_expChar_pow, mul_pow, pow_right_comm _ 2 (2 ^ m),
      hβ_pow, hα_pow]
  have hδ_ne :
      (x ^ (2 ^ m + 1)) ^ 2 + x ^ (2 ^ m + 1) + (x + x ^ 2 ^ m) * x ^ (2 ^ m + 1) ≠ 0 := by
    rw [← hprod_xx]
    exact mul_ne_zero hxx1 (pow_ne_zero _ hxx1)
  exact ⟨hsum_xx, hprod_xx, hN_dickson, hD_dickson, hN_pow, hδ_pow, hδ_ne⟩

private lemma subfield_case_of_not_mem_subfield {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hcop : Nat.Coprime j (2 ^ m + 1))
    {b x : K} (hb0 : b ≠ 0) (hb_pow : b ^ 2 ^ m = b) (hx_not_sub : x ^ 2 ^ m ≠ x)
    (hsol : (x + 1) ^ (j * (2 ^ m - 1)) + x ^ (j * (2 ^ m - 1)) = b) :
    (x ^ 2 + x)⁻¹ ∈ subfieldTraceOneInvSet K m ∧
      (Polynomial.dickson 1 (1 : K) j).eval (x ^ 2 + x)⁻¹ = b := by
  obtain ⟨hx0, hx1, hxx1⟩ := ne_zero_ne_one_sq_add_ne_zero_of_not_mem_subfield hx_not_sub
  obtain ⟨hα_pow, hβ_pow, hα_ne, hβ_ne, hroot, -, htr⟩ :=
    quadratic_trace_one_of_not_mem_subfield hcard hx_not_sub
  obtain ⟨hsum_xx, hprod_xx, hN_dickson, -, hN_pow, -, -⟩ :=
    dickson_numerator_package (j := j) hcard hx_not_sub
  have hdiv := (diff_pow_mul_two_pow_sub_one_eq_div (m := m) (j := j) hx0 hx1).symm.trans hsol
  have hN_eq : (x ^ (2 ^ m + 1) + x) ^ j + (x ^ (2 ^ m + 1) + x ^ 2 ^ m) ^ j =
      b * (x ^ 2 + x) ^ j := (div_eq_iff (pow_ne_zero j hxx1)).mp hdiv
  have hpow_xx_j : ((x ^ 2 + x) ^ j) ^ 2 ^ m = (x ^ 2 + x) ^ j := by
    apply mul_left_cancel₀ hb0
    calc b * ((x ^ 2 + x) ^ j) ^ 2 ^ m
        = (b * (x ^ 2 + x) ^ j) ^ 2 ^ m := by rw [mul_pow, hb_pow]
      _ = b * (x ^ 2 + x) ^ j := by rw [← hN_eq, hN_pow, hN_eq]
  have hw_j : ((x ^ 2 + x) ^ (2 ^ m - 1)) ^ j = 1 := by
    rw [pow_right_comm, pow_two_pow_sub_one_eq_div_first (pow_ne_zero j hxx1),
      hpow_xx_j, div_self (pow_ne_zero j hxx1)]
  have hw_m : ((x ^ 2 + x) ^ (2 ^ m - 1)) ^ (2 ^ m + 1) = 1 := by
    rw [← pow_mul, ← two_pow_two_mul_sub_one_eq_first]
    exact pow_two_pow_two_mul_sub_one_eq_one_first hcard hxx1
  have hxx_pow : (x ^ 2 + x) ^ 2 ^ m = x ^ 2 + x :=
    (pow_two_pow_sub_one_eq_one_iff_first hxx1).mp
      (eq_one_of_pow_eq_one_of_coprime_first hcop hw_j hw_m)
  have hα_sq_add : (x + x ^ 2 ^ m) ^ 2 + (x + x ^ 2 ^ m) = 0 := by
    rw [← hsum_xx, hxx_pow, TauCeti.add_self_eq_zero_of_charTwo K]
  have hα_eq_one : x + x ^ 2 ^ m = 1 := by
    have hfac : (x + x ^ 2 ^ m) * ((x + x ^ 2 ^ m) + 1) = 0 := by
      calc (x + x ^ 2 ^ m) * ((x + x ^ 2 ^ m) + 1) =
          (x + x ^ 2 ^ m) ^ 2 + (x + x ^ 2 ^ m) := by ring
        _ = 0 := hα_sq_add
    exact (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp ((mul_eq_zero.mp hfac).resolve_left hα_ne)
  have hβ_eq_xx : x ^ 2 + x = x ^ (2 ^ m + 1) := by
    rw [hα_eq_one, one_mul] at hroot
    exact (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hroot
  have hinv_mem : (x ^ 2 + x)⁻¹ ∈ subfieldTraceOneInvSet K m := by
    rw [mem_subfieldTraceOneInvSet, inv_pow, hxx_pow, inv_inv, hβ_eq_xx]
    rw [hα_eq_one, one_pow, div_one] at htr
    exact ⟨rfl, inv_ne_zero hβ_ne, htr⟩
  have heval : (Polynomial.dickson 1 (1 : K) j).eval (x ^ 2 + x)⁻¹ = b := by
    apply mul_left_cancel₀ (pow_ne_zero j hxx1)
    rw [← dickson_one_eval_mul_sq 1 (x ^ 2 + x) (x ^ 2 + x)⁻¹ j, mul_one,
      mul_inv_cancel₀ hxx1]
    have hδ_eq : (x ^ (2 ^ m + 1)) ^ 2 + x ^ (2 ^ m + 1) +
        (x + x ^ 2 ^ m) * x ^ (2 ^ m + 1) = (x ^ 2 + x) ^ 2 := by
      rw [← hprod_xx, hxx_pow, ← sq]
    rw [← hδ_eq, ← hα_eq_one, ← hN_dickson, hN_eq, mul_comm]
  exact ⟨hinv_mem, heval⟩

omit [Fintype K] in
private lemma div_sq_add_alpha_sq_decomp {α β γ : K} (hα_ne : α ≠ 0) (hα2_ne : α ^ 2 + α ≠ 0)
    (hγ_sq : γ ^ 2 = β ^ 2 + β + α * β) :
    (γ / (α ^ 2 + α)) ^ 2 = ((β / (α ^ 2 + α)) ^ 2 + β / (α ^ 2 + α)) + β / α ^ 2 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hfac : (α ^ 2 + α) ^ 2 = (α + 1) ^ 2 * α ^ 2 := by ring
  apply mul_right_cancel₀ (pow_ne_zero 2 hα2_ne)
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hα2_ne), hγ_sq, add_mul, add_mul, div_pow,
    div_mul_cancel₀ _ (pow_ne_zero 2 hα2_ne), sq (α ^ 2 + α), ← mul_assoc,
    div_mul_cancel₀ _ hα2_ne, ← sq (α ^ 2 + α), hfac,
    div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero 2 hα_ne)]
  linear_combination -(α ^ 2 * β + α * β) * h2

private lemma non_subfield_case_dickson_package {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) {b x : K} (hb_not_sub : b ^ 2 ^ m ≠ b)
    (hx_not_sub : x ^ 2 ^ m ≠ x)
    (hsol : (x + 1) ^ (j * (2 ^ m - 1)) + x ^ (j * (2 ^ m - 1)) = b) :
    let α := x + x ^ 2 ^ m
    let β := x ^ (2 ^ m + 1)
    let δ := β ^ 2 + β + α * β
    let γ := δ ^ 2 ^ (m - 1)
    γ ^ 2 = δ ∧
      γ ^ 2 ^ m = γ ∧
      γ ≠ 0 ∧
      α ≠ 1 ∧
      α / γ ∈ subfieldTraceOneInvSet K m ∧
      (α ^ 2 + α) / γ ∈ subfieldTraceOneInvSet K m ∧
      (Polynomial.dickson 1 (1 : K) j).eval (α / γ) ^ 2 = b ^ (2 ^ m + 1) ∧
      (Polynomial.dickson 1 (1 : K) j).eval (α / γ) *
        (Polynomial.dickson 1 (1 : K) j).eval ((α ^ 2 + α) / γ) = b + b ^ 2 ^ m := by
  dsimp only
  have h1 : 1 < 2 ^ m := one_lt_two_pow_of_card_first hcard
  have hm1 : 1 ≤ m := by
    by_contra! hm0
    interval_cases m
    norm_num at h1
  obtain ⟨hx0, hx1, hxx1⟩ := ne_zero_ne_one_sq_add_ne_zero_of_not_mem_subfield hx_not_sub
  obtain ⟨hα_pow, hβ_pow, hα_ne, -, -, -, htr⟩ :=
    quadratic_trace_one_of_not_mem_subfield hcard hx_not_sub
  obtain ⟨hsum_xx, hprod_xx, hN_dickson, hD_dickson, hN_pow, hδ_pow, hδ_ne⟩ :=
    dickson_numerator_package (j := j) hcard hx_not_sub
  set α := x + x ^ 2 ^ m
  set β := x ^ (2 ^ m + 1)
  set δ := β ^ 2 + β + α * β
  set γ := δ ^ 2 ^ (m - 1)
  set N := (x ^ (2 ^ m + 1) + x) ^ j + (x ^ (2 ^ m + 1) + x ^ 2 ^ m) ^ j
  have hγ_sq : γ ^ 2 = δ := by
    dsimp only [γ]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm1, hδ_pow]
  have hγ_pow : γ ^ 2 ^ m = γ := by
    dsimp only [γ]
    rw [pow_right_comm, hδ_pow]
  have hγ_ne : γ ≠ 0 := pow_ne_zero _ hδ_ne
  have hb_eq : b = N / (x ^ 2 + x) ^ j :=
    hsol.symm.trans (diff_pow_mul_two_pow_sub_one_eq_div hx0 hx1)
  have hb_pow_eq : b ^ 2 ^ m = N / ((x ^ 2 + x) ^ 2 ^ m) ^ j := by
    rw [hb_eq, div_pow, hN_pow, pow_right_comm (x ^ 2 + x) j (2 ^ m)]
  have hα_ne1 : α ≠ 1 := by
    intro hα1
    have hsum0 : (x ^ 2 + x) + (x ^ 2 + x) ^ 2 ^ m = 0 := by
      rw [hsum_xx, hα1, one_pow, TauCeti.add_self_eq_zero_of_charTwo K]
    have hxx_pow : (x ^ 2 + x) ^ 2 ^ m = x ^ 2 + x :=
      ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hsum0).symm
    apply hb_not_sub
    rw [hb_pow_eq, hxx_pow, ← hb_eq]
  have hα2_ne : α ^ 2 + α ≠ 0 := by
    have hfac : α ^ 2 + α = α * (α + 1) := by ring
    rw [hfac]
    exact mul_ne_zero hα_ne (fun h ↦ hα_ne1 ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h))
  have hN_scale : N = γ ^ j * (Polynomial.dickson 1 (1 : K) j).eval (α / γ) := by
    rw [hN_dickson, ← dickson_one_eval_mul_sq 1 γ (α / γ) j, hγ_sq, mul_one,
      mul_div_cancel₀ α hγ_ne]
  have hD_scale : (x ^ 2 + x) ^ j + ((x ^ 2 + x) ^ 2 ^ m) ^ j =
      γ ^ j * (Polynomial.dickson 1 (1 : K) j).eval ((α ^ 2 + α) / γ) := by
    rw [hD_dickson, ← dickson_one_eval_mul_sq 1 γ ((α ^ 2 + α) / γ) j, hγ_sq, mul_one,
      mul_div_cancel₀ (α ^ 2 + α) hγ_ne]
  have hden_prod : (x ^ 2 + x) ^ j * ((x ^ 2 + x) ^ 2 ^ m) ^ j = γ ^ j * γ ^ j := by
    rw [← mul_pow, hprod_xx, ← hγ_sq, sq, mul_pow]
  have hγj_ne : γ ^ j ≠ 0 := pow_ne_zero j hγ_ne
  have hb_norm : (Polynomial.dickson 1 (1 : K) j).eval (α / γ) ^ 2 = b ^ (2 ^ m + 1) := by
    rw [pow_add, pow_one, mul_comm, hb_pow_eq, hb_eq, div_mul_div_comm, hden_prod, hN_scale, sq,
      mul_mul_mul_comm, mul_div_cancel_left₀ _ (mul_ne_zero hγj_ne hγj_ne)]
  have hb_trace : (Polynomial.dickson 1 (1 : K) j).eval (α / γ) *
      (Polynomial.dickson 1 (1 : K) j).eval ((α ^ 2 + α) / γ) = b + b ^ 2 ^ m := by
    rw [hb_pow_eq, hb_eq,
      div_add_div _ _ (pow_ne_zero j hxx1) (pow_ne_zero j (pow_ne_zero _ hxx1)),
      hden_prod]
    have hnum : N * ((x ^ 2 + x) ^ 2 ^ m) ^ j + (x ^ 2 + x) ^ j * N =
        N * ((x ^ 2 + x) ^ j + ((x ^ 2 + x) ^ 2 ^ m) ^ j) := by ring
    rw [hnum, hN_scale, hD_scale, mul_mul_mul_comm,
      mul_div_cancel_left₀ _ (mul_ne_zero hγj_ne hγj_ne)]
  have hmem1 : α / γ ∈ subfieldTraceOneInvSet K m := by
    rw [mem_subfieldTraceOneInvSet, div_pow, hα_pow, hγ_pow, inv_div]
    refine ⟨rfl, div_ne_zero hα_ne hγ_ne, ?_⟩
    have hinv_pow : (γ / α) ^ 2 ^ m = γ / α := by rw [div_pow, hγ_pow, hα_pow]
    have hβα_pow : (β / α) ^ 2 ^ m = β / α := by rw [div_pow, hβ_pow, hα_pow]
    have hsq_decomp : (γ / α) ^ 2 = ((β / α) ^ 2 + β / α) + β / α ^ 2 := by
      rw [div_pow, hγ_sq]
      dsimp only [δ]
      field_simp [hα_ne]
      ring
    rw [← frobeniusTrace_sq_eq hinv_pow, hsq_decomp, map_add,
      frobeniusTrace_add_sq_eq_zero hβα_pow, zero_add, htr]
  have hmem2 : (α ^ 2 + α) / γ ∈ subfieldTraceOneInvSet K m := by
    have hα2_pow : (α ^ 2 + α) ^ 2 ^ m = α ^ 2 + α := by
      rw [add_pow_expChar_pow, pow_right_comm α 2 (2 ^ m), hα_pow]
    rw [mem_subfieldTraceOneInvSet, div_pow, hα2_pow, hγ_pow, inv_div]
    refine ⟨rfl, div_ne_zero hα2_ne hγ_ne, ?_⟩
    have hinv_pow : (γ / (α ^ 2 + α)) ^ 2 ^ m = γ / (α ^ 2 + α) := by
      rw [div_pow, hγ_pow, hα2_pow]
    have hu_pow : (β / (α ^ 2 + α)) ^ 2 ^ m = β / (α ^ 2 + α) := by
      rw [div_pow, hβ_pow, hα2_pow]
    have hsq_decomp : (γ / (α ^ 2 + α)) ^ 2 =
        ((β / (α ^ 2 + α)) ^ 2 + β / (α ^ 2 + α)) + β / α ^ 2 :=
      div_sq_add_alpha_sq_decomp hα_ne hα2_ne hγ_sq
    rw [← frobeniusTrace_sq_eq hinv_pow, hsq_decomp, map_add,
      frobeniusTrace_add_sq_eq_zero hu_pow, zero_add, htr]
  exact ⟨hγ_sq, hγ_pow, hγ_ne, hα_ne1, hmem1, hmem2, hb_norm, hb_trace⟩

/-- **Fiber bound of Theorem 2.4**: over a finite field $K$ of
characteristic $2$ and cardinality $2^{2m}$ with $m$ even, $j > 0$, and $\gcd(j, 2^m + 1) = 1$,
for every nonzero $b \in K^\times$, the differential equation
$(x + 1)^{j(2^m - 1)} + x^{j(2^m - 1)} = b$ has at most $2$ solutions in $K$. -/
theorem diffTableCount_pow_mul_two_pow_sub_one_le_two {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (hj : 0 < j)
    (hcop : Nat.Coprime j (2 ^ m + 1)) {b : K} (hb0 : b ≠ 0) :
    Function.diffTableCount (fun x : K ↦ x ^ (j * (2 ^ m - 1))) 1 b ≤ 2 := by
  rw [diffTableCount_one_le_two_iff]
  intro x₁ x₂ hx₁ hx₂
  have hbij := (bijOn_dickson_one_subfieldTraceOneInvSet_iff hcard j).mpr hcop
  have hnot_sub_of_ne_one {x : K} (hsol : (x + 1) ^ (j * (2 ^ m - 1)) + x ^ (j * (2 ^ m - 1)) = b)
      (hx_sub : x ^ 2 ^ m = x) : b = 1 ∧ (x = 0 ∨ x = 1) := by
    by_cases hx01 : x = 0 ∨ x = 1
    · exact ⟨hsol.symm.trans (diff_pow_mul_two_pow_sub_one_at_zero_or_one hcard hj hx01), hx01⟩
    · push Not at hx01
      have h0 := (pow_mul_two_pow_sub_one_add_eq_zero_iff hcard hj hcop x).mpr
        ⟨hx_sub, hx01.1, hx01.2⟩
      exact False.elim (hb0 (hsol.symm.trans h0))
  by_cases hb1 : b = 1
  · subst hb1
    have hx₁_01 : x₁ = 0 ∨ x₁ = 1 := by
      by_contra hx₁_not
      push Not at hx₁_not
      have hx₁_not_sub : x₁ ^ 2 ^ m ≠ x₁ := fun hsub ↦ by
        rcases (hnot_sub_of_ne_one hx₁ hsub).2 with rfl | rfl <;> tauto
      obtain ⟨hmem, heval⟩ :=
        subfield_case_of_not_mem_subfield hcard hcop one_ne_zero (one_pow _) hx₁_not_sub hx₁
      exact one_notMem_subfieldTraceOneInvSet_of_even hm (heval ▸ hbij.mapsTo hmem)
    have hx₂_01 : x₂ = 0 ∨ x₂ = 1 := by
      by_contra hx₂_not
      push Not at hx₂_not
      have hx₂_not_sub : x₂ ^ 2 ^ m ≠ x₂ := fun hsub ↦ by
        rcases (hnot_sub_of_ne_one hx₂ hsub).2 with rfl | rfl <;> tauto
      obtain ⟨hmem, heval⟩ :=
        subfield_case_of_not_mem_subfield hcard hcop one_ne_zero (one_pow _) hx₂_not_sub hx₂
      exact one_notMem_subfieldTraceOneInvSet_of_even hm (heval ▸ hbij.mapsTo hmem)
    rcases hx₁_01 with rfl | rfl <;> rcases hx₂_01 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (zero_add 1).symm
    · exact Or.inr (TauCeti.add_self_eq_zero_of_charTwo K 1).symm
    · exact Or.inl rfl
  · have hx₁_not_sub : x₁ ^ 2 ^ m ≠ x₁ := fun hsub ↦ hb1 (hnot_sub_of_ne_one hx₁ hsub).1
    have hx₂_not_sub : x₂ ^ 2 ^ m ≠ x₂ := fun hsub ↦ hb1 (hnot_sub_of_ne_one hx₂ hsub).1
    by_cases hb_sub : b ^ 2 ^ m = b
    · obtain ⟨hmem₁, heval₁⟩ :=
        subfield_case_of_not_mem_subfield hcard hcop hb0 hb_sub hx₁_not_sub hx₁
      obtain ⟨hmem₂, heval₂⟩ :=
        subfield_case_of_not_mem_subfield hcard hcop hb0 hb_sub hx₂_not_sub hx₂
      have hinv_eq : (x₁ ^ 2 + x₁)⁻¹ = (x₂ ^ 2 + x₂)⁻¹ :=
        hbij.injOn hmem₁ hmem₂ (heval₁.trans heval₂.symm)
      have hsq_eq : x₂ ^ 2 + 1 * x₂ = x₁ ^ 2 + 1 * x₁ := by
        simpa using (inv_injective hinv_eq).symm
      exact TauCeti.eq_or_eq_add_of_sq_add_mul_eq_of_charTwo rfl hsq_eq
    · obtain ⟨hγ₁_sq, -, hγ₁_ne, -, hmem₁_1, hmem₁_2, hnorm₁, htr₁⟩ :=
        non_subfield_case_dickson_package hcard hb_sub hx₁_not_sub hx₁
      obtain ⟨hγ₂_sq, -, hγ₂_ne, -, hmem₂_1, hmem₂_2, hnorm₂, htr₂⟩ :=
        non_subfield_case_dickson_package hcard hb_sub hx₂_not_sub hx₂
      obtain ⟨-, -, hα₁_ne, -, hroot₁, -, -⟩ :=
        quadratic_trace_one_of_not_mem_subfield hcard hx₁_not_sub
      obtain ⟨-, -, hα₂_ne, -, hroot₂, -, -⟩ :=
        quadratic_trace_one_of_not_mem_subfield hcard hx₂_not_sub
      set α₁ := x₁ + x₁ ^ 2 ^ m
      set β₁ := x₁ ^ (2 ^ m + 1)
      set δ₁ := β₁ ^ 2 + β₁ + α₁ * β₁
      set γ₁ := δ₁ ^ 2 ^ (m - 1)
      set α₂ := x₂ + x₂ ^ 2 ^ m
      set β₂ := x₂ ^ (2 ^ m + 1)
      set δ₂ := β₂ ^ 2 + β₂ + α₂ * β₂
      set γ₂ := δ₂ ^ 2 ^ (m - 1)
      have hd₁_eq : (Polynomial.dickson 1 (1 : K) j).eval (α₁ / γ₁) =
          (Polynomial.dickson 1 (1 : K) j).eval (α₂ / γ₂) :=
        CharTwo.eq_of_sq_eq_of_sq_eq hnorm₁ hnorm₂
      have hu1_eq : α₁ / γ₁ = α₂ / γ₂ := hbij.injOn hmem₁_1 hmem₂_1 hd₁_eq
      have hd₁_ne : (Polynomial.dickson 1 (1 : K) j).eval (α₁ / γ₁) ≠ 0 :=
        ne_zero_of_mem_subfieldTraceOneInvSet (hbij.mapsTo hmem₁_1)
      have hd₂_eq : (Polynomial.dickson 1 (1 : K) j).eval ((α₁ ^ 2 + α₁) / γ₁) =
          (Polynomial.dickson 1 (1 : K) j).eval ((α₂ ^ 2 + α₂) / γ₂) := by
        apply mul_left_cancel₀ hd₁_ne
        rw [htr₁, hd₁_eq, htr₂]
      have hu2_eq : (α₁ ^ 2 + α₁) / γ₁ = (α₂ ^ 2 + α₂) / γ₂ :=
        hbij.injOn hmem₁_2 hmem₂_2 hd₂_eq
      have hu1_ne : α₁ / γ₁ ≠ 0 := div_ne_zero hα₁_ne hγ₁_ne
      have hα_add_one_eq : α₁ + 1 = α₂ + 1 := by
        apply mul_right_cancel₀ hu1_ne
        have hfac₁ : (α₁ + 1) * (α₁ / γ₁) = (α₁ ^ 2 + α₁) / γ₁ := by ring
        have hfac₂ : (α₂ + 1) * (α₂ / γ₂) = (α₂ ^ 2 + α₂) / γ₂ := by ring
        rw [hfac₁, hu2_eq, ← hfac₂, hu1_eq]
      have hα_eq : α₁ = α₂ := add_right_cancel hα_add_one_eq
      have hγ_eq : γ₁ = γ₂ := by
        have h1 : γ₁⁻¹ = γ₂⁻¹ := by
          apply mul_left_cancel₀ hα₁_ne
          rw [← div_eq_mul_inv, hu1_eq, ← hα_eq, div_eq_mul_inv]
        exact inv_injective h1
      have hδ_eq : δ₁ = δ₂ := by rw [← hγ₁_sq, ← hγ₂_sq, hγ_eq]
      have hβ_quad : β₂ ^ 2 + (α₁ + 1) * β₂ = β₁ ^ 2 + (α₁ + 1) * β₁ := by
        calc β₂ ^ 2 + (α₁ + 1) * β₂ = δ₂ := by dsimp only [δ₂]; rw [← hα_eq]; ring
          _ = δ₁ := hδ_eq.symm
          _ = β₁ ^ 2 + (α₁ + 1) * β₁ := by dsimp only [δ₁]; ring
      have hx₁_quad : x₁ ^ 2 + α₁ * x₁ = β₁ :=
        (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hroot₁
      have hx₂_quad : x₂ ^ 2 + α₁ * x₂ = β₂ := by
        rw [hα_eq]
        exact (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hroot₂
      have hconj_val (z : K) :
          (z ^ 2 ^ m + 1) ^ (j * (2 ^ m - 1)) + (z ^ 2 ^ m) ^ (j * (2 ^ m - 1)) =
            ((z + 1) ^ (j * (2 ^ m - 1)) + z ^ (j * (2 ^ m - 1))) ^ 2 ^ m := by
        rw [add_pow_expChar_pow, pow_right_comm (z + 1) (j * (2 ^ m - 1)) (2 ^ m),
          pow_right_comm z (j * (2 ^ m - 1)) (2 ^ m), add_pow_expChar_pow, one_pow]
      rcases TauCeti.eq_or_eq_add_of_sq_add_mul_eq_of_charTwo rfl hβ_quad with hβ_eq | hβ_shift
      · rw [← hβ_eq] at hx₁_quad
        rcases TauCeti.eq_or_eq_add_of_sq_add_mul_eq_of_charTwo hx₁_quad hx₂_quad with h1 | h2
        · exact Or.inl h1
        · exfalso
          have hx₂_conj : x₂ = x₁ ^ 2 ^ m := by
            dsimp only [α₁] at h2
            rw [h2, ← add_assoc, TauCeti.add_self_eq_zero_of_charTwo K, zero_add]
          rw [hx₂_conj, hconj_val, hx₁] at hx₂
          exact hb_sub hx₂
      · have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        have hx₁_shift_quad : (x₁ + 1) ^ 2 + α₁ * (x₁ + 1) = β₂ := by
          rw [hβ_shift, ← hx₁_quad]
          linear_combination x₁ * h2
        rcases TauCeti.eq_or_eq_add_of_sq_add_mul_eq_of_charTwo hx₁_shift_quad hx₂_quad with h1 | h2
        · exact Or.inr h1
        · exfalso
          have hx₂_conj : x₂ = x₁ ^ 2 ^ m + 1 := by
            dsimp only [α₁] at h2
            calc x₂ = (x₁ + x₁) + x₁ ^ 2 ^ m + 1 := by rw [h2]; abel
              _ = x₁ ^ 2 ^ m + 1 := by
                rw [TauCeti.add_self_eq_zero_of_charTwo K, zero_add]
          have hx₂_val : (x₂ + 1) ^ (j * (2 ^ m - 1)) + x₂ ^ (j * (2 ^ m - 1)) = b ^ 2 ^ m := by
            rw [hx₂_conj, add_assoc, TauCeti.add_self_eq_zero_of_charTwo K, add_zero,
              add_comm, hconj_val, hx₁]
          exact hb_sub (hx₂_val.symm.trans hx₂)

/-- At $b = 1$, the differential equation $(x + 1)^{j(2^m - 1)} + x^{j(2^m - 1)} = 1$ over
$\mathbb{F}_{2^{2m}}$ ($m$ even, $j > 0$, $\gcd(j, 2^m + 1) = 1$) has exactly the $2$ solutions
$x = 0$ and $x = 1$. -/
theorem diffTableCount_pow_mul_two_pow_sub_one_one {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (hj : 0 < j)
    (hcop : Nat.Coprime j (2 ^ m + 1)) :
    Function.diffTableCount (fun x : K ↦ x ^ (j * (2 ^ m - 1))) 1 1 = 2 := by
  classical
  have hle : Function.diffTableCount (fun x : K ↦ x ^ (j * (2 ^ m - 1))) 1 1 ≤ 2 :=
    diffTableCount_pow_mul_two_pow_sub_one_le_two hcard hm hj hcop one_ne_zero
  have hge : 2 ≤ Function.diffTableCount (fun x : K ↦ x ^ (j * (2 ^ m - 1))) 1 1 := by
    rw [diffTableCount_eq_card_filter_add]
    have hsub : ({0, 1} : Finset K) ⊆
        univ.filter (fun x : K ↦ (x + 1) ^ (j * (2 ^ m - 1)) + x ^ (j * (2 ^ m - 1)) = 1) := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      exact mem_filter.mpr
        ⟨mem_univ _, diff_pow_mul_two_pow_sub_one_at_zero_or_one hcard hj hx⟩
    calc 2 = #({0, 1} : Finset K) := (card_pair zero_ne_one).symm
      _ ≤ _ := card_le_card hsub
  exact le_antisymm hle hge

/-- **Theorem 2.4**: let $K$ be a finite field of characteristic $2$ and
cardinality $2^{2m}$ with $m$ even, and let $j$ be a positive integer satisfying
$\gcd(j, 2^m + 1) = 1$. Then $\mathcal{F}_1(x) = x^{j(2^m - 1)}$ is locally-APN over $K$. -/
theorem isLocallyAPN_pow_mul_two_pow_sub_one {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (hj : 0 < j)
    (hcop : Nat.Coprime j (2 ^ m + 1)) :
    IsLocallyAPN (fun x : K ↦ x ^ (j * (2 ^ m - 1))) :=
  isLocallyAPN_iff.mpr fun _ hb0 _ ↦
    diffTableCount_pow_mul_two_pow_sub_one_le_two hcard hm hj hcop hb0

/-- By the $b = 1$ case of the proof of Theorem 2.4 (noted in Section 3, line 620 of the paper),
the power function $\mathcal{F}_1(x) = x^{j(2^m - 1)}$ over $\mathbb{F}_{2^{2m}}$ ($m$ even,
$j > 0$, $\gcd(j, 2^m + 1) = 1$) is also $0$-APN. -/
theorem isZeroAPN_pow_mul_two_pow_sub_one {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (hj : 0 < j)
    (hcop : Nat.Coprime j (2 ^ m + 1)) :
    IsZeroAPN (fun x : K ↦ x ^ (j * (2 ^ m - 1))) := by
  have hd : 0 < j * (2 ^ m - 1) := Nat.mul_pos hj (two_pow_sub_one_pos_of_card_first hcard)
  rw [isZeroAPN_pow_iff hd]
  intro x hx0 hx1 heq
  have hsol : (x + 1) ^ (j * (2 ^ m - 1)) + x ^ (j * (2 ^ m - 1)) = 1 :=
    (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp heq
  have h0 : (0 + 1 : K) ^ (j * (2 ^ m - 1)) + (0 : K) ^ (j * (2 ^ m - 1)) = 1 :=
    diff_pow_mul_two_pow_sub_one_at_zero_or_one hcard hj (Or.inl rfl)
  have hle := diffTableCount_pow_mul_two_pow_sub_one_le_two hcard hm hj hcop (b := 1) one_ne_zero
  rcases (diffTableCount_one_le_two_iff _ 1).mp hle 0 x h0 hsol with rfl | h1
  · exact hx0 rfl
  · exact hx1 (by simpa using h1)

/-- At $b = 0$, the differential equation $(x + 1)^{j(2^m - 1)} + x^{j(2^m - 1)} = 0$ over
$\mathbb{F}_{2^{2m}}$ ($m$ even, $j > 0$, $\gcd(j, 2^m + 1) = 1$) has exactly $2^m - 2$ solutions
in $K$. -/
theorem diffTableCount_pow_mul_two_pow_sub_one_zero {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hj : 0 < j) (hcop : Nat.Coprime j (2 ^ m + 1)) :
    Function.diffTableCount (fun x : K ↦ x ^ (j * (2 ^ m - 1))) 1 0 = 2 ^ m - 2 := by
  classical
  rw [diffTableCount_eq_card_filter_add]
  have hfilter :
      (univ.filter fun x : K ↦ (x + 1) ^ (j * (2 ^ m - 1)) + x ^ (j * (2 ^ m - 1)) = 0) =
        univ.filter fun x : K ↦ x ^ 2 ^ m = x ∧ x ≠ 0 ∧ x ≠ 1 := by
    ext x
    simp only [mem_filter, mem_univ, true_and,
      pow_mul_two_pow_sub_one_add_eq_zero_iff hcard hj hcop]
  rw [hfilter, card_filter_pow_two_pow_eq_self_and_ne hcard]

/-- **Proposition 2.5, Part 1**: over a finite field $K$ of characteristic $2$
and cardinality $2^{2m}$ with $m$ even, $j > 0$, and $\gcd(j, 2^m + 1) = 1$, the differential
uniformity of $\mathcal{F}_1(x) = x^{j(2^m - 1)}$ is $2^m - 2$. -/
theorem differentialUniformity_pow_mul_two_pow_sub_one {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (hj : 0 < j)
    (hcop : Nat.Coprime j (2 ^ m + 1)) :
    Function.differentialUniformity (fun x : K ↦ x ^ (j * (2 ^ m - 1))) = 2 ^ m - 2 := by
  have hm2 : 2 ≤ m := two_le_of_even_of_card_first hcard hm
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
  rw [differentialUniformity_pow_eq_iff]
  refine ⟨fun b ↦ ?_, ⟨0, diffTableCount_pow_mul_two_pow_sub_one_zero hcard hj hcop⟩⟩
  by_cases hb0 : b = 0
  · subst hb0
    exact (diffTableCount_pow_mul_two_pow_sub_one_zero hcard hj hcop).le
  · refine (diffTableCount_pow_mul_two_pow_sub_one_le_two hcard hm hj hcop hb0).trans (by omega)

/-- For $\mathcal{F}_1(x) = x^{j(2^m - 1)}$ and every nonzero $b \in K^\times$, the boomerang
solutions at $(1, b)$ are precisely the pairs $(x, x + 1)$ where $x$ solves
$(x + 1)^{j(2^m - 1)} + x^{j(2^m - 1)} = b$, so `boomerangCount` equals `Function.diffTableCount`
at $(1, b)$. -/
theorem boomerangCount_pow_mul_two_pow_sub_one_eq_diffTableCount {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (hj : 0 < j)
    (hcop : Nat.Coprime j (2 ^ m + 1)) {b : K} (hb0 : b ≠ 0) :
    boomerangCount (fun x : K ↦ x ^ (j * (2 ^ m - 1))) 1 b =
      Function.diffTableCount (fun x : K ↦ x ^ (j * (2 ^ m - 1))) 1 b := by
  set F : K → K := fun x : K ↦ x ^ (j * (2 ^ m - 1))
  have hrel (x y : K) :
      (F (x + 1) + F (y + 1) = b ∧ F x + F y = b) ↔ (y = x + 1 ∧ F (x + 1) + F x = b) := by
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hy, hx⟩ ↦ ?_⟩
    · have hsum : (F (x + 1) + F x) + (F (y + 1) + F y) = 0 := by
        calc (F (x + 1) + F x) + (F (y + 1) + F y) =
            (F (x + 1) + F (y + 1)) + (F x + F y) := by abel
          _ = b + b := by rw [h1, h2]
          _ = 0 := TauCeti.add_self_eq_zero_of_charTwo K b
      have hc : F (x + 1) + F x = F (y + 1) + F y :=
        (TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp hsum
      by_cases hc0 : F (x + 1) + F x = 0
      · have hx_sub := (pow_mul_two_pow_sub_one_add_eq_zero_iff hcard hj hcop x).mp hc0
        have hy_sub := (pow_mul_two_pow_sub_one_add_eq_zero_iff hcard hj hcop y).mp
          (hc.symm.trans hc0)
        have hFx : F x = 1 := pow_mul_two_pow_sub_one_eq_one_of_subfield hx_sub.1 hx_sub.2.1
        have hFy : F y = 1 := pow_mul_two_pow_sub_one_eq_one_of_subfield hy_sub.1 hy_sub.2.1
        rw [hFx, hFy, TauCeti.add_self_eq_zero_of_charTwo K] at h2
        exact False.elim (hb0 h2.symm)
      · have hle := diffTableCount_pow_mul_two_pow_sub_one_le_two hcard hm hj hcop hc0
        rcases (diffTableCount_one_le_two_iff F (F (x + 1) + F x)).mp hle x y rfl hc.symm with
          rfl | hy
        · rw [TauCeti.add_self_eq_zero_of_charTwo K] at h2
          exact False.elim (hb0 h2.symm)
        · refine ⟨hy, ?_⟩
          rw [hy, add_comm] at h2
          exact h2
    · subst hy
      refine ⟨?_, by rwa [add_comm]⟩
      rw [add_assoc, TauCeti.add_self_eq_zero_of_charTwo K, add_zero]
      exact hx
  rw [boomerangCount_def, diffTableCount_eq_natCard_add]
  refine Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1, ((hrel p.1 p.2).mp hp).2⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨(x, x + 1), (hrel x (x + 1)).mpr ⟨rfl, hx⟩⟩
      left_inv := fun ⟨⟨x, y⟩, hp⟩ ↦ Subtype.ext (Prod.ext rfl ((hrel x y).mp hp).1.symm)
      right_inv := fun ⟨x, _⟩ ↦ rfl }

/-- **Proposition 2.5, Part 2**: over a finite field $K$ of characteristic $2$
and cardinality $2^{2m}$ with $m$ even, $j > 0$, and $\gcd(j, 2^m + 1) = 1$, the boomerang
uniformity of $\mathcal{F}_1(x) = x^{j(2^m - 1)}$ equals $2$. -/
theorem boomerangUniformity_pow_mul_two_pow_sub_one {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (hj : 0 < j)
    (hcop : Nat.Coprime j (2 ^ m + 1)) :
    boomerangUniformity (fun x : K ↦ x ^ (j * (2 ^ m - 1))) = 2 := by
  rw [boomerangUniformity_pow_eq_iff]
  refine ⟨fun b hb0 ↦ ?_, ⟨1, one_ne_zero, ?_⟩⟩
  · rw [boomerangCount_pow_mul_two_pow_sub_one_eq_diffTableCount hcard hm hj hcop hb0]
    exact diffTableCount_pow_mul_two_pow_sub_one_le_two hcard hm hj hcop hb0
  · rw [boomerangCount_pow_mul_two_pow_sub_one_eq_diffTableCount hcard hm hj hcop one_ne_zero]
    exact diffTableCount_pow_mul_two_pow_sub_one_one hcard hm hj hcop

/-- For $m \ge 4$ even, $j > 0$, and $\gcd(j, 2^m + 1) = 1$, the boomerang uniformity ($2$) of
$\mathcal{F}_1(x) = x^{j(2^m - 1)}$ over $\mathbb{F}_{2^{2m}}$ is strictly less than its
differential uniformity ($2^m - 2$). -/
theorem boomerangUniformity_lt_differentialUniformity_pow_mul_two_pow_sub_one {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (hm4 : 4 ≤ m) (hj : 0 < j)
    (hcop : Nat.Coprime j (2 ^ m + 1)) :
    boomerangUniformity (fun x : K ↦ x ^ (j * (2 ^ m - 1))) <
      Function.differentialUniformity (fun x : K ↦ x ^ (j * (2 ^ m - 1))) := by
  rw [boomerangUniformity_pow_mul_two_pow_sub_one hcard hm hj hcop,
    differentialUniformity_pow_mul_two_pow_sub_one hcard hm hj hcop]
  have h16 : 16 ≤ 2 ^ m := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
  omega

/-- For $m \ge 4$ even, $j > 0$, and $\gcd(j, 2^m + 1) = 1$, the locally-APN power function
$\mathcal{F}_1(x) = x^{j(2^m - 1)}$ over $\mathbb{F}_{2^{2m}}$ is not APN. -/
theorem not_isAPN_pow_mul_two_pow_sub_one {m j : ℕ}
    (hcard : Fintype.card K = 2 ^ (2 * m)) (hm : Even m) (hm4 : 4 ≤ m) (hj : 0 < j)
    (hcop : Nat.Coprime j (2 ^ m + 1)) :
    ¬ Function.IsAPN (fun x : K ↦ x ^ (j * (2 ^ m - 1))) := by
  rw [isAPN_iff_differentialUniformity_eq_two,
    differentialUniformity_pow_mul_two_pow_sub_one hcard hm hj hcop]
  have h16 : 16 ≤ 2 ^ m := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
  omega

end FirstClass

/-! ### Concrete Intended-Domain Benchmark over $\mathbb{F}_{2^8}$ ($m = 4, j = 1, d = 15$) -/

section Benchmark

/-- Concrete benchmark for Theorem 2.4 and Proposition 2.5 on $\mathbb{F}_{2^8}$ ($m = 4, j = 1$,
exponent $d = 15$): $x \mapsto x^{15}$ on `GaloisField 2 8` is locally-APN and $0$-APN, has
boomerang uniformity $2$ and differential uniformity $14$, and is not APN. -/
theorem isLocallyAPN_galoisField_two_eight_pow_fifteen :
    IsLocallyAPN (fun x : GaloisField 2 8 ↦ x ^ 15) ∧
      IsZeroAPN (fun x : GaloisField 2 8 ↦ x ^ 15) ∧
      boomerangUniformity (fun x : GaloisField 2 8 ↦ x ^ 15) = 2 ∧
      Function.differentialUniformity (fun x : GaloisField 2 8 ↦ x ^ 15) = 14 ∧
      ¬ Function.IsAPN (fun x : GaloisField 2 8 ↦ x ^ 15) := by
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  have hcard : Fintype.card (GaloisField 2 8) = 2 ^ (2 * 4) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
  have hm : Even 4 := by decide
  have hm4 : 4 ≤ 4 := le_rfl
  have hj : 0 < 1 := by decide
  have hcop : Nat.Coprime 1 (2 ^ 4 + 1) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using isLocallyAPN_pow_mul_two_pow_sub_one hcard hm hj hcop
  · simpa using isZeroAPN_pow_mul_two_pow_sub_one hcard hm hj hcop
  · simpa using boomerangUniformity_pow_mul_two_pow_sub_one hcard hm hj hcop
  · simpa using differentialUniformity_pow_mul_two_pow_sub_one hcard hm hj hcop
  · simpa using not_isAPN_pow_mul_two_pow_sub_one hcard hm hm4 hj hcop

/-- Counterexample at $m = 2$, $j = 1$ to the prose claim that $\mathcal{F}_1$ is never APN for
even $m$ (`More_APN-like_Power_Functions.tex:97, 198, 396`): over `GaloisField 2 4`,
$\mathcal{F}_1(x) = x^{1 \cdot (2^2 - 1)} = x^3$ has differential uniformity $2$ and is APN. -/
theorem isAPN_galoisField_two_four_pow_three :
    Function.IsAPN (fun x : GaloisField 2 4 ↦ x ^ (1 * (2 ^ 2 - 1))) := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ (2 * 2) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
  rw [isAPN_iff_differentialUniformity_eq_two,
    differentialUniformity_pow_mul_two_pow_sub_one hcard (by decide) (by decide) (by decide)]
  decide

/-- Counterexample at $m = 2$, $j = 1$ to the prose claim that $\Delta_{\mathcal{F}_1} <
\delta_{\mathcal{F}_1}$ for all even $m$ (`More_APN-like_Power_Functions.tex:97, 199, 396`):
over `GaloisField 2 4`, both uniformities equal $2$. -/
theorem not_boomerangUniformity_lt_differentialUniformity_galoisField_two_four_pow_three :
    ¬ (boomerangUniformity (fun x : GaloisField 2 4 ↦ x ^ (1 * (2 ^ 2 - 1))) <
      Function.differentialUniformity (fun x : GaloisField 2 4 ↦ x ^ (1 * (2 ^ 2 - 1)))) := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ (2 * 2) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
  rw [boomerangUniformity_pow_mul_two_pow_sub_one hcard (by decide) (by decide) (by decide),
    differentialUniformity_pow_mul_two_pow_sub_one hcard (by decide) (by decide) (by decide)]
  decide

end Benchmark

end Papers.arxiv_2209_13456

end
