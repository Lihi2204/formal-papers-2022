module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Omar, "Sets Avoiding Full-Rank
   Three-Point Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small", arXiv:2208.14266,
   https://arxiv.org/abs/2208.14266. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14266.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Chernoff Monomial Bounds and Slice-Rank Exponential Base Estimates

This module establishes the analytic and probabilistic estimates on `lowDegreeMonomialCount`,
`sliceRankObj`, and `sliceRankConst` used in Mohamed Omar, *Sets Avoiding Full-Rank Three-Point
Patterns in $(\mathbb{F}_q^n)^k$ Are Exponentially Small* (`arXiv:2208.14266v1`), proved strictly
under standard Lean axioms:

1. **Chernoff / Generating-Function Monomial Count Bounds**:
   `lowDegreeMonomialCount_le_rpow` bounds the number of `N`-variable `{0, …, q - 1}`-degree
   tuples of total degree at most `B ≤ N * b` by `((1 - x ^ q) / (x ^ b * (1 - x))) ^ N` for all
   `x ∈ (0, 1)` (following Lemma 5 of Naslund, 2020), specializing at `r = 3` to
   `lowDegreeMonomialCount_le_sliceRankObj_pow` and `lowDegreeMonomialCount_le_sliceRankConst_pow`.
2. **Exact Small-`q` Values, Minimum Attainment, and `r ≥ 4` Obstruction**:
   `one_le_sliceRankConst`, `sliceRankConst_two`, `sliceRankConst_lt_self`,
   `exists_isMinOn_sliceRankObj` (attaining `sliceRankConst q` on `Set.Ioo (0 : ℝ) 1` for `2 ≤ q`),
   and `card_le_rPointChernoffObj_of_four_le` (showing the `r`-point Chernoff base is at least `q`
   for all `r ≥ 4`).
3. **Explicit Linear Bounds on `sliceRankConst q`**:
   `sliceRankConst_lower_of_two_le`, `sliceRankConst_upper_of_three_le`, and
   `sliceRankConst_bounds` establishing `0.8414 * q ≤ sliceRankConst q ≤ 0.9184 * q` for all
   `3 ≤ q` (following Proposition 4.12 of Blasiak, Church, Cohn, Grochow, Naslund, Sawin, and
   Umans, 2017), together with `sliceRankConst_two_gt_upper` showing `3 ≤ q` is sharp for the
   upper coefficient `0.9184`.

## Main declarations

* `Papers.arxiv_2208_14266.lowDegreeMonomialCount_le_rpow`
* `Papers.arxiv_2208_14266.lowDegreeMonomialCount_le_sliceRankObj_pow`
* `Papers.arxiv_2208_14266.lowDegreeMonomialCount_le_sliceRankConst_pow`
* `Papers.arxiv_2208_14266.one_le_sliceRankObj`
* `Papers.arxiv_2208_14266.one_le_sliceRankConst`
* `Papers.arxiv_2208_14266.sliceRankConst_pos`
* `Papers.arxiv_2208_14266.sliceRankConst_two`
* `Papers.arxiv_2208_14266.sliceRankConst_two_gt_upper`
* `Papers.arxiv_2208_14266.sliceRankConst_lower_of_two_le`
* `Papers.arxiv_2208_14266.sliceRankConst_upper_of_three_le`
* `Papers.arxiv_2208_14266.sliceRankConst_bounds`
* `Papers.arxiv_2208_14266.sliceRankConst_lt_self`
* `Papers.arxiv_2208_14266.exists_isMinOn_sliceRankObj`
* `Papers.arxiv_2208_14266.card_le_rPointChernoffObj_of_four_le`

## Source correspondence

* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, lines 161–166:
  `lowDegreeMonomialCount_le_rpow`, `lowDegreeMonomialCount_le_sliceRankObj_pow`,
  `lowDegreeMonomialCount_le_sliceRankConst_pow`.
* `Three-Point_Patterns__arXiv_Aug_30_2022_.tex`, line 167:
  `one_le_sliceRankConst`, `sliceRankConst_lt_self`, `exists_isMinOn_sliceRankObj`,
  `card_le_rPointChernoffObj_of_four_le`, `sliceRankConst_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14266

private theorem pow_rpow_eq_rpow_mul {y : ℝ} (hy : 0 ≤ y) (n : ℕ) (a : ℝ) :
    (y ^ n) ^ a = y ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast y n, ← Real.rpow_mul hy]

private theorem rpow_pow_eq_rpow_mul {y : ℝ} (hy : 0 ≤ y) (a : ℝ) (n : ℕ) :
    (y ^ a) ^ n = y ^ (a * (n : ℝ)) := by
  rw [← Real.rpow_natCast (y ^ a) n, ← Real.rpow_mul hy]

private theorem le_sub_inv_of_mul_le {a b c : ℝ} (hc : 0 < c) (h : a * c ≤ b * c - 1) :
    a ≤ b - c⁻¹ := by
  have hmul : (a + c⁻¹) * c ≤ b * c := by
    calc (a + c⁻¹) * c = a * c + 1 := by rw [add_mul, inv_mul_cancel₀ hc.ne']
      _ ≤ b * c := by linarith
  linarith [le_of_mul_le_mul_right hmul hc]

/-! ### 1. Generating-Function / Chernoff Bounds on `lowDegreeMonomialCount` -/

private theorem geom_sum_fin_eq {q : ℕ} {x : ℝ} (hx : x ≠ 1) :
    (∑ a : Fin q, x ^ (a : ℕ)) = (1 - x ^ q) / (1 - x) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j) q, geom_sum_eq hx q]
  have h1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h2 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp
  ring

private theorem geom_sum_range_eq {q : ℕ} {x : ℝ} (hx : x ≠ 1) :
    (∑ j ∈ Finset.range q, x ^ j) = (1 - x ^ q) / (1 - x) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ x ^ j) q, geom_sum_fin_eq hx]

/-- Generating-function / Chernoff upper bound on `lowDegreeMonomialCount q N B`: when `(B : ℝ) ≤
N * b` and `x ∈ (0, 1)`, the number of `N`-tuples in `{0, …, q - 1}^N` of coordinate sum at most
`B` is at most `((1 - x ^ q) / (x ^ b * (1 - x))) ^ N`. -/
theorem lowDegreeMonomialCount_le_rpow {q N B : ℕ} (hq : 1 ≤ q) {b x : ℝ}
    (hB : (B : ℝ) ≤ (N : ℝ) * b) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (lowDegreeMonomialCount q N B : ℝ) ≤
      ((1 - x ^ q) / (x ^ b * (1 - x))) ^ N := by
  rcases hx with ⟨hx0, hx1⟩
  rw [lowDegreeMonomialCount_def]
  set S : Finset (Fin N → Fin q) :=
    Finset.univ.filter fun e : Fin N → Fin q ↦ (∑ t : Fin N, (e t : ℕ)) ≤ B
  set Z : ℝ := (1 - x ^ q) / (1 - x)
  have hZ_pos : 0 < Z :=
    div_pos (sub_pos.mpr (pow_lt_one₀ hx0.le hx1 (by omega))) (sub_pos.mpr hx1)
  have hterm : ∀ e ∈ S, x ^ ((N : ℝ) * b) ≤ ∏ t : Fin N, x ^ (e t : ℕ) := by
    intro e he
    have hexp : ((∑ t : Fin N, (e t : ℕ) : ℕ) : ℝ) ≤ (N : ℝ) * b :=
      (Nat.cast_le.mpr (Finset.mem_filter.mp he).2).trans hB
    calc x ^ ((N : ℝ) * b)
        ≤ x ^ (((∑ t : Fin N, (e t : ℕ) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hexp
      _ = x ^ (∑ t : Fin N, (e t : ℕ)) := Real.rpow_natCast x _
      _ = ∏ t : Fin N, x ^ (e t : ℕ) :=
          (Finset.prod_pow_eq_pow_sum Finset.univ (fun t : Fin N ↦ (e t : ℕ)) x).symm
  have hsum_S : (S.card : ℝ) * x ^ ((N : ℝ) * b) ≤ Z ^ N := by
    calc (S.card : ℝ) * x ^ ((N : ℝ) * b)
        = ∑ _e ∈ S, x ^ ((N : ℝ) * b) := by simp
      _ ≤ ∑ e ∈ S, ∏ t : Fin N, x ^ (e t : ℕ) := Finset.sum_le_sum hterm
      _ ≤ ∑ e : Fin N → Fin q, ∏ t : Fin N, x ^ (e t : ℕ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            Finset.prod_nonneg fun _ _ ↦ pow_nonneg hx0.le _
      _ = Z ^ N := by
          rw [← Fintype.prod_sum (fun (_ : Fin N) (a : Fin q) ↦ x ^ (a : ℕ)),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, geom_sum_fin_eq hx1.ne]
  have hrpow_N : x ^ ((N : ℝ) * b) = (x ^ b) ^ N := by
    rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_natCast]
  have hxb_pos : 0 < x ^ b := Real.rpow_pos_of_pos hx0 b
  have hprob : (S.card : ℝ) / Z ^ N ≤ (x ^ b)⁻¹ ^ N := by
    rw [inv_pow, div_le_iff₀ (pow_pos hZ_pos N)]
    rw [hrpow_N] at hsum_S
    calc (S.card : ℝ) ≤ Z ^ N / (x ^ b) ^ N := (le_div_iff₀ (pow_pos hxb_pos N)).mpr hsum_S
      _ = ((x ^ b) ^ N)⁻¹ * Z ^ N := by rw [div_eq_inv_mul]
  have hbound : (S.card : ℝ) ≤ (Z * (x ^ b)⁻¹) ^ N := by
    rw [mul_comm, mul_pow]
    exact (div_le_iff₀ (pow_pos hZ_pos N)).mp hprob
  refine hbound.trans_eq ?_
  congr 1
  simp only [Z, ← div_eq_mul_inv, div_div, mul_comm (1 - x)]

/-- For `1 ≤ q` and any `x ∈ (0, 1)`, the three-point degree-bounded monomial count in `k * n`
variables is bounded above by `(sliceRankObj q x) ^ (k * n)`. -/
theorem lowDegreeMonomialCount_le_sliceRankObj_pow {q : ℕ} (hq : 1 ≤ q) (k n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (lowDegreeMonomialCount q (k * n) (k * n * (q - 1) / 3) : ℝ) ≤
      (sliceRankObj q x) ^ (k * n) := by
  have hcast : (((3 * (k * n * (q - 1) / 3) : ℕ) : ℝ)) ≤ (((k * n * (q - 1) : ℕ) : ℝ)) :=
    Nat.cast_le.mpr (Nat.mul_div_le _ 3)
  have hdiv_real : (3 : ℝ) * ((k * n * (q - 1) / 3 : ℕ) : ℝ) ≤
      ((k * n : ℕ) : ℝ) * ((q : ℝ) - 1) := by
    simpa [Nat.cast_mul, Nat.cast_sub hq] using hcast
  simpa [sliceRankObj_apply] using
    lowDegreeMonomialCount_le_rpow hq (b := ((q : ℝ) - 1) / 3) (by linarith) hx

/-- Optimizing over `x ∈ (0, 1)`, the three-point degree-bounded monomial count in `k * n`
variables is bounded above by `(sliceRankConst q) ^ (k * n)`. -/
theorem lowDegreeMonomialCount_le_sliceRankConst_pow {q : ℕ} (hq : 1 ≤ q) (k n : ℕ) :
    (lowDegreeMonomialCount q (k * n) (k * n * (q - 1) / 3) : ℝ) ≤
      (sliceRankConst q) ^ (k * n) := by
  set N : ℕ := k * n
  by_cases hN : N = 0
  · rw [hN, pow_zero, lowDegreeMonomialCount_def]
    have hcard : (Finset.univ.filter fun e : Fin 0 → Fin q ↦
        (∑ t : Fin 0, (e t : ℕ)) ≤ 0 * (q - 1) / 3).card ≤ 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hcard
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    set M : ℝ := (lowDegreeMonomialCount q N (N * (q - 1) / 3) : ℝ)
    have hM_nonneg : 0 ≤ M := Nat.cast_nonneg _
    have hroot : M ^ (1 / (N : ℝ)) ≤ sliceRankConst q := by
      rw [le_sliceRankConst_iff]
      intro x hx
      calc M ^ (1 / (N : ℝ))
          ≤ ((sliceRankObj q x ^ N) : ℝ) ^ (1 / (N : ℝ)) :=
            Real.rpow_le_rpow hM_nonneg
              (lowDegreeMonomialCount_le_sliceRankObj_pow hq k n hx) (by positivity)
        _ = sliceRankObj q x := by
            rw [pow_rpow_eq_rpow_mul (sliceRankObj_nonneg q hx) N,
              mul_one_div_cancel hN_pos.ne', Real.rpow_one]
    calc M = (M ^ (1 / (N : ℝ))) ^ N := by
            rw [rpow_pow_eq_rpow_mul hM_nonneg _ N, one_div_mul_cancel hN_pos.ne', Real.rpow_one]
      _ ≤ (sliceRankConst q) ^ N :=
            pow_le_pow_left₀ (Real.rpow_nonneg hM_nonneg _) hroot N

/-! ### 2. Positivity, Exact `q = 2` Value, and `r ≥ 4` Obstruction -/

/-- For `1 ≤ q` and `x ∈ (0, 1)`, `1 ≤ sliceRankObj q x`. -/
theorem one_le_sliceRankObj {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ sliceRankObj q x := by
  rcases hx with ⟨hx0, hx1⟩
  have hgeom : 1 ≤ (1 - x ^ q) / (1 - x) := by
    rw [← geom_sum_range_eq hx1.ne]
    exact (show (1 : ℝ) = x ^ 0 by simp).trans_le
      (Finset.single_le_sum (fun j _ ↦ pow_nonneg hx0.le j) (Finset.mem_range.mpr hq))
  have hexp_nonneg : 0 ≤ ((q : ℝ) - 1) / 3 := by
    have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
    linarith
  have hrpow_le : x ^ (((q : ℝ) - 1) / 3) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hexp_nonneg
  have hrpow_pos : 0 < x ^ (((q : ℝ) - 1) / 3) := Real.rpow_pos_of_pos hx0 _
  have hdiv : sliceRankObj q x = ((1 - x ^ q) / (1 - x)) / x ^ (((q : ℝ) - 1) / 3) := by
    rw [sliceRankObj_apply, div_div, mul_comm]
  rw [hdiv, le_div_iff₀ hrpow_pos]
  linarith

/-- For `1 ≤ q`, the slice-rank base satisfies `1 ≤ sliceRankConst q`. -/
theorem one_le_sliceRankConst {q : ℕ} (hq : 1 ≤ q) :
    1 ≤ sliceRankConst q :=
  (le_sliceRankConst_iff q).mpr fun _ hx ↦ one_le_sliceRankObj hq hx

/-- For `1 ≤ q`, `0 < sliceRankConst q`. -/
theorem sliceRankConst_pos {q : ℕ} (hq : 1 ≤ q) :
    0 < sliceRankConst q :=
  zero_lt_one.trans_le (one_le_sliceRankConst hq)

private theorem two_rpow_two_thirds_cubed :
    ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 4 := by
  rw [rpow_pow_eq_rpow_mul (by norm_num) _ 3]
  norm_num

/-- At `q = 2`, the slice-rank exponential base equals `3 / 2 ^ (2 / 3)` (attained at `x = 1 / 2`).
-/
theorem sliceRankConst_two :
    sliceRankConst 2 = 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  set a : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha3 : a ^ 3 = 1 / 2 := by
    rw [rpow_pow_eq_rpow_mul (by norm_num) _ 3,
      show (-(1 : ℝ) / 3) * (3 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    norm_num
  have ha2 : 3 * a ^ 2 = 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [rpow_pow_eq_rpow_mul (by norm_num) _ 2,
      show (-(1 : ℝ) / 3) * (2 : ℕ) = -((2 : ℝ) / 3) by push_cast; ring,
      Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
  have hobj_eq : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      sliceRankObj 2 x = (1 + x) / x ^ ((1 : ℝ) / 3) := by
    intro x ⟨_, hx1⟩
    rw [sliceRankObj_apply, show (((2 : ℕ) : ℝ) - 1) / 3 = (1 : ℝ) / 3 by norm_num,
      show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
      mul_div_mul_right _ _ (sub_ne_zero.mpr hx1.ne.symm)]
  apply le_antisymm
  · have hx_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine (sliceRankConst_le_of_mem_Ioo 2 hx_half).trans ?_
    rw [hobj_eq hx_half]
    set y : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 3)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
    have hy3 : y ^ 3 = 1 / 2 := by
      rw [rpow_pow_eq_rpow_mul (by norm_num) _ 3]
      norm_num
    have hya : y = a := by
      have hdiff : (y - a) * (y ^ 2 + y * a + a ^ 2) = 0 := by linarith
      have hpos : 0 < y ^ 2 + y * a + a ^ 2 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')
    rw [hya, ← ha2, div_le_iff₀ ha_pos]
    linarith [show 3 * a ^ 2 * a = 3 * a ^ 3 by ring, ha3]
  · rw [le_sliceRankConst_iff]
    intro x hx
    rw [hobj_eq hx, ← ha2]
    set y : ℝ := x ^ ((1 : ℝ) / 3)
    have hy_pos : 0 < y := Real.rpow_pos_of_pos hx.1 _
    have hy3 : y ^ 3 = x := by
      rw [rpow_pow_eq_rpow_mul hx.1.le _ 3, show ((1 : ℝ) / 3) * (3 : ℕ) = 1 by norm_num,
        Real.rpow_one]
    rw [le_div_iff₀ hy_pos]
    have hid : 1 + x - 3 * a ^ 2 * y = (y - a) ^ 2 * (y + 2 * a) := by
      rw [← hy3]
      linear_combination (2 : ℝ) * ha3.symm
    have hnonneg : 0 ≤ (y - a) ^ 2 * (y + 2 * a) := by positivity
    linarith

/-- At `q = 2`, `0.9184 * 2 < sliceRankConst 2`, showing the hypothesis `3 ≤ q` in the upper bound
`sliceRankConst q ≤ 0.9184 * q` is sharp. -/
theorem sliceRankConst_two_gt_upper :
    0.9184 * (2 : ℝ) < sliceRankConst 2 := by
  rw [sliceRankConst_two]
  have hc_pos : 0 < 3 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  by_contra! hle
  have hpow : (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (0.9184 * (2 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hc_pos.le hle 3
  rw [div_pow, two_rpow_two_thirds_cubed] at hpow
  norm_num at hpow

/-- Obstruction for `r ≥ 4`: for any `r ≥ 4`, `q ≥ 1`, and `x ∈ (0, 1)`, the `r`-point Chernoff
base `(1 - x ^ q) / (x ^ ((q - 1) / (r / (r - 2))) * (1 - x))` is at least `q`, yielding no
exponential saving over `q ^ (k * n)`. -/
theorem card_le_rPointChernoffObj_of_four_le {r q : ℕ} (hr : 4 ≤ r) (hq : 1 ≤ q)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (q : ℝ) ≤ (1 - x ^ q) / (x ^ (((q : ℝ) - 1) / ((r : ℝ) / ((r : ℝ) - 2))) * (1 - x)) := by
  rcases hx with ⟨hx0, hx1⟩
  have hr_real : (4 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  set m : ℝ := (r : ℝ) / ((r : ℝ) - 2)
  have hm_pos : 0 < m := div_pos (by linarith) (by linarith)
  have hm_le_two : m ≤ 2 := (div_le_iff₀ (by linarith : (0 : ℝ) < (r : ℝ) - 2)).mpr (by linarith)
  have hrpow_le : x ^ (((q : ℝ) - 1) / m) ≤ x ^ (((q : ℝ) - 1) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le
      (div_le_div_of_nonneg_left (by linarith) hm_pos hm_le_two)
  have hpair : ∀ j ∈ Finset.range q,
      2 * x ^ (((q : ℝ) - 1) / 2) ≤ x ^ j + x ^ (q - 1 - j) := by
    intro j hj
    have hj_lt : j < q := Finset.mem_range.mp hj
    set u : ℝ := x ^ ((j : ℝ) / 2)
    set v : ℝ := x ^ (((q - 1 - j : ℕ) : ℝ) / 2)
    have hu2 : u ^ 2 = x ^ j := by
      rw [rpow_pow_eq_rpow_mul hx0.le _ 2, show ((j : ℝ) / 2) * (2 : ℕ) = (j : ℝ) by ring_nf,
        Real.rpow_natCast]
    have hv2 : v ^ 2 = x ^ (q - 1 - j) := by
      rw [rpow_pow_eq_rpow_mul hx0.le _ 2,
        show (((q - 1 - j : ℕ) : ℝ) / 2) * (2 : ℕ) = ((q - 1 - j : ℕ) : ℝ) by ring_nf,
        Real.rpow_natCast]
    have huv : u * v = x ^ (((q : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add hx0]
      congr 1
      have hnat : j + (q - 1 - j) = q - 1 := Nat.add_sub_of_le (Nat.le_sub_one_of_lt hj_lt)
      have hcast : (j : ℝ) + ((q - 1 - j : ℕ) : ℝ) = (q : ℝ) - 1 := by
        calc (j : ℝ) + ((q - 1 - j : ℕ) : ℝ)
            = ((j + (q - 1 - j) : ℕ) : ℝ) := (Nat.cast_add j (q - 1 - j)).symm
          _ = ((q - 1 : ℕ) : ℝ) := by rw [hnat]
          _ = (q : ℝ) - 1 := by simp [Nat.cast_sub hq]
      linarith
    nlinarith [sq_nonneg (u - v)]
  have hsum2 : (q : ℝ) * (2 * x ^ (((q : ℝ) - 1) / 2)) ≤
      2 * (∑ j ∈ Finset.range q, x ^ j) := by
    calc (q : ℝ) * (2 * x ^ (((q : ℝ) - 1) / 2))
        = ∑ _j ∈ Finset.range q, 2 * x ^ (((q : ℝ) - 1) / 2) := by simp
      _ ≤ ∑ j ∈ Finset.range q, (x ^ j + x ^ (q - 1 - j)) := Finset.sum_le_sum hpair
      _ = (∑ j ∈ Finset.range q, x ^ j) + ∑ j ∈ Finset.range q, x ^ (q - 1 - j) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ j ∈ Finset.range q, x ^ j := by
          rw [Finset.sum_range_reflect (fun j ↦ x ^ j) q, two_mul]
  have hsum : (q : ℝ) * x ^ (((q : ℝ) - 1) / m) ≤ (1 - x ^ q) / (1 - x) := by
    rw [← geom_sum_range_eq hx1.ne]
    calc (q : ℝ) * x ^ (((q : ℝ) - 1) / m)
        ≤ (q : ℝ) * x ^ (((q : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg q)
      _ ≤ ∑ j ∈ Finset.range q, x ^ j := by linarith
  have hdiv : (q : ℝ) ≤ ((1 - x ^ q) / (1 - x)) / x ^ (((q : ℝ) - 1) / m) :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).mpr hsum
  simpa only [div_div, mul_comm (1 - x)] using hdiv

/-! ### 3. Explicit Linear Bounds `0.8414 * q ≤ sliceRankConst q ≤ 0.9184 * q` -/

private noncomputable def phi (u : ℝ) : ℝ :=
  (Real.exp (u / 3) - Real.exp (-2 * u / 3)) / u

private theorem phi_pos {u : ℝ} (hu : 0 < u) : 0 < phi u :=
  div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) hu

private theorem sliceRankObj_exp_neg_div_eq_phi {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    sliceRankObj q (Real.exp (-t)) / (q : ℝ) = phi ((q : ℝ) * t) / phi t := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set e₁ : ℝ := Real.exp (t / 3)
  set e₂ : ℝ := Real.exp ((q : ℝ) * t / 3)
  have he₁_pos : 0 < e₁ := Real.exp_pos _
  have he₂_pos : 0 < e₂ := Real.exp_pos _
  have hexp_t : Real.exp (-t) = (e₁ ^ 3)⁻¹ := by
    rw [show e₁ ^ 3 = Real.exp t by rw [← Real.exp_nat_mul]; congr 1; ring, Real.exp_neg]
  have hexp_qt : (Real.exp (-t)) ^ q = (e₂ ^ 3)⁻¹ := by
    rw [← Real.exp_nat_mul, show e₂ ^ 3 = Real.exp ((q : ℝ) * t) by
      rw [← Real.exp_nat_mul]; congr 1; ring, ← Real.exp_neg]
    congr 1
    ring
  have hexp_rpow : (Real.exp (-t)) ^ (((q : ℝ) - 1) / 3) = e₁ / e₂ := by
    rw [Real.rpow_def_of_pos (Real.exp_pos (-t)), Real.log_exp, ← Real.exp_sub]
    congr 1
    ring
  have hexp_m2t : Real.exp (-2 * t / 3) = (e₁ ^ 2)⁻¹ := by
    rw [show e₁ ^ 2 = Real.exp (2 * t / 3) by rw [← Real.exp_nat_mul]; congr 1; ring,
      ← Real.exp_neg]
    congr 1
    ring
  have hexp_m2qt : Real.exp (-2 * ((q : ℝ) * t) / 3) = (e₂ ^ 2)⁻¹ := by
    rw [show e₂ ^ 2 = Real.exp (2 * ((q : ℝ) * t) / 3) by rw [← Real.exp_nat_mul]; congr 1; ring,
      ← Real.exp_neg]
    congr 1
    ring
  have he₁_gt1 : 1 < e₁ := Real.one_lt_exp_iff.mpr (by linarith)
  have h1_sub_ne : 1 - (e₁ ^ 3)⁻¹ ≠ 0 := by
    linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ he₁_gt1 (by decide : (3 : ℕ) ≠ 0))]
  have he₁_diff_ne : e₁ - (e₁ ^ 2)⁻¹ ≠ 0 := by
    linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ he₁_gt1 (by decide : (2 : ℕ) ≠ 0))]
  rw [sliceRankObj_apply, phi, phi, hexp_qt, hexp_rpow, hexp_t, hexp_m2t, hexp_m2qt]
  field_simp [he₁_pos.ne', he₂_pos.ne', ht.ne', hq_pos.ne', h1_sub_ne, he₁_diff_ne]
  ring

private theorem phi_twenty_one_tenths_le :
    phi (21 / 10 : ℝ) ≤ 8416 / 10000 := by
  have hb := Real.exp_bound' (x := (7 / 10 : ℝ)) (by norm_num) (by norm_num)
    (n := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  set U₀ : ℝ := (30207773 / 15000000 : ℝ)
  have hexp_le : Real.exp (7 / 10 : ℝ) ≤ U₀ := hb.trans (by norm_num [U₀])
  have hexp_pos : 0 < Real.exp (7 / 10 : ℝ) := Real.exp_pos _
  have hinv_ge : (U₀ ^ 2)⁻¹ ≤ Real.exp (-2 * (21 / 10 : ℝ) / 3) := by
    rw [show Real.exp (-2 * (21 / 10 : ℝ) / 3) = ((Real.exp (7 / 10 : ℝ)) ^ 2)⁻¹ by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num]
    exact inv_anti₀ (pow_pos hexp_pos 2) (pow_le_pow_left₀ hexp_pos.le hexp_le 2)
  rw [phi, show (21 / 10 : ℝ) / 3 = 7 / 10 by norm_num]
  exact (div_le_div_of_nonneg_right (by linarith : _ ≤ U₀ - (U₀ ^ 2)⁻¹) (by norm_num)).trans
    (by norm_num [U₀])

private theorem phi_three_mul_ge_of_bounds {s c E₁ E₂ : ℝ} (hs : 0 < s) (hE₂ : 0 < E₂)
    (he₁ : E₁ ≤ Real.exp s) (he₂ : E₂ ≤ Real.exp (2 * s))
    (hpoly : c * (3 * s) * E₂ ≤ E₁ * E₂ - 1) :
    c ≤ phi (3 * s) := by
  have hexp_neg2s : Real.exp (-2 * s) ≤ E₂⁻¹ := by
    rw [show -2 * s = -(2 * s) by ring, Real.exp_neg]
    exact inv_anti₀ hE₂ he₂
  rw [phi, show (3 * s) / 3 = s by ring, show -2 * (3 * s) / 3 = -2 * s by ring,
    le_div_iff₀ (by positivity : 0 < 3 * s)]
  linarith [le_sub_inv_of_mul_le hE₂ hpoly]

private theorem phi_three_mul_ge_of_le_seven_fortieths {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 7 / 40) :
    (917 / 1000 : ℝ) ≤ phi (3 * s) := by
  have he1 := Real.sum_le_exp_of_nonneg hs0.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he1
  norm_num at he1
  have he2 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * s) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he2
  norm_num at he2
  set E₁ : ℝ := 1 + s + s ^ 2 / 2 + s ^ 3 / 6
  set E₂ : ℝ := 1 + 2 * s + 2 * s ^ 2
  have hexp_2s : E₂ ≤ Real.exp (2 * s) := by
    simp only [E₂]; linarith [show (2 * s) ^ 2 / 2 = 2 * s ^ 2 by ring]
  refine phi_three_mul_ge_of_bounds hs0 (by simp only [E₂]; positivity) he1 hexp_2s ?_
  have hsq_le : s ^ 2 ≤ (7 / 40 : ℝ) ^ 2 := pow_le_pow_left₀ hs0.le hs1 2
  set R : ℝ := s ^ 4 / 3 + 4 * s ^ 3 / 3 + (3503 / 1500 : ℝ) * ((7 / 40 : ℝ) ^ 2 - s ^ 2) +
    (501 / 500 : ℝ) * (7 / 40 - s) + 5113 / 2400000
  have hid : E₁ * E₂ - 1 - (917 / 1000 : ℝ) * (3 * s) * E₂ = s * R := by
    simp only [E₁, E₂, R]; ring
  have hR : 0 ≤ R := by
    have h1 : 0 ≤ (7 / 40 : ℝ) ^ 2 - s ^ 2 := sub_nonneg.mpr hsq_le
    have h2 : 0 ≤ (7 / 40 : ℝ) - s := sub_nonneg.mpr hs1
    simp only [R]; positivity
  linarith [mul_nonneg hs0.le hR]

/-- Upper bound on the slice-rank exponential base: for all `3 ≤ q`,
`sliceRankConst q ≤ 0.9184 * q`. -/
theorem sliceRankConst_upper_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    sliceRankConst q ≤ 0.9184 * (q : ℝ) := by
  by_cases hq3 : q = 3
  · subst hq3
    set y : ℝ := 21 / 25
    have hx_mem : y ^ 3 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num [y], by norm_num [y]⟩
    refine (sliceRankConst_le_of_mem_Ioo 3 hx_mem).trans ?_
    rw [sliceRankObj_apply]
    push_cast
    rw [pow_rpow_eq_rpow_mul (by norm_num [y]) 3,
      show ((3 : ℕ) : ℝ) * ((3 - 1) / 3) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num [y]
  · have hq4 : 4 ≤ q := by omega
    have hq1 : 1 ≤ q := by omega
    have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    set t : ℝ := (21 / 10 : ℝ) / (q : ℝ)
    have ht_pos : 0 < t := div_pos (by norm_num) hq_pos
    have hx_mem : Real.exp (-t) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
    refine (sliceRankConst_le_of_mem_Ioo q hx_mem).trans ((div_le_iff₀ hq_pos).mp ?_)
    rw [sliceRankObj_exp_neg_div_eq_phi hq1 ht_pos, mul_div_cancel₀ _ hq_pos.ne']
    set s : ℝ := (7 / 10 : ℝ) / (q : ℝ)
    have hs_pos : 0 < s := div_pos (by norm_num) hq_pos
    have hs_le : s ≤ 7 / 40 := by
      calc (7 / 10 : ℝ) / (q : ℝ)
          ≤ (7 / 10 : ℝ) / 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Nat.ofNat_le_cast.mpr hq4)
        _ = 7 / 40 := by norm_num
    rw [show t = 3 * s by simp only [t, s]; ring]
    exact (div_le_div₀ (by norm_num) phi_twenty_one_tenths_le (by norm_num)
      (phi_three_mul_ge_of_le_seven_fortieths hs_pos hs_le)).trans (by norm_num)

private theorem phi_le_one_of_le_three {t : ℝ} (ht0 : 0 < t) (ht3 : t ≤ 3) :
    phi t ≤ 1 := by
  set s : ℝ := t / 3 with hs_def
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs_def]; linarith
  have hb := Real.exp_bound' hs0.le hs1 (n := 3) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  set U : ℝ := 1 + s + s ^ 2 / 2 + 2 * s ^ 3 / 9
  have hexp_le : Real.exp s ≤ U := hb.trans (by simp only [U]; linarith)
  have hU_pos : 0 < U := by positivity
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hexp_neg2s : (U ^ 2)⁻¹ ≤ Real.exp (-2 * t / 3) := by
    rw [show Real.exp (-2 * t / 3) = ((Real.exp s) ^ 2)⁻¹ by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; rw [hs_def]; ring]
    exact inv_anti₀ (pow_pos hexp_pos 2) (pow_le_pow_left₀ hexp_pos.le hexp_le 2)
  rw [phi, ← hs_def, div_le_one ht0]
  suffices hU_bound : U ^ 3 - 1 ≤ 3 * s * U ^ 2 by
    have hmul : (U - (U ^ 2)⁻¹) * U ^ 2 ≤ (3 * s) * U ^ 2 := by
      have hdiv : (U - (U ^ 2)⁻¹) * U ^ 2 = U ^ 3 - 1 := by field_simp [hU_pos.ne']
      linarith
    have hstep : U - (U ^ 2)⁻¹ ≤ 3 * s := le_of_mul_le_mul_right hmul (pow_pos hU_pos 2)
    have ht_eq : t = 3 * s := by rw [hs_def]; ring
    linarith
  set R : ℝ := 4 * s / 3 + 3 * s ^ 2 / 4 + (59 / 216 : ℝ) * (1 - s ^ 4) +
    (1 / 6 : ℝ) * (1 - s ^ 5) + (2 / 27 : ℝ) * (1 - s ^ 6) +
    (8 / 729 : ℝ) * (1 - s ^ 7) + 5687 / 5832
  have hid : 3 * s * U ^ 2 - (U ^ 3 - 1) = s ^ 2 * R := by simp only [U, R]; ring
  have hR : 0 ≤ R := by
    have h4 : 0 ≤ 1 - s ^ 4 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs1)
    have h5 : 0 ≤ 1 - s ^ 5 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs1)
    have h6 : 0 ≤ 1 - s ^ 6 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs1)
    have h7 : 0 ≤ 1 - s ^ 7 := sub_nonneg.mpr (pow_le_one₀ hs0.le hs1)
    simp only [R]; positivity
  linarith [mul_nonneg (sq_nonneg s) hR]

private theorem cubic_pos_of_gt_neg_one {t : ℝ} (ht : -1 < t) :
    0 < 1 + t + t ^ 2 / 2 + t ^ 3 / 6 := by
  have hid : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 = (1 + t) + t ^ 2 * (3 + t) / 6 := by ring
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 ≤ 3 + t := by linarith
  rw [hid]
  positivity

private theorem cubic_le_exp_of_neg_one_le {d : ℝ} (hd : -1 ≤ d) :
    1 + d + d ^ 2 / 2 + d ^ 3 / 6 ≤ Real.exp d := by
  by_cases hd0 : 0 ≤ d
  · have h := Real.sum_le_exp_of_nonneg hd0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h
    linarith
  · push Not at hd0
    set u : ℝ := -d with hu_def
    have hu0 : 0 ≤ u := by rw [hu_def]; linarith
    have hu1 : u ≤ 1 := by rw [hu_def]; linarith
    have hb := Real.exp_bound' hu0 hu1 (n := 5) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    set Q : ℝ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 100
    have hexp_le : Real.exp u ≤ Q := hb.trans (by simp only [Q]; linarith)
    set P : ℝ := 1 - u + u ^ 2 / 2 - u ^ 3 / 6
    have hP_nonneg : 0 ≤ P := by
      have hid : P = (1 - u) + u ^ 2 * (3 - u) / 6 := by simp only [P]; ring
      have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
      have h3u : 0 ≤ 3 - u := by linarith
      rw [hid]; positivity
    have hPQ_le : P * Q ≤ 1 := by
      have hid : 1 - P * Q = u ^ 4 / 24 + 19 * u ^ 5 / 600 + 61 * u ^ 6 / 3600 +
          7 * u ^ 7 / 3600 + u ^ 8 / 600 := by simp only [P, Q]; ring
      have hnonneg : 0 ≤ 1 - P * Q := by rw [hid]; positivity
      linarith
    have hP_exp : P * Real.exp u ≤ 1 :=
      (mul_le_mul_of_nonneg_left hexp_le hP_nonneg).trans hPQ_le
    have hexp_d : Real.exp d = (Real.exp u)⁻¹ := by
      rw [show d = -u by rw [hu_def]; ring, Real.exp_neg]
    rw [show 1 + d + d ^ 2 / 2 + d ^ 3 / 6 = P by simp only [P, hu_def]; ring,
      hexp_d, inv_eq_one_div, le_div_iff₀ (Real.exp_pos u)]
    exact hP_exp

private theorem phi_lower_small {s : ℝ} (hs0 : 0 < s) (hs_half : s ≤ 1 / 2) :
    0.8414 ≤ phi (3 * s) := by
  have he1 := Real.sum_le_exp_of_nonneg hs0.le 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he1
  norm_num at he1
  set E₁ : ℝ := 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24
  have he2 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * s) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at he2
  norm_num at he2
  set E₂ : ℝ := 1 + 2 * s + 2 * s ^ 2 + 4 * s ^ 3 / 3 + 2 * s ^ 4 / 3 + 4 * s ^ 5 / 15
  have hexp_2s : E₂ ≤ Real.exp (2 * s) := by
    refine le_trans ?_ he2
    simp only [E₂]
    linarith [show (2 * s) ^ 2 / 2 + (2 * s) ^ 3 / 6 + (2 * s) ^ 4 / 24 + (2 * s) ^ 5 / 120 =
      2 * s ^ 2 + 4 * s ^ 3 / 3 + 2 * s ^ 4 / 3 + 4 * s ^ 5 / 15 by ring]
  refine phi_three_mul_ge_of_bounds hs0 (by simp only [E₂]; positivity) he1 hexp_2s ?_
  have hs2_le : s ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ hs0.le hs_half 2).trans (by norm_num)
  set R : ℝ := s ^ 8 / 90 + 13 * s ^ 7 / 180 + 3 * s ^ 6 / 10 + 26149 * s ^ 5 / 112500 +
    626 * s ^ 4 / 1875 + 47 * s ^ 3 / 5000 + (1371 / 2500 : ℝ) * (1 / 4 - s ^ 2) +
    (1371 / 2500 : ℝ) * (1 / 2 - s) + 645 / 10000
  have hid : E₁ * E₂ - 1 - 0.8414 * (3 * s) * E₂ = s * R := by simp only [E₁, E₂, R]; ring
  have hR : 0 ≤ R := by
    have h1 : 0 ≤ (1 / 4 : ℝ) - s ^ 2 := sub_nonneg.mpr hs2_le
    have h2 : 0 ≤ (1 / 2 : ℝ) - s := sub_nonneg.mpr hs_half
    simp only [R]; positivity
  linarith [mul_nonneg hs0.le hR]

private theorem phi_lower_large {s : ℝ} (hs_half : 1 / 2 ≤ s) :
    0.8414 ≤ phi (3 * s) := by
  set d : ℝ := s - 5 / 7 with hd_def
  have hd_ge : -3 / 14 ≤ d := by rw [hd_def]; linarith
  have hs_pos : 0 < s := by linarith
  have he_s0 : (20427 / 10000 : ℝ) ≤ Real.exp (5 / 7 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 7) 7
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    exact le_trans (by norm_num) h
  have he_2s0 : (41722 / 10000 : ℝ) ≤ Real.exp (10 / 7 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 7) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    exact le_trans (by norm_num) h
  set P₁ : ℝ := 1 + d + d ^ 2 / 2 + d ^ 3 / 6
  set P₂ : ℝ := 1 + 2 * d + 2 * d ^ 2 + 4 * d ^ 3 / 3
  have hP₁_le : P₁ ≤ Real.exp d := cubic_le_exp_of_neg_one_le (by linarith)
  have hP₂_eq : P₂ = 1 + (2 * d) + (2 * d) ^ 2 / 2 + (2 * d) ^ 3 / 6 := by simp only [P₂]; ring
  have hP₂_le : P₂ ≤ Real.exp (2 * d) := by
    rw [hP₂_eq]; exact cubic_le_exp_of_neg_one_le (by linarith)
  have hP₁_pos : 0 < P₁ := cubic_pos_of_gt_neg_one (by linarith)
  have hP₂_pos : 0 < P₂ := by rw [hP₂_eq]; exact cubic_pos_of_gt_neg_one (by linarith)
  have hexp_s : (20427 / 10000 : ℝ) * P₁ ≤ Real.exp s := by
    rw [show s = (5 / 7 : ℝ) + d by rw [hd_def]; ring, Real.exp_add]
    exact mul_le_mul he_s0 hP₁_le hP₁_pos.le (Real.exp_pos _).le
  set E₂ : ℝ := (41722 / 10000 : ℝ) * P₂
  have hexp_2s : E₂ ≤ Real.exp (2 * s) := by
    rw [show 2 * s = (10 / 7 : ℝ) + 2 * d by rw [hd_def]; ring, Real.exp_add]
    exact mul_le_mul he_2s0 hP₂_le hP₂_pos.le (Real.exp_pos _).le
  refine phi_three_mul_ge_of_bounds hs_pos (by simp only [E₂]; positivity) hexp_s hexp_2s ?_
  rw [show s = 5 / 7 + d by rw [hd_def]; ring]
  by_cases hd0 : 0 ≤ d
  · set R : ℝ := 142042549 * d ^ 6 / 75000000 + 426127647 * d ^ 5 / 50000000 +
      27140161 * d ^ 4 / 3125000 + 145171699 * d ^ 3 / 20000000 +
      (44872011 / 20000000 : ℝ) * (d - 1 / 500) ^ 2 +
      1063911 * d / 5000000000 + 336827989 / 5000000000000
    have hid : (20427 / 10000 : ℝ) * P₁ * E₂ - 1 - 0.8414 * (3 * (5 / 7 + d)) * E₂ = R := by
      simp only [P₁, P₂, E₂, R]; ring
    have hR : 0 ≤ R := by simp only [R]; positivity
    linarith
  · push Not at hd0
    set v : ℝ := -d with hv_def
    have hv0 : 0 ≤ v := by rw [hv_def]; linarith
    have hv_le : v ≤ 3 / 14 := by rw [hv_def]; linarith
    set R : ℝ := 142042549 * v ^ 6 / 75000000 +
      v ^ 4 * ((27140161 / 3125000 : ℝ) - (426127647 / 50000000 : ℝ) * v) +
      v ^ 2 * ((44872011 / 20000000 : ℝ) - (145171699 / 20000000 : ℝ) * v) +
      438081 * v / 50000000 + 3817 / 50000000
    have hid : (20427 / 10000 : ℝ) * P₁ * E₂ - 1 - 0.8414 * (3 * (5 / 7 + d)) * E₂ = R := by
      rw [show d = -v by rw [hv_def]; ring]
      simp only [P₁, P₂, E₂, R]; ring
    have hc1 : 0 ≤ (27140161 / 3125000 : ℝ) - (426127647 / 50000000 : ℝ) * v := by linarith
    have hc2 : 0 ≤ (44872011 / 20000000 : ℝ) - (145171699 / 20000000 : ℝ) * v := by linarith
    have hR : 0 ≤ R := by simp only [R]; positivity
    linarith

private theorem phi_lower_all {u : ℝ} (hu : 0 < u) : 0.8414 ≤ phi u := by
  set s : ℝ := u / 3 with hs_def
  have hs : 0 < s := by positivity
  rw [show u = 3 * s by rw [hs_def]; ring]
  by_cases hhalf : s ≤ 1 / 2
  · exact phi_lower_small hs hhalf
  · push Not at hhalf
    exact phi_lower_large hhalf.le

private theorem nat_le_two_pow_pred {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ≤ (2 : ℝ) ^ (q - 1) := by
  have hlt : q - 1 < 2 ^ (q - 1) := Nat.lt_two_pow_self
  exact_mod_cast (show q ≤ 2 ^ (q - 1) by omega)

/-- Lower bound on the slice-rank exponential base: for all `2 ≤ q`,
`0.8414 * q ≤ sliceRankConst q`. -/
theorem sliceRankConst_lower_of_two_le {q : ℕ} (hq : 2 ≤ q) :
    0.8414 * (q : ℝ) ≤ sliceRankConst q := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_sliceRankConst_iff]
  intro x ⟨hx0, hx1⟩
  by_cases hx_small : x ≤ 1 / 8
  · rw [sliceRankObj_apply]
    have hxq_le : x ^ q ≤ (1 / 64 : ℝ) :=
      (pow_le_pow_of_le_one hx0.le hx1.le hq).trans
        ((pow_le_pow_left₀ hx0.le hx_small 2).trans (by norm_num))
    have hexp_nonneg : 0 ≤ ((q : ℝ) - 1) / 3 := by
      have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
      linarith
    have hrpow_le : x ^ (((q : ℝ) - 1) / 3) ≤ ((2 : ℝ) ^ (q - 1))⁻¹ := by
      calc x ^ (((q : ℝ) - 1) / 3)
          ≤ (((2 : ℝ)⁻¹) ^ 3) ^ (((q : ℝ) - 1) / 3) := by
            rw [show ((2 : ℝ)⁻¹) ^ 3 = (1 / 8 : ℝ) by norm_num]
            exact Real.rpow_le_rpow hx0.le hx_small hexp_nonneg
        _ = ((2 : ℝ)⁻¹) ^ ((q : ℝ) - 1) := by
            rw [pow_rpow_eq_rpow_mul (by norm_num) 3,
              show ((3 : ℕ) : ℝ) * (((q : ℝ) - 1) / 3) = (q : ℝ) - 1 by push_cast; ring]
        _ = ((2 : ℝ) ^ (q - 1))⁻¹ := by
            rw [show (q : ℝ) - 1 = ((q - 1 : ℕ) : ℝ) by simp [Nat.cast_sub hq1],
              Real.rpow_natCast, inv_pow]
    have hden_pos : 0 < x ^ (((q : ℝ) - 1) / 3) * (1 - x) :=
      mul_pos (Real.rpow_pos_of_pos hx0 _) (sub_pos.mpr hx1)
    have hden_le : x ^ (((q : ℝ) - 1) / 3) * (1 - x) ≤ ((2 : ℝ) ^ (q - 1))⁻¹ := by
      calc x ^ (((q : ℝ) - 1) / 3) * (1 - x)
          ≤ x ^ (((q : ℝ) - 1) / 3) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hx0 _).le
        _ ≤ ((2 : ℝ) ^ (q - 1))⁻¹ := by simpa using hrpow_le
    have hq_pow : (q : ℝ) ≤ (2 : ℝ) ^ (q - 1) := nat_le_two_pow_pred hq1
    calc 0.8414 * (q : ℝ)
        ≤ (63 / 64 : ℝ) * (2 : ℝ) ^ (q - 1) := by linarith
      _ = (63 / 64 : ℝ) / ((2 : ℝ) ^ (q - 1))⁻¹ := by rw [div_inv_eq_mul]
      _ ≤ (1 - x ^ q) / (x ^ (((q : ℝ) - 1) / 3) * (1 - x)) :=
          div_le_div₀ (by linarith) (by linarith) hden_pos hden_le
  · push Not at hx_small
    set t : ℝ := -Real.log x with ht_def
    have ht_pos : 0 < t := neg_pos.mpr (Real.log_neg hx0 hx1)
    have hexp_nt : Real.exp (-t) = x := by rw [ht_def, neg_neg, Real.exp_log hx0]
    have ht_le_3 : t ≤ 3 := by
      have hexp3_gt8 : (8 : ℝ) < Real.exp 3 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h
        linarith
      have hexp_m3 : Real.exp (-3) < x := by
        rw [Real.exp_neg]
        exact ((inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)).mpr
          (by simpa using hexp3_gt8)).trans hx_small
      rw [← hexp_nt, Real.exp_lt_exp] at hexp_m3
      linarith
    refine (le_div_iff₀ hq_pos).mp ?_
    rw [← hexp_nt, sliceRankObj_exp_neg_div_eq_phi hq1 ht_pos]
    calc 0.8414 = 0.8414 / 1 := by norm_num
      _ ≤ phi ((q : ℝ) * t) / phi t :=
          div_le_div₀ (phi_pos (mul_pos hq_pos ht_pos)).le
            (phi_lower_all (mul_pos hq_pos ht_pos))
            (phi_pos ht_pos) (phi_le_one_of_le_three ht_pos ht_le_3)

/-- Two-sided linear bounds on the slice-rank exponential base: for all `3 ≤ q`,
`0.8414 * q ≤ sliceRankConst q ≤ 0.9184 * q`. -/
theorem sliceRankConst_bounds {q : ℕ} (hq : 3 ≤ q) :
    0.8414 * (q : ℝ) ≤ sliceRankConst q ∧
      sliceRankConst q ≤ 0.9184 * (q : ℝ) :=
  ⟨sliceRankConst_lower_of_two_le (by omega), sliceRankConst_upper_of_three_le hq⟩

/-! ### 4. Strict Exponential Saving (`c_q < q`) and Attainment of the Minimum -/

/-- For every `2 ≤ q`, the slice-rank exponential base is strictly smaller than `q`. -/
theorem sliceRankConst_lt_self {q : ℕ} (hq : 2 ≤ q) :
    sliceRankConst q < (q : ℝ) := by
  by_cases hq2 : q = 2
  · subst hq2
    rw [sliceRankConst_two]
    by_contra! hge
    have hpow : (2 : ℝ) ^ 3 ≤ (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    rw [div_pow, two_rpow_two_thirds_cubed] at hpow
    norm_num at hpow
  · have hq3 : 3 ≤ q := by omega
    have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (sliceRankConst_upper_of_three_le hq3).trans_lt (by linarith)

private theorem continuousOn_sliceRankObj (q : ℕ) :
    ContinuousOn (sliceRankObj q) (Set.Ioo (0 : ℝ) 1) := by
  rw [show sliceRankObj q = fun y ↦ (1 - y ^ q) / (y ^ (((q : ℝ) - 1) / 3) * (1 - y)) from
    funext (sliceRankObj_apply q)]
  intro x ⟨hx0, hx1⟩
  have hnum : ContinuousAt (fun y : ℝ ↦ 1 - y ^ q) x :=
    continuousAt_const.sub (continuousAt_id.pow q)
  have hrpow : ContinuousAt (fun y : ℝ ↦ y ^ (((q : ℝ) - 1) / 3)) x :=
    continuousAt_id.rpow continuousAt_const (Or.inl hx0.ne')
  have hden : ContinuousAt (fun y : ℝ ↦ y ^ (((q : ℝ) - 1) / 3) * (1 - y)) x :=
    hrpow.mul (continuousAt_const.sub continuousAt_id)
  have hden_ne : x ^ (((q : ℝ) - 1) / 3) * (1 - x) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hx0 _) (sub_pos.mpr hx1)).ne'
  exact (hnum.div hden hden_ne).continuousWithinAt

/-- For every `2 ≤ q`, the infimum defining `sliceRankConst q` is attained at some interior point
`x₀ ∈ (0, 1)`. -/
theorem exists_isMinOn_sliceRankObj {q : ℕ} (hq : 2 ≤ q) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      IsMinOn (sliceRankObj q) (Set.Ioo 0 1) x₀ ∧ sliceRankConst q = sliceRankObj q x₀ := by
  have hq1 : 1 ≤ q := by omega
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hlt_q : sliceRankConst q < (q : ℝ) := sliceRankConst_lt_self hq
  rw [sliceRankConst_def] at hlt_q
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hv₁_lt_q⟩ :=
    (csInf_lt_iff (bddBelow_image_sliceRankObj q) (nonempty_image_sliceRankObj q)).mp hlt_q
  set v₁ : ℝ := sliceRankObj q x₁
  have hv₁_pos : 0 < v₁ := zero_lt_one.trans_le (one_le_sliceRankObj hq1 hx₁)
  have hq_pos : 0 < (q : ℝ) := by linarith
  set p : ℝ := ((q : ℝ) - 1) / 3 with hp_def
  have hp_pos : 0 < p := by rw [hp_def]; linarith
  set a : ℝ := min x₁ (v₁ ^ (-(1 / p)))
  set b : ℝ := max x₁ ((v₁ / (q : ℝ)) ^ (1 / (2 * p)))
  have ha_pos : 0 < a := lt_min hx₁.1 (Real.rpow_pos_of_pos hv₁_pos _)
  have hb_lt1 : b < 1 := max_lt hx₁.2
    (Real.rpow_lt_one (by positivity) ((div_lt_one hq_pos).mpr hv₁_lt_q) (by positivity))
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦
    ⟨ha_pos.trans_le hx.1, hx.2.trans_lt hb_lt1⟩
  have hx₁_ab : x₁ ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨x₀, hx₀_ab, hx₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨x₁, hx₁_ab⟩
    ((continuousOn_sliceRankObj q).mono hsub)
  have hx₀_le_v₁ : sliceRankObj q x₀ ≤ v₁ := hx₀_min hx₁_ab
  have hlow_zero : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → x ≤ v₁ ^ (-(1 / p)) →
      v₁ ≤ sliceRankObj q x := by
    intro x ⟨hx0, hx1⟩ hx_le
    have hxp_le : x ^ p ≤ v₁⁻¹ := by
      calc x ^ p ≤ (v₁ ^ (-(1 / p))) ^ p := Real.rpow_le_rpow hx0.le hx_le hp_pos.le
        _ = v₁⁻¹ := by
            rw [← Real.rpow_mul hv₁_pos.le, neg_mul, one_div_mul_cancel hp_pos.ne',
              Real.rpow_neg hv₁_pos.le, Real.rpow_one]
    have hgeom : 1 ≤ (1 - x ^ q) / (1 - x) := by
      rw [← geom_sum_range_eq hx1.ne]
      exact (show (1 : ℝ) = x ^ 0 by simp).trans_le
        (Finset.single_le_sum (fun j _ ↦ pow_nonneg hx0.le j) (Finset.mem_range.mpr hq1))
    rw [sliceRankObj_apply, ← hp_def,
      show (1 - x ^ q) / (x ^ p * (1 - x)) = ((1 - x ^ q) / (1 - x)) / x ^ p by
        rw [div_div, mul_comm]]
    calc v₁ = 1 / v₁⁻¹ := by field_simp [hv₁_pos.ne']
      _ ≤ ((1 - x ^ q) / (1 - x)) / x ^ p :=
          div_le_div₀ (by positivity) hgeom (Real.rpow_pos_of_pos hx0 p) hxp_le
  have hlow_one : ∀ {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 → (v₁ / (q : ℝ)) ^ (1 / (2 * p)) ≤ x →
      v₁ ≤ sliceRankObj q x := by
    intro x ⟨hx0, hx1⟩ hx_ge
    have hx2p_ge : v₁ / (q : ℝ) ≤ x ^ (2 * p) := by
      calc v₁ / (q : ℝ)
          = ((v₁ / (q : ℝ)) ^ (1 / (2 * p))) ^ (2 * p) := by
              rw [← Real.rpow_mul (by positivity),
                one_div_mul_cancel (by positivity : (2 * p) ≠ 0), Real.rpow_one]
        _ ≤ x ^ (2 * p) := Real.rpow_le_rpow (by positivity) hx_ge (by positivity)
    have hgeom : (q : ℝ) * x ^ (q - 1) ≤ (1 - x ^ q) / (1 - x) := by
      rw [← geom_sum_range_eq hx1.ne]
      calc (q : ℝ) * x ^ (q - 1)
          = ∑ _j ∈ Finset.range q, x ^ (q - 1) := by simp
        _ ≤ ∑ j ∈ Finset.range q, x ^ j := Finset.sum_le_sum fun j hj ↦
            pow_le_pow_of_le_one hx0.le hx1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
    have hxq_div : x ^ (q - 1) / x ^ p = x ^ (2 * p) := by
      rw [← Real.rpow_natCast x (q - 1), ← Real.rpow_sub hx0, Nat.cast_sub hq1]
      congr 1
      rw [hp_def]
      push_cast
      ring
    rw [sliceRankObj_apply, ← hp_def,
      show (1 - x ^ q) / (x ^ p * (1 - x)) = ((1 - x ^ q) / (1 - x)) / x ^ p by
        rw [div_div, mul_comm]]
    calc v₁ = (q : ℝ) * (v₁ / (q : ℝ)) := (mul_div_cancel₀ v₁ hq_pos.ne').symm
      _ ≤ (q : ℝ) * x ^ (2 * p) := mul_le_mul_of_nonneg_left hx2p_ge hq_pos.le
      _ = ((q : ℝ) * x ^ (q - 1)) / x ^ p := by rw [mul_div_assoc, hxq_div]
      _ ≤ ((1 - x ^ q) / (1 - x)) / x ^ p :=
          div_le_div_of_nonneg_right hgeom (Real.rpow_pos_of_pos hx0 p).le
  have hglobal : IsMinOn (sliceRankObj q) (Set.Ioo 0 1) x₀ := by
    intro x hx
    by_cases hx_ab : x ∈ Set.Icc a b
    · exact hx₀_min hx_ab
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx_ab
      rcases hx_ab with hlt_a | hgt_b
      · exact hx₀_le_v₁.trans (hlow_zero hx (hlt_a.le.trans (min_le_right _ _)))
      · exact hx₀_le_v₁.trans (hlow_one hx ((le_max_right _ _).trans hgt_b.le))
  exact ⟨x₀, hsub hx₀_ab, hglobal, le_antisymm (sliceRankConst_le_of_mem_Ioo q (hsub hx₀_ab))
    ((le_sliceRankConst_iff q).mpr fun _ hx ↦ hglobal hx)⟩

end Papers.arxiv_2208_14266
