module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Yu-Chen Sun, Li-Yuan Wang,
   Yutong Xia, "A note on additive complements of the squares", arXiv:2211.16810 (v3),
   https://arxiv.org/abs/2211.16810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Quarter-Circle Euler–Maclaurin Lattice Summation Identities and Bounds

This module establishes the exact first-order Euler–Maclaurin summation identity, subinterval
remainder positivity, and sharp upper bound for the quarter-circle lattice sum
`∑ m ∈ Finset.Icc 1 (Nat.sqrt N), √(N - m ^ 2)` at square integers `N = M ^ 2`, together with
strict-inequality and non-square counterexample witnesses:

1. **Subinterval fractional-part remainder positivity**: for every integer radius `M` and
   subinterval index `k < M`, the Euler–Maclaurin remainder integral
   `∫ t in (k : ℝ)..((k : ℝ) + 1), t * (Int.fract t - 1 / 2) / √(M ^ 2 - t ^ 2)` is strictly
   positive (and hence nonnegative), proved by midpoint reflection `t ↦ 2 * (k + 1 / 2) - t`
   after controlling the integrable inverse-square-root singularity at `t = M`.
2. **Quarter-circle Euler–Maclaurin summation identity**: for every `M : ℕ` (and verbatim for
   every square integer `N`), the lattice sum `∑ m ∈ Finset.Icc 1 M, √(M ^ 2 - m ^ 2)` equals
   `π / 4 * M ^ 2 - M / 2` minus the sum over `k ∈ Finset.range M` of the subinterval remainder
   integrals.
3. **Quarter-circle lattice sum upper bounds and sharpness**: nonnegativity (and strict
   positivity for `1 ≤ M`) of the Euler–Maclaurin remainders yields `≤` for all `M : ℕ` (and all
   square `N`) and strict `<` for `1 ≤ M` (and positive square `N`), whereas at the non-square
   integer `N = 2` the inequality reverses strictly (`1 > π / 2 - √2 / 2`), showing that the
   `IsSquare N` hypothesis cannot be omitted.

## Main declarations

- `Papers.arxiv_2211_16810.intervalIntegrable_mul_fract_sub_half_div_sqrt_sq_sub_sq`,
  `Papers.arxiv_2211_16810.intervalIntegrable_mul_fract_sub_half_div_sqrt_sub_sq`,
  `Papers.arxiv_2211_16810.integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_pos`,
  `Papers.arxiv_2211_16810.integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_nonneg`,
  `Papers.arxiv_2211_16810.integral_mul_fract_sub_half_div_sqrt_sub_sq_pos`,
  `Papers.arxiv_2211_16810.integral_mul_fract_sub_half_div_sqrt_sub_sq_nonneg`: interval
  integrability, strict positivity, and nonnegativity of the subinterval Euler–Maclaurin
  remainder integrals in integer-radius and square-integer forms.
- `Papers.arxiv_2211_16810.sum_Icc_sqrt_sq_sub_sq_eq`,
  `Papers.arxiv_2211_16810.sum_Icc_sqrt_sub_sq_eq`: exact first-order Euler–Maclaurin
  identity for the quarter-circle lattice sum in integer-radius and square-integer forms.
- `Papers.arxiv_2211_16810.sum_Icc_sqrt_sq_sub_sq_le`,
  `Papers.arxiv_2211_16810.sum_Icc_sqrt_sub_sq_le`: upper bound on the quarter-circle
  lattice sum in integer-radius and square-integer forms.
- `Papers.arxiv_2211_16810.integral_zero_one_mul_fract_sub_half_div_sqrt_one_sub_sq_eq`,
  `Papers.arxiv_2211_16810.sum_Icc_sqrt_sq_sub_sq_lt`,
  `Papers.arxiv_2211_16810.sum_Icc_sqrt_sub_sq_lt`,
  `Papers.arxiv_2211_16810.lt_sum_Icc_sqrt_sub_sq_two`,
  `Papers.arxiv_2211_16810.not_sum_Icc_sqrt_sub_sq_le_two`: exact evaluation of the unit-radius
  remainder integral `π / 4 - 1 / 2`, strict upper bounds for positive radius, and non-square
  counterexample at `N = 2` refuting the upper bound without `IsSquare N`.

## Source correspondence

Corresponds to Section 3 of `main.tex`:

- : `Papers.arxiv_2211_16810.sum_Icc_sqrt_sq_sub_sq_eq`,
  `Papers.arxiv_2211_16810.sum_Icc_sqrt_sub_sq_eq`
- :
  `Papers.arxiv_2211_16810.intervalIntegrable_mul_fract_sub_half_div_sqrt_sq_sub_sq`,
  `Papers.arxiv_2211_16810.intervalIntegrable_mul_fract_sub_half_div_sqrt_sub_sq`,
  `Papers.arxiv_2211_16810.integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_nonneg`,
  `Papers.arxiv_2211_16810.integral_mul_fract_sub_half_div_sqrt_sub_sq_nonneg`,
  `Papers.arxiv_2211_16810.integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_pos`,
  `Papers.arxiv_2211_16810.integral_mul_fract_sub_half_div_sqrt_sub_sq_pos`,
  `Papers.arxiv_2211_16810.integral_zero_one_mul_fract_sub_half_div_sqrt_one_sub_sq_eq`
- : `Papers.arxiv_2211_16810.sum_Icc_sqrt_sq_sub_sq_le`,
  `Papers.arxiv_2211_16810.sum_Icc_sqrt_sub_sq_le`,
  `Papers.arxiv_2211_16810.sum_Icc_sqrt_sq_sub_sq_lt`,
  `Papers.arxiv_2211_16810.sum_Icc_sqrt_sub_sq_lt`,
  `Papers.arxiv_2211_16810.lt_sum_Icc_sqrt_sub_sq_two`,
  `Papers.arxiv_2211_16810.not_sum_Icc_sqrt_sub_sq_le_two`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_16810

/-! ### 1. Subinterval integrability and fractional-part remainder positivity -/

private lemma fract_eq_sub_natCast_of_mem_Ico {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)) :
    Int.fract t = t - (k : ℝ) := by
  calc
    Int.fract t = Int.fract ((t - (k : ℝ)) + (k : ℝ)) := by congr 1; ring
    _ = Int.fract (t - (k : ℝ)) := Int.fract_add_natCast (t - (k : ℝ)) k
    _ = t - (k : ℝ) := Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma intervalIntegrable_mul_sub_half_div_sqrt_sq_sub_sq {M k : ℕ} (hk : k < M) :
    IntervalIntegrable
      (fun t : ℝ ↦ t * (t - (k : ℝ) - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))
      MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) := by
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hkM : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk
  have hM₁_nat : 1 ≤ M := by omega
  have hM₁ : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₁_nat
  have hk₀ : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hrpow :
      IntervalIntegrable (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) MeasureTheory.volume
        ((M : ℝ) - (k : ℝ)) ((M : ℝ) - ((k : ℝ) + 1)) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hdom :
      IntervalIntegrable (fun t : ℝ ↦ (M : ℝ) * ((M : ℝ) - t) ^ (-1 / 2 : ℝ))
        MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) := by
    have hsub := hrpow.comp_sub_left (M : ℝ) eNorm_ne_top
    simp only [sub_sub_cancel] at hsub
    exact hsub.const_mul (M : ℝ)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hk_le] at hdom ⊢
  have hcont :
      ContinuousOn (fun t : ℝ ↦ t * (t - (k : ℝ) - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))
        (Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := by
    refine ((continuousOn_id.mul (continuousOn_id.sub continuousOn_const |>.sub
        continuousOn_const)).div
      ((continuousOn_const.sub (continuousOn_id.pow 2)).sqrt) ?_)
    intro t ht
    exact (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])).ne'
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  have ht_pos : 0 < (M : ℝ) - t := by linarith [ht.2]
  have hsq_ge : (M : ℝ) - t ≤ (M : ℝ) ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hsqrt_pos : 0 < Real.sqrt ((M : ℝ) - t) := Real.sqrt_pos.mpr ht_pos
  have hsqrt_le : Real.sqrt ((M : ℝ) - t) ≤ Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) :=
    Real.sqrt_le_sqrt hsq_ge
  have hnum_le : |t * (t - (k : ℝ) - 1 / 2)| ≤ (M : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by linarith [ht.1])]
    have habs_sub : |t - (k : ℝ) - 1 / 2| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    nlinarith [ht.2, abs_nonneg (t - (k : ℝ) - 1 / 2)]
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    |t * (t - (k : ℝ) - 1 / 2)| / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)
        ≤ |t * (t - (k : ℝ) - 1 / 2)| / Real.sqrt ((M : ℝ) - t) :=
      div_le_div_of_nonneg_left (abs_nonneg _) hsqrt_pos hsqrt_le
    _ ≤ (M : ℝ) / Real.sqrt ((M : ℝ) - t) :=
      div_le_div_of_nonneg_right hnum_le hsqrt_pos.le
    _ = (M : ℝ) * ((M : ℝ) - t) ^ (-1 / 2 : ℝ) := by
      rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg ht_pos.le]
      norm_num

/-- For every integer radius `M` and subinterval index `k < M`, the subinterval Euler–Maclaurin
remainder integrand `t ↦ t * (Int.fract t - 1 / 2) / √(M ^ 2 - t ^ 2)` is interval-integrable
with respect to Lebesgue measure on `[k, k + 1]`. -/
theorem intervalIntegrable_mul_fract_sub_half_div_sqrt_sq_sub_sq {M k : ℕ} (hk : k < M) :
    IntervalIntegrable
      (fun t : ℝ ↦ t * (Int.fract t - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))
      MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) := by
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have h₀ := intervalIntegrable_mul_sub_half_div_sqrt_sq_sub_sq hk
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hk_le] at h₀ ⊢
  refine h₀.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  rw [fract_eq_sub_natCast_of_mem_Ico ⟨ht.1.le, ht.2⟩]

/-- For every square integer `N` and subinterval index `k < Nat.sqrt N`, the subinterval
Euler–Maclaurin remainder integrand `t ↦ t * (Int.fract t - 1 / 2) / √(N - t ^ 2)` is
interval-integrable with respect to Lebesgue measure on `[k, k + 1]`. -/
theorem intervalIntegrable_mul_fract_sub_half_div_sqrt_sub_sq {N k : ℕ} (hN : IsSquare N)
    (hk : k < Nat.sqrt N) :
    IntervalIntegrable
      (fun t : ℝ ↦ t * (Int.fract t - 1 / 2) / Real.sqrt ((N : ℝ) - t ^ 2))
      MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) := by
  rcases hN with ⟨M, rfl⟩
  rw [Nat.sqrt_eq M] at hk
  have hcast : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
  rw [hcast]
  exact intervalIntegrable_mul_fract_sub_half_div_sqrt_sq_sub_sq hk

private lemma integral_mul_fract_eq_integral_mul_sub {M k : ℕ} :
    (∫ t in (k : ℝ)..((k : ℝ) + 1),
        t * (Int.fract t - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)) =
      ∫ t in (k : ℝ)..((k : ℝ) + 1),
        t * (t - (k : ℝ) - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) := by
  refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun t ht ↦ ?_
  rw [fract_eq_sub_natCast_of_mem_Ico ⟨ht.1.le, ht.2⟩]

/-- For every integer radius `M` and subinterval index `k < M`, the subinterval Euler–Maclaurin
remainder integral of `t ↦ √(M ^ 2 - t ^ 2)` over `[k, k + 1]` is strictly positive. -/
theorem integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_pos {M k : ℕ} (hk : k < M) :
    0 < ∫ t in (k : ℝ)..((k : ℝ) + 1),
      t * (Int.fract t - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) := by
  rw [integral_mul_fract_eq_integral_mul_sub]
  let g : ℝ → ℝ := fun t ↦ t * (t - (k : ℝ) - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)
  set m : ℝ := (k : ℝ) + 1 / 2 with hm_def
  have hg : IntervalIntegrable g MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) :=
    intervalIntegrable_mul_sub_half_div_sqrt_sq_sub_sq hk
  have hsub_left : Set.uIcc (k : ℝ) m ⊆ Set.uIcc (k : ℝ) ((k : ℝ) + 1) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hsub_right : Set.uIcc m ((k : ℝ) + 1) ⊆ Set.uIcc (k : ℝ) ((k : ℝ) + 1) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left (by linarith)
  have hg_left : IntervalIntegrable g MeasureTheory.volume (k : ℝ) m := hg.mono_set hsub_left
  have hg_right : IntervalIntegrable g MeasureTheory.volume m ((k : ℝ) + 1) :=
    hg.mono_set hsub_right
  have hint_sub : IntervalIntegrable (fun u ↦ g (m - u)) MeasureTheory.volume 0 (1 / 2) := by
    have h := hg_left.symm.comp_sub_left m eNorm_ne_top
    have ha : m - m = (0 : ℝ) := sub_self m
    have hb : m - (k : ℝ) = 1 / 2 := by linarith
    rwa [ha, hb] at h
  have hint_add : IntervalIntegrable (fun u ↦ g (m + u)) MeasureTheory.volume 0 (1 / 2) := by
    have h := hg_right.comp_add_left m eNorm_ne_top
    have ha : m - m = (0 : ℝ) := sub_self m
    have hb : (k : ℝ) + 1 - m = 1 / 2 := by linarith
    rwa [ha, hb] at h
  have hsplit : (∫ t in (k : ℝ)..((k : ℝ) + 1), g t) =
      ∫ u in (0 : ℝ)..(1 / 2), (g (m - u) + g (m + u)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_left hg_right,
      intervalIntegral.integral_add hint_sub hint_add,
      intervalIntegral.integral_comp_sub_left g m,
      intervalIntegral.integral_comp_add_left g m]
    have h₁ : m - 1 / 2 = (k : ℝ) := by linarith
    have h₂ : m - 0 = m := sub_zero m
    have h₃ : m + 0 = m := add_zero m
    have h₄ : m + 1 / 2 = (k : ℝ) + 1 := by linarith
    rw [h₁, h₂, h₃, h₄]
  rw [hsplit]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint_sub.add hint_add) ?_ (by norm_num)
  intro u hu
  have hkM : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have ht₁_pos : 0 < m - u := by linarith [hu.2]
  have ht₁_lt_t₂ : m - u < m + u := by linarith [hu.1]
  have ht₂_lt_M : m + u < (M : ℝ) := by linarith [hu.2]
  have hsq₂_pos : 0 < (M : ℝ) ^ 2 - (m + u) ^ 2 := by nlinarith
  have hsq_lt : (M : ℝ) ^ 2 - (m + u) ^ 2 < (M : ℝ) ^ 2 - (m - u) ^ 2 := by nlinarith
  have hsqrt₂_pos : 0 < Real.sqrt ((M : ℝ) ^ 2 - (m + u) ^ 2) := Real.sqrt_pos.mpr hsq₂_pos
  have hsqrt_lt :
      Real.sqrt ((M : ℝ) ^ 2 - (m + u) ^ 2) < Real.sqrt ((M : ℝ) ^ 2 - (m - u) ^ 2) :=
    Real.sqrt_lt_sqrt hsq₂_pos.le hsq_lt
  have hdiv_lt :
      (m - u) / Real.sqrt ((M : ℝ) ^ 2 - (m - u) ^ 2) <
        (m + u) / Real.sqrt ((M : ℝ) ^ 2 - (m + u) ^ 2) :=
    calc
      (m - u) / Real.sqrt ((M : ℝ) ^ 2 - (m - u) ^ 2)
          < (m - u) / Real.sqrt ((M : ℝ) ^ 2 - (m + u) ^ 2) :=
        div_lt_div_of_pos_left ht₁_pos hsqrt₂_pos hsqrt_lt
      _ < (m + u) / Real.sqrt ((M : ℝ) ^ 2 - (m + u) ^ 2) :=
        div_lt_div_of_pos_right ht₁_lt_t₂ hsqrt₂_pos
  have hpair :
      g (m - u) + g (m + u) =
        u * ((m + u) / Real.sqrt ((M : ℝ) ^ 2 - (m + u) ^ 2) -
          (m - u) / Real.sqrt ((M : ℝ) ^ 2 - (m - u) ^ 2)) := by
    simp only [g, hm_def]
    ring
  rw [hpair]
  exact mul_pos hu.1 (sub_pos.mpr hdiv_lt)

/-- For every integer radius `M` and subinterval index `k < M`, the subinterval Euler–Maclaurin
remainder integral of `t ↦ √(M ^ 2 - t ^ 2)` over `[k, k + 1]` is nonnegative. -/
theorem integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_nonneg {M k : ℕ} (hk : k < M) :
    0 ≤ ∫ t in (k : ℝ)..((k : ℝ) + 1),
      t * (Int.fract t - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) :=
  (integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_pos hk).le

/-- For every square integer `N` and subinterval index `k < Nat.sqrt N`, the subinterval
Euler–Maclaurin remainder integral of `t ↦ √(N - t ^ 2)` over `[k, k + 1]` is strictly positive. -/
theorem integral_mul_fract_sub_half_div_sqrt_sub_sq_pos {N k : ℕ} (hN : IsSquare N)
    (hk : k < Nat.sqrt N) :
    0 < ∫ t in (k : ℝ)..((k : ℝ) + 1),
      t * (Int.fract t - 1 / 2) / Real.sqrt ((N : ℝ) - t ^ 2) := by
  rcases hN with ⟨M, rfl⟩
  rw [Nat.sqrt_eq M] at hk
  have hcast : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
  rw [hcast]
  exact integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_pos hk

/-- For every square integer `N` and subinterval index `k < Nat.sqrt N`, the subinterval
Euler–Maclaurin remainder integral of `t ↦ √(N - t ^ 2)` over `[k, k + 1]` is nonnegative. -/
theorem integral_mul_fract_sub_half_div_sqrt_sub_sq_nonneg {N k : ℕ} (hN : IsSquare N)
    (hk : k < Nat.sqrt N) :
    0 ≤ ∫ t in (k : ℝ)..((k : ℝ) + 1),
      t * (Int.fract t - 1 / 2) / Real.sqrt ((N : ℝ) - t ^ 2) :=
  (integral_mul_fract_sub_half_div_sqrt_sub_sq_pos hN hk).le

/-! ### 2. Quarter-circle Euler–Maclaurin summation identity -/

private lemma integral_sqrt_sq_sub_sq_zero_natCast (M : ℕ) :
    (∫ t in (0 : ℝ)..(M : ℝ), Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)) =
      Real.pi / 4 * (M : ℝ) ^ 2 := by
  rcases eq_zero_or_pos M with rfl | hM_pos
  · simp
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let A : ℝ → ℝ := fun t ↦
    (t * Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) + (M : ℝ) ^ 2 * Real.arcsin (t / (M : ℝ))) / 2
  have hcont : ContinuousOn A (Set.Icc 0 (M : ℝ)) := by fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) (M : ℝ),
      HasDerivAt A (Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)) t := by
    intro t ht
    have hsq_pos : 0 < (M : ℝ) ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hdiv_gt : -1 < t / (M : ℝ) := by
      have h₀ : 0 < t / (M : ℝ) := div_pos ht.1 hM
      linarith
    have hdiv_lt : t / (M : ℝ) < 1 := (div_lt_one hM).mpr ht.2
    have hd_sqrt :
        HasDerivAt (fun x : ℝ ↦ Real.sqrt ((M : ℝ) ^ 2 - x ^ 2))
          ((0 - 2 * t ^ (2 - 1)) / (2 * Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))) t := by
      have hd_poly : HasDerivAt (fun x : ℝ ↦ (M : ℝ) ^ 2 - x ^ 2) (0 - 2 * t ^ (2 - 1)) t := by
        simpa only [Nat.cast_ofNat] using
          (hasDerivAt_const t ((M : ℝ) ^ 2)).fun_sub (hasDerivAt_pow 2 t)
      exact hd_poly.sqrt hsq_pos.ne'
    have hd_prod :
        HasDerivAt (fun x : ℝ ↦ x * Real.sqrt ((M : ℝ) ^ 2 - x ^ 2))
          (1 * Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) +
            t * ((0 - 2 * t ^ (2 - 1)) / (2 * Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)))) t :=
      (hasDerivAt_id t).fun_mul hd_sqrt
    have hd_asin :
        HasDerivAt (fun x : ℝ ↦ (M : ℝ) ^ 2 * Real.arcsin (x / (M : ℝ)))
          ((M : ℝ) ^ 2 * (1 / Real.sqrt (1 - (t / (M : ℝ)) ^ 2) * (1 / (M : ℝ)))) t := by
      have hd_div : HasDerivAt (fun x : ℝ ↦ x / (M : ℝ)) (1 / (M : ℝ)) t := by
        simpa only [id_eq] using (hasDerivAt_id t).div_const (M : ℝ)
      exact ((Real.hasDerivAt_arcsin hdiv_gt.ne' hdiv_lt.ne).comp t hd_div).const_mul ((M : ℝ) ^ 2)
    have hd_A :
        HasDerivAt A
          ((1 * Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) +
              t * ((0 - 2 * t ^ (2 - 1)) / (2 * Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))) +
              (M : ℝ) ^ 2 * (1 / Real.sqrt (1 - (t / (M : ℝ)) ^ 2) * (1 / (M : ℝ)))) / 2) t :=
      (hd_prod.fun_add hd_asin).div_const 2
    refine hd_A.congr_deriv ?_
    have hsqrt_pos : 0 < Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hsq_pos
    have hsqrt_div :
        Real.sqrt (1 - (t / (M : ℝ)) ^ 2) = Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) / (M : ℝ) := by
      have hrew : 1 - (t / (M : ℝ)) ^ 2 = ((M : ℝ) ^ 2 - t ^ 2) / (M : ℝ) ^ 2 := by
        field_simp [hM.ne']
      rw [hrew, Real.sqrt_div hsq_pos.le, Real.sqrt_sq hM.le]
    have hsq_sqrt : Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) ^ 2 = (M : ℝ) ^ 2 - t ^ 2 :=
      Real.sq_sqrt hsq_pos.le
    rw [hsqrt_div]
    field_simp [hM.ne', hsqrt_pos.ne']
    rw [hsq_sqrt]
    ring
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))
        MeasureTheory.volume 0 (M : ℝ) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hM.le hcont hderiv hint]
  simp only [A, zero_mul, sub_self, Real.sqrt_zero, mul_zero, zero_div, Real.arcsin_zero, add_zero,
    div_self hM.ne', Real.arcsin_one, zero_add, sub_zero]
  ring

private lemma subinterval_euler_maclaurin_step {M k : ℕ} (hk : k < M) :
    (∫ t in (k : ℝ)..((k : ℝ) + 1), Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)) -
        (∫ t in (k : ℝ)..((k : ℝ) + 1),
          t * (Int.fract t - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)) =
      (Real.sqrt ((M : ℝ) ^ 2 - ((k : ℝ) + 1) ^ 2) +
        Real.sqrt ((M : ℝ) ^ 2 - (k : ℝ) ^ 2)) / 2 := by
  rw [integral_mul_fract_eq_integral_mul_sub]
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hkM : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  let F : ℝ → ℝ := fun t ↦ (t - (k : ℝ) - 1 / 2) * Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)
  have hcont : ContinuousOn F (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt F
        (Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) -
          t * (t - (k : ℝ) - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)) t := by
    intro t ht
    have hsq_pos : 0 < (M : ℝ) ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsqrt_pos : 0 < Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) := Real.sqrt_pos.mpr hsq_pos
    have hd_lin : HasDerivAt (fun x : ℝ ↦ x - (k : ℝ) - 1 / 2) 1 t := by
      simpa only [id_eq] using ((hasDerivAt_id t).sub_const (k : ℝ)).sub_const (1 / 2 : ℝ)
    have hd_sqrt :
        HasDerivAt (fun x : ℝ ↦ Real.sqrt ((M : ℝ) ^ 2 - x ^ 2))
          ((0 - 2 * t ^ (2 - 1)) / (2 * Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))) t := by
      have hd_poly : HasDerivAt (fun x : ℝ ↦ (M : ℝ) ^ 2 - x ^ 2) (0 - 2 * t ^ (2 - 1)) t := by
        simpa only [Nat.cast_ofNat] using
          (hasDerivAt_const t ((M : ℝ) ^ 2)).fun_sub (hasDerivAt_pow 2 t)
      exact hd_poly.sqrt hsq_pos.ne'
    refine (hd_lin.fun_mul hd_sqrt).congr_deriv ?_
    field_simp [hsqrt_pos.ne']
    ring
  have hint_sqrt :
      IntervalIntegrable (fun t : ℝ ↦ Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))
        MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)).intervalIntegrable _ _
  have hint_rem :
      IntervalIntegrable
        (fun t : ℝ ↦ t * (t - (k : ℝ) - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))
        MeasureTheory.volume (k : ℝ) ((k : ℝ) + 1) :=
    intervalIntegrable_mul_sub_half_div_sqrt_sq_sub_sq hk
  rw [← intervalIntegral.integral_sub hint_sqrt hint_rem,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hk_le hcont hderiv
      (hint_sqrt.sub hint_rem)]
  simp only [F]
  ring

/-- First-order Euler–Maclaurin summation identity for the quarter-circle lattice sum of integer
radius `M`: for every `M : ℕ`, `∑ m ∈ Finset.Icc 1 M, √(M ^ 2 - m ^ 2)` equals
`π / 4 * M ^ 2 - M / 2` minus the sum of subinterval fractional-part remainder integrals. -/
theorem sum_Icc_sqrt_sq_sub_sq_eq (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2)) =
      Real.pi / 4 * (M : ℝ) ^ 2 - (M : ℝ) / 2 -
        ∑ k ∈ Finset.range M,
          ∫ t in (k : ℝ)..((k : ℝ) + 1),
            t * (Int.fract t - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) := by
  rcases M with _ | n
  · simp
  let M : ℕ := n + 1
  let s : ℕ → ℝ := fun m ↦ Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2)
  have hstep :
      (∑ k ∈ Finset.range M,
          ((∫ t in (k : ℝ)..((k : ℝ) + 1), Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)) -
            ∫ t in (k : ℝ)..((k : ℝ) + 1),
              t * (Int.fract t - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2))) =
        ∑ k ∈ Finset.range M, (s (k + 1) + s k) / 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [subinterval_euler_maclaurin_step (Finset.mem_range.mp hk)]
    simp only [s, Nat.cast_add, Nat.cast_one]
  have hsum_int :
      (∑ k ∈ Finset.range M, ∫ t in (k : ℝ)..((k : ℝ) + 1), Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)) =
        Real.pi / 4 * (M : ℝ) ^ 2 := by
    have hadj :=
      intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ)) (n := M)
        (f := fun t : ℝ ↦ Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)) (μ := MeasureTheory.volume) fun k _ ↦
          (by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt ((M : ℝ) ^ 2 - t ^ 2)).intervalIntegrable
            _ _
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hadj
    rw [hadj, integral_sqrt_sq_sub_sq_zero_natCast]
  have hIcc_eq_succ : (∑ m ∈ Finset.Icc 1 M, s m) = ∑ k ∈ Finset.range M, s (k + 1) := by
    have hIcc_Ico : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc_Ico, Finset.sum_Ico_eq_sum_range]
    have hsub : M + 1 - 1 = M := Nat.add_sub_cancel M 1
    rw [hsub]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm]
  have hrange_eq : (∑ k ∈ Finset.range M, s k) = (∑ m ∈ Finset.Icc 1 M, s m) + (M : ℝ) := by
    have h₁ : (∑ k ∈ Finset.range (n + 1), s k) = (∑ k ∈ Finset.range n, s (k + 1)) + s 0 :=
      Finset.sum_range_succ' s n
    have h₂ : (∑ k ∈ Finset.range (n + 1), s (k + 1)) =
        (∑ k ∈ Finset.range n, s (k + 1)) + s (n + 1) :=
      Finset.sum_range_succ (fun k ↦ s (k + 1)) n
    have hs0 : s 0 = (M : ℝ) := by
      simp [s, Real.sqrt_sq (Nat.cast_nonneg M)]
    have hsM : s (n + 1) = 0 := by
      change s M = 0
      simp [s]
    rw [hIcc_eq_succ]
    change (∑ k ∈ Finset.range (n + 1), s k) = (∑ k ∈ Finset.range (n + 1), s (k + 1)) + (M : ℝ)
    linarith
  have htrap :
      (∑ k ∈ Finset.range M, (s (k + 1) + s k) / 2) =
        (∑ m ∈ Finset.Icc 1 M, s m) + (M : ℝ) / 2 := by
    have hsplit_div :
        (∑ k ∈ Finset.range M, (s (k + 1) + s k) / 2) =
          ((∑ k ∈ Finset.range M, s (k + 1)) + ∑ k ∈ Finset.range M, s k) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hsplit_div, ← hIcc_eq_succ, hrange_eq]
    ring
  rw [Finset.sum_sub_distrib, hsum_int, htrap] at hstep
  change ∑ m ∈ Finset.Icc 1 M, s m = _
  linarith

/-- First-order Euler–Maclaurin summation identity for the quarter-circle lattice sum at a square
integer `N`: `∑ m ∈ Finset.Icc 1 (Nat.sqrt N), √(N - m ^ 2)` equals `π / 4 * N - √N / 2` minus
the sum of subinterval fractional-part remainder integrals. -/
theorem sum_Icc_sqrt_sub_sq_eq {N : ℕ} (hN : IsSquare N) :
    (∑ m ∈ Finset.Icc 1 (Nat.sqrt N), Real.sqrt ((N : ℝ) - (m : ℝ) ^ 2)) =
      Real.pi / 4 * (N : ℝ) - Real.sqrt (N : ℝ) / 2 -
        ∑ k ∈ Finset.range (Nat.sqrt N),
          ∫ t in (k : ℝ)..((k : ℝ) + 1),
            t * (Int.fract t - 1 / 2) / Real.sqrt ((N : ℝ) - t ^ 2) := by
  rcases hN with ⟨M, rfl⟩
  have hcast : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
  rw [Nat.sqrt_eq M, hcast, Real.sqrt_sq (Nat.cast_nonneg M)]
  exact sum_Icc_sqrt_sq_sub_sq_eq M

/-! ### 3. Quarter-circle lattice sum upper bounds -/

/-- For every `M : ℕ`, the quarter-circle lattice sum `∑ m ∈ Finset.Icc 1 M, √(M ^ 2 - m ^ 2)` is
bounded above by `π / 4 * M ^ 2 - M / 2`. -/
theorem sum_Icc_sqrt_sq_sub_sq_le (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2)) ≤
      Real.pi / 4 * (M : ℝ) ^ 2 - (M : ℝ) / 2 := by
  rw [sum_Icc_sqrt_sq_sub_sq_eq M]
  have hrem_nonneg :
      0 ≤ ∑ k ∈ Finset.range M,
        ∫ t in (k : ℝ)..((k : ℝ) + 1),
          t * (Int.fract t - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) :=
    Finset.sum_nonneg fun k hk ↦
      integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_nonneg (Finset.mem_range.mp hk)
  linarith

/-- For every square integer `N`, the quarter-circle lattice sum
`∑ m ∈ Finset.Icc 1 (Nat.sqrt N), √(N - m ^ 2)` is bounded above by `π / 4 * N - √N / 2`. -/
theorem sum_Icc_sqrt_sub_sq_le {N : ℕ} (hN : IsSquare N) :
    (∑ m ∈ Finset.Icc 1 (Nat.sqrt N), Real.sqrt ((N : ℝ) - (m : ℝ) ^ 2)) ≤
      Real.pi / 4 * (N : ℝ) - Real.sqrt (N : ℝ) / 2 := by
  rcases hN with ⟨M, rfl⟩
  have hcast : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
  rw [Nat.sqrt_eq M, hcast, Real.sqrt_sq (Nat.cast_nonneg M)]
  exact sum_Icc_sqrt_sq_sub_sq_le M

/-! ### 4. Unit-radius evaluation, strict upper bounds, and non-square counterexample -/

/-- Exact evaluation of the unit-radius Euler–Maclaurin remainder integral: on `[0, 1]`,
`∫ t in 0..1, t * (Int.fract t - 1 / 2) / √(1 - t ^ 2) = π / 4 - 1 / 2`. -/
theorem integral_zero_one_mul_fract_sub_half_div_sqrt_one_sub_sq_eq :
    (∫ t in (0 : ℝ)..1,
      t * (Int.fract t - 1 / 2) / Real.sqrt (1 - t ^ 2)) =
        Real.pi / 4 - 1 / 2 := by
  have h₁ := sum_Icc_sqrt_sq_sub_sq_eq 1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_pow, sub_self,
    Real.sqrt_zero, mul_one, Finset.range_one, Nat.cast_zero, zero_add] at h₁
  linarith

/-- For every positive integer radius `1 ≤ M`, the quarter-circle lattice sum is strictly bounded
above by `π / 4 * M ^ 2 - M / 2`. -/
theorem sum_Icc_sqrt_sq_sub_sq_lt {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, Real.sqrt ((M : ℝ) ^ 2 - (m : ℝ) ^ 2)) <
      Real.pi / 4 * (M : ℝ) ^ 2 - (M : ℝ) / 2 := by
  rw [sum_Icc_sqrt_sq_sub_sq_eq M]
  have hne : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hrem_pos :
      0 < ∑ k ∈ Finset.range M,
        ∫ t in (k : ℝ)..((k : ℝ) + 1),
          t * (Int.fract t - 1 / 2) / Real.sqrt ((M : ℝ) ^ 2 - t ^ 2) :=
    Finset.sum_pos
      (fun k hk ↦ integral_mul_fract_sub_half_div_sqrt_sq_sub_sq_pos (Finset.mem_range.mp hk)) hne
  linarith

/-- For every positive square integer `N` (`IsSquare N` and `1 ≤ N`), the quarter-circle lattice
sum `∑ m ∈ Finset.Icc 1 (Nat.sqrt N), √(N - m ^ 2)` is strictly less than `π / 4 * N - √N / 2`. -/
theorem sum_Icc_sqrt_sub_sq_lt {N : ℕ} (hN : IsSquare N) (hN₁ : 1 ≤ N) :
    (∑ m ∈ Finset.Icc 1 (Nat.sqrt N), Real.sqrt ((N : ℝ) - (m : ℝ) ^ 2)) <
      Real.pi / 4 * (N : ℝ) - Real.sqrt (N : ℝ) / 2 := by
  rcases hN with ⟨M, rfl⟩
  have hM : 1 ≤ M := by nlinarith
  have hcast : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
  rw [Nat.sqrt_eq M, hcast, Real.sqrt_sq (Nat.cast_nonneg M)]
  exact sum_Icc_sqrt_sq_sub_sq_lt hM

/-- At the non-square integer `N = 2`, the quarter-circle lattice sum equals `1`, which strictly
exceeds `π / 4 * 2 - √2 / 2`. -/
theorem lt_sum_Icc_sqrt_sub_sq_two :
    Real.pi / 4 * 2 - Real.sqrt 2 / 2 <
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt 2), Real.sqrt ((2 : ℝ) - (m : ℝ) ^ 2) := by
  have hsqrt_two : Nat.sqrt 2 = 1 := (Nat.eq_sqrt.mpr ⟨by omega, by omega⟩).symm
  rw [hsqrt_two, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
  have hval : Real.sqrt ((2 : ℝ) - 1 ^ 2) = 1 := by norm_num
  rw [hval]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- Non-square counterexample at `N = 2` demonstrating that the `IsSquare N` hypothesis in
`Papers.arxiv_2211_16810.sum_Icc_sqrt_sub_sq_le` cannot be omitted. -/
theorem not_sum_Icc_sqrt_sub_sq_le_two :
    ¬ ((∑ m ∈ Finset.Icc 1 (Nat.sqrt 2), Real.sqrt ((2 : ℝ) - (m : ℝ) ^ 2)) ≤
        Real.pi / 4 * 2 - Real.sqrt 2 / 2) :=
  not_le_of_gt lt_sum_Icc_sqrt_sub_sq_two

end Papers.arxiv_2211_16810

end
