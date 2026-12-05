module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosanna Campagna and Costanza Conti,
   "Reproduction Capabilities of Penalized Hyperbolic-polynomial Splines", arXiv:2202.06678 (v1),
   https://arxiv.org/abs/2202.06678. Original paper copyright (c) 2022 Rosanna Campagna and
   Costanza Conti, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.Positivity

/-!
# Cardinal and Dilated Hyperbolic-Polynomial B-Splines

This module constructs cardinal and uniform dilated hyperbolic-polynomial B-splines (HB-splines)
via iterated Lebesgue convolution on `ℝ` and proves their regularity, support, positivity,
piecewise segment structure, and exponential-polynomial reproduction identities.

Starting from the order-1 cardinal HB-spline `cardinalHBSpline1 α` (`e^{α x} χ_{[0, 1]}(x)`), the
order-2 spline `cardinalHBSpline2 α` and order-4 spline `cardinalHBSpline4 α` corresponding to the
frequency vector `(α, α, -α, -α)` are defined as genuine convolutions with respect to Lebesgue
measure. Uniform grid dilations of step size `h > 0` are defined by `dilatedHBSpline2 h α` and
`dilatedHBSpline4 h α`, and shown to reproduce all generators `e^{α x}`, `x e^{α x}`, `e^{-α x}`,
and `x e^{-α x}` of `𝔼_{4, α}`, as well as `{1, x, x^2, x^3}` at `α = 0`.

## Main declarations

* `cardinalHBSpline1`: order-1 cardinal HB-spline `e^{α x} χ_{[0, 1]}(x)`.
* `cardinalHBSpline2`: order-2 cardinal HB-spline `B^1_α ⋆ B^1_α`, together with its closed-form
  formula `cardinalHBSpline2_eq` and cardinal reproduction identities
  `tsum_cardinalHBSpline2_exp` and `tsum_cardinalHBSpline2_mul_exp`.
* `cardinalHBSpline4`: order-4 cardinal HB-spline
  `((B^1_α ⋆ B^1_α) ⋆ B^1_{-α}) ⋆ B^1_{-α}`, its convolution factorization
  `cardinalHBSpline4_eq_conv_cardinalHBSpline2`, piecewise exponential-polynomial segment structure
  `exists_cardinalHBSpline4_eq_on_Icc_int`, and cubic B-spline specialization
  `cardinalHBSpline4_zero_eq` at `α = 0`.
* `dilatedHBSpline2`, `dilatedHBSpline4`, `scaledHBSpline1`: dilated uniform-knot HB-splines of
  grid step `h` and their convolution scaling relations.
* `hbConvScale`, `hbConvShift`: convolution eigenvalues and shifts for the action of
  `B^h_{-α h, -α h}` on `e^{α x}` and `x e^{α x}`.
* `tsum_dilatedHBSpline4_exp`, `tsum_dilatedHBSpline4_mul_exp`, `tsum_dilatedHBSpline4_zero_pow`:
  reproduction of exponential-polynomial and cubic monomial generators by uniform integer-step
  translates of `dilatedHBSpline4`.

## Source correspondence

* : `cardinalHBSpline1`, `cardinalHBSpline4`.
* : `dilatedHBSpline2`, `dilatedHBSpline4`, `scaledHBSpline1`,
  `conv_scaledHBSpline1_eq`.
* : `tsum_cardinalHBSpline2_exp`, `tsum_dilatedHBSpline2_exp`.
* : `tsum_cardinalHBSpline2_mul_exp`, `tsum_dilatedHBSpline2_mul_exp`.
* : `dilatedHBSpline4_eq_conv_dilatedHBSpline2`,
  `conv_dilatedHBSpline2_exp`, `conv_dilatedHBSpline2_mul_exp`, `tsum_dilatedHBSpline4_exp`,
  `tsum_dilatedHBSpline4_mul_exp`, `tsum_dilatedHBSpline4_exp_neg`,
  `tsum_dilatedHBSpline4_mul_exp_neg`, `tsum_dilatedHBSpline4_zero_pow`.

## Formalization Notes

* Formalization notes on minor typographical slips in the proof of reproduction in the preprint:
  in the unnumbered cardinal display preceding `(def:E2gen0)` and again before `(def:E2gen1)`, the
  right-hand side of the second order-2 cardinal identity is printed as `x e^{α k}` rather than
  `x e^{α x}`; and in the convolution display following `(def:E2gen1)` the subscripts of the
  negative-frequency kernel are printed as `B^h_{-α h, h α h}` and `B^h_{-α h, α h}` rather than
  `B^h_{-α h, -α h}`. All statements here formalize the corrected identities.
-/

public section

open MeasureTheory Set Function
open scoped Convolution Pointwise

namespace Papers.arxiv_2202_06678

/-! ### Order-1 Cardinal HB-Spline -/

/-- The order-1 cardinal hyperbolic-polynomial B-spline `B^1_α(x) = e^{α x} χ_{[0, 1]}(x)`
supported on `[0, 1]`. -/
noncomputable def cardinalHBSpline1 (α : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ Real.exp (α * x))

/-- Defining indicator representation of `cardinalHBSpline1`. -/
theorem cardinalHBSpline1_def (α : ℝ) :
    cardinalHBSpline1 α = Set.indicator (Set.Icc (0 : ℝ) 1) (fun x ↦ Real.exp (α * x)) := (rfl)

@[simp, grind =]
theorem cardinalHBSpline1_apply (α x : ℝ) :
    cardinalHBSpline1 α x = if x ∈ Set.Icc (0 : ℝ) 1 then Real.exp (α * x) else 0 := by
  rw [cardinalHBSpline1_def, Set.indicator_apply]

/-- On `[0, 1]`, `cardinalHBSpline1 α` agrees with `x ↦ e^{α x}`. -/
theorem cardinalHBSpline1_of_mem_Icc {α x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cardinalHBSpline1 α x = Real.exp (α * x) := by
  rw [cardinalHBSpline1_apply, ite_eq_left hx]

/-- Outside `[0, 1]`, `cardinalHBSpline1 α` vanishes. -/
theorem cardinalHBSpline1_of_notMem_Icc {α x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    cardinalHBSpline1 α x = 0 := by
  rw [cardinalHBSpline1_apply, ite_eq_right hx]

/-- Pointwise nonnegativity of `cardinalHBSpline1 α`. -/
theorem cardinalHBSpline1_nonneg (α x : ℝ) : 0 ≤ cardinalHBSpline1 α x := by
  rw [cardinalHBSpline1_apply]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Explicit uniform bound `|B^1_α(x)| ≤ max 1 (e^α)` on `ℝ`. -/
theorem abs_cardinalHBSpline1_le (α x : ℝ) :
    |cardinalHBSpline1 α x| ≤ max 1 (Real.exp α) := by
  rw [abs_of_nonneg (cardinalHBSpline1_nonneg α x), cardinalHBSpline1_apply]
  split_ifs with hx
  · rcases le_total 0 α with hα | hα
    · exact (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])).trans (le_max_right _ _)
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [hx.1, hx.2])).trans (le_max_left _ _)
  · positivity

/-- Uniform boundedness of `cardinalHBSpline1 α` on `ℝ`. -/
theorem exists_abs_cardinalHBSpline1_le (α : ℝ) :
    ∃ M ≥ 0, ∀ x, |cardinalHBSpline1 α x| ≤ M :=
  ⟨max 1 (Real.exp α), by positivity, abs_cardinalHBSpline1_le α⟩

/-- Lebesgue integrability of `cardinalHBSpline1 α` on `ℝ`. -/
theorem integrable_cardinalHBSpline1 (α : ℝ) :
    MeasureTheory.Integrable (cardinalHBSpline1 α) := by
  rw [cardinalHBSpline1_def, integrable_indicator_iff measurableSet_Icc]
  exact Continuous.integrableOn_Icc (by fun_prop)

/-! ### Order-2 Cardinal HB-Spline and Cardinal Reproduction -/

/-- The order-2 cardinal hyperbolic-polynomial B-spline `B^1_{α, α} = B^1_α ⋆ B^1_α`, defined by
Lebesgue convolution on `ℝ`. -/
noncomputable def cardinalHBSpline2 (α : ℝ) : ℝ → ℝ :=
  cardinalHBSpline1 α ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] cardinalHBSpline1 α

/-- Defining convolution formula for `cardinalHBSpline2`. -/
theorem cardinalHBSpline2_def (α : ℝ) :
    cardinalHBSpline2 α =
      cardinalHBSpline1 α ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
        cardinalHBSpline1 α := (rfl)

private lemma cardinalHBSpline2_eq_tent_mul_exp (α x : ℝ) :
    cardinalHBSpline2 α x = max (min 1 x - max 0 (x - 1)) 0 * Real.exp (α * x) := by
  rw [cardinalHBSpline2_def, convolution_def]
  have hprod : (fun t ↦ ContinuousLinearMap.mul ℝ ℝ (cardinalHBSpline1 α t)
        (cardinalHBSpline1 α (x - t))) =
      Set.indicator (Set.Icc (max 0 (x - 1)) (min 1 x)) (fun _ ↦ Real.exp (α * x)) := by
    ext t
    have hmem : t ∈ Set.Icc (max 0 (x - 1)) (min 1 x) ↔
        t ∈ Set.Icc (0 : ℝ) 1 ∧ x - t ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [Set.mem_Icc, max_le_iff, le_min_iff]
      constructor <;> intro h <;> constructor <;> constructor <;> linarith
    by_cases ht : t ∈ Set.Icc (max 0 (x - 1)) (min 1 x)
    · obtain ⟨ht1, ht2⟩ := hmem.mp ht
      rw [Set.indicator_of_mem ht, ContinuousLinearMap.mul_apply',
        cardinalHBSpline1_of_mem_Icc ht1, cardinalHBSpline1_of_mem_Icc ht2, ← Real.exp_add]
      ring_nf
    · rw [Set.indicator_of_notMem ht, ContinuousLinearMap.mul_apply']
      rcases not_and_or.mp (mt hmem.mpr ht) with ht1 | ht2
      · rw [cardinalHBSpline1_of_notMem_Icc ht1, zero_mul]
      · rw [cardinalHBSpline1_of_notMem_Icc ht2, mul_zero]
  rw [hprod, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
    smul_eq_mul]

/-- Explicit closed-form piecewise evaluation of `cardinalHBSpline2 α`, proved directly from the
Lebesgue convolution integral. -/
theorem cardinalHBSpline2_eq (α x : ℝ) :
    cardinalHBSpline2 α x =
      if x ∈ Set.Icc (0 : ℝ) 1 then x * Real.exp (α * x)
      else if x ∈ Set.Ioc (1 : ℝ) 2 then (2 - x) * Real.exp (α * x)
      else 0 := by
  rw [cardinalHBSpline2_eq_tent_mul_exp]
  split_ifs with hx1 hx2
  · obtain ⟨h0, h1⟩ := hx1
    have hmin : min 1 x = x := min_eq_right h1
    have hmax : max 0 (x - 1) = 0 := max_eq_left (by linarith)
    rw [hmin, hmax, sub_zero, max_eq_left h0]
  · obtain ⟨h1, h2⟩ := hx2
    have hmin : min 1 x = 1 := min_eq_left h1.le
    have hmax : max 0 (x - 1) = x - 1 := max_eq_right (by linarith)
    have hsub : 1 - (x - 1) = 2 - x := by ring
    rw [hmin, hmax, hsub, max_eq_left (by linarith)]
  · simp only [Set.mem_Icc, Set.mem_Ioc, not_and_or, not_le, not_lt] at hx1 hx2
    have hle : min 1 x - max 0 (x - 1) ≤ 0 := by
      rcases lt_or_ge x 0 with hx0 | hx0
      · have hmin : min 1 x = x := min_eq_right (by linarith)
        have hmax : max 0 (x - 1) = 0 := max_eq_left (by linarith)
        linarith
      · have hx1' : 1 < x := hx1.resolve_left (not_lt.mpr hx0)
        have hx2' : 2 < x := hx2.resolve_left (not_le.mpr hx1')
        have hmin : min 1 x = 1 := min_eq_left hx1'.le
        have hmax : max 0 (x - 1) = x - 1 := max_eq_right (by linarith)
        linarith
    rw [max_eq_right hle, zero_mul]

/-- On `[0, 1]`, `cardinalHBSpline2 α x = x e^{α x}`. -/
theorem cardinalHBSpline2_of_mem_Icc_zero_one {α x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cardinalHBSpline2 α x = x * Real.exp (α * x) := by
  rw [cardinalHBSpline2_eq, ite_eq_left hx]

/-- On `[1, 2]`, `cardinalHBSpline2 α x = (2 - x) e^{α x}`. -/
theorem cardinalHBSpline2_of_mem_Icc_one_two {α x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    cardinalHBSpline2 α x = (2 - x) * Real.exp (α * x) := by
  rcases eq_or_lt_of_le hx.1 with rfl | h1
  · rw [cardinalHBSpline2_of_mem_Icc_zero_one ⟨by norm_num, le_rfl⟩]; ring
  · rw [cardinalHBSpline2_eq, ite_eq_right (fun h ↦ h1.not_ge h.2), ite_eq_left ⟨h1, hx.2⟩]

/-- `cardinalHBSpline2 α` vanishes on `(-∞, 0]`. -/
theorem cardinalHBSpline2_eq_zero_of_le_zero {α x : ℝ} (hx : x ≤ 0) :
    cardinalHBSpline2 α x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [cardinalHBSpline2_of_mem_Icc_zero_one ⟨le_rfl, zero_le_one⟩, zero_mul]
  · rw [cardinalHBSpline2_eq, ite_eq_right (fun h ↦ hlt.not_ge h.1),
      ite_eq_right (fun h ↦ (hlt.trans zero_lt_one).not_gt h.1)]

/-- `cardinalHBSpline2 α` vanishes on `[2, ∞)`. -/
theorem cardinalHBSpline2_eq_zero_of_two_le {α x : ℝ} (hx : 2 ≤ x) :
    cardinalHBSpline2 α x = 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · rw [cardinalHBSpline2_of_mem_Icc_one_two ⟨by norm_num, le_rfl⟩, sub_self, zero_mul]
  · rw [cardinalHBSpline2_eq, ite_eq_right (fun h ↦ (by linarith [h.2] : ¬ 2 < x) hlt),
      ite_eq_right (fun h ↦ hlt.not_ge h.2)]

private lemma cardinalHBSpline2_two_sub (α x : ℝ) :
    cardinalHBSpline2 α (2 - x) = Real.exp (2 * α) * cardinalHBSpline2 (-α) x := by
  rw [cardinalHBSpline2_eq_tent_mul_exp, cardinalHBSpline2_eq_tent_mul_exp]
  have htent : min 1 (2 - x) - max 0 (2 - x - 1) = min 1 x - max 0 (x - 1) := by
    rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right hx1,
        max_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left hx1,
        max_eq_right (by linarith)]; ring
  have hexp : Real.exp (α * (2 - x)) = Real.exp (2 * α) * Real.exp (-α * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [htent, hexp]; ring

/-- Continuity of `cardinalHBSpline2 α` on `ℝ`. -/
@[fun_prop]
theorem continuous_cardinalHBSpline2 (α : ℝ) : Continuous (cardinalHBSpline2 α) := by
  have hfun : cardinalHBSpline2 α =
      fun x ↦ max (min 1 x - max 0 (x - 1)) 0 * Real.exp (α * x) :=
    funext (cardinalHBSpline2_eq_tent_mul_exp α)
  rw [hfun]
  fun_prop

/-- Pointwise nonnegativity of `cardinalHBSpline2 α`. -/
theorem cardinalHBSpline2_nonneg (α x : ℝ) : 0 ≤ cardinalHBSpline2 α x := by
  rw [cardinalHBSpline2_eq_tent_mul_exp]; positivity

/-- `cardinalHBSpline2 α` is strictly positive precisely on `(0, 2)`. -/
@[simp, grind =]
theorem cardinalHBSpline2_pos_iff (α x : ℝ) :
    0 < cardinalHBSpline2 α x ↔ x ∈ Set.Ioo (0 : ℝ) 2 := by
  rw [cardinalHBSpline2_eq_tent_mul_exp, mul_pos_iff_of_pos_right (Real.exp_pos _),
    lt_max_iff, sub_pos, max_lt_iff, lt_min_iff, lt_min_iff, Set.mem_Ioo]
  constructor
  · rintro (⟨⟨-, h0x⟩, hx1, -⟩ | hfalse)
    · exact ⟨h0x, by linarith⟩
    · exact False.elim (lt_irrefl 0 hfalse)
  · rintro ⟨h0x, hx2⟩
    exact Or.inl ⟨⟨zero_lt_one, h0x⟩, by linarith, by linarith⟩

/-- The open support of `cardinalHBSpline2 α` is `(0, 2)`. -/
@[simp, grind =]
theorem support_cardinalHBSpline2 (α : ℝ) :
    Function.support (cardinalHBSpline2 α) = Set.Ioo (0 : ℝ) 2 := by
  ext x
  rw [Function.mem_support, ← cardinalHBSpline2_pos_iff α x]
  exact ⟨fun hne ↦ lt_of_le_of_ne (cardinalHBSpline2_nonneg α x) hne.symm, ne_of_gt⟩

/-- The topological support of `cardinalHBSpline2 α` is `[0, 2]`. -/
@[simp, grind =]
theorem tsupport_cardinalHBSpline2 (α : ℝ) :
    tsupport (cardinalHBSpline2 α) = Set.Icc (0 : ℝ) 2 := by
  rw [tsupport, support_cardinalHBSpline2, closure_Ioo (by norm_num)]

private lemma hasCompactSupport_cardinalHBSpline2 (α : ℝ) :
    HasCompactSupport (cardinalHBSpline2 α) := by
  rw [HasCompactSupport, tsupport_cardinalHBSpline2]; exact isCompact_Icc

/-- Lebesgue integrability of `cardinalHBSpline2 α` on `ℝ`. -/
theorem integrable_cardinalHBSpline2 (α : ℝ) :
    MeasureTheory.Integrable (cardinalHBSpline2 α) :=
  (continuous_cardinalHBSpline2 α).integrable_of_hasCompactSupport
    (hasCompactSupport_cardinalHBSpline2 α)

private lemma cardinalHBSpline2_sub_int_eq_zero_of_notMem (α x : ℝ) {k : ℤ}
    (hk : k ∉ ({⌊x⌋ - 1, ⌊x⌋} : Finset ℤ)) :
    cardinalHBSpline2 α (x - (k : ℝ)) = 0 := by
  by_contra hne
  have ⟨h0, h2⟩ : x - (k : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by rwa [← support_cardinalHBSpline2 α]
  have hle1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hkm : k ≤ ⌊x⌋ := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < ⌊x⌋ + 1))
  have hlt2 : ⌊x⌋ - 2 < k := by exact_mod_cast (by linarith : (⌊x⌋ : ℝ) - 2 < k)
  exact hk (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)

/-- At each point `x : ℝ`, `k ↦ c k * cardinalHBSpline2 α (x - k)` has finite support. -/
theorem finite_support_mul_cardinalHBSpline2_sub_int (α : ℝ) (c : ℤ → ℝ) (x : ℝ) :
    (Function.support fun k : ℤ ↦ c k * cardinalHBSpline2 α (x - (k : ℝ))).Finite := by
  refine (({⌊x⌋ - 1, ⌊x⌋} : Finset ℤ).finite_toSet).subset fun k hk ↦ ?_
  rw [Finset.mem_coe]
  by_contra hnot
  exact hk (by simp [cardinalHBSpline2_sub_int_eq_zero_of_notMem α x hnot])

/-- Summability over `k : ℤ` of `c k * cardinalHBSpline2 α (x - k)` for any sequence `c`. -/
theorem summable_mul_cardinalHBSpline2_sub_int (α : ℝ) (c : ℤ → ℝ) (x : ℝ) :
    Summable (fun k : ℤ ↦ c k * cardinalHBSpline2 α (x - (k : ℝ))) :=
  summable_of_ne_finset_zero (s := ({⌊x⌋ - 1, ⌊x⌋} : Finset ℤ)) fun k hk ↦ by
    simp [cardinalHBSpline2_sub_int_eq_zero_of_notMem α x hk]

private lemma tsum_mul_cardinalHBSpline2_sub_int_eq (α : ℝ) (c : ℤ → ℝ) (x : ℝ) :
    (∑' k : ℤ, c k * cardinalHBSpline2 α (x - (k : ℝ))) =
      c (⌊x⌋ - 1) * ((1 - x + (⌊x⌋ : ℝ)) * Real.exp (α * (x - (⌊x⌋ : ℝ) + 1))) +
        c ⌊x⌋ * ((x - (⌊x⌋ : ℝ)) * Real.exp (α * (x - (⌊x⌋ : ℝ)))) := by
  rw [tsum_eq_sum (s := ({⌊x⌋ - 1, ⌊x⌋} : Finset ℤ)) fun k hk ↦ by
      simp [cardinalHBSpline2_sub_int_eq_zero_of_notMem α x hk],
    Finset.sum_pair (by omega)]
  have hle : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have h1 : cardinalHBSpline2 α (x - ((⌊x⌋ - 1 : ℤ) : ℝ)) =
      (1 - x + (⌊x⌋ : ℝ)) * Real.exp (α * (x - (⌊x⌋ : ℝ) + 1)) := by
    rw [cardinalHBSpline2_of_mem_Icc_one_two ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast; ring_nf
  have h2 : cardinalHBSpline2 α (x - (⌊x⌋ : ℝ)) =
      (x - (⌊x⌋ : ℝ)) * Real.exp (α * (x - (⌊x⌋ : ℝ))) :=
    cardinalHBSpline2_of_mem_Icc_zero_one ⟨by linarith, by linarith⟩
  rw [h1, h2]

/-- Cardinal reproduction of `e^{α x}` by integer shifts of `cardinalHBSpline2 α`. -/
theorem tsum_cardinalHBSpline2_exp (α x : ℝ) :
    (∑' k : ℤ, Real.exp (α * (k : ℝ)) * cardinalHBSpline2 α (x - (k : ℝ))) =
      Real.exp (α * x) := by
  rw [tsum_mul_cardinalHBSpline2_sub_int_eq]
  push_cast
  have he1 : Real.exp (α * (x - (⌊x⌋ : ℝ) + 1)) =
      Real.exp (-α * ((⌊x⌋ : ℝ) - 1)) * Real.exp (α * x) := by rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (α * (x - (⌊x⌋ : ℝ))) =
      Real.exp (-α * (⌊x⌋ : ℝ)) * Real.exp (α * x) := by rw [← Real.exp_add]; ring_nf
  have hc1 : Real.exp (α * ((⌊x⌋ : ℝ) - 1)) * Real.exp (-α * ((⌊x⌋ : ℝ) - 1)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hc2 : Real.exp (α * (⌊x⌋ : ℝ)) * Real.exp (-α * (⌊x⌋ : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  rw [he1, he2]
  linear_combination ((1 - x + (⌊x⌋ : ℝ)) * Real.exp (α * x)) * hc1 +
    ((x - (⌊x⌋ : ℝ)) * Real.exp (α * x)) * hc2

/-- Cardinal reproduction of `x e^{α x}` by integer shifts of `cardinalHBSpline2 α`. -/
theorem tsum_cardinalHBSpline2_mul_exp (α x : ℝ) :
    (∑' k : ℤ, ((k : ℝ) + 1) * Real.exp (α * (k : ℝ)) * cardinalHBSpline2 α (x - (k : ℝ))) =
      x * Real.exp (α * x) := by
  rw [tsum_mul_cardinalHBSpline2_sub_int_eq (c := fun k : ℤ ↦ ((k : ℝ) + 1) * Real.exp (α * k))]
  push_cast
  have he1 : Real.exp (α * (x - (⌊x⌋ : ℝ) + 1)) =
      Real.exp (-α * ((⌊x⌋ : ℝ) - 1)) * Real.exp (α * x) := by rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (α * (x - (⌊x⌋ : ℝ))) =
      Real.exp (-α * (⌊x⌋ : ℝ)) * Real.exp (α * x) := by rw [← Real.exp_add]; ring_nf
  have hc1 : Real.exp (α * ((⌊x⌋ : ℝ) - 1)) * Real.exp (-α * ((⌊x⌋ : ℝ) - 1)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hc2 : Real.exp (α * (⌊x⌋ : ℝ)) * Real.exp (-α * (⌊x⌋ : ℝ)) = 1 := by
    rw [← Real.exp_add]; norm_num
  rw [he1, he2]
  linear_combination ((⌊x⌋ : ℝ) * (1 - x + (⌊x⌋ : ℝ)) * Real.exp (α * x)) * hc1 +
    (((⌊x⌋ : ℝ) + 1) * (x - (⌊x⌋ : ℝ)) * Real.exp (α * x)) * hc2

/-! ### Order-4 Cardinal HB-Spline -/

/-- The order-4 cardinal hyperbolic-polynomial B-spline
`B^1_{(α, α, -α, -α)} = ((B^1_α ⋆ B^1_α) ⋆ B^1_{-α}) ⋆ B^1_{-α}` supported on `[0, 4]`. -/
noncomputable def cardinalHBSpline4 (α : ℝ) : ℝ → ℝ :=
  ((cardinalHBSpline1 α ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] cardinalHBSpline1 α)
      ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] cardinalHBSpline1 (-α))
    ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] cardinalHBSpline1 (-α)

/-- Defining four-fold convolution formula for `cardinalHBSpline4`. -/
theorem cardinalHBSpline4_def (α : ℝ) :
    cardinalHBSpline4 α =
      ((cardinalHBSpline1 α ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
          cardinalHBSpline1 α)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] cardinalHBSpline1 (-α))
      ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] cardinalHBSpline1 (-α) := (rfl)

private lemma clm_mul_flip :
    (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
  ext; exact mul_comm _ _

/-- Associativity factorization `B^1_{(α, α, -α, -α)} = B^1_{α, α} ⋆ B^1_{-α, -α}`. -/
theorem cardinalHBSpline4_eq_conv_cardinalHBSpline2 (α : ℝ) :
    cardinalHBSpline4 α =
      cardinalHBSpline2 α ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
        cardinalHBSpline2 (-α) := by
  rw [cardinalHBSpline4_def, ← cardinalHBSpline2_def α, cardinalHBSpline2_def (-α)]
  exact MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (fun x y z ↦ mul_assoc x y z)
    (integrable_cardinalHBSpline2 α)
    (integrable_cardinalHBSpline1 (-α))
    (integrable_cardinalHBSpline1 (-α)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using abs_cardinalHBSpline1_le (-α) x)

/-- Frequency symmetry `B^1_{(-α, -α, α, α)} = B^1_{(α, α, -α, -α)}`. -/
@[simp]
theorem cardinalHBSpline4_neg (α : ℝ) :
    cardinalHBSpline4 (-α) = cardinalHBSpline4 α := by
  rw [cardinalHBSpline4_eq_conv_cardinalHBSpline2 (-α), neg_neg,
    cardinalHBSpline4_eq_conv_cardinalHBSpline2 α]
  exact MeasureTheory.convolution_symm (ContinuousLinearMap.mul ℝ ℝ) clm_mul_flip

/-- Reflection symmetry `B^1_α(4 - x) = B^1_α(x)` of the order-4 cardinal HB-spline around
`x = 2`. -/
theorem cardinalHBSpline4_four_sub (α x : ℝ) :
    cardinalHBSpline4 α (4 - x) = cardinalHBSpline4 α x := by
  have h1 : cardinalHBSpline4 α (4 - x) = cardinalHBSpline4 (-α) x := by
    rw [cardinalHBSpline4_eq_conv_cardinalHBSpline2 α,
      cardinalHBSpline4_eq_conv_cardinalHBSpline2 (-α), neg_neg, convolution_def, convolution_def,
      ← integral_sub_left_eq_self _ volume (2 : ℝ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have hsub : 4 - x - (2 - t) = 2 - (x - t) := by ring
    simp only [ContinuousLinearMap.mul_apply', hsub, cardinalHBSpline2_two_sub, neg_neg]
    have hexp : Real.exp (2 * α) * Real.exp (2 * -α) = 1 := by rw [← Real.exp_add]; norm_num
    linear_combination (cardinalHBSpline2 (-α) t * cardinalHBSpline2 α (x - t)) * hexp
  rw [h1, cardinalHBSpline4_neg]

/-- Continuity of `cardinalHBSpline4 α` on `ℝ`. -/
theorem continuous_cardinalHBSpline4 (α : ℝ) : Continuous (cardinalHBSpline4 α) := by
  rw [cardinalHBSpline4_eq_conv_cardinalHBSpline2]
  exact (hasCompactSupport_cardinalHBSpline2 (-α)).continuous_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (integrable_cardinalHBSpline2 α).locallyIntegrable
    (continuous_cardinalHBSpline2 (-α))

/-- Pointwise nonnegativity of `cardinalHBSpline4 α`. -/
theorem cardinalHBSpline4_nonneg (α x : ℝ) : 0 ≤ cardinalHBSpline4 α x := by
  rw [cardinalHBSpline4_eq_conv_cardinalHBSpline2, convolution_def]
  exact integral_nonneg fun t ↦
    mul_nonneg (cardinalHBSpline2_nonneg α t) (cardinalHBSpline2_nonneg (-α) (x - t))

private lemma Icc_zero_two_add :
    Set.Icc (0 : ℝ) 2 + Set.Icc (0 : ℝ) 2 = Set.Icc (0 : ℝ) 4 := by
  ext x
  constructor
  · rintro ⟨a, ⟨ha0, ha2⟩, b, ⟨hb0, hb2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx0, hx4⟩
    exact ⟨x / 2, ⟨by linarith, by linarith⟩, x / 2, ⟨by linarith, by linarith⟩, by ring⟩

/-- `cardinalHBSpline4 α` is strictly positive precisely on `(0, 4)`. -/
@[simp, grind =]
theorem cardinalHBSpline4_pos_iff (α x : ℝ) :
    0 < cardinalHBSpline4 α x ↔ x ∈ Set.Ioo (0 : ℝ) 4 := by
  have hexists : ConvolutionExistsAt (cardinalHBSpline2 α) (cardinalHBSpline2 (-α)) x
      (ContinuousLinearMap.mul ℝ ℝ) volume :=
    (hasCompactSupport_cardinalHBSpline2 (-α)).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) (integrable_cardinalHBSpline2 α).locallyIntegrable
      (continuous_cardinalHBSpline2 (-α)) x
  rw [cardinalHBSpline4_eq_conv_cardinalHBSpline2,
    convolution_pos_iff_mem_interior_add_tsupport
      (continuous_cardinalHBSpline2 α) (continuous_cardinalHBSpline2 (-α))
      (cardinalHBSpline2_nonneg α) (cardinalHBSpline2_nonneg (-α))
      (by rw [tsupport_cardinalHBSpline2]; exact convex_Icc 0 2)
      (by rw [tsupport_cardinalHBSpline2]; exact convex_Icc 0 2) hexists,
    tsupport_cardinalHBSpline2, tsupport_cardinalHBSpline2, Icc_zero_two_add, interior_Icc]

/-- The open support of `cardinalHBSpline4 α` is `(0, 4)`. -/
@[simp, grind =]
theorem support_cardinalHBSpline4 (α : ℝ) :
    Function.support (cardinalHBSpline4 α) = Set.Ioo (0 : ℝ) 4 := by
  ext x
  rw [Function.mem_support, ← cardinalHBSpline4_pos_iff α x]
  exact ⟨fun hne ↦ lt_of_le_of_ne (cardinalHBSpline4_nonneg α x) hne.symm, ne_of_gt⟩

/-- The topological support of `cardinalHBSpline4 α` is `[0, 4]`. -/
@[simp, grind =]
theorem tsupport_cardinalHBSpline4 (α : ℝ) :
    tsupport (cardinalHBSpline4 α) = Set.Icc (0 : ℝ) 4 := by
  rw [tsupport, support_cardinalHBSpline4, closure_Ioo (by norm_num)]

/-- `cardinalHBSpline4 α` vanishes on `(-∞, 0]`. -/
theorem cardinalHBSpline4_eq_zero_of_le_zero {α x : ℝ} (hx : x ≤ 0) :
    cardinalHBSpline4 α x = 0 := by
  by_contra hne
  have hmem : x ∈ Set.Ioo (0 : ℝ) 4 := by rwa [← support_cardinalHBSpline4 α]
  linarith [hmem.1]

/-- `cardinalHBSpline4 α` vanishes on `[4, ∞)`. -/
theorem cardinalHBSpline4_eq_zero_of_four_le {α x : ℝ} (hx : 4 ≤ x) :
    cardinalHBSpline4 α x = 0 := by
  by_contra hne
  have hmem : x ∈ Set.Ioo (0 : ℝ) 4 := by rwa [← support_cardinalHBSpline4 α]
  linarith [hmem.2]

/-- Lebesgue integrability of `cardinalHBSpline4 α` on `ℝ`. -/
theorem integrable_cardinalHBSpline4 (α : ℝ) :
    MeasureTheory.Integrable (cardinalHBSpline4 α) := by
  refine (continuous_cardinalHBSpline4 α).integrable_of_hasCompactSupport ?_
  rw [HasCompactSupport, tsupport_cardinalHBSpline4]; exact isCompact_Icc

/-! #### Piecewise Segment Structure and Cubic B-Spline Specialization -/

private lemma cardinalHBSpline4_eq_intervalIntegral_of_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    cardinalHBSpline4 α x =
      ∫ t in (0 : ℝ)..x, cardinalHBSpline2 α t * cardinalHBSpline2 (-α) (x - t) := by
  rw [cardinalHBSpline4_eq_conv_cardinalHBSpline2, convolution_def,
    intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) x
  · rw [Set.indicator_of_mem ht]; rfl
  · rw [Set.indicator_of_notMem ht]; dsimp only
    rw [ContinuousLinearMap.mul_apply']
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with ht0 | hxt
    · rw [cardinalHBSpline2_eq_zero_of_le_zero ht0, zero_mul]
    · have hxt0 : x - t ≤ 0 := by linarith
      rw [cardinalHBSpline2_eq_zero_of_le_zero hxt0, mul_zero]

private lemma intervalIntegral_quad (A B C a b : ℝ) :
    (∫ t in a..b, (A * t ^ 2 + B * t + C)) =
      (A * b ^ 3 / 3 + B * b ^ 2 / 2 + C * b) - (A * a ^ 3 / 3 + B * a ^ 2 / 2 + C * a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ A * t ^ 3 / 3 + B * t ^ 2 / 2 + C * t) (fun t _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert (((hd1.const_mul A).div_const 3).add ((hd2.const_mul B).div_const 2)).add
    ((hasDerivAt_id t).const_mul C) using 1
  · ext y; dsimp only [Pi.add_apply, id_eq]
  · ring

private noncomputable def quadExpPoly (β A B C t : ℝ) : ℝ :=
  (A * β ^ 2 * t ^ 2 + (B * β ^ 2 - 2 * A * β) * t + (C * β ^ 2 - B * β + 2 * A)) / β ^ 3

private lemma intervalIntegral_quad_mul_exp {β : ℝ} (hβ : β ≠ 0) (A B C a b : ℝ) :
    (∫ t in a..b, (A * t ^ 2 + B * t + C) * Real.exp (β * t)) =
      quadExpPoly β A B C b * Real.exp (β * b) - quadExpPoly β A B C a * Real.exp (β * a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ quadExpPoly β A B C t * Real.exp (β * t)) (fun t _ ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hdp : HasDerivAt (quadExpPoly β A B C)
      ((2 * A * β ^ 2 * t + (B * β ^ 2 - 2 * A * β)) / β ^ 3) t := by
    unfold quadExpPoly
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (((hd2.const_mul (A * β ^ 2)).add
      ((hasDerivAt_id t).const_mul (B * β ^ 2 - 2 * A * β))).add_const
      (C * β ^ 2 - B * β + 2 * A)).div_const (β ^ 3) using 1
    · ext y; dsimp only [Pi.add_apply, id_eq]
    · ring
  have hde : HasDerivAt (fun t : ℝ ↦ Real.exp (β * t)) (Real.exp (β * t) * (β * 1)) t :=
    ((hasDerivAt_id t).const_mul β).exp
  convert hdp.mul hde using 1
  unfold quadExpPoly
  have hβ3 : β ^ 3 ≠ 0 := pow_ne_zero 3 hβ
  field_simp [hβ3]; ring

private lemma exp_split_conv (α x t : ℝ) :
    Real.exp (α * t) * Real.exp (-α * (x - t)) =
      Real.exp (-α * x) * Real.exp ((2 * α) * t) := by
  rw [← Real.exp_add, ← Real.exp_add]; ring_nf

private lemma cardinalHBSpline4_on_Icc_zero_one (α : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cardinalHBSpline4 α x =
      Real.exp (-α * x) *
        ∫ t in (0 : ℝ)..x, (-1 * t ^ 2 + x * t + 0) * Real.exp ((2 * α) * t) := by
  rw [cardinalHBSpline4_eq_intervalIntegral_of_nonneg α hx.1, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hx.1] at ht
  rw [cardinalHBSpline2_of_mem_Icc_zero_one ⟨ht.1, ht.2.trans hx.2⟩,
    cardinalHBSpline2_of_mem_Icc_zero_one ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩]
  linear_combination (t * (x - t)) * exp_split_conv α x t

private lemma cardinalHBSpline4_on_Icc_one_two (α : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    cardinalHBSpline4 α x =
      Real.exp (-α * x) *
        ((∫ t in (0 : ℝ)..(x - 1), (1 * t ^ 2 + (2 - x) * t + 0) * Real.exp ((2 * α) * t)) +
         (∫ t in (x - 1)..1, (-1 * t ^ 2 + x * t + 0) * Real.exp ((2 * α) * t)) +
         (∫ t in (1 : ℝ)..x, (1 * t ^ 2 + (-x - 2) * t + 2 * x) * Real.exp ((2 * α) * t))) := by
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hcont : Continuous (fun t ↦ cardinalHBSpline2 α t * cardinalHBSpline2 (-α) (x - t)) := by
    fun_prop
  rw [cardinalHBSpline4_eq_intervalIntegral_of_nonneg α hx0,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 x),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (x - 1)) (hcont.intervalIntegrable (x - 1) 1)]
  have hi1 : (∫ t in (0 : ℝ)..(x - 1), cardinalHBSpline2 α t * cardinalHBSpline2 (-α) (x - t)) =
      Real.exp (-α * x) *
        ∫ t in (0 : ℝ)..(x - 1), (1 * t ^ 2 + (2 - x) * t + 0) * Real.exp ((2 * α) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith [hx.1])] at ht
    rw [cardinalHBSpline2_of_mem_Icc_zero_one ⟨ht.1, by linarith [ht.2, hx.2]⟩,
      cardinalHBSpline2_of_mem_Icc_one_two ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩]
    linear_combination (t * (2 - (x - t))) * exp_split_conv α x t
  have hi2 : (∫ t in (x - 1)..1, cardinalHBSpline2 α t * cardinalHBSpline2 (-α) (x - t)) =
      Real.exp (-α * x) *
        ∫ t in (x - 1)..1, (-1 * t ^ 2 + x * t + 0) * Real.exp ((2 * α) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith [hx.2])] at ht
    rw [cardinalHBSpline2_of_mem_Icc_zero_one ⟨by linarith [ht.1, hx.1], ht.2⟩,
      cardinalHBSpline2_of_mem_Icc_zero_one ⟨by linarith [ht.2, hx.1], by linarith [ht.1]⟩]
    linear_combination (t * (x - t)) * exp_split_conv α x t
  have hi3 : (∫ t in (1 : ℝ)..x, cardinalHBSpline2 α t * cardinalHBSpline2 (-α) (x - t)) =
      Real.exp (-α * x) *
        ∫ t in (1 : ℝ)..x, (1 * t ^ 2 + (-x - 2) * t + 2 * x) * Real.exp ((2 * α) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx.1] at ht
    rw [cardinalHBSpline2_of_mem_Icc_one_two ⟨ht.1, ht.2.trans hx.2⟩,
      cardinalHBSpline2_of_mem_Icc_zero_one ⟨by linarith [ht.2], by linarith [ht.1, hx.2]⟩]
    linear_combination ((2 - t) * (x - t)) * exp_split_conv α x t
  rw [hi1, hi2, hi3]; ring

private lemma exists_cardinalHBSpline4_eq_on_Icc_zero_one {α : ℝ} (hα : α ≠ 0) :
    ∃ c₀ c₁ d₀ d₁ : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      cardinalHBSpline4 α x =
        (c₀ + c₁ * x) * Real.exp (α * x) + (d₀ + d₁ * x) * Real.exp (-α * x) := by
  have hβ : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  refine ⟨-2 / (2 * α) ^ 3, 1 / (2 * α) ^ 2, 2 / (2 * α) ^ 3, 1 / (2 * α) ^ 2, fun x hx ↦ ?_⟩
  rw [cardinalHBSpline4_on_Icc_zero_one α hx, intervalIntegral_quad_mul_exp hβ]
  unfold quadExpPoly
  have hexpx : Real.exp (α * x) = Real.exp (-α * x) * Real.exp ((2 * α) * x) := by
    rw [← Real.exp_add]; ring_nf
  have hexp0 : Real.exp ((2 * α) * 0) = 1 := by simp
  rw [hexpx, hexp0]
  field_simp [hβ]; ring

private lemma exists_cardinalHBSpline4_eq_on_Icc_one_two {α : ℝ} (hα : α ≠ 0) :
    ∃ c₀ c₁ d₀ d₁ : ℝ, ∀ x ∈ Set.Icc (1 : ℝ) 2,
      cardinalHBSpline4 α x =
        (c₀ + c₁ * x) * Real.exp (α * x) + (d₀ + d₁ * x) * Real.exp (-α * x) := by
  have hβ : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  refine ⟨((2 * (2 * α) + 4) * Real.exp (-2 * α) + (2 * (2 * α) + 2)) / (2 * α) ^ 3,
    (-2 * (2 * α) * Real.exp (-2 * α) - 2 * α) / (2 * α) ^ 3,
    ((2 * (2 * α) - 4) * Real.exp (2 * α) + (2 * (2 * α) - 2)) / (2 * α) ^ 3,
    (-2 * (2 * α) * Real.exp (2 * α) - 2 * α) / (2 * α) ^ 3, fun x hx ↦ ?_⟩
  rw [cardinalHBSpline4_on_Icc_one_two α hx, intervalIntegral_quad_mul_exp hβ,
    intervalIntegral_quad_mul_exp hβ, intervalIntegral_quad_mul_exp hβ]
  unfold quadExpPoly
  have hexpx1 : Real.exp ((2 * α) * (x - 1)) = Real.exp (-2 * α) * Real.exp ((2 * α) * x) := by
    rw [← Real.exp_add]; ring_nf
  have hexpx : Real.exp (α * x) = Real.exp (-α * x) * Real.exp ((2 * α) * x) := by
    rw [← Real.exp_add]; ring_nf
  have hexp0 : Real.exp ((2 * α) * 0) = 1 := by simp
  have hexp1 : Real.exp ((2 * α) * 1) = Real.exp (2 * α) := by ring_nf
  rw [hexpx1, hexpx, hexp0, hexp1]
  ring

private lemma reflect_exp_segment (α c₀ c₁ d₀ d₁ x : ℝ) :
    (c₀ + c₁ * (4 - x)) * Real.exp (α * (4 - x)) +
        (d₀ + d₁ * (4 - x)) * Real.exp (-α * (4 - x)) =
      ((d₀ + 4 * d₁) * Real.exp (-4 * α) + (-d₁ * Real.exp (-4 * α)) * x) * Real.exp (α * x) +
        ((c₀ + 4 * c₁) * Real.exp (4 * α) + (-c₁ * Real.exp (4 * α)) * x) * Real.exp (-α * x) := by
  have hexp1 : Real.exp (α * (4 - x)) = Real.exp (4 * α) * Real.exp (-α * x) := by
    rw [← Real.exp_add]; ring_nf
  have hexp2 : Real.exp (-α * (4 - x)) = Real.exp (-4 * α) * Real.exp (α * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp1, hexp2]; ring

/-- For every nonzero frequency `α` and integer knot interval `[m, m + 1]`, the order-4 cardinal
HB-spline `cardinalHBSpline4 α` agrees on `[m, m + 1]` with a function in
`𝔼_{4, α} = span{e^{α x}, x e^{α x}, e^{-α x}, x e^{-α x}}`. -/
theorem exists_cardinalHBSpline4_eq_on_Icc_int {α : ℝ} (hα : α ≠ 0) (m : ℤ) :
    ∃ c₀ c₁ d₀ d₁ : ℝ, ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      cardinalHBSpline4 α x =
        (c₀ + c₁ * x) * Real.exp (α * x) + (d₀ + d₁ * x) * Real.exp (-α * x) := by
  by_cases hm_neg : m < 0
  · refine ⟨0, 0, 0, 0, fun x hx ↦ ?_⟩
    have hm1 : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : m + 1 ≤ 0)
    rw [cardinalHBSpline4_eq_zero_of_le_zero (hx.2.trans hm1)]; ring
  by_cases hm_ge : 4 ≤ m
  · refine ⟨0, 0, 0, 0, fun x hx ↦ ?_⟩
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    rw [cardinalHBSpline4_eq_zero_of_four_le (hm4.trans hx.1)]; ring
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · simpa using exists_cardinalHBSpline4_eq_on_Icc_zero_one hα
  · simpa [(by norm_num : (1 : ℝ) + 1 = 2)] using exists_cardinalHBSpline4_eq_on_Icc_one_two hα
  · obtain ⟨c₀, c₁, d₀, d₁, h12⟩ := exists_cardinalHBSpline4_eq_on_Icc_one_two hα
    refine ⟨(d₀ + 4 * d₁) * Real.exp (-4 * α), -d₁ * Real.exp (-4 * α),
      (c₀ + 4 * c₁) * Real.exp (4 * α), -c₁ * Real.exp (4 * α), fun x hx ↦ ?_⟩
    push_cast at hx
    rw [← cardinalHBSpline4_four_sub α x, h12 (4 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      reflect_exp_segment]
  · obtain ⟨c₀, c₁, d₀, d₁, h01⟩ := exists_cardinalHBSpline4_eq_on_Icc_zero_one hα
    refine ⟨(d₀ + 4 * d₁) * Real.exp (-4 * α), -d₁ * Real.exp (-4 * α),
      (c₀ + 4 * c₁) * Real.exp (4 * α), -c₁ * Real.exp (4 * α), fun x hx ↦ ?_⟩
    push_cast at hx
    rw [← cardinalHBSpline4_four_sub α x, h01 (4 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩,
      reflect_exp_segment]

private lemma cardinalHBSpline4_zero_on_Icc_zero_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cardinalHBSpline4 0 x = x ^ 3 / 6 := by
  have h := cardinalHBSpline4_on_Icc_zero_one 0 hx
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_zero, mul_one] at h
  rw [h, one_mul, intervalIntegral_quad]; ring

private lemma cardinalHBSpline4_zero_on_Icc_one_two {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    cardinalHBSpline4 0 x = (-3 * x ^ 3 + 12 * x ^ 2 - 12 * x + 4) / 6 := by
  have h := cardinalHBSpline4_on_Icc_one_two 0 hx
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_zero, mul_one] at h
  rw [h, one_mul, intervalIntegral_quad, intervalIntegral_quad, intervalIntegral_quad]; ring

private lemma cardinalHBSpline4_zero_on_Icc_two_three {x : ℝ} (hx : x ∈ Set.Icc (2 : ℝ) 3) :
    cardinalHBSpline4 0 x = (3 * x ^ 3 - 24 * x ^ 2 + 60 * x - 44) / 6 := by
  rw [← cardinalHBSpline4_four_sub 0 x,
    cardinalHBSpline4_zero_on_Icc_one_two ⟨by linarith [hx.2], by linarith [hx.1]⟩]; ring

private lemma cardinalHBSpline4_zero_on_Icc_three_four {x : ℝ} (hx : x ∈ Set.Icc (3 : ℝ) 4) :
    cardinalHBSpline4 0 x = (4 - x) ^ 3 / 6 := by
  rw [← cardinalHBSpline4_four_sub 0 x,
    cardinalHBSpline4_zero_on_Icc_zero_one ⟨by linarith [hx.2], by linarith [hx.1]⟩]

/-- At `α = 0`, `cardinalHBSpline4 0` is the classical four-piece cardinal cubic B-spline on
`[0, 4]`. -/
theorem cardinalHBSpline4_zero_eq (x : ℝ) :
    cardinalHBSpline4 0 x =
      if x ∈ Set.Icc (0 : ℝ) 1 then x ^ 3 / 6
      else if x ∈ Set.Ioc (1 : ℝ) 2 then (-3 * x ^ 3 + 12 * x ^ 2 - 12 * x + 4) / 6
      else if x ∈ Set.Ioc (2 : ℝ) 3 then (3 * x ^ 3 - 24 * x ^ 2 + 60 * x - 44) / 6
      else if x ∈ Set.Ioc (3 : ℝ) 4 then (4 - x) ^ 3 / 6
      else 0 := by
  split_ifs with h01 h12 h23 h34
  · exact cardinalHBSpline4_zero_on_Icc_zero_one h01
  · exact cardinalHBSpline4_zero_on_Icc_one_two ⟨h12.1.le, h12.2⟩
  · exact cardinalHBSpline4_zero_on_Icc_two_three ⟨h23.1.le, h23.2⟩
  · exact cardinalHBSpline4_zero_on_Icc_three_four ⟨h34.1.le, h34.2⟩
  · simp only [Set.mem_Icc, Set.mem_Ioc, not_and_or, not_le, not_lt] at h01 h12 h23 h34
    rcases lt_or_ge x 0 with hx0 | hx0
    · exact cardinalHBSpline4_eq_zero_of_le_zero hx0.le
    · have hx1 : 1 < x := h01.resolve_left (not_lt.mpr hx0)
      have hx2 : 2 < x := h12.resolve_left (not_le.mpr hx1)
      have hx3 : 3 < x := h23.resolve_left (not_le.mpr hx2)
      exact cardinalHBSpline4_eq_zero_of_four_le (h34.resolve_left (not_le.mpr hx3)).le

/-- At `α = 0`, `cardinalHBSpline4 0` agrees with a cubic polynomial on every integer knot interval
`[m, m + 1]`. -/
theorem exists_cardinalHBSpline4_zero_eq_poly_on_Icc_int (m : ℤ) :
    ∃ p₀ p₁ p₂ p₃ : ℝ, ∀ x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1),
      cardinalHBSpline4 0 x = p₀ + p₁ * x + p₂ * x ^ 2 + p₃ * x ^ 3 := by
  by_cases hm_neg : m < 0
  · refine ⟨0, 0, 0, 0, fun x hx ↦ ?_⟩
    have hm1 : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : m + 1 ≤ 0)
    rw [cardinalHBSpline4_eq_zero_of_le_zero (hx.2.trans hm1)]; ring
  by_cases hm_ge : 4 ≤ m
  · refine ⟨0, 0, 0, 0, fun x hx ↦ ?_⟩
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    rw [cardinalHBSpline4_eq_zero_of_four_le (hm4.trans hx.1)]; ring
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · refine ⟨0, 0, 0, 1 / 6, fun x hx ↦ ?_⟩
    push_cast at hx
    rw [cardinalHBSpline4_zero_on_Icc_zero_one ⟨by linarith [hx.1], by linarith [hx.2]⟩]; ring
  · refine ⟨4 / 6, -2, 2, -1 / 2, fun x hx ↦ ?_⟩
    push_cast at hx
    rw [cardinalHBSpline4_zero_on_Icc_one_two ⟨by linarith [hx.1], by linarith [hx.2]⟩]; ring
  · refine ⟨-44 / 6, 10, -4, 1 / 2, fun x hx ↦ ?_⟩
    push_cast at hx
    rw [cardinalHBSpline4_zero_on_Icc_two_three ⟨by linarith [hx.1], by linarith [hx.2]⟩]; ring
  · refine ⟨64 / 6, -8, 2, -1 / 6, fun x hx ↦ ?_⟩
    push_cast at hx
    rw [cardinalHBSpline4_zero_on_Icc_three_four ⟨by linarith [hx.1], by linarith [hx.2]⟩]; ring

private lemma cardinalHBSpline4_sub_int_eq_zero_of_notMem (α x : ℝ) {k : ℤ}
    (hk : k ∉ Finset.Icc (⌊x⌋ - 3) ⌊x⌋) :
    cardinalHBSpline4 α (x - (k : ℝ)) = 0 := by
  by_contra hne
  have ⟨h0, h4⟩ : x - (k : ℝ) ∈ Set.Ioo (0 : ℝ) 4 := by rwa [← support_cardinalHBSpline4 α]
  have hle1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hkm : k ≤ ⌊x⌋ := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < ⌊x⌋ + 1))
  have hlt4 : ⌊x⌋ - 4 < k := by exact_mod_cast (by linarith : (⌊x⌋ : ℝ) - 4 < k)
  exact hk (Finset.mem_Icc.mpr ⟨by omega, hkm⟩)

/-- At each `x : ℝ`, `k ↦ c k * cardinalHBSpline4 α (x - k)` has finite support. -/
theorem finite_support_mul_cardinalHBSpline4_sub_int (α : ℝ) (c : ℤ → ℝ) (x : ℝ) :
    (Function.support fun k : ℤ ↦ c k * cardinalHBSpline4 α (x - (k : ℝ))).Finite := by
  refine ((Finset.Icc (⌊x⌋ - 3) ⌊x⌋).finite_toSet).subset fun k hk ↦ ?_
  rw [Finset.mem_coe]
  by_contra hnot
  exact hk (by simp [cardinalHBSpline4_sub_int_eq_zero_of_notMem α x hnot])

/-- Summability over `k : ℤ` of `c k * cardinalHBSpline4 α (x - k)` for any sequence `c`. -/
theorem summable_mul_cardinalHBSpline4_sub_int (α : ℝ) (c : ℤ → ℝ) (x : ℝ) :
    Summable (fun k : ℤ ↦ c k * cardinalHBSpline4 α (x - (k : ℝ))) :=
  summable_of_ne_finset_zero (s := Finset.Icc (⌊x⌋ - 3) ⌊x⌋) fun k hk ↦ by
    simp [cardinalHBSpline4_sub_int_eq_zero_of_notMem α x hk]

private lemma finset_Icc_sub_three_eq (m : ℤ) :
    Finset.Icc (m - 3) m = {m - 3, m - 2, m - 1, m} := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega

private lemma tsum_mul_cardinalHBSpline4_zero_sub_int_eq (c : ℤ → ℝ) (x : ℝ) :
    (∑' k : ℤ, c k * cardinalHBSpline4 0 (x - (k : ℝ))) =
      c (⌊x⌋ - 3) * ((1 - (x - (⌊x⌋ : ℝ))) ^ 3 / 6) +
      c (⌊x⌋ - 2) * ((3 * (x - (⌊x⌋ : ℝ) + 2) ^ 3 - 24 * (x - (⌊x⌋ : ℝ) + 2) ^ 2 +
          60 * (x - (⌊x⌋ : ℝ) + 2) - 44) / 6) +
      c (⌊x⌋ - 1) * ((-3 * (x - (⌊x⌋ : ℝ) + 1) ^ 3 + 12 * (x - (⌊x⌋ : ℝ) + 1) ^ 2 -
          12 * (x - (⌊x⌋ : ℝ) + 1) + 4) / 6) +
      c ⌊x⌋ * ((x - (⌊x⌋ : ℝ)) ^ 3 / 6) := by
  rw [tsum_eq_sum (s := Finset.Icc (⌊x⌋ - 3) ⌊x⌋) fun k hk ↦ by
      simp [cardinalHBSpline4_sub_int_eq_zero_of_notMem 0 x hk],
    finset_Icc_sub_three_eq, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  have hle : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have h3 : cardinalHBSpline4 0 (x - ((⌊x⌋ - 3 : ℤ) : ℝ)) = (1 - (x - (⌊x⌋ : ℝ))) ^ 3 / 6 := by
    rw [cardinalHBSpline4_zero_on_Icc_three_four ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast; ring
  have h2 : cardinalHBSpline4 0 (x - ((⌊x⌋ - 2 : ℤ) : ℝ)) =
      (3 * (x - (⌊x⌋ : ℝ) + 2) ^ 3 - 24 * (x - (⌊x⌋ : ℝ) + 2) ^ 2 +
          60 * (x - (⌊x⌋ : ℝ) + 2) - 44) / 6 := by
    rw [cardinalHBSpline4_zero_on_Icc_two_three ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast; ring
  have h1 : cardinalHBSpline4 0 (x - ((⌊x⌋ - 1 : ℤ) : ℝ)) =
      (-3 * (x - (⌊x⌋ : ℝ) + 1) ^ 3 + 12 * (x - (⌊x⌋ : ℝ) + 1) ^ 2 -
          12 * (x - (⌊x⌋ : ℝ) + 1) + 4) / 6 := by
    rw [cardinalHBSpline4_zero_on_Icc_one_two ⟨by push_cast; linarith, by push_cast; linarith⟩]
    push_cast; ring
  have h0 : cardinalHBSpline4 0 (x - (⌊x⌋ : ℝ)) = (x - (⌊x⌋ : ℝ)) ^ 3 / 6 :=
    cardinalHBSpline4_zero_on_Icc_zero_one ⟨by linarith, by linarith⟩
  rw [h3, h2, h1, h0]; ring

/-- Partition of unity for the cardinal cubic B-spline `cardinalHBSpline4 0`. -/
theorem tsum_cardinalHBSpline4_zero_const (x : ℝ) :
    (∑' k : ℤ, 1 * cardinalHBSpline4 0 (x - (k : ℝ))) = 1 := by
  rw [tsum_mul_cardinalHBSpline4_zero_sub_int_eq (fun _ ↦ 1)]; ring

/-- Linear reproduction `∑_{k ∈ ℤ} (k + 2) B^1_0(x - k) = x` for the cardinal cubic B-spline. -/
theorem tsum_cardinalHBSpline4_zero_id (x : ℝ) :
    (∑' k : ℤ, ((k : ℝ) + 2) * cardinalHBSpline4 0 (x - (k : ℝ))) = x := by
  rw [tsum_mul_cardinalHBSpline4_zero_sub_int_eq (fun k : ℤ ↦ (k : ℝ) + 2)]; push_cast; ring

/-- Quadratic reproduction `∑_{k ∈ ℤ} ((k + 2)^2 - 1/3) B^1_0(x - k) = x^2` for the cardinal cubic
B-spline. -/
theorem tsum_cardinalHBSpline4_zero_sq (x : ℝ) :
    (∑' k : ℤ, (((k : ℝ) + 2) ^ 2 - 1 / 3) * cardinalHBSpline4 0 (x - (k : ℝ))) = x ^ 2 := by
  rw [tsum_mul_cardinalHBSpline4_zero_sub_int_eq (fun k : ℤ ↦ ((k : ℝ) + 2) ^ 2 - 1 / 3)]
  push_cast; ring

/-- Cubic reproduction `∑_{k ∈ ℤ} ((k + 2)^3 - (k + 2)) B^1_0(x - k) = x^3` for the cardinal cubic
B-spline. -/
theorem tsum_cardinalHBSpline4_zero_cube (x : ℝ) :
    (∑' k : ℤ, (((k : ℝ) + 2) ^ 3 - ((k : ℝ) + 2)) * cardinalHBSpline4 0 (x - (k : ℝ))) =
      x ^ 3 := by
  rw [tsum_mul_cardinalHBSpline4_zero_sub_int_eq (fun k : ℤ ↦ ((k : ℝ) + 2) ^ 3 - ((k : ℝ) + 2))]
  push_cast; ring

/-! ### Dilated Uniform HB-Splines and Generator Reproduction -/

/-- The dilated order-2 uniform HB-spline `B^h_{α, α}(x) = B^1_{α, α}(x / h)` on a grid of
step `h`. -/
noncomputable def dilatedHBSpline2 (h α : ℝ) (x : ℝ) : ℝ :=
  cardinalHBSpline2 α (x / h)

/-- Defining formula for `dilatedHBSpline2`. -/
theorem dilatedHBSpline2_def (h α x : ℝ) :
    dilatedHBSpline2 h α x = cardinalHBSpline2 α (x / h) := (rfl)

/-- The dilated order-4 uniform HB-spline `B^h_{(α, α, -α, -α)}(x) = B^1_{(α, α, -α, -α)}(x / h)`
on a grid of step `h`. -/
noncomputable def dilatedHBSpline4 (h α : ℝ) (x : ℝ) : ℝ :=
  cardinalHBSpline4 α (x / h)

/-- Defining formula for `dilatedHBSpline4`. -/
theorem dilatedHBSpline4_def (h α x : ℝ) :
    dilatedHBSpline4 h α x = cardinalHBSpline4 α (x / h) := (rfl)

/-- The scaled order-1 HB-spline `B^h_α(x) = e^{(α / h) x} χ_{[0, h]}(x)` supported on `[0, h]`. -/
noncomputable def scaledHBSpline1 (h α : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) h) (fun x ↦ Real.exp ((α / h) * x))

/-- Defining indicator representation of `scaledHBSpline1`. -/
theorem scaledHBSpline1_def (h α : ℝ) :
    scaledHBSpline1 h α = Set.indicator (Set.Icc (0 : ℝ) h) (fun x ↦ Real.exp ((α / h) * x)) :=
  (rfl)

@[simp, grind =]
theorem scaledHBSpline1_apply (h α x : ℝ) :
    scaledHBSpline1 h α x = if x ∈ Set.Icc (0 : ℝ) h then Real.exp ((α / h) * x) else 0 := by
  rw [scaledHBSpline1_def, Set.indicator_apply]

private lemma scaledHBSpline1_eq_cardinal_div {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    scaledHBSpline1 h α x = cardinalHBSpline1 α (x / h) := by
  rw [scaledHBSpline1_apply, cardinalHBSpline1_apply]
  have hmem : x ∈ Set.Icc (0 : ℝ) h ↔ x / h ∈ Set.Icc (0 : ℝ) 1 := by
    simp only [Set.mem_Icc, div_nonneg_iff, div_le_one hh]
    exact ⟨fun ⟨hx0, hxh⟩ ↦ ⟨Or.inl ⟨hx0, hh.le⟩, hxh⟩,
      fun ⟨h0, hxh⟩ ↦ ⟨h0.elim And.left fun ⟨_, hle⟩ ↦ absurd hh (not_lt.mpr hle), hxh⟩⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) h
  · rw [ite_eq_left hx, ite_eq_left (hmem.mp hx)]; congr 1; ring
  · rw [ite_eq_right hx, ite_eq_right (mt hmem.mpr hx)]

private lemma conv_comp_div_eq {h : ℝ} (hh : 0 < h) (f g : ℝ → ℝ) (x : ℝ) :
    ((fun t ↦ f (t / h)) ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
      (fun t ↦ g (t / h))) x =
      h * (f ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] g) (x / h) := by
  rw [convolution_def, convolution_def]
  let F : ℝ → ℝ := fun u ↦ ContinuousLinearMap.mul ℝ ℝ (f u) (g (x / h - u))
  have hsub : (fun t : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ (f (t / h)) (g ((x - t) / h))) =
      fun t : ℝ ↦ F (t / h) := by
    ext t; dsimp only [F]; rw [sub_div]
  rw [hsub, Measure.integral_comp_div F h, abs_of_pos hh, smul_eq_mul]

/-- Self-convolution of the scaled order-1 HB-spline `scaledHBSpline1 h α` recovers
`h * dilatedHBSpline2 h α` for `0 < h`. -/
theorem conv_scaledHBSpline1_eq {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    (scaledHBSpline1 h α ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
      scaledHBSpline1 h α) x = h * dilatedHBSpline2 h α x := by
  have hfun : scaledHBSpline1 h α = fun t ↦ cardinalHBSpline1 α (t / h) :=
    funext (scaledHBSpline1_eq_cardinal_div hh α)
  rw [hfun, conv_comp_div_eq hh, ← cardinalHBSpline2_def, ← dilatedHBSpline2_def]

/-- Convolution scaling factorization `B^h_{(α h, α h, -α h, -α h)} = (1 / h) (B^h_{α h, α h} ⋆
B^h_{-α h, -α h})` for `0 < h`. -/
theorem dilatedHBSpline4_eq_conv_dilatedHBSpline2 {h : ℝ} (hh : 0 < h) (α : ℝ) :
    dilatedHBSpline4 h (α * h) =
      (1 / h) • (dilatedHBSpline2 h (α * h)
        ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume] dilatedHBSpline2 h (-α * h)) := by
  ext x
  have hneg : -α * h = -(α * h) := by ring
  rw [Pi.smul_apply, smul_eq_mul, dilatedHBSpline4_def, hneg]
  have hconv := conv_comp_div_eq hh (cardinalHBSpline2 (α * h))
    (cardinalHBSpline2 (-(α * h))) x
  simp only [← dilatedHBSpline2_def, ← cardinalHBSpline4_eq_conv_cardinalHBSpline2] at hconv
  rw [hconv]; field_simp [hh.ne']

/-- Frequency symmetry of `dilatedHBSpline4`. -/
@[simp]
theorem dilatedHBSpline4_neg (h α : ℝ) :
    dilatedHBSpline4 h (-α) = dilatedHBSpline4 h α := by
  ext x; rw [dilatedHBSpline4_def, dilatedHBSpline4_def, cardinalHBSpline4_neg]

/-- Continuity of `dilatedHBSpline4 h α` for `h ≠ 0`. -/
theorem continuous_dilatedHBSpline4 {h : ℝ} (hh : h ≠ 0) (α : ℝ) :
    Continuous (dilatedHBSpline4 h α) := by
  unfold dilatedHBSpline4
  exact (continuous_cardinalHBSpline4 α).comp (continuous_id.div continuous_const fun _ ↦ hh)

private lemma continuous_dilatedHBSpline2 {h : ℝ} (hh : h ≠ 0) (α : ℝ) :
    Continuous (dilatedHBSpline2 h α) := by
  unfold dilatedHBSpline2
  exact (continuous_cardinalHBSpline2 α).comp (continuous_id.div continuous_const fun _ ↦ hh)

/-- Pointwise nonnegativity of `dilatedHBSpline4`. -/
theorem dilatedHBSpline4_nonneg (h α x : ℝ) : 0 ≤ dilatedHBSpline4 h α x :=
  cardinalHBSpline4_nonneg α (x / h)

private lemma dilatedHBSpline2_nonneg (h α x : ℝ) : 0 ≤ dilatedHBSpline2 h α x :=
  cardinalHBSpline2_nonneg α (x / h)

/-- For `0 < h`, `dilatedHBSpline4 h α` is strictly positive precisely on `(0, 4 * h)`. -/
theorem dilatedHBSpline4_pos_iff {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    0 < dilatedHBSpline4 h α x ↔ x ∈ Set.Ioo (0 : ℝ) (4 * h) := by
  rw [dilatedHBSpline4_def, cardinalHBSpline4_pos_iff, Set.mem_Ioo, Set.mem_Ioo,
    div_pos_iff_of_pos_right hh, div_lt_iff₀ hh]

/-- For `0 < h`, the open support of `dilatedHBSpline4 h α` is `(0, 4 * h)`. -/
theorem support_dilatedHBSpline4 {h : ℝ} (hh : 0 < h) (α : ℝ) :
    Function.support (dilatedHBSpline4 h α) = Set.Ioo (0 : ℝ) (4 * h) := by
  ext x
  rw [Function.mem_support, ← dilatedHBSpline4_pos_iff hh α x]
  exact ⟨fun hne ↦ lt_of_le_of_ne (dilatedHBSpline4_nonneg h α x) hne.symm, ne_of_gt⟩

/-- For `0 < h`, the topological support of `dilatedHBSpline4 h α` is `[0, 4 * h]`. -/
theorem tsupport_dilatedHBSpline4 {h : ℝ} (hh : 0 < h) (α : ℝ) :
    tsupport (dilatedHBSpline4 h α) = Set.Icc (0 : ℝ) (4 * h) := by
  rw [tsupport, support_dilatedHBSpline4 hh, closure_Ioo (by positivity)]

private lemma support_dilatedHBSpline2 {h : ℝ} (hh : 0 < h) (α : ℝ) :
    Function.support (dilatedHBSpline2 h α) = Set.Ioo (0 : ℝ) (2 * h) := by
  ext x
  rw [Function.mem_support, dilatedHBSpline2_def, ← Function.mem_support,
    support_cardinalHBSpline2, Set.mem_Ioo, Set.mem_Ioo, div_pos_iff_of_pos_right hh,
    div_lt_iff₀ hh]

/-- For `0 < h`, `dilatedHBSpline4 h α` vanishes on `(-∞, 0]`. -/
theorem dilatedHBSpline4_eq_zero_of_le_zero {h α x : ℝ} (hh : 0 < h) (hx : x ≤ 0) :
    dilatedHBSpline4 h α x = 0 :=
  cardinalHBSpline4_eq_zero_of_le_zero (div_nonpos_of_nonpos_of_nonneg hx hh.le)

/-- For `0 < h`, `dilatedHBSpline4 h α` vanishes on `[4 * h, ∞)`. -/
theorem dilatedHBSpline4_eq_zero_of_four_mul_le {h α x : ℝ} (hh : 0 < h) (hx : 4 * h ≤ x) :
    dilatedHBSpline4 h α x = 0 :=
  cardinalHBSpline4_eq_zero_of_four_le ((le_div_iff₀ hh).mpr hx)

/-- Explicit finite index set containing all `k : ℤ` for which `dilatedHBSpline4 h α (x - h * k)`
can be nonzero as `x` ranges over `[X₀, X₁]`. -/
noncomputable def dilatedHBSpline4SupportFinset (h X₀ X₁ : ℝ) : Finset ℤ :=
  Finset.Icc (⌊X₀ / h⌋ - 3) ⌈X₁ / h⌉

/-- Defining formula for `dilatedHBSpline4SupportFinset`. -/
theorem dilatedHBSpline4SupportFinset_def (h X₀ X₁ : ℝ) :
    dilatedHBSpline4SupportFinset h X₀ X₁ = Finset.Icc (⌊X₀ / h⌋ - 3) ⌈X₁ / h⌉ := (rfl)

/-- Uniform finite-support witness on `[X₀, X₁]`: for `0 < h`, every `x ∈ [X₀, X₁]` and every
`k ∉ dilatedHBSpline4SupportFinset h X₀ X₁` satisfy `dilatedHBSpline4 h α (x - h * k) = 0`. -/
theorem dilatedHBSpline4_sub_eq_zero_of_mem_Icc_of_notMem {h : ℝ} (hh : 0 < h) (α : ℝ)
    {X₀ X₁ x : ℝ} (hx : x ∈ Set.Icc X₀ X₁) {k : ℤ}
    (hk : k ∉ dilatedHBSpline4SupportFinset h X₀ X₁) :
    dilatedHBSpline4 h α (x - h * (k : ℝ)) = 0 := by
  by_contra hne
  have ⟨h0, h4⟩ : x - h * (k : ℝ) ∈ Set.Ioo (0 : ℝ) (4 * h) := by
    rwa [← support_dilatedHBSpline4 hh α]
  have hk_lt : (k : ℝ) < X₁ / h := (lt_div_iff₀ hh).mpr (by linarith [hx.2])
  have hk_le : k ≤ ⌈X₁ / h⌉ := by exact_mod_cast hk_lt.le.trans (Int.le_ceil _)
  have hdiv : (X₀ - 4 * h) / h < (k : ℝ) := (div_lt_iff₀ hh).mpr (by linarith [hx.1])
  have hrew : (X₀ - 4 * h) / h = X₀ / h - 4 := by field_simp [hh.ne']
  have hfl : (⌊X₀ / h⌋ : ℝ) ≤ X₀ / h := Int.floor_le _
  have hlt : ⌊X₀ / h⌋ - 4 < k := by exact_mod_cast (by linarith : (⌊X₀ / h⌋ : ℝ) - 4 < k)
  exact hk (by rw [dilatedHBSpline4SupportFinset_def, Finset.mem_Icc]; exact ⟨by omega, hk_le⟩)

/-- Finite support of `k ↦ c k * dilatedHBSpline4 h α (x - h * k)` for `0 < h`. -/
theorem finite_support_mul_dilatedHBSpline4_sub {h : ℝ} (hh : 0 < h) (α : ℝ) (c : ℤ → ℝ)
    (x : ℝ) :
    (Function.support fun k : ℤ ↦ c k * dilatedHBSpline4 h α (x - h * (k : ℝ))).Finite := by
  refine ((dilatedHBSpline4SupportFinset h x x).finite_toSet).subset fun k hk ↦ ?_
  rw [Finset.mem_coe]
  by_contra hnot
  exact hk (by simp [dilatedHBSpline4_sub_eq_zero_of_mem_Icc_of_notMem hh α ⟨le_rfl, le_rfl⟩ hnot])

/-- Summability of `k ↦ c k * dilatedHBSpline4 h α (x - h * k)` for `0 < h` and arbitrary
coefficients `c : ℤ → ℝ`. -/
theorem summable_mul_dilatedHBSpline4_sub {h : ℝ} (hh : 0 < h) (α : ℝ) (c : ℤ → ℝ) (x : ℝ) :
    Summable (fun k : ℤ ↦ c k * dilatedHBSpline4 h α (x - h * (k : ℝ))) :=
  summable_of_ne_finset_zero (s := dilatedHBSpline4SupportFinset h x x) fun k hk ↦ by
    simp [dilatedHBSpline4_sub_eq_zero_of_mem_Icc_of_notMem hh α ⟨le_rfl, le_rfl⟩ hk]

private lemma dilatedHBSpline2_sub_eq_cardinal {h : ℝ} (hh : 0 < h) (α x : ℝ) (k : ℤ) :
    dilatedHBSpline2 h α (x - (k : ℝ) * h) = cardinalHBSpline2 α (x / h - (k : ℝ)) := by
  rw [dilatedHBSpline2_def]; congr 1; field_simp [hh.ne']

/-- Scaled reproduction of `e^{α x}` by grid-step shifts of `dilatedHBSpline2 h (α * h)` for
`0 < h`. -/
theorem tsum_dilatedHBSpline2_exp {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    (∑' k : ℤ, Real.exp (α * ((k : ℝ) * h)) * dilatedHBSpline2 h (α * h) (x - (k : ℝ) * h)) =
      Real.exp (α * x) := by
  have hterm : (fun k : ℤ ↦
      Real.exp (α * ((k : ℝ) * h)) * dilatedHBSpline2 h (α * h) (x - (k : ℝ) * h)) =
      fun k : ℤ ↦ Real.exp ((α * h) * (k : ℝ)) * cardinalHBSpline2 (α * h) (x / h - (k : ℝ)) := by
    ext k; rw [dilatedHBSpline2_sub_eq_cardinal hh]; congr 2; ring
  rw [hterm, tsum_cardinalHBSpline2_exp]; congr 1; field_simp [hh.ne']

/-- Scaled reproduction of `x e^{α x}` by grid-step shifts of `dilatedHBSpline2 h (α * h)` for
`0 < h`. -/
theorem tsum_dilatedHBSpline2_mul_exp {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    (∑' k : ℤ,
      ((k : ℝ) * h + h) * Real.exp (α * ((k : ℝ) * h)) *
        dilatedHBSpline2 h (α * h) (x - (k : ℝ) * h)) = x * Real.exp (α * x) := by
  have hterm : (fun k : ℤ ↦
      ((k : ℝ) * h + h) * Real.exp (α * ((k : ℝ) * h)) *
        dilatedHBSpline2 h (α * h) (x - (k : ℝ) * h)) =
      fun k : ℤ ↦ h * (((k : ℝ) + 1) * Real.exp ((α * h) * (k : ℝ)) *
        cardinalHBSpline2 (α * h) (x / h - (k : ℝ))) := by
    ext k
    rw [dilatedHBSpline2_sub_eq_cardinal hh]
    have hexp : α * ((k : ℝ) * h) = α * h * (k : ℝ) := by ring
    rw [hexp]; ring
  rw [hterm, tsum_mul_left, tsum_cardinalHBSpline2_mul_exp]
  have hexp : (α * h) * (x / h) = α * x := by field_simp [hh.ne']
  rw [hexp]; field_simp [hh.ne']

/-! #### Convolution Action on Exponential Polynomials and Order-4 Reproduction -/

/-- Eigenvalue scalar `∫_{y ∈ [0, 2h]} B^h_{-α h, -α h}(y) e^{-α y} dy` for the convolution of
`dilatedHBSpline2 h (-α * h)` against `x ↦ e^{α x}`. -/
noncomputable def hbConvScale (h α : ℝ) : ℝ :=
  ∫ y in Set.Icc (0 : ℝ) (2 * h), dilatedHBSpline2 h (-α * h) y * Real.exp (-α * y)

/-- Defining integral formula for `hbConvScale`. -/
theorem hbConvScale_def (h α : ℝ) :
    hbConvScale h α =
      ∫ y in Set.Icc (0 : ℝ) (2 * h), dilatedHBSpline2 h (-α * h) y * Real.exp (-α * y) := (rfl)

/-- Shift scalar `- ∫_{y ∈ [0, 2h]} y B^h_{-α h, -α h}(y) e^{-α y} dy` governing the lower-order
term in the convolution of `dilatedHBSpline2 h (-α * h)` against `x ↦ x e^{α x}`. -/
noncomputable def hbConvShift (h α : ℝ) : ℝ :=
  -∫ y in Set.Icc (0 : ℝ) (2 * h), y * dilatedHBSpline2 h (-α * h) y * Real.exp (-α * y)

/-- Defining integral formula for `hbConvShift`. -/
theorem hbConvShift_def (h α : ℝ) :
    hbConvShift h α =
      -∫ y in Set.Icc (0 : ℝ) (2 * h), y * dilatedHBSpline2 h (-α * h) y * Real.exp (-α * y) :=
  (rfl)

private lemma hasCompactSupport_mul_dilatedHBSpline2 {h : ℝ} (hh : 0 < h) (β : ℝ) (φ : ℝ → ℝ) :
    HasCompactSupport (fun y ↦ dilatedHBSpline2 h β y * φ y) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 2 * h)) ?_
  intro y hy
  have hy' : y ∈ Function.support (dilatedHBSpline2 h β) := fun h0 ↦ hy (by simp [h0])
  rw [support_dilatedHBSpline2 hh] at hy'
  exact Set.Ioo_subset_Icc_self hy'

private lemma integral_eq_setIntegral_Icc_of_mul_dilatedHBSpline2 {h : ℝ} (hh : 0 < h) (β : ℝ)
    (φ : ℝ → ℝ) :
    (∫ y, dilatedHBSpline2 h β y * φ y) =
      ∫ y in Set.Icc (0 : ℝ) (2 * h), dilatedHBSpline2 h β y * φ y := by
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.Icc (0 : ℝ) (2 * h)
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]; dsimp only
    have h0 : dilatedHBSpline2 h β y = 0 := by
      by_contra hne
      have hmem : y ∈ Set.Ioo (0 : ℝ) (2 * h) := by rwa [← support_dilatedHBSpline2 hh]
      exact hy (Set.Ioo_subset_Icc_self hmem)
    rw [h0, zero_mul]

/-- Strict positivity of `hbConvScale h α` for `0 < h`. -/
theorem hbConvScale_pos {h : ℝ} (hh : 0 < h) (α : ℝ) : 0 < hbConvScale h α := by
  rw [hbConvScale_def, ← integral_eq_setIntegral_Icc_of_mul_dilatedHBSpline2 hh (-α * h)]
  have hcont : Continuous (fun y ↦ dilatedHBSpline2 h (-α * h) y * Real.exp (-α * y)) :=
    (continuous_dilatedHBSpline2 hh.ne' (-α * h)).mul (by fun_prop)
  have hint : Integrable (fun y ↦ dilatedHBSpline2 h (-α * h) y * Real.exp (-α * y)) :=
    hcont.integrable_of_hasCompactSupport (hasCompactSupport_mul_dilatedHBSpline2 hh (-α * h) _)
  refine MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := h) hcont hint
    (fun y ↦ mul_nonneg (dilatedHBSpline2_nonneg h (-α * h) y) (Real.exp_pos _).le) ?_
  have hpos : 0 < dilatedHBSpline2 h (-α * h) h := by
    rw [dilatedHBSpline2_def, div_self hh.ne', cardinalHBSpline2_pos_iff]
    exact ⟨zero_lt_one, by norm_num⟩
  exact ne_of_gt (mul_pos hpos (Real.exp_pos _))

/-- Convolution of `dilatedHBSpline2 h (-α * h)` with `x ↦ e^{α x}` scales `e^{α x}` by
`hbConvScale h α`. -/
theorem conv_dilatedHBSpline2_exp {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    (dilatedHBSpline2 h (-α * h) ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
      (fun z ↦ Real.exp (α * z))) x = hbConvScale h α * Real.exp (α * x) := by
  rw [convolution_def]
  have hrew : (fun y ↦ ContinuousLinearMap.mul ℝ ℝ (dilatedHBSpline2 h (-α * h) y)
      (Real.exp (α * (x - y)))) =
      fun y ↦ (dilatedHBSpline2 h (-α * h) y * Real.exp (-α * y)) * Real.exp (α * x) := by
    ext y; rw [ContinuousLinearMap.mul_apply']
    have hexp : Real.exp (α * (x - y)) = Real.exp (-α * y) * Real.exp (α * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp, mul_assoc]
  rw [hrew, integral_mul_const, integral_eq_setIntegral_Icc_of_mul_dilatedHBSpline2 hh,
    hbConvScale_def]

/-- Convolution of `dilatedHBSpline2 h (-α * h)` with `x ↦ x e^{α x}` produces the exponential
polynomial `hbConvShift h α * e^{α x} + hbConvScale h α * (x e^{α x})`. -/
theorem conv_dilatedHBSpline2_mul_exp {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    (dilatedHBSpline2 h (-α * h) ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
      (fun z ↦ z * Real.exp (α * z))) x =
      hbConvShift h α * Real.exp (α * x) + hbConvScale h α * (x * Real.exp (α * x)) := by
  rw [convolution_def]
  let g₁ : ℝ → ℝ := fun y ↦ dilatedHBSpline2 h (-α * h) y * (y * Real.exp (-α * y))
  let g₂ : ℝ → ℝ := fun y ↦ dilatedHBSpline2 h (-α * h) y * Real.exp (-α * y)
  have hg₁ : Integrable g₁ :=
    ((continuous_dilatedHBSpline2 hh.ne' (-α * h)).mul
      (by fun_prop)).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_dilatedHBSpline2 hh (-α * h) _)
  have hg₂ : Integrable g₂ :=
    ((continuous_dilatedHBSpline2 hh.ne' (-α * h)).mul
      (by fun_prop)).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_dilatedHBSpline2 hh (-α * h) _)
  have hrew : (fun y ↦ ContinuousLinearMap.mul ℝ ℝ (dilatedHBSpline2 h (-α * h) y)
      ((x - y) * Real.exp (α * (x - y)))) =
      fun y ↦ g₂ y * (x * Real.exp (α * x)) - g₁ y * Real.exp (α * x) := by
    ext y; simp only [ContinuousLinearMap.mul_apply', g₁, g₂]
    have hexp : Real.exp (α * (x - y)) = Real.exp (-α * y) * Real.exp (α * x) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]; ring
  rw [hrew, integral_sub (hg₂.mul_const _) (hg₁.mul_const _), integral_mul_const,
    integral_mul_const]
  have hint1 : ∫ y, g₁ y =
      ∫ y in Set.Icc (0 : ℝ) (2 * h), y * dilatedHBSpline2 h (-α * h) y * Real.exp (-α * y) := by
    rw [integral_eq_setIntegral_Icc_of_mul_dilatedHBSpline2 hh]
    exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by ring
  have hint2 : ∫ y, g₂ y = hbConvScale h α := by
    rw [hbConvScale_def, ← integral_eq_setIntegral_Icc_of_mul_dilatedHBSpline2 hh]
  rw [hint1, hint2, hbConvShift_def]; ring

private lemma conv_dilatedHBSpline2_tsum_eq {h : ℝ} (hh : 0 < h) (α : ℝ) (c : ℤ → ℝ) (x : ℝ) :
    (dilatedHBSpline2 h (-α * h) ⋆[ContinuousLinearMap.mul ℝ ℝ, MeasureTheory.volume]
      (fun z ↦ ∑' k : ℤ, c k * dilatedHBSpline2 h (α * h) (z - (k : ℝ) * h))) x =
      ∑' k : ℤ, (h * c k) * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ)) := by
  let S : Finset ℤ := dilatedHBSpline4SupportFinset h x x
  have hS2 : ∀ y ∈ Set.Icc (0 : ℝ) (2 * h), ∀ k ∉ S,
      dilatedHBSpline2 h (α * h) (x - y - (k : ℝ) * h) = 0 := by
    intro y hy k hk
    by_contra hne
    have ⟨h0, h2⟩ : x - y - (k : ℝ) * h ∈ Set.Ioo (0 : ℝ) (2 * h) := by
      rwa [← support_dilatedHBSpline2 hh]
    have hk_lt : (k : ℝ) < x / h := (lt_div_iff₀ hh).mpr (by linarith [hy.1])
    have hk_le : k ≤ ⌈x / h⌉ := by exact_mod_cast hk_lt.le.trans (Int.le_ceil _)
    have hdiv : (x - 4 * h) / h < (k : ℝ) := (div_lt_iff₀ hh).mpr (by linarith [hy.2])
    have hrew : (x - 4 * h) / h = x / h - 4 := by field_simp [hh.ne']
    have hfl : (⌊x / h⌋ : ℝ) ≤ x / h := Int.floor_le _
    have hlt : ⌊x / h⌋ - 4 < k := by exact_mod_cast (by linarith : (⌊x / h⌋ : ℝ) - 4 < k)
    exact hk (by
      dsimp only [S]; rw [dilatedHBSpline4SupportFinset_def, Finset.mem_Icc]
      exact ⟨by omega, hk_le⟩)
  rw [convolution_def]
  let F : ℤ → ℝ → ℝ := fun k y ↦
    c k * (dilatedHBSpline2 h (-α * h) y * dilatedHBSpline2 h (α * h) ((x - h * (k : ℝ)) - y))
  have hint_eq : (fun y ↦ ContinuousLinearMap.mul ℝ ℝ (dilatedHBSpline2 h (-α * h) y)
      (∑' k : ℤ, c k * dilatedHBSpline2 h (α * h) (x - y - (k : ℝ) * h))) =
      fun y ↦ ∑ k ∈ S, F k y := by
    ext y; rw [ContinuousLinearMap.mul_apply']
    by_cases hy : y ∈ Set.Icc (0 : ℝ) (2 * h)
    · rw [tsum_eq_sum (s := S) fun k hk ↦ by simp [hS2 y hy k hk], Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [F]
      have harg : x - y - (k : ℝ) * h = x - h * (k : ℝ) - y := by ring
      rw [harg]; ring
    · have h0 : dilatedHBSpline2 h (-α * h) y = 0 := by
        by_contra hne
        have hmem : y ∈ Set.Ioo (0 : ℝ) (2 * h) := by rwa [← support_dilatedHBSpline2 hh]
        exact hy (Set.Ioo_subset_Icc_self hmem)
      rw [h0, zero_mul, Finset.sum_eq_zero fun k _ ↦ by dsimp only [F]; rw [h0]; ring]
  have hF_int : ∀ k ∈ S, Integrable (F k) := fun k _ ↦
    (((continuous_dilatedHBSpline2 hh.ne' (-α * h)).mul
      ((continuous_dilatedHBSpline2 hh.ne' (α * h)).comp
        (by fun_prop))).integrable_of_hasCompactSupport
        (hasCompactSupport_mul_dilatedHBSpline2 hh (-α * h) _)).const_mul (c k)
  rw [hint_eq, integral_finsetSum S hF_int]
  rw [tsum_eq_sum (s := S) fun k hk ↦ by
    simp [dilatedHBSpline4_sub_eq_zero_of_mem_Icc_of_notMem hh (α * h) ⟨le_rfl, le_rfl⟩ hk]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [F]
  rw [integral_const_mul]
  have hcomm := congr_fun
    (MeasureTheory.convolution_symm (μ := MeasureTheory.volume)
      (ContinuousLinearMap.mul ℝ ℝ) clm_mul_flip
      (f := dilatedHBSpline2 h (-α * h)) (f' := dilatedHBSpline2 h (α * h)))
    (x - h * (k : ℝ))
  simp only [convolution_def, ContinuousLinearMap.mul_apply'] at hcomm
  rw [hcomm]
  have h4 := congr_fun (dilatedHBSpline4_eq_conv_dilatedHBSpline2 hh α) (x - h * (k : ℝ))
  simp only [Pi.smul_apply, smul_eq_mul, convolution_def, ContinuousLinearMap.mul_apply'] at h4
  have h4' : (∫ t, dilatedHBSpline2 h (α * h) t *
      dilatedHBSpline2 h (-α * h) (x - h * (k : ℝ) - t)) =
      h * dilatedHBSpline4 h (α * h) (x - h * (k : ℝ)) := by rw [h4]; field_simp [hh.ne']
  rw [h4']; ring

/-- Reproduction of `e^{α x}` by grid-step shifts of `dilatedHBSpline4 h (α * h)` for `0 < h`. -/
theorem tsum_dilatedHBSpline4_exp {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    (∑' k : ℤ, ((h / hbConvScale h α) * Real.exp (α * h * (k : ℝ))) *
      dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) = Real.exp (α * x) := by
  have hscale_ne : hbConvScale h α ≠ 0 := (hbConvScale_pos hh α).ne'
  have hconv := conv_dilatedHBSpline2_tsum_eq hh α (fun k : ℤ ↦ Real.exp (α * ((k : ℝ) * h))) x
  simp_rw [tsum_dilatedHBSpline2_exp hh α] at hconv
  rw [conv_dilatedHBSpline2_exp hh α x] at hconv
  have hterm : (fun k : ℤ ↦ ((h / hbConvScale h α) * Real.exp (α * h * (k : ℝ))) *
      dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) =
      fun k : ℤ ↦ (1 / hbConvScale h α) *
        ((h * Real.exp (α * ((k : ℝ) * h))) *
          dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) := by
    ext k
    have hexp : α * h * (k : ℝ) = α * ((k : ℝ) * h) := by ring
    rw [hexp]; ring
  rw [hterm, tsum_mul_left, ← hconv]; field_simp [hscale_ne]

/-- Reproduction of `x e^{α x}` by grid-step shifts of `dilatedHBSpline4 h (α * h)` for `0 < h`,
with explicit affine-exponential coefficients `(A + B * k) e^{α h k}`. -/
theorem tsum_dilatedHBSpline4_mul_exp {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    (∑' k : ℤ,
      (((h ^ 2 * hbConvScale h α - h * hbConvShift h α) / hbConvScale h α ^ 2 +
          (h ^ 2 / hbConvScale h α) * (k : ℝ)) *
        Real.exp (α * h * (k : ℝ))) *
      dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) = x * Real.exp (α * x) := by
  have hscale_ne : hbConvScale h α ≠ 0 := (hbConvScale_pos hh α).ne'
  have hconv := conv_dilatedHBSpline2_tsum_eq hh α
    (fun k : ℤ ↦ ((k : ℝ) * h + h) * Real.exp (α * ((k : ℝ) * h))) x
  simp_rw [tsum_dilatedHBSpline2_mul_exp hh α] at hconv
  rw [conv_dilatedHBSpline2_mul_exp hh α x] at hconv
  let f₁ : ℤ → ℝ := fun k ↦
    (h * (((k : ℝ) * h + h) * Real.exp (α * ((k : ℝ) * h)))) *
      dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))
  let f₂ : ℤ → ℝ := fun k ↦
    ((h / hbConvScale h α) * Real.exp (α * h * (k : ℝ))) *
      dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))
  have hf₁ : Summable f₁ := summable_mul_dilatedHBSpline4_sub hh (α * h) _ x
  have hf₂ : Summable f₂ := summable_mul_dilatedHBSpline4_sub hh (α * h) _ x
  have hterm : (fun k : ℤ ↦
      (((h ^ 2 * hbConvScale h α - h * hbConvShift h α) / hbConvScale h α ^ 2 +
          (h ^ 2 / hbConvScale h α) * (k : ℝ)) *
        Real.exp (α * h * (k : ℝ))) *
      dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) =
      fun k : ℤ ↦ (1 / hbConvScale h α) * (f₁ k - hbConvShift h α * f₂ k) := by
    ext k; dsimp only [f₁, f₂]
    have hexp : α * ((k : ℝ) * h) = α * h * (k : ℝ) := by ring
    rw [hexp]; field_simp [hscale_ne]; ring
  rw [hterm, tsum_mul_left, hf₁.tsum_sub (hf₂.mul_left _), tsum_mul_left]
  dsimp only [f₁, f₂]
  rw [← hconv, tsum_dilatedHBSpline4_exp hh α x]; field_simp [hscale_ne]; ring

/-- Reproduction of `e^{-α x}` by grid-step shifts of `dilatedHBSpline4 h (α * h)` for `0 < h`. -/
theorem tsum_dilatedHBSpline4_exp_neg {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    (∑' k : ℤ, ((h / hbConvScale h (-α)) * Real.exp (-α * h * (k : ℝ))) *
      dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) = Real.exp (-α * x) := by
  have htsum := tsum_dilatedHBSpline4_exp hh (-α) x
  have hneg : -α * h = -(α * h) := by ring
  simpa only [hneg, dilatedHBSpline4_neg] using htsum

/-- Reproduction of `x e^{-α x}` by grid-step shifts of `dilatedHBSpline4 h (α * h)` for `0 < h`. -/
theorem tsum_dilatedHBSpline4_mul_exp_neg {h : ℝ} (hh : 0 < h) (α x : ℝ) :
    (∑' k : ℤ,
      (((h ^ 2 * hbConvScale h (-α) - h * hbConvShift h (-α)) / hbConvScale h (-α) ^ 2 +
          (h ^ 2 / hbConvScale h (-α)) * (k : ℝ)) *
        Real.exp (-α * h * (k : ℝ))) *
      dilatedHBSpline4 h (α * h) (x - h * (k : ℝ))) = x * Real.exp (-α * x) := by
  have htsum := tsum_dilatedHBSpline4_mul_exp hh (-α) x
  have hneg : -α * h = -(α * h) := by ring
  simpa only [hneg, dilatedHBSpline4_neg] using htsum

/-! #### Cubic Monomial Reproduction at `α = 0` for `dilatedHBSpline4 h 0` -/

/-- Explicit dual-polynomial coefficient sequence reproducing the monomials `x ^ m` (`m ≤ 3`)
against grid-step translates `dilatedHBSpline4 h 0 (x - h * k)`. -/
noncomputable def cubicReprodCoeff (h : ℝ) : ℕ → ℤ → ℝ
  | 0, _ => 1
  | 1, k => h * ((k : ℝ) + 2)
  | 2, k => h ^ 2 * (((k : ℝ) + 2) ^ 2 - 1 / 3)
  | 3, k => h ^ 3 * (((k : ℝ) + 2) ^ 3 - ((k : ℝ) + 2))
  | _ + 4, _ => 0

@[simp, grind =]
theorem cubicReprodCoeff_zero (h : ℝ) (k : ℤ) : cubicReprodCoeff h 0 k = 1 := (rfl)

@[simp, grind =]
theorem cubicReprodCoeff_one (h : ℝ) (k : ℤ) :
    cubicReprodCoeff h 1 k = h * ((k : ℝ) + 2) := (rfl)

@[simp, grind =]
theorem cubicReprodCoeff_two (h : ℝ) (k : ℤ) :
    cubicReprodCoeff h 2 k = h ^ 2 * (((k : ℝ) + 2) ^ 2 - 1 / 3) := (rfl)

@[simp, grind =]
theorem cubicReprodCoeff_three (h : ℝ) (k : ℤ) :
    cubicReprodCoeff h 3 k = h ^ 3 * (((k : ℝ) + 2) ^ 3 - ((k : ℝ) + 2)) := (rfl)

private lemma dilatedHBSpline4_zero_sub_eq_cardinal {h : ℝ} (hh : 0 < h) (x : ℝ) (k : ℤ) :
    dilatedHBSpline4 h 0 (x - h * (k : ℝ)) = cardinalHBSpline4 0 (x / h - (k : ℝ)) := by
  rw [dilatedHBSpline4_def]; congr 1; field_simp [hh.ne']

/-- Exact reproduction of `x ^ m` (`m ∈ {0, 1, 2, 3}`) by grid-step translates of the dilated
cubic B-spline `dilatedHBSpline4 h 0` for `0 < h`. -/
theorem tsum_dilatedHBSpline4_zero_pow {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : m ≤ 3) (x : ℝ) :
    (∑' k : ℤ, cubicReprodCoeff h m k * dilatedHBSpline4 h 0 (x - h * (k : ℝ))) = x ^ m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · simp_rw [cubicReprodCoeff_zero, dilatedHBSpline4_zero_sub_eq_cardinal hh, pow_zero]
    exact tsum_cardinalHBSpline4_zero_const (x / h)
  · simp_rw [cubicReprodCoeff_one, dilatedHBSpline4_zero_sub_eq_cardinal hh, pow_one, mul_assoc]
    rw [tsum_mul_left, tsum_cardinalHBSpline4_zero_id]; field_simp [hh.ne']
  · simp_rw [cubicReprodCoeff_two, dilatedHBSpline4_zero_sub_eq_cardinal hh, mul_assoc]
    rw [tsum_mul_left, tsum_cardinalHBSpline4_zero_sq]; field_simp [hh.ne']
  · simp_rw [cubicReprodCoeff_three, dilatedHBSpline4_zero_sub_eq_cardinal hh, mul_assoc]
    rw [tsum_mul_left, tsum_cardinalHBSpline4_zero_cube]; field_simp [hh.ne']

end Papers.arxiv_2202_06678
