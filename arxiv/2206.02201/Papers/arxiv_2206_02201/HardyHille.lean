module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.HilleHardy
public import Papers.arxiv_2206_02201.BivariateGamma
public import Papers.arxiv_2206_02201.LaguerrePolynomials

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hardy–Hille / Lancaster Bilinear Laguerre Expansion of the Bivariate Gamma Density

This module establishes the full pointwise Hardy–Hille / Lancaster bilinear Laguerre expansion
(`\label{MG}`, `main.tex` lines 486–487) of the repaired Kibble
bivariate Gamma probability density `bivariateGammaPDF β ρ x y` for all `0 < β`, `0 ≤ ρ < 1`,
`0 < x`, and `0 < y`, together with a pointwise literal-density normalization witness at
`(3, 1 / 2, 1, 1)` and a negative-correlation sign-change witness at `(1, -1 / 8, 5, 5)`, in Lean
with standard Lean axioms.

## Main declarations

* `hasSum_normGenLaguerre_bivariateGammaPDF`: `HasSum` bilinear Laguerre expansion of
  `bivariateGammaPDF β ρ x y` in terms of `gammaPDFReal β 1` and `normGenLaguerre β n`.
* `tsum_normGenLaguerre_bivariateGammaPDF`: `tsum` equality form of the Hardy–Hille expansion.
* `bivariateGammaPDFLiteral_three_half_ne_hardyHille`: discrepancy witness showing that the
  literal unnormalized formula `bivariateGammaPDFLiteral 3 (1 / 2) 1 1` differs from the
  Hardy–Hille series sum.
* `hardyHille_series_neg_at_neg_one_eighth`: negative-correlation witness showing that at
  `β = 1`, `ρ = -1 / 8`, and `x = y = 5`, the Hardy–Hille series has strictly negative sum.

## Source correspondence

* `main.tex`:
  * Section 3.1, `\label{MG}` (lines 486–487): `hasSum_normGenLaguerre_bivariateGammaPDF`,
    `tsum_normGenLaguerre_bivariateGammaPDF`, `bivariateGammaPDFLiteral_three_half_ne_hardyHille`,
    `hardyHille_series_neg_at_neg_one_eighth`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_02201

open MeasureTheory Polynomial ProbabilityTheory

private lemma laguerreFun_sub_one_eq {β x : ℝ} (hβ : 0 < β) (m : ℕ) :
    Real.laguerreFun (β - 1) m x =
      Real.sqrt (Real.Gamma β)⁻¹ * normGenLaguerre β m x *
        x ^ ((β - 1) / 2) * Real.exp (-x / 2) := by
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hP : 0 < (ascPochhammer ℝ m).eval β := ascPochhammer_eval_pos_of_pos hβ m
  have hγ : Real.Gamma ((m : ℝ) + (β - 1) + 1) =
      (ascPochhammer ℝ m).eval β * Real.Gamma β := by
    rw [show (m : ℝ) + (β - 1) + 1 = β + m by ring,
      ascPochhammer_eval_eq_Gamma_div_real hβ m, div_mul_cancel₀ _ hG.ne']
  have hsqrt : Real.sqrt ((m.factorial : ℝ) / Real.Gamma ((m : ℝ) + (β - 1) + 1)) =
      Real.sqrt (Real.Gamma β)⁻¹ *
        Real.sqrt ((m.factorial : ℝ) / (ascPochhammer ℝ m).eval β) := by
    rw [hγ, ← div_div, div_eq_mul_inv ((m.factorial : ℝ) / (ascPochhammer ℝ m).eval β),
      Real.sqrt_mul (by positivity), mul_comm]
  rw [Real.laguerreFun_def, Polynomial.unitLaguerrePoly_def, Polynomial.eval_mul,
    Polynomial.eval_C, hsqrt, normGenLaguerre_def]
  change Real.sqrt (Real.Gamma β)⁻¹ *
      Real.sqrt ((m.factorial : ℝ) / (ascPochhammer ℝ m).eval β) *
      (genLaguerre β m).eval x * x ^ ((β - 1) / 2) * Real.exp (-x / 2) = _
  ring

private lemma scale_mul_laguerreFun_term {β ρ x y : ℝ} (hβ : 0 < β) (hx : 0 < x) (hy : 0 < y)
    (m : ℕ) :
    (Real.Gamma β)⁻¹ * (x ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) * Real.exp (-(x + y) / 2)) *
        (Real.laguerreFun (β - 1) m x * Real.laguerreFun (β - 1) m y * ρ ^ m) =
      gammaPDFReal β 1 x * gammaPDFReal β 1 y *
        (ρ ^ m * normGenLaguerre β m x * normGenLaguerre β m y) := by
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hsqG : Real.sqrt (Real.Gamma β)⁻¹ * Real.sqrt (Real.Gamma β)⁻¹ = (Real.Gamma β)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr hG.le)
  have hxpow : x ^ ((β - 1) / 2) * x ^ ((β - 1) / 2) = x ^ (β - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hypow : y ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) = y ^ (β - 1) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have hexp : Real.exp (-(x + y) / 2) * Real.exp (-x / 2) * Real.exp (-y / 2) =
      Real.exp (-x) * Real.exp (-y) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [laguerreFun_sub_one_eq hβ m, laguerreFun_sub_one_eq hβ m,
    gammaPDFReal_one_of_pos β hx, gammaPDFReal_one_of_pos β hy]
  calc
    (Real.Gamma β)⁻¹ * (x ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) * Real.exp (-(x + y) / 2)) *
        (Real.sqrt (Real.Gamma β)⁻¹ * normGenLaguerre β m x * x ^ ((β - 1) / 2) *
          Real.exp (-x / 2) *
          (Real.sqrt (Real.Gamma β)⁻¹ * normGenLaguerre β m y * y ^ ((β - 1) / 2) *
            Real.exp (-y / 2)) * ρ ^ m)
      = (Real.Gamma β)⁻¹ * (Real.sqrt (Real.Gamma β)⁻¹ * Real.sqrt (Real.Gamma β)⁻¹) *
          (x ^ ((β - 1) / 2) * x ^ ((β - 1) / 2)) *
          (y ^ ((β - 1) / 2) * y ^ ((β - 1) / 2)) *
          (Real.exp (-(x + y) / 2) * Real.exp (-x / 2) * Real.exp (-y / 2)) *
          (ρ ^ m * normGenLaguerre β m x * normGenLaguerre β m y) := by ring
    _ = (Real.Gamma β)⁻¹ * (Real.Gamma β)⁻¹ * x ^ (β - 1) * y ^ (β - 1) *
          (Real.exp (-x) * Real.exp (-y)) *
          (ρ ^ m * normGenLaguerre β m x * normGenLaguerre β m y) := by
        rw [hsqG, hxpow, hypow, hexp]
    _ = (x ^ (β - 1) * Real.exp (-x) / Real.Gamma β) *
          (y ^ (β - 1) * Real.exp (-y) / Real.Gamma β) *
          (ρ ^ m * normGenLaguerre β m x * normGenLaguerre β m y) := by
        field_simp

private lemma scale_mul_hilleHardy_rhs {β ρ x y : ℝ} (hβ : 0 < β) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hx : 0 < x) (hy : 0 < y) :
    (Real.Gamma β)⁻¹ * (x ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) * Real.exp (-(x + y) / 2)) *
        (ρ ^ (-(β - 1) / 2) / (1 - ρ) * Real.exp (-(x + y) / 2 * ((1 + ρ) / (1 - ρ))) *
          Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ))) =
      bivariateGammaPDF β ρ x y := by
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
  have hxpow : x ^ ((β - 1) / 2) * x ^ ((β - 1) / 2) = x ^ (β - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hypow : y ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) = y ^ (β - 1) := by
    rw [← Real.rpow_add hy]; congr 1; ring
  have hxyρ_pow : (x * y * ρ) ^ ((β - 1) / 2) =
      x ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) * ρ ^ ((β - 1) / 2) := by
    rw [Real.mul_rpow (mul_nonneg hx.le hy.le) hρ0.le, Real.mul_rpow hx.le hy.le]
  have hρpow : ρ ^ (-(β - 1) / 2) = (ρ ^ ((β - 1) / 2))⁻¹ := by
    rw [show -(β - 1) / 2 = -((β - 1) / 2) by ring, Real.rpow_neg hρ0.le]
  have hexp : Real.exp (-(x + y) / 2) * Real.exp (-(x + y) / 2 * ((1 + ρ) / (1 - ρ))) =
      Real.exp (-x) * Real.exp (-y) * Real.exp (-(ρ * (x + y) / (1 - ρ))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  have hx_ne : x ^ ((β - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hy_ne : y ^ ((β - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hρ_ne : ρ ^ ((β - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ0 _).ne'
  rw [bivariateGammaPDF_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx, hy⟩).elim,
    ite_eq_right_iff.mpr fun h ↦ (hρ0.ne' h).elim,
    gammaPDFReal_one_of_pos β hx, gammaPDFReal_one_of_pos β hy,
    ← hxpow, ← hypow, hxyρ_pow, hρpow]
  calc
    (Real.Gamma β)⁻¹ * (x ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) * Real.exp (-(x + y) / 2)) *
        ((ρ ^ ((β - 1) / 2))⁻¹ / (1 - ρ) *
          Real.exp (-(x + y) / 2 * ((1 + ρ) / (1 - ρ))) *
          Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ)))
      = (Real.exp (-(x + y) / 2) * Real.exp (-(x + y) / 2 * ((1 + ρ) / (1 - ρ)))) *
          ((Real.Gamma β)⁻¹ * x ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) *
            (ρ ^ ((β - 1) / 2))⁻¹ / (1 - ρ) *
            Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ))) := by ring
    _ = (Real.exp (-x) * Real.exp (-y) * Real.exp (-(ρ * (x + y) / (1 - ρ)))) *
          ((Real.Gamma β)⁻¹ * x ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) *
            (ρ ^ ((β - 1) / 2))⁻¹ / (1 - ρ) *
            Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ))) := by rw [hexp]
    _ = x ^ ((β - 1) / 2) * x ^ ((β - 1) / 2) * Real.exp (-x) / Real.Gamma β *
          (y ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) * Real.exp (-y) / Real.Gamma β) *
          (Real.Gamma β * Real.exp (-(ρ * (x + y) / (1 - ρ))) /
            ((1 - ρ) * (x ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) * ρ ^ ((β - 1) / 2))) *
            Real.besselI (β - 1) (2 * Real.sqrt (x * y * ρ) / (1 - ρ))) := by
        field_simp

/-- **Full pointwise Hardy–Hille / Lancaster bilinear Laguerre expansion (`\label{MG}`, lines
486–487).** For all `0 < β`, `0 ≤ ρ < 1`, `0 < x`, and `0 < y`, the bilinear orthonormal Laguerre
series `∑' n, f(x | β) f(y | β) ρⁿ lₙ(x | β) lₙ(y | β)` converges to the repaired bivariate
Gamma probability density `bivariateGammaPDF β ρ x y`. -/
theorem hasSum_normGenLaguerre_bivariateGammaPDF {β ρ x y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hx : 0 < x) (hy : 0 < y) :
    HasSum
      (fun n : ℕ ↦
        gammaPDFReal β 1 x * gammaPDFReal β 1 y *
          (ρ ^ n * normGenLaguerre β n x * normGenLaguerre β n y))
      (bivariateGammaPDF β ρ x y) := by
  by_cases hρz : ρ = 0
  · subst hρz
    rw [bivariateGammaPDF_zero β hx hy]
    convert hasSum_single (f := fun n : ℕ ↦
      gammaPDFReal β 1 x * gammaPDFReal β 1 y *
        ((0 : ℝ) ^ n * normGenLaguerre β n x * normGenLaguerre β n y)) 0 fun n hn ↦ ?_ using 1
    · simp
    · simp [zero_pow hn]
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    have hs := (Real.hasSum_laguerreFun_mul_pow (by linarith : -1 < β - 1) hx hy hρpos hρ1).mul_left
      ((Real.Gamma β)⁻¹ * (x ^ ((β - 1) / 2) * y ^ ((β - 1) / 2) * Real.exp (-(x + y) / 2)))
    rw [scale_mul_hilleHardy_rhs hβ hρpos hρ1 hx hy] at hs
    exact hs.congr_fun fun m ↦ (scale_mul_laguerreFun_term hβ hx hy m).symm

/-- `tsum` form of the Hardy–Hille / Lancaster bilinear Laguerre expansion (`\label{MG}`, lines
486–487) of `bivariateGammaPDF β ρ x y` for `0 < β`, `0 ≤ ρ < 1`, `0 < x`, and `0 < y`. -/
theorem tsum_normGenLaguerre_bivariateGammaPDF {β ρ x y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hx : 0 < x) (hy : 0 < y) :
    (∑' n : ℕ,
      gammaPDFReal β 1 x * gammaPDFReal β 1 y *
        (ρ ^ n * normGenLaguerre β n x * normGenLaguerre β n y)) =
      bivariateGammaPDF β ρ x y :=
  (hasSum_normGenLaguerre_bivariateGammaPDF hβ hρ0 hρ1 hx hy).tsum_eq

/-- **Literal-density pointwise discrepancy witness (`\label{MG}`, lines 486–487).** At `β = 3`,
`ρ = 1 / 2`, `x = 1`, `y = 1`, the unnormalized literal bivariate Gamma formula
`bivariateGammaPDFLiteral 3 (1 / 2) 1 1` differs from the Hardy–Hille bilinear Laguerre series
sum because the literal formula omits the factor `Real.Gamma 3 = 2`. -/
theorem bivariateGammaPDFLiteral_three_half_ne_hardyHille :
    bivariateGammaPDFLiteral 3 (1 / 2) 1 1 ≠
      ∑' n : ℕ,
        gammaPDFReal 3 1 1 * gammaPDFReal 3 1 1 *
          ((1 / 2 : ℝ) ^ n * normGenLaguerre 3 n 1 * normGenLaguerre 3 n 1) := by
  rw [tsum_normGenLaguerre_bivariateGammaPDF (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one zero_lt_one,
    bivariateGammaPDFLiteral_eq_inv_Gamma_mul (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 1 / 2)]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
    norm_num
  have hpos : 0 < bivariateGammaPDF 3 (1 / 2) 1 1 :=
    bivariateGammaPDF_pos (by norm_num) (by norm_num) (by norm_num) zero_lt_one zero_lt_one
  rw [hG3]
  linarith

private lemma besselI_zero_le_exp {w : ℝ} (hw : 0 ≤ w) : Real.besselI 0 w ≤ Real.exp w := by
  have hbess : HasSum (fun k : ℕ ↦ w ^ (2 * k) / (((k.factorial : ℝ) ^ 2) * (4 : ℝ) ^ k))
      (Real.besselI 0 w) := by
    simpa only [Nat.cast_zero] using (Real.hasSum_besselI_natCast 0 w).congr_fun fun k ↦ by
      rw [Nat.add_zero, div_pow, show (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k by rw [pow_mul]; norm_num]
      ring
  have hexp : HasSum (fun m : ℕ ↦ w ^ m / (m.factorial : ℝ)) (Real.exp w) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp w
  have hexp_even : HasSum (fun k : ℕ ↦ w ^ (2 * k) / ((2 * k).factorial : ℝ))
      (∑' k : ℕ, w ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
    (hexp.summable.comp_injective fun _ _ h ↦ by omega).hasSum
  have hb_le_even : Real.besselI 0 w ≤ ∑' k : ℕ, w ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    rw [← hbess.tsum_eq]
    refine hbess.summable.tsum_le_tsum (fun k ↦ ?_) hexp_even.summable
    have hch_le : ((2 * k).choose k : ℝ) ≤ (4 : ℝ) ^ k := by
      have hnat : (2 * k).choose k ≤ 2 ^ (2 * k) := Nat.choose_le_two_pow (2 * k) k
      have hcast : ((2 * k).choose k : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast hnat
      rwa [pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num] at hcast
    have hchoose : ((2 * k).choose k : ℝ) * (k.factorial : ℝ) * (k.factorial : ℝ) =
        ((2 * k).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
      rw [show 2 * k - k = k by omega] at hnat
      exact_mod_cast hnat
    have hchk : ((2 * k).choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2kf : ((2 * k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
    have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hid : w ^ (2 * k) / (((k.factorial : ℝ) ^ 2) * (4 : ℝ) ^ k) =
        (((2 * k).choose k : ℝ) / (4 : ℝ) ^ k) * (w ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
      rw [← hchoose]; field_simp
    rw [hid]
    exact mul_le_of_le_one_left (div_nonneg (pow_nonneg hw _) (Nat.cast_nonneg _))
      ((div_le_one (by positivity)).mpr hch_le)
  have heven_le_exp : (∑' k : ℕ, w ^ (2 * k) / ((2 * k).factorial : ℝ)) ≤ Real.exp w := by
    rw [← hexp.tsum_eq]
    exact tsum_comp_le_tsum_of_inj hexp.summable
      (fun m ↦ div_nonneg (pow_nonneg hw m) (Nat.cast_nonneg _)) fun _ _ h ↦ by omega
  exact hb_le_even.trans heven_le_exp

private lemma normGenLaguerre_one_five_eval_zero : normGenLaguerre 1 0 5 = 1 :=
  normGenLaguerre_zero 1 5

private lemma normGenLaguerre_one_five_eval_one : normGenLaguerre 1 1 5 = -4 := by
  rw [normGenLaguerre_def, ascPochhammer_eval_one, Nat.factorial_one, Nat.cast_one, div_one,
    Real.sqrt_one, one_mul, genLaguerre_one, eval_sub, eval_C, eval_X]
  norm_num

private lemma normGenLaguerre_one_five_eval_two : normGenLaguerre 1 2 5 = 7 / 2 := by
  rw [normGenLaguerre_def, ascPochhammer_eval_one, div_self (by norm_num), Real.sqrt_one, one_mul,
    genLaguerre_eval_eq_sum_ascPochhammer 1 2 5 (fun k _ ↦
      (ascPochhammer_eval_pos_of_pos zero_lt_one k).ne'),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ascPochhammer_eval_one]
  norm_num

private lemma normGenLaguerre_one_five_eval_three : normGenLaguerre 1 3 5 = 8 / 3 := by
  rw [normGenLaguerre_def, ascPochhammer_eval_one, div_self (by norm_num), Real.sqrt_one, one_mul,
    genLaguerre_eval_eq_sum_ascPochhammer 1 3 5 (fun k _ ↦
      (ascPochhammer_eval_pos_of_pos zero_lt_one k).ne'),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ascPochhammer_eval_one]
  norm_num

private lemma normGenLaguerre_one_five_eval_four : normGenLaguerre 1 4 5 = -31 / 24 := by
  rw [normGenLaguerre_def, ascPochhammer_eval_one, div_self (by norm_num), Real.sqrt_one, one_mul,
    genLaguerre_eval_eq_sum_ascPochhammer 1 4 5 (fun k _ ↦
      (ascPochhammer_eval_pos_of_pos zero_lt_one k).ne'),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ascPochhammer_eval_one, Nat.factorial]
  norm_num

/-- **Negative-correlation sign-change witness (`\label{MG}`, lines 435–441, 486–487).**
At `β = 1`, `ρ = -1 / 8` (which satisfies `|ρ| < 1`), and `x = y = 5`, the Hardy–Hille
bilinear Laguerre series is summable with strictly negative sum, showing that a nonnegative
bivariate Gamma density requires `0 ≤ ρ < 1` rather than `|ρ| < 1`. -/
theorem hardyHille_series_neg_at_neg_one_eighth :
    Summable (fun n : ℕ ↦
      gammaPDFReal 1 1 5 * gammaPDFReal 1 1 5 *
        ((-1 / 8 : ℝ) ^ n * normGenLaguerre 1 n 5 * normGenLaguerre 1 n 5)) ∧
      (∑' n : ℕ,
        gammaPDFReal 1 1 5 * gammaPDFReal 1 1 5 *
          ((-1 / 8 : ℝ) ^ n * normGenLaguerre 1 n 5 * normGenLaguerre 1 n 5)) < 0 := by
  have hf5 : 0 < gammaPDFReal 1 1 5 := by
    rw [gammaPDFReal_one_of_pos 1 (by norm_num : (0 : ℝ) < 5), Real.Gamma_one]
    positivity
  have hhalf := hasSum_normGenLaguerre_bivariateGammaPDF (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 5)
  have hpdf_half : bivariateGammaPDF 1 (1 / 2) 5 5 =
      gammaPDFReal 1 1 5 * gammaPDFReal 1 1 5 *
        (2 * Real.exp (-10) * Real.besselI 0 (10 * Real.sqrt 2)) := by
    rw [bivariateGammaPDF_def]
    simp only [show (0 : ℝ) < 5 by norm_num, and_self, ↓reduceIte,
      show (1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte, Real.Gamma_one, sub_self]
    have hsqrt : 2 * Real.sqrt (5 * 5 * (1 / 2)) / (1 - 1 / 2) = 10 * Real.sqrt 2 := by
      have h52 : (5 * 5 * (1 / 2) : ℝ) = (5 / 2 : ℝ) ^ 2 * 2 := by norm_num
      rw [h52, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      ring
    rw [hsqrt, zero_div, Real.rpow_zero]
    ring
  have hhalf_sq : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * normGenLaguerre 1 n 5 ^ 2)
      (2 * Real.exp (-10) * Real.besselI 0 (10 * Real.sqrt 2)) := by
    have hdiv := hhalf.div_const (gammaPDFReal 1 1 5 * gammaPDFReal 1 1 5)
    rw [hpdf_half, mul_div_cancel_left₀ _ (mul_pos hf5 hf5).ne'] at hdiv
    refine hdiv.congr_fun fun n ↦ ?_
    rw [mul_div_cancel_left₀ _ (mul_pos hf5 hf5).ne']; ring
  have hbound_sum : 2 * Real.exp (-10) * Real.besselI 0 (10 * Real.sqrt 2) ≤ 486 := by
    have h10sqrt : 10 * Real.sqrt 2 ≤ 15 := by
      have hsq : (10 * Real.sqrt 2 : ℝ) ^ 2 ≤ 15 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    have hexp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    have hexp5 : Real.exp 5 ≤ 243 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 5 ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 5
        _ = 243 := by norm_num
    have hbess_le : Real.besselI 0 (10 * Real.sqrt 2) ≤ Real.exp (10 * Real.sqrt 2) :=
      besselI_zero_le_exp (by positivity)
    have hprod_le : 2 * Real.exp (-10) * Real.besselI 0 (10 * Real.sqrt 2) ≤
        2 * Real.exp (10 * Real.sqrt 2 - 10) := by
      have h1 : 2 * Real.exp (-10) * Real.besselI 0 (10 * Real.sqrt 2) ≤
          2 * Real.exp (-10) * Real.exp (10 * Real.sqrt 2) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbess_le (Real.exp_nonneg _))
          (by norm_num)
      calc 2 * Real.exp (-10) * Real.besselI 0 (10 * Real.sqrt 2)
          ≤ 2 * (Real.exp (-10) * Real.exp (10 * Real.sqrt 2)) := by
            simpa only [mul_assoc] using h1
        _ = 2 * Real.exp (10 * Real.sqrt 2 - 10) := by
            rw [← Real.exp_add, show -10 + 10 * Real.sqrt 2 = 10 * Real.sqrt 2 - 10 by ring]
    have h5_le : 2 * Real.exp (10 * Real.sqrt 2 - 10) ≤ 2 * Real.exp 5 := by
      gcongr; linarith
    linarith
  have hterm_bound : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * normGenLaguerre 1 n 5 ^ 2 ≤ 486 := fun n ↦ by
    have hle := hhalf_sq.summable.le_tsum n fun k _ ↦ by positivity
    rw [hhalf_sq.tsum_eq] at hle
    exact hle.trans hbound_sum
  have hnorm_bound : ∀ n : ℕ,
      ‖(-1 / 8 : ℝ) ^ n * normGenLaguerre 1 n 5 ^ 2‖ ≤ 486 * (1 / 4 : ℝ) ^ n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_sq,
      show |(-1 / 8 : ℝ)| = (1 / 4 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow, mul_assoc]
    calc (1 / 4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * normGenLaguerre 1 n 5 ^ 2)
        ≤ (1 / 4 : ℝ) ^ n * 486 := mul_le_mul_of_nonneg_left (hterm_bound n) (by positivity)
      _ = 486 * (1 / 4 : ℝ) ^ n := by ring
  have hgeom : Summable (fun n : ℕ ↦ (486 : ℝ) * (1 / 4 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 486
  have hsumm_core : Summable (fun n : ℕ ↦ (-1 / 8 : ℝ) ^ n * normGenLaguerre 1 n 5 ^ 2) :=
    Summable.of_norm_bounded hgeom hnorm_bound
  have hcore_eq : (fun n : ℕ ↦
      gammaPDFReal 1 1 5 * gammaPDFReal 1 1 5 *
        ((-1 / 8 : ℝ) ^ n * normGenLaguerre 1 n 5 * normGenLaguerre 1 n 5)) =
      fun n : ℕ ↦ (gammaPDFReal 1 1 5 * gammaPDFReal 1 1 5) *
        ((-1 / 8 : ℝ) ^ n * normGenLaguerre 1 n 5 ^ 2) := by
    ext n; ring
  rw [hcore_eq]
  refine ⟨hsumm_core.mul_left _, ?_⟩
  rw [tsum_mul_left]
  refine mul_neg_of_pos_of_neg (mul_pos hf5 hf5) ?_
  rw [← hsumm_core.sum_add_tsum_nat_add 5]
  have hhead : (∑ n ∈ Finset.range 5, (-1 / 8 : ℝ) ^ n * normGenLaguerre 1 n 5 ^ 2) < -0.82 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [normGenLaguerre_one_five_eval_zero, normGenLaguerre_one_five_eval_one,
      normGenLaguerre_one_five_eval_two, normGenLaguerre_one_five_eval_three,
      normGenLaguerre_one_five_eval_four]
    norm_num
  have htail_summ : Summable (fun k : ℕ ↦ (486 : ℝ) * (1 / 4 : ℝ) ^ (k + 5)) :=
    hgeom.comp_injective fun _ _ h ↦ by omega
  have htail_le : (∑' k : ℕ, (-1 / 8 : ℝ) ^ (k + 5) * normGenLaguerre 1 (k + 5) 5 ^ 2) ≤
      ∑' k : ℕ, (486 : ℝ) * (1 / 4 : ℝ) ^ (k + 5) := by
    refine (hsumm_core.comp_injective fun _ _ h ↦ by omega).tsum_le_tsum (fun k ↦ ?_) htail_summ
    have hb := hnorm_bound (k + 5)
    rw [Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans hb
  have htail_val : (∑' k : ℕ, (486 : ℝ) * (1 / 4 : ℝ) ^ (k + 5)) = 81 / 128 := by
    simp_rw [pow_add, ← mul_assoc]
    rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

end Papers.arxiv_2206_02201
