module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.SaddlePoint

import PaperLib.Probability.SteinMethod.NormalEquation.Basic

/-!
# Saddle-Point Taylor Series and Gaussian Integral Asymptotics

Formalizes Section 6 (lines 1445–1540, Equations (6.6)–(6.11)) and Section 7 (lines 1549–1728,
Equations (7.1)–(7.7)) of S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's local limit
theorem, its refinement, and related results* (`arXiv:2208.09534v2`), under standard Lean axioms.

## Main declarations

- `saddleDerivCoeff`, `saddleQuadraticSeries`, `saddleQuarticRem`, `saddleCutoff`: vertical Taylor
  coefficients $\rho_k(\tau) = K^{(k)}(z_0(\tau))$, series, quartic remainder, and cutoff $t_n$.
- `complexCGF_saddlePoint_add_I_mul_sub_eq`, `re_saddleQuadraticSeries_le`,
  `setIntegral_norm_exp_saddleQuadraticSeries_tail_le`,
  `norm_intervalIntegral_exp_saddleQuadraticSeries_sub_min_le`: exponent expansion, quadratic bound
  $\le -t^2 / 8$, and tail truncation.
- `norm_intervalIntegral_exp_saddleQuadraticSeries_cutoff_sub_le`,
  `norm_integral_exp_saddleQuadraticSeries_sub_le`,
  `abs_re_integral_exp_saddleQuadraticSeries_sub_le`, `contour_remainder_absorption_le`: Gaussian
  integral asymptotics with $O(\alpha^{-6} (\log n)^3 / n)$ error and remainder absorption.

## Source correspondence

- `main.tex`, Section 6 (lines 1445–1540): `saddleDerivCoeff`,
  `saddleQuadraticSeries`, `saddleCutoff`, `norm_saddleDerivCoeff_le`,
  `norm_saddleDerivCoeff_ofReal_le`, `im_saddleDerivCoeff_ofReal`,
  `im_saddleDerivCoeff_two_ofReal_and_re_mem_Icc`, `saddlePoint_add_I_mul_mem_closedBall`,
  `complexCGF_saddlePoint_add_I_mul_sub_eq`, `exp_mul_complexCGF_saddlePoint_add_I_mul_sub_eq`,
  `re_saddleQuadraticSeries_le`, `setIntegral_norm_exp_saddleQuadraticSeries_tail_le`,
  `norm_intervalIntegral_exp_saddleQuadraticSeries_sub_min_le`.
- `main.tex`, Section 7 (lines 1549–1728): `saddleQuarticRem`,
  `saddleQuadraticSeries_eq_add_saddleQuarticRem`, `norm_saddleQuarticRem_le`,
  `saddleCutoff_le_of_pow_four_le`, `norm_mul_saddleQuarticRem_le`,
  `norm_mul_saddleDerivCoeff_three_le`, `setIntegral_exp_saddleDerivCoeff_two_tail_le`,
  `integral_exp_saddleDerivCoeff_two_eq`,
  `norm_intervalIntegral_exp_saddleQuadraticSeries_cutoff_sub_le`,
  `norm_integral_exp_saddleQuadraticSeries_sub_le`,
  `abs_re_integral_exp_saddleQuadraticSeries_sub_le`,
  `exists_abs_re_integral_exp_saddleQuadraticSeries_sub_le`, `contour_remainder_absorption_le`,
  `exists_contour_remainder_absorption_le`.

## Formalization Notes

None.
-/

public section

open Complex Filter Function MeasureTheory Metric Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory Real Topology

namespace Papers.arxiv_2208_09534

open ProbabilityTheory

section Definitions
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The $k$-th complex derivative $\rho_k(\tau) = K^{(k)}(z_0(\tau))$ at `saddlePoint X μ τ`. -/
noncomputable def saddleDerivCoeff (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k (complexCGF X μ) (saddlePoint X μ τ)

theorem saddleDerivCoeff_def (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) (k : ℕ) :
    saddleDerivCoeff X μ τ k = iteratedDeriv k (complexCGF X μ) (saddlePoint X μ τ) := by rfl

/-- Vertical Taylor series $\sum_{k=0}^\infty \rho_{k+2}(\tau) \frac{(i t)^{k+2}}{(k+2)!}$. -/
noncomputable def saddleQuadraticSeries (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, saddleDerivCoeff X μ τ (k + 2) * (I * (t : ℂ)) ^ (k + 2) / ((k + 2).factorial : ℂ)

theorem saddleQuadraticSeries_def (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) (t : ℝ) :
    saddleQuadraticSeries X μ τ t = ∑' k : ℕ, saddleDerivCoeff X μ τ (k + 2) *
      (I * (t : ℂ)) ^ (k + 2) / ((k + 2).factorial : ℂ) := by rfl

/-- Quartic Taylor remainder $\sum_{k=0}^\infty \rho_{k+4}(\tau) \frac{(i t)^{k+4}}{(k+4)!}$. -/
noncomputable def saddleQuarticRem (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) (t : ℝ) : ℂ :=
  ∑' k : ℕ, saddleDerivCoeff X μ τ (k + 4) * (I * (t : ℂ)) ^ (k + 4) / ((k + 4).factorial : ℂ)

theorem saddleQuarticRem_def (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) (t : ℝ) :
    saddleQuarticRem X μ τ t = ∑' k : ℕ, saddleDerivCoeff X μ τ (k + 4) *
      (I * (t : ℂ)) ^ (k + 4) / ((k + 4).factorial : ℂ) := by rfl

/-- Logarithmic saddle-point integration cutoff $t_n = \sqrt{8 \log n} / \sqrt{n}$. -/
noncomputable def saddleCutoff (n : ℕ) : ℝ := Real.sqrt (8 * Real.log n) / Real.sqrt n

theorem saddleCutoff_def (n : ℕ) :
    saddleCutoff n = Real.sqrt (8 * Real.log n) / Real.sqrt n := by rfl

@[simp, grind =] theorem saddleDerivCoeff_zero_measure (X : Ω → ℝ) (τ : ℂ) (k : ℕ) :
    saddleDerivCoeff X (0 : Measure Ω) τ k = 0 := by
  rw [saddleDerivCoeff_def, funext (complexCGF_zero_measure X)]; rcases k with _ | k <;> simp
@[simp, grind =] theorem saddleQuadraticSeries_zero_right (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) :
    saddleQuadraticSeries X μ τ 0 = 0 := by simp [saddleQuadraticSeries_def]
@[simp, grind =] theorem saddleQuarticRem_zero_right (X : Ω → ℝ) (μ : Measure Ω) (τ : ℂ) :
    saddleQuarticRem X μ τ 0 = 0 := by simp [saddleQuarticRem_def]
@[simp, grind =] theorem saddleCutoff_zero : saddleCutoff 0 = 0 := by simp [saddleCutoff_def]
@[simp, grind =] theorem saddleCutoff_one : saddleCutoff 1 = 0 := by simp [saddleCutoff_def]

/-- `saddleCutoff n` is nonnegative for all `n : ℕ`. -/
theorem saddleCutoff_nonneg (n : ℕ) : 0 ≤ saddleCutoff n := by rw [saddleCutoff_def]; positivity

/-- For `2 ≤ n`, `saddleCutoff n` is strictly positive. -/
theorem saddleCutoff_pos {n : ℕ} (hn : 2 ≤ n) : 0 < saddleCutoff n := by
  rw [saddleCutoff_def]; have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega))
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))
end Definitions

section AnalyticHelpers
private lemma pow_three_lt_of_lt_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : α ^ 3 < α := by
  nlinarith [show α ^ 2 < α by nlinarith]
private lemma norm_ofReal_le_of_mem_Icc {r b : ℝ} (h : r ∈ Icc (-b) b) : ‖(r : ℂ)‖ ≤ b := by
  rw [norm_real, Real.norm_eq_abs]; exact abs_le.mpr h
private lemma rpow_three_halves {x : ℝ} (hx : 0 < x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
private lemma saddleCutoff_sq {n : ℕ} (hn : 1 ≤ n) :
    saddleCutoff n ^ 2 = 8 * Real.log (n : ℝ) / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [saddleCutoff_def, div_pow, Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg hn1)),
    Real.sq_sqrt (by positivity)]
private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.add_one_le_exp (-1 / 2 : ℝ), Real.exp_pos (1 / 2)]
private lemma norm_add_sub_le (a b c : ℂ) : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_sub_le (a + b) c, norm_add_le a b]
private lemma re_div_real_mul_I_pow_odd {c : ℂ} (hc : c.im = 0) (t d : ℝ) (m : ℕ) :
    (c * (I * (t : ℂ)) ^ (2 * m + 1) / (d : ℂ)).re = 0 := by
  have hI : (I * (t : ℂ)) ^ (2 * m + 1) = (((-1) ^ m * t ^ (2 * m + 1) : ℝ) : ℂ) * I :=
    (by push_cast; rw [mul_pow, pow_add, pow_mul, I_sq, pow_one]; ring)
  rw [hI, ← mul_assoc, mul_div_right_comm, mul_I_re, div_ofReal_im, mul_im, ofReal_re, ofReal_im,
    hc]; simp
private lemma intervalIntegral_cubic_mul_exp_eq_zero (r c : ℝ) :
    ∫ t in -r..r, t ^ 3 * Real.exp (-c * t ^ 2) = 0 := by
  set g : ℝ → ℝ := fun t ↦ t ^ 3 * Real.exp (-c * t ^ 2)
  have hcomp : (∫ t in -r..r, g (-t)) = ∫ t in -r..r, g t :=
    (by simp [intervalIntegral.integral_comp_neg])
  simp_rw [show ∀ t : ℝ, g (-t) = -g t from fun _ ↦
    by dsimp only [g]; ring_nf, intervalIntegral.integral_neg] at hcomp; linarith
private lemma integral_Ioi_exp_neg_mul_sq_le {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫ t in Ioi a, Real.exp (-c * t ^ 2) ≤ √π / (2 * √c) * Real.exp (-c * a ^ 2) := by
  set b : ℝ := √(2 * c); have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hb_sq : b ^ 2 = 2 * c := Real.sq_sqrt (by positivity)
  simp_rw [show ∀ t : ℝ, Real.exp (-c * t ^ 2) = Real.exp (-((b * t) ^ 2 / 2)) from fun t ↦
    by congr 1; rw [mul_pow, hb_sq]; ring]
  rw [integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2))) a hb_pos, smul_eq_mul]
  have hm := exp_mul_setIntegral_Ioi_exp_neg_half_sq_le_sqrt_pi_div_two (mul_nonneg hb_pos.le ha)
  have htail : ∫ u in Ioi (b * a), Real.exp (-(u ^ 2 / 2)) ≤
      √(π / 2) * Real.exp (-((b * a) ^ 2 / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hm (Real.exp_pos (-((b * a) ^ 2 / 2))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
    exact h1.trans_eq (mul_comm _ _)
  have hb_mul : b * √2 = 2 * √c := by
    dsimp only [b]; rw [Real.sqrt_mul zero_le_two, mul_right_comm, ← sq, Real.sq_sqrt zero_le_two]
  refine (mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq ?_
  rw [show -((b * a) ^ 2 / 2) = -c * a ^ 2 by rw [mul_pow, hb_sq]; ring, Real.sqrt_div pi_pos.le]
  have : 0 < √c := Real.sqrt_pos.mpr hc; have : 0 < √2 := Real.sqrt_pos.mpr two_pos
  field_simp; rw [← hb_mul]
private lemma setIntegral_abs_even_eq {g : ℝ → ℝ} (hg : Integrable g)
    (heven : ∀ t : ℝ, g (-t) = g t) {a : ℝ} (ha : 0 < a) :
    (∫ t in {t : ℝ | a ≤ |t|}, g t) = 2 * (∫ t in Ioi a, g t) ∧
      (∫ t in {t : ℝ | a < |t|}, g t) = 2 * ∫ t in Ioi a, g t := by
  have hneg : (∫ t in Iio (-a), g t) = ∫ t in Ioi a, g t :=
    (by rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi a g]; simp_rw [heven])
  have h1 : {t : ℝ | a ≤ |t|} = Iic (-a) ∪ Ici a := by ext t; simp [le_abs]; grind
  have h2 : {t : ℝ | a < |t|} = Iio (-a) ∪ Ioi a := by ext t; simp [lt_abs]; grind
  have hd1 := disjoint_left.mpr fun (t : ℝ) (hL : t ∈ Iic (-a)) (hR : t ∈ Ici a) ↦ by
    linarith [mem_Iic.mp hL, mem_Ici.mp hR]
  have hd2 := disjoint_left.mpr fun (t : ℝ) (hL : t ∈ Iio (-a)) (hR : t ∈ Ioi a) ↦ by
    linarith [mem_Iio.mp hL, mem_Ioi.mp hR]
  exact ⟨by rw [h1, setIntegral_union hd1 measurableSet_Ici hg.integrableOn hg.integrableOn,
      integral_Iic_eq_integral_Iio, integral_Ici_eq_integral_Ioi, hneg]; ring,
    by rw [h2, setIntegral_union hd2 measurableSet_Ioi hg.integrableOn hg.integrableOn, hneg]; ring⟩
private lemma log_and_cutoff_bounds_of_pow_four_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {n : ℕ}
    (hn : (80 / α ^ 3) ^ 4 ≤ (n : ℝ)) :
    4 ≤ n ∧ 1 ≤ Real.log (n : ℝ) ∧ saddleCutoff n ≤ α ^ 3 / 80 ∧
      α⁻¹ ^ 4 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤ 1 / 8000 ∧
      α⁻¹ ^ 3 * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) / √(n : ℝ) ≤ 1 / 5 := by
  have hα3 : α ^ 3 < 1 := by nlinarith [show α ^ 2 < α by nlinarith]
  have h80 : (80 : ℝ) ≤ 80 / α ^ 3 := (le_div_iff₀ (pow_pos hα 3)).mpr (by linarith)
  have hn_big : (80 : ℝ) ^ 4 ≤ (n : ℝ) := (pow_le_pow_left₀ (by positivity) h80 4).trans hn
  have hn4 : 4 ≤ n := by have h' := hn_big; norm_num at h'; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set L : ℝ := Real.log (n : ℝ)
  have hL1 : 1 ≤ L := (le_log_iff_exp_le hn_pos).mpr (by
    have : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2), exp_half_le_two]
    linarith [show (4 : ℝ) ≤ (80 : ℝ) ^ 4 by norm_num])
  set z : ℝ := (n : ℝ) ^ (1 / 16 : ℝ); have hz_pos : 0 < z := Real.rpow_pos_of_pos hn_pos _
  have hz_pow : ∀ k : ℕ, z ^ k = (n : ℝ) ^ ((k : ℝ) / 16) := fun k ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; ring_nf
  have hz16 : z ^ 16 = (n : ℝ) := by rw [hz_pow 16]; norm_num
  have hz8 : z ^ 8 = √(n : ℝ) := by rw [hz_pow 8, Real.sqrt_eq_rpow]; norm_num
  have hz4_ge : 80 / α ^ 3 ≤ z ^ 4 := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity)
    (hn.trans_eq (by rw [← hz16]; ring))
  have hz2 : 8 ≤ z ^ 2 := by nlinarith [show (z ^ 2) ^ 2 = z ^ 4 by ring]
  have hz_ge2 : 2 ≤ z := by nlinarith
  have hLz : L ≤ 16 * z := by
    dsimp only [L]; rw [← hz16, Real.log_pow]; norm_num
    linarith [Real.log_le_sub_one_of_pos hz_pos]
  have hαz : 80 * α⁻¹ ^ 3 ≤ z ^ 4 := by simpa [div_eq_mul_inv, inv_pow] using hz4_ge
  have hz6_num : (512 : ℝ) ≤ z ^ 6 := (by norm_num : (512 : ℝ) ≤ 8 ^ 3).trans ((pow_le_pow_left₀
    (by positivity) hz2 3).trans_eq (by ring))
  have hcut : saddleCutoff n ≤ α ^ 3 / 80 := by
    have h1 : √(8 * L) ≤ z ^ 4 := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [show z ^ 6 * z = z ^ 7 by ring, show z ^ 7 * z = z ^ 8 by ring]⟩
    rw [saddleCutoff_def, div_le_iff₀ (Real.sqrt_pos.mpr hn_pos), ← hz8]
    have hm := mul_le_mul hαz h1 (by positivity) (by positivity)
    have hinv : α ^ 3 * α⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hα.ne', one_pow]
    nlinarith [pow_pos hα 3, show (α ^ 3 / 80) * (80 * α⁻¹ ^ 3 * √(8 * L)) = √(8 * L) by
      rw [← mul_assoc, show α ^ 3 / 80 * (80 * α⁻¹ ^ 3) = α ^ 3 * α⁻¹ ^ 3 by ring, hinv, one_mul],
      show z ^ 4 * z ^ 4 = z ^ 8 by ring]
  have hb1 : α⁻¹ ^ 4 * L ^ 2 / (n : ℝ) ≤ 1 / 8000 := by
    rw [div_le_iff₀ hn_pos]
    have hsq_L : L ^ 2 ≤ 256 * z ^ 2 := by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ L) hLz 2]
    have hα6 : α⁻¹ ^ 4 ≤ α⁻¹ ^ 6 := pow_le_pow_right₀ (one_le_inv₀ hα |>.mpr hα1.le) (by omega)
    have hz8_α : 6400 * α⁻¹ ^ 6 ≤ z ^ 8 := (by ring : (80 * α⁻¹ ^ 3) ^ 2 = 6400 * α⁻¹ ^ 6) ▸
      (pow_le_pow_left₀ (by positivity) hαz 2).trans_eq (by ring)
    have hz14 := (mul_le_mul hz8_α hz6_num (by positivity) (by positivity)).trans_eq
      (by ring : z ^ 8 * z ^ 6 = z ^ 14)
    nlinarith [mul_le_mul_of_nonneg_left hsq_L (show 0 ≤ α⁻¹ ^ 4 by positivity),
      mul_le_mul_of_nonneg_right hz14 (sq_nonneg z), show z ^ 14 * z ^ 2 = (n : ℝ)
      by rw [← hz16]; ring]
  have hb2 : α⁻¹ ^ 3 * L ^ (3 / 2 : ℝ) / √(n : ℝ) ≤ 1 / 5 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos), ← hz8, rpow_three_halves (by linarith)]
    have hs : √L ≤ 4 * z := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hLr : L * √L ≤ 64 * z ^ 2 := by nlinarith [Real.sqrt_nonneg L]
    have hz6 : 320 * α⁻¹ ^ 3 ≤ z ^ 6 := by
      have hm := mul_le_mul hαz hz2 (by positivity) (by positivity)
      nlinarith [pow_pos (inv_pos.mpr hα) 3, show z ^ 4 * z ^ 2 = z ^ 6 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hLr (show 0 ≤ α⁻¹ ^ 3 by positivity),
      mul_le_mul_of_nonneg_right hz6 (sq_nonneg z), show z ^ 6 * z ^ 2 = z ^ 8 by ring]
  exact ⟨hn4, hL1, hcut, hb1, hb2⟩
end AnalyticHelpers

section CutoffBound
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ}

/-- Whenever $(80 / \alpha^3)^4 \le n$, $4 \le n$, $t_n \le \alpha^3 / 80$, and
$\min(t_n, \alpha^3 / 80) = t_n$. -/
theorem saddleCutoff_le_of_pow_four_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {n : ℕ}
    (hn : (80 / α ^ 3) ^ 4 ≤ (n : ℝ)) :
    4 ≤ n ∧ saddleCutoff n ≤ α ^ 3 / 80 ∧ min (saddleCutoff n) (α ^ 3 / 80) = saddleCutoff n := by
  obtain ⟨hn4, _, hcut, _, _⟩ := log_and_cutoff_bounds_of_pow_four_le hα (lt_one_of_exp_abs_le_two
    hX hα hint hbound hsq) hn
  exact ⟨hn4, hcut, min_eq_left hcut⟩

private lemma iteratedDeriv_complexCGF_ofReal_eq_cgf (hX : AEMeasurable X μ)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) :
    ∀ (k : ℕ) {r : ℝ}, r ∈ Ioo (-(α / 2)) (α / 2) →
      iteratedDeriv k (complexCGF X μ) (r : ℂ) = ((iteratedDeriv k (cgf X μ) r : ℝ) : ℂ)
  | 0, _, _ => by simp [complexCGF_ofReal]
  | k + 1, r, hr => by
    have hα : 0 < α := by linarith [hr.1, hr.2]
    have hA := (analyticOnNhd_complexCGF_closedBall hX hα hint hbound).mono ball_subset_closedBall
    have hr_b : (r : ℂ) ∈ ball (0 : ℂ) (α / 2) := by
      rw [mem_ball, dist_zero_right, norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hr
    have hr_i : r ∈ interior (integrableExpSet X μ) :=
      Ioo_neg_subset_interior_integrableExpSet hX hint ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have h1 : HasDerivAt (fun u : ℝ ↦ iteratedDeriv k (complexCGF X μ) (u : ℂ))
        (iteratedDeriv (k + 1) (complexCGF X μ) (r : ℂ)) r := by
      rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
      exact (hA.iterated_deriv k (r : ℂ) hr_b).differentiableAt.hasDerivAt.comp_ofReal
    have h2 : HasDerivAt (fun u : ℝ ↦ ((iteratedDeriv k (cgf X μ) u : ℝ) : ℂ))
        ((iteratedDeriv (k + 1) (cgf X μ) r : ℝ) : ℂ) r := by
      rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
      exact (analyticOnNhd_cgf.iterated_deriv k r hr_i).differentiableAt.hasDerivAt.ofReal_comp
    refine (h1.congr_of_eventuallyEq ?_).unique h2
    filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
    exact (iteratedDeriv_complexCGF_ofReal_eq_cgf hX hint hbound k hu).symm
private lemma alpha_pow_three_lt (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) :
    α < 1 ∧ α ^ 3 < α := by
  have h1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  exact ⟨h1, pow_three_lt_of_lt_one hα h1⟩
end CutoffBound

section StandingAssumptions
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ} {α : ℝ} (hX : AEMeasurable X μ) (hα : 0 < α)
  (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
  (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
  (hsq : ∫ ω, X ω ^ 2 ∂μ = 1)
include hX hα hint hbound hmean hsq

/-- Cauchy factorial upper bound $\|\rho_k(\tau)\| \le 3 k!\, (4 / \alpha)^k$ on
$\|\tau\| \le \alpha^3 / 32$. -/
theorem norm_saddleDerivCoeff_le {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) (k : ℕ) :
    ‖saddleDerivCoeff X μ τ k‖ ≤ 3 * (k.factorial : ℝ) * (4 / α) ^ k := by
  have hα3 := (alpha_pow_three_lt hX hα hint hbound hsq).2
  have hz₀ := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
  exact norm_iteratedDeriv_complexCGF_le hX hα hint hbound k (by linarith)

/-- Real-parameter Cauchy bound on $\rho_k(\tau)$ for $\tau \in [-\alpha^3 / 32, \alpha^3 / 32]$. -/
theorem norm_saddleDerivCoeff_ofReal_le {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32))
    (k : ℕ) : ‖saddleDerivCoeff X μ (τ : ℂ) k‖ ≤ 3 * (k.factorial : ℝ) * (4 / α) ^ k :=
  norm_saddleDerivCoeff_le hX hα hint hbound hmean hsq (norm_ofReal_le_of_mem_Icc hτ) k

/-- For real $\tau \in [-\alpha^3 / 32, \alpha^3 / 32]$ and all $k \in \mathbb{N}$,
`saddleDerivCoeff X μ (τ : ℂ) k` is real. -/
theorem im_saddleDerivCoeff_ofReal {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) (k : ℕ) :
    (saddleDerivCoeff X μ (τ : ℂ) k).im = 0 := by
  have hα3 := (alpha_pow_three_lt hX hα hint hbound hsq).2
  have hs_eq := saddlePoint_ofReal_eq_re hX hα hint hbound hmean hsq hτ
  have hs_abs : |(saddlePoint X μ (τ : ℂ)).re| ≤ α ^ 3 / 16 := by
    have h := norm_saddlePoint_le hX hα hint hbound hmean hsq (norm_ofReal_le_of_mem_Icc hτ)
    rwa [hs_eq, norm_real, Real.norm_eq_abs] at h
  rw [saddleDerivCoeff_def, hs_eq, iteratedDeriv_complexCGF_ofReal_eq_cgf hX hint hbound k
    (abs_lt.mp (by linarith)), ofReal_im]

/-- For real $\tau \in [-\alpha^3 / 32, \alpha^3 / 32]$, $\rho_2(\tau)$ is real and in
$[1 / 2, 3 / 2]$. -/
theorem im_saddleDerivCoeff_two_ofReal_and_re_mem_Icc {τ : ℝ}
    (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    (saddleDerivCoeff X μ (τ : ℂ) 2).im = 0 ∧ (1 / 2 ≤ (saddleDerivCoeff X μ (τ : ℂ) 2).re ∧
      (saddleDerivCoeff X μ (τ : ℂ) 2).re ≤ 3 / 2) :=
  iteratedDeriv_two_complexCGF_saddlePoint_ofReal hX hα hint hbound hmean hsq hτ

/-- For $\|\tau\| \le \alpha^3 / 32$ and $|t| \le \alpha^3 / 16$, $z_0(\tau) + i t$ lies in
`Metric.closedBall 0 (α / 2)`. -/
theorem saddlePoint_add_I_mul_mem_closedBall {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) {t : ℝ}
    (ht : |t| ≤ α ^ 3 / 16) :
    saddlePoint X μ τ + Complex.I * (t : ℂ) ∈ Metric.closedBall (0 : ℂ) (α / 2) := by
  have hα3 := (alpha_pow_three_lt hX hα hint hbound hsq).2
  have hz₀ := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
  rw [mem_closedBall, dist_zero_right]; have htri := norm_add_le (saddlePoint X μ τ) (I * (t : ℂ))
  rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs] at htri; linarith

/-- Vertical Taylor decomposition of $K(z_0(\tau) + i t) - \tau (z_0(\tau) + i t)$ for
$\|\tau\| \le \alpha^3 / 32$ and $|t| \le \alpha^3 / 16$. -/
theorem complexCGF_saddlePoint_add_I_mul_sub_eq {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) {t : ℝ}
    (ht : |t| ≤ α ^ 3 / 16) :
    complexCGF X μ (saddlePoint X μ τ + Complex.I * (t : ℂ)) -
        τ * (saddlePoint X μ τ + Complex.I * (t : ℂ)) =
      -τ ^ 2 / 2 + τ ^ 3 * cramerSeries X μ τ + saddleQuadraticSeries X μ τ t := by
  have hα3 := (alpha_pow_three_lt hX hα hint hbound hsq).2
  have hz : saddlePoint X μ τ + I * (t : ℂ) ∈ ball (saddlePoint X μ τ) (α / 4) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_eq_abs]; linarith
  have hsum := (hasSum_complexCGF_sub_saddlePoint hX hα hint hbound hmean hsq hτ hz).congr_fun
    fun k ↦ by rw [← saddleDerivCoeff_def, add_sub_cancel_left, div_mul_eq_mul_div]
  rw [saddleQuadraticSeries_def, hsum.tsum_eq, complexCGF_saddlePoint_sub_mul_eq hX hα hint hbound
    hmean hsq τ]; ring

/-- Exponential factorization of $\exp(n (K(z_0(\tau) + i t) - \tau (z_0(\tau) + i t)))$. -/
theorem exp_mul_complexCGF_saddlePoint_add_I_mul_sub_eq {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) {t : ℝ}
    (ht : |t| ≤ α ^ 3 / 16) (n : ℕ) :
    Complex.exp ((n : ℂ) * (complexCGF X μ (saddlePoint X μ τ + Complex.I * (t : ℂ)) -
        τ * (saddlePoint X μ τ + Complex.I * (t : ℂ)))) =
      Complex.exp ((n : ℂ) * (-τ ^ 2 / 2 + τ ^ 3 * cramerSeries X μ τ)) *
        Complex.exp ((n : ℂ) * saddleQuadraticSeries X μ τ t) := by
  rw [complexCGF_saddlePoint_add_I_mul_sub_eq hX hα hint hbound hmean hsq hτ ht, mul_add,
    Complex.exp_add]

private lemma norm_saddleTerm_le {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) (t : ℝ) (k : ℕ) :
    ‖saddleDerivCoeff X μ τ k * (I * (t : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤ 3 * (4 * |t| / α) ^ k := by
  have hkf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hcoeff := norm_saddleDerivCoeff_le hX hα hint hbound hmean hsq hτ k
  rw [norm_div, norm_mul, norm_pow, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity))
    hkf.le).trans_eq ?_
  rw [show 3 * (k.factorial : ℝ) * (4 / α) ^ k * |t| ^ k / (k.factorial : ℝ) = 3 * ((4 / α) ^ k *
    |t| ^ k) by field_simp [hkf.ne'], ← mul_pow]; ring_nf
private lemma summable_norm_saddleTerm {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) {t : ℝ} (ht : |t| < α / 4) :
    Summable (fun k : ℕ ↦ ‖saddleDerivCoeff X μ τ k * (I * (t : ℂ)) ^ k / (k.factorial : ℂ)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_saddleTerm_le hX hα hint hbound hmean hsq hτ t)
    ((summable_geometric_of_lt_one (by positivity) (by rw [div_lt_one hα]; linarith)).mul_left 3)

/-- Decomposition of `saddleQuadraticSeries X μ τ t` into quadratic, cubic, and quartic-tail parts.
-/
theorem saddleQuadraticSeries_eq_add_saddleQuarticRem {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) {t : ℝ}
    (ht : |t| ≤ α ^ 3 / 16) :
    saddleQuadraticSeries X μ τ t = -saddleDerivCoeff X μ τ 2 * (t : ℂ) ^ 2 / 2 +
      saddleDerivCoeff X μ τ 3 * (Complex.I * (t : ℂ)) ^ 3 / 6 + saddleQuarticRem X μ τ t := by
  have hα3 := (alpha_pow_three_lt hX hα hint hbound hsq).2
  have hsum := ((summable_norm_saddleTerm hX hα hint hbound hmean hsq hτ
    (by linarith : |t| < α / 4)).comp_injective (add_left_injective 2)).of_norm
  rw [saddleQuadraticSeries_def, ← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ,
    Finset.sum_range_one, saddleQuarticRem_def]
  have hI2 : (I * (t : ℂ)) ^ 2 = -(t : ℂ) ^ 2 := by rw [mul_pow, I_sq, neg_one_mul]
  simp only [zero_add, show 1 + 2 = 3 from rfl, show ∀ k : ℕ, k + 2 + 2 = k + 4 from fun _ ↦
    by omega]; norm_num [Nat.factorial, hI2]

private lemma norm_tsum_saddleTerm_shift_le {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) {t : ℝ}
    (ht : |t| ≤ α ^ 3 / 80) (m : ℕ) :
    ‖∑' k : ℕ, saddleDerivCoeff X μ τ (k + m) * (I * (t : ℂ)) ^ (k + m) / ((k + m).factorial : ℂ)‖ ≤
      (60 / 19 : ℝ) * (4 * |t| / α) ^ m := by
  have hα3 := (alpha_pow_three_lt hX hα hint hbound hsq).2
  set q : ℝ := 4 * |t| / α; have hq0 : 0 ≤ q := by positivity
  have hq20 : q ≤ 1 / 20 := by dsimp only [q]; rw [div_le_iff₀ hα]; nlinarith [sq_nonneg α]
  have hq1 : q < 1 := by linarith
  have hsum := (summable_norm_saddleTerm hX hα hint hbound hmean hsq hτ
    (by linarith : |t| < α / 4)).comp_injective (add_left_injective m)
  have h1 := (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum (fun k ↦ (norm_saddleTerm_le hX
    hα hint hbound hmean hsq hτ t (k + m)).trans_eq (by dsimp only [q]; rw [pow_add]; ring))
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (3 * q ^ m)))
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1] at h1
  exact (h1.trans
    (by gcongr; linarith : 3 * q ^ m * (1 - q)⁻¹ ≤ 3 * q ^ m * (19 / 20 : ℝ)⁻¹)).trans_eq (by ring)

/-- Quartic geometric-series bound $\|v(t)\| \le 810\,\alpha^{-4} t^4$ on $\|\tau\| \le \alpha^3/32$
and $|t| \le \alpha^3 / 80$. -/
theorem norm_saddleQuarticRem_le {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) {t : ℝ} (ht : |t| ≤ α ^ 3 / 80) :
    ‖saddleQuarticRem X μ τ t‖ ≤ 810 * α⁻¹ ^ 4 * t ^ 4 := by
  rw [saddleQuarticRem_def]
  refine (norm_tsum_saddleTerm_shift_le hX hα hint hbound hmean hsq hτ ht 4).trans ?_
  rw [show (60 / 19 : ℝ) * (4 * |t| / α) ^ 4 = (15360 / 19 : ℝ) * (α⁻¹ ^ 4 * t ^ 4) by
    rw [div_pow, mul_pow, show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs, div_eq_mul_inv, inv_pow]
    ring]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (15360 / 19 : ℝ) ≤ 810)
    (by positivity)).trans_eq (by ring)

/-- Quadratic upper bound $\mathrm{Re}(\mathrm{saddleQuadraticSeries}\,X\,\mu\,\tau\,t) \le
-t^2 / 8$ for real $\tau \in [-\alpha^3 / 32, \alpha^3 / 32]$ and $|t| \le \alpha^3 / 80$. -/
theorem re_saddleQuadraticSeries_le {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) {t : ℝ}
    (ht : |t| ≤ α ^ 3 / 80) :
    (saddleQuadraticSeries X μ (τ : ℂ) t).re ≤ -(t ^ 2 / 8) := by
  obtain ⟨hα1, hα3⟩ := alpha_pow_three_lt hX hα hint hbound hsq
  have hτ_norm := norm_ofReal_le_of_mem_Icc hτ; set ρ := saddleDerivCoeff X μ (τ : ℂ)
  obtain ⟨him2, hre2_lo, _⟩ := im_saddleDerivCoeff_two_ofReal_and_re_mem_Icc hX hα hint hbound
    hmean hsq hτ
  have hsum2 := ((summable_norm_saddleTerm hX hα hint hbound hmean hsq hτ_norm
    (by linarith : |t| < α / 4)).comp_injective (add_left_injective 2)).of_norm
  rw [saddleQuadraticSeries_def, ← hsum2.sum_add_tsum_nat_add 4, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_add, show 1 + 2 = 3 from rfl, show 2 + 2 = 4 from rfl, show 3 + 2 = 5 from rfl,
    show ∀ k : ℕ, k + 4 + 2 = k + 6 from fun _ ↦ by omega, add_re]
  have h2_re : (ρ 2 * (I * (t : ℂ)) ^ 2 / ((2 : ℕ).factorial : ℂ)).re ≤ -(t ^ 2 / 4) := by
    have hc2 : ρ 2 = ((ρ 2).re : ℂ) := Complex.ext rfl him2
    have heq : ρ 2 * (I * (t : ℂ)) ^ 2 / ((2 : ℕ).factorial : ℂ) =
        ((-(ρ 2).re * t ^ 2 / 2 : ℝ) : ℂ) := by
      (conv_lhs => rw [hc2]); rw [mul_pow, I_sq, show ((2 : ℕ).factorial : ℂ) = 2 from rfl]
      push_cast; ring
    rw [heq, ofReal_re]; nlinarith [sq_nonneg t]
  have h3_re : (ρ 3 * (I * (t : ℂ)) ^ 3 / ((3 : ℕ).factorial : ℂ)).re = 0 := by
    simpa only [ofReal_natCast] using re_div_real_mul_I_pow_odd (im_saddleDerivCoeff_ofReal hX hα
      hint hbound hmean hsq hτ 3) t ((3 : ℕ).factorial) 1
  have h5_re : (ρ 5 * (I * (t : ℂ)) ^ 5 / ((5 : ℕ).factorial : ℂ)).re = 0 := by
    simpa only [ofReal_natCast] using re_div_real_mul_I_pow_odd (im_saddleDerivCoeff_ofReal hX hα
      hint hbound hmean hsq hτ 5) t ((5 : ℕ).factorial) 2
  set q : ℝ := 4 * |t| / α; have hq0 : 0 ≤ q := by positivity
  have hqα : q * α = 4 * |t| := div_mul_cancel₀ _ hα.ne'
  have h80t : 80 * |t| ≤ α ^ 2 := by nlinarith [sq_nonneg α]
  have h5q2 : 5 * q ^ 2 ≤ |t| := by
    have hmul : 5 * (q * α) ^ 2 ≤ α ^ 2 * |t| := by rw [hqα]; nlinarith [abs_nonneg t]
    nlinarith [pow_pos hα 2, show 5 * (q * α) ^ 2 = α ^ 2 * (5 * q ^ 2) by ring]
  have hq4_le : q ^ 4 ≤ t ^ 2 / 25 :=
    (by have hsq := pow_le_pow_left₀ (by positivity) h5q2 2; rw [sq_abs] at hsq; linarith)
  have hq2_400 : q ^ 2 ≤ 1 / 400 := by
    have hq20 : 20 * q ≤ 1 := (by nlinarith); nlinarith [pow_le_pow_left₀ (by positivity) hq20 2]
  have h4_re : (ρ 4 * (I * (t : ℂ)) ^ 4 / ((4 : ℕ).factorial : ℂ)).re ≤ 3 * (t ^ 2 / 25) :=
    (re_le_norm _).trans ((norm_saddleTerm_le hX hα hint hbound hmean hsq hτ_norm t 4).trans
    (mul_le_mul_of_nonneg_left hq4_le (by positivity)))
  have h6 := (re_le_norm _).trans (norm_tsum_saddleTerm_shift_le hX hα hint hbound hmean hsq
    hτ_norm ht 6)
  have hq6 : q ^ 6 ≤ (1 / 400 : ℝ) * (t ^ 2 / 25) := (show q ^ 6 = q ^ 2 * q ^ 4 by ring) ▸
    mul_le_mul hq2_400 hq4_le (by positivity) (by positivity)
  linarith [sq_nonneg t]

private lemma continuousOn_exp_mul_saddleQuadraticSeries {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32)
    (n : ℕ) {r : ℝ} (hr : r ≤ α ^ 3 / 16) :
    ContinuousOn (fun t : ℝ ↦ exp ((n : ℂ) * saddleQuadraticSeries X μ τ t)) (Icc (-r) r) := by
  have hA := (analyticOnNhd_complexCGF_closedBall hX hα hint hbound).continuousOn
  have hpath : Continuous (fun t : ℝ ↦ saddlePoint X μ τ + I * (t : ℂ)) := continuous_const.add
    (continuous_const.mul continuous_ofReal)
  have hmaps : MapsTo (fun t : ℝ ↦ saddlePoint X μ τ + I * (t : ℂ)) (Icc (-r) r) (closedBall 0
    (α / 2)) := fun _ ht ↦ saddlePoint_add_I_mul_mem_closedBall hX hα hint hbound hmean hsq hτ
    ((abs_le.mpr ht).trans hr)
  have hcont : ContinuousOn (fun t : ℝ ↦ (complexCGF X μ (saddlePoint X μ τ + I * (t : ℂ)) - τ *
    (saddlePoint X μ τ + I * (t : ℂ))) - (-τ ^ 2 / 2 + τ ^ 3 * cramerSeries X μ τ)) (Icc (-r) r) :=
    ((hA.comp hpath.continuousOn hmaps).sub (continuous_const.mul hpath).continuousOn).sub
    continuousOn_const
  refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (hcont.congr fun t ht ↦
    ?_))
  dsimp only
  rw [complexCGF_saddlePoint_add_I_mul_sub_eq hX hα hint hbound hmean hsq hτ ((abs_le.mpr ht).trans
    hr)]; ring

/-- Gaussian tail bound on $\{t \in [-\varepsilon, \varepsilon] : t_n \le |t|\}$ for $n \ge 2$,
$\tau \in [-\alpha^3 / 32, \alpha^3 / 32]$, and $0 < \varepsilon \le \alpha^3 / 80$. -/
theorem setIntegral_norm_exp_saddleQuadraticSeries_tail_le {n : ℕ} (hn : 2 ≤ n)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ α ^ 3 / 80) :
    (∫ t in {t ∈ Set.Icc (-ε) ε | saddleCutoff n ≤ |t|},
        ‖Complex.exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t)‖) ≤
      2 * (∫ t in Set.Ioi (saddleCutoff n), Real.exp (-(n : ℝ) * t ^ 2 / 8)) ∧
    2 * (∫ t in Set.Ioi (saddleCutoff n), Real.exp (-(n : ℝ) * t ^ 2 / 8)) ≤
      2 * Real.sqrt (2 * Real.pi) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc_pos : 0 < (n : ℝ) / 8 := by positivity
  have hg_int : Integrable (fun t : ℝ ↦ Real.exp (-(n : ℝ) * t ^ 2 / 8)) :=
    (integrable_exp_neg_mul_sq hc_pos).congr (ae_of_all _ fun _ ↦ by ring_nf)
  have hf_cont := (continuousOn_exp_mul_saddleQuadraticSeries hX hα hint hbound hmean hsq
    (norm_ofReal_le_of_mem_Icc hτ) n (by linarith : ε ≤ α ^ 3 / 16)).norm
  refine ⟨?_, ?_⟩
  · refine (setIntegral_mono_on ((hf_cont.integrableOn_Icc).mono_set fun _ ht ↦ (mem_sep_iff.mp
      ht).1) hg_int.integrableOn (measurableSet_Icc.inter (measurableSet_Ici.preimage
      continuous_abs.measurable)) fun t ht ↦ ?_).trans ((setIntegral_mono_set hg_int.integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall fun _ ht ↦ (mem_sep_iff.mp
      ht).2)).trans_eq (setIntegral_abs_even_eq hg_int (fun _ ↦ by ring_nf) (saddleCutoff_pos
      hn)).1)
    rw [norm_exp, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    have hre := re_saddleQuadraticSeries_le hX hα hint hbound hmean hsq hτ ((abs_le.mpr
      (mem_sep_iff.mp ht).1).trans hε)
    exact Real.exp_le_exp.mpr (by nlinarith)
  · have htail := integral_Ioi_exp_neg_mul_sq_le hc_pos (saddleCutoff_nonneg n)
    simp_rw [show ∀ t : ℝ, Real.exp (-((n : ℝ) / 8) * t ^ 2) = Real.exp (-(n : ℝ) * t ^ 2 / 8) from
      fun _ ↦ by ring_nf] at htail
    have hexp_cut : Real.exp (-(n : ℝ) * saddleCutoff n ^ 2 / 8) = (n : ℝ)⁻¹ := by
      rw [saddleCutoff_sq (by omega), show -(n : ℝ) * (8 * Real.log (n : ℝ) / (n : ℝ)) / 8 =
        -Real.log (n : ℝ) by field_simp, Real.exp_neg, Real.exp_log hn_pos]
    have hsqrt_c : 2 * √((n : ℝ) / 8) = √(n : ℝ) / √2 := by
      rw [Real.sqrt_div hn_pos.le, show √8 = 2 * √2 by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq zero_le_two]]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    refine (mul_le_mul_of_nonneg_left htail zero_le_two).trans_eq ?_
    have : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos; have : 0 < √2 := Real.sqrt_pos.mpr two_pos
    rw [hexp_cut, hsqrt_c, rpow_three_halves hn_pos, Real.sqrt_mul zero_le_two]; field_simp

/-- Interval-integral truncation from $[-\varepsilon, \varepsilon]$ to
$[-\min(t_n, \varepsilon), \min(t_n, \varepsilon)]$ for $n \ge 2$ and $\varepsilon \le \alpha^3/80$.
-/
theorem norm_intervalIntegral_exp_saddleQuadraticSeries_sub_min_le {n : ℕ} (hn : 2 ≤ n)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) {ε : ℝ} (hε : ε ≤ α ^ 3 / 80) :
    ‖(∫ t in -ε..ε, Complex.exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t)) -
        (∫ t in -(min (saddleCutoff n) ε)..(min (saddleCutoff n) ε),
          Complex.exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t))‖ ≤
      2 * Real.sqrt (2 * Real.pi) / (n : ℝ) ^ (3 / 2 : ℝ) := by
  by_cases hle : ε ≤ saddleCutoff n
  · rw [min_eq_right hle, sub_self, norm_zero]; positivity
  · push Not at hle; rw [min_eq_left hle.le]
    have hε_pos : 0 < ε := (saddleCutoff_pos hn).trans hle
    have hr_nn : 0 ≤ saddleCutoff n := saddleCutoff_nonneg n
    have hf_cont := continuousOn_exp_mul_saddleQuadraticSeries hX hα hint hbound hmean hsq
      (norm_ofReal_le_of_mem_Icc hτ) n (by linarith : ε ≤ α ^ 3 / 16)
    have htail := setIntegral_norm_exp_saddleQuadraticSeries_tail_le hX hα hint hbound hmean hsq hn
      hτ hε_pos hε
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le
      (by linarith), ← setIntegral_sdiff measurableSet_Ioc (hf_cont.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) (Ioc_subset_Ioc (by linarith) hle.le)]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_set
      ((hf_cont.norm.integrableOn_Icc).mono_set fun _ ht ↦ (mem_sep_iff.mp ht).1) (ae_of_all _ fun
      _ ↦ norm_nonneg _) (Eventually.of_forall fun t ht ↦ ?_)).trans (htail.1.trans htail.2))
    obtain ⟨ht1, ht2⟩ := ht; simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht1 ht2
    exact ⟨⟨ht1.1.le, ht1.2⟩, le_abs.mpr (ht2.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl
      h.le))⟩

/-- Quartic remainder bound on $|t| \le t_n$ when $(80 / \alpha^3)^4 \le n$. -/
theorem norm_mul_saddleQuarticRem_le {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) {n : ℕ}
    (hn : (80 / α ^ 3) ^ 4 ≤ (n : ℝ)) {t : ℝ} (ht : |t| ≤ saddleCutoff n) :
    ‖(n : ℂ) * saddleQuarticRem X μ τ t‖ ≤ 51840 * α⁻¹ ^ 4 * (Real.log n) ^ 2 / (n : ℝ) ∧
      ‖(n : ℂ) * saddleQuarticRem X μ τ t‖ ≤ 7 := by
  obtain ⟨hn4, _, hcut, hb1, _⟩ := log_and_cutoff_bounds_of_pow_four_le hα (alpha_pow_three_lt hX
    hα hint hbound hsq).1 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq_t : t ^ 2 ≤ 8 * Real.log (n : ℝ) / (n : ℝ) := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht 2; rwa [sq_abs, saddleCutoff_sq (by omega)] at h
  have ht4 : t ^ 4 ≤ 64 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := (show t ^ 4 = (t ^ 2) ^ 2
    by ring) ▸ (pow_le_pow_left₀ (sq_nonneg t) hsq_t 2).trans_eq (by ring)
  have h1 : ‖(n : ℂ) * saddleQuarticRem X μ τ t‖ ≤
      51840 * α⁻¹ ^ 4 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left ((norm_saddleQuarticRem_le hX hα hint hbound hmean hsq hτ
      (ht.trans hcut)).trans (mul_le_mul_of_nonneg_left ht4 (by positivity))) hn_pos.le).trans_eq
      (by field_simp; ring)
  exact ⟨h1, h1.trans (by rw [mul_assoc 51840, mul_div_assoc]; linarith [hb1])⟩

/-- Cubic saddle-point term bound on $|t| \le t_n$ when $(80 / \alpha^3)^4 \le n$. -/
theorem norm_mul_saddleDerivCoeff_three_le {τ : ℂ} (hτ : ‖τ‖ ≤ α ^ 3 / 32) {n : ℕ}
    (hn : (80 / α ^ 3) ^ 4 ≤ (n : ℝ)) {t : ℝ} (ht : |t| ≤ saddleCutoff n) :
    ‖(n : ℂ) * saddleDerivCoeff X μ τ 3 * (Complex.I * (t : ℂ)) ^ 3 / 6‖ ≤
        32 * α⁻¹ ^ 3 * (Real.log n) ^ (3 / 2 : ℝ) / Real.sqrt n ∧
      ‖(n : ℂ) * saddleDerivCoeff X μ τ 3 * (Complex.I * (t : ℂ)) ^ 3 / 6‖ ≤ 7 := by
  obtain ⟨hα1, hα3⟩ := alpha_pow_three_lt hX hα hint hbound hsq
  obtain ⟨hn4, hlog1, _, _, hb2⟩ := log_and_cutoff_bounds_of_pow_four_le hα hα1 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set L : ℝ := Real.log (n : ℝ); have hL_pos : 0 < L := by linarith
  have hρ3 : ‖saddleDerivCoeff X μ τ 3‖ ≤ 8 * α⁻¹ ^ 3 := by
    have hz₀ := norm_saddlePoint_le hX hα hint hbound hmean hsq hτ
    simpa [saddleDerivCoeff_def, div_eq_mul_inv, inv_pow] using
      norm_iteratedDeriv_three_complexCGF_le hX hα hint hbound (by linarith)
  have hsqrt8 : √8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  have ht2 : |t| ^ 2 ≤ 8 * L / (n : ℝ) := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht 2; rwa [saddleCutoff_sq (by omega)] at h
  have ht3 : |t| ^ 3 ≤ 24 * L ^ (3 / 2 : ℝ) / ((n : ℝ) * √(n : ℝ)) := by
    calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
      _ ≤ (8 * L / (n : ℝ)) * saddleCutoff n := mul_le_mul ht2 ht (abs_nonneg t) (by positivity)
      _ = 8 * √8 * L ^ (3 / 2 : ℝ) / ((n : ℝ) * √(n : ℝ)) := by
          rw [rpow_three_halves hL_pos, saddleCutoff_def, Real.sqrt_mul (by positivity)]; ring
      _ ≤ 24 * L ^ (3 / 2 : ℝ) / ((n : ℝ) * √(n : ℝ)) := by gcongr; linarith
  have h1 : ‖(n : ℂ) * saddleDerivCoeff X μ τ 3 * (I * (t : ℂ)) ^ 3 / 6‖ ≤
      32 * α⁻¹ ^ 3 * L ^ (3 / 2 : ℝ) / √(n : ℝ) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_mul, norm_I, one_mul,
      norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    have : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    exact (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hρ3 hn_pos.le) ht3
      (by positivity) (by positivity)) (by positivity : (0 : ℝ) ≤ 6)).trans_eq
      (by field_simp; ring)
  exact ⟨h1, h1.trans (by rw [mul_assoc 32, mul_div_assoc]; linarith [hb2])⟩

/-- Two-sided Gaussian tail bound $\int_{|t| > t_n} e^{-n \rho_2(\tau) t^2 / 2}\,dt \le
\frac{2 \sqrt{\pi}}{\sqrt{n}} n^{-2}$. -/
theorem setIntegral_exp_saddleDerivCoeff_two_tail_le {n : ℕ} (hn : 2 ≤ n)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    (∫ t in {t : ℝ | saddleCutoff n < |t|},
        Real.exp (-(n : ℝ) * (saddleDerivCoeff X μ (τ : ℂ) 2).re * t ^ 2 / 2)) ≤
      2 * Real.sqrt Real.pi / Real.sqrt n * ((n : ℝ)⁻¹) ^ 2 := by
  obtain ⟨_, hρ_lo, _⟩ := im_saddleDerivCoeff_two_ofReal_and_re_mem_Icc hX hα hint hbound hmean hsq
    hτ
  set ρ₂ : ℝ := (saddleDerivCoeff X μ (τ : ℂ) 2).re
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc_pos : 0 < (n : ℝ) * ρ₂ / 2 := by nlinarith
  have hg_int : Integrable (fun t : ℝ ↦ Real.exp (-(n : ℝ) * ρ₂ * t ^ 2 / 2)) :=
    (integrable_exp_neg_mul_sq hc_pos).congr (ae_of_all _ fun _ ↦ by ring_nf)
  rw [(setIntegral_abs_even_eq hg_int (fun _ ↦ by ring_nf) (saddleCutoff_pos hn)).2]
  have htail := integral_Ioi_exp_neg_mul_sq_le hc_pos (saddleCutoff_nonneg n)
  simp_rw [show ∀ t : ℝ, Real.exp (-((n : ℝ) * ρ₂ / 2) * t ^ 2) = Real.exp (-(n : ℝ) * ρ₂ * t ^ 2 /
    2) from fun _ ↦ by ring_nf] at htail
  have hden : √(n : ℝ) ≤ 2 * √((n : ℝ) * ρ₂ / 2) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith⟩
  have hexp_le : Real.exp (-(n : ℝ) * ρ₂ * saddleCutoff n ^ 2 / 2) ≤ ((n : ℝ)⁻¹) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hexp_arg : -(n : ℝ) * ρ₂ * saddleCutoff n ^ 2 / 2 ≤ -2 * Real.log (n : ℝ) := by
      rw [saddleCutoff_sq (by omega), show -(n : ℝ) * ρ₂ * (8 * Real.log (n : ℝ) / (n : ℝ)) / 2 =
        -4 * ρ₂ * Real.log (n : ℝ) by field_simp; ring]
      nlinarith [Real.log_nonneg hn1]
    exact (Real.exp_le_exp.mpr hexp_arg).trans_eq (by
      rw [show -2 * Real.log (n : ℝ) = -(Real.log ((n : ℝ) ^ 2)) by rw [Real.log_pow]; norm_num,
        Real.exp_neg, Real.exp_log (pow_pos hn_pos 2), inv_pow])
  refine (mul_le_mul_of_nonneg_left htail zero_le_two).trans ((by gcongr :
    2 * (√π / (2 * √((n : ℝ) * ρ₂ / 2)) *
      Real.exp (-(n : ℝ) * ρ₂ * saddleCutoff n ^ 2 / 2)) ≤
    2 * (√π / √(n : ℝ) * ((n : ℝ)⁻¹) ^ 2)).trans_eq (by ring))

/-- Full-line Gaussian integral identity $\int_{\mathbb{R}} e^{-n \rho_2(\tau) t^2 / 2}\,dt =
\frac{\sqrt{2 \pi}}{\sqrt{n}} e^{-\mathrm{Re}\,\mu(\tau)}$. -/
theorem integral_exp_saddleDerivCoeff_two_eq {n : ℕ} (hn : 1 ≤ n)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    (∫ t : ℝ, Real.exp (-(n : ℝ) * (saddleDerivCoeff X μ (τ : ℂ) 2).re * t ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) / Real.sqrt n * Real.exp (-(richterMu X μ (τ : ℂ)).re) := by
  obtain ⟨_, hρ_lo, _⟩ := im_saddleDerivCoeff_two_ofReal_and_re_mem_Icc hX hα hint hbound hmean hsq
    hτ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set ρ₂ : ℝ := (saddleDerivCoeff X μ (τ : ℂ) 2).re; have hρ_pos : 0 < ρ₂ := by linarith
  rw [show (fun t : ℝ ↦ Real.exp (-(n : ℝ) * ρ₂ * t ^ 2 / 2)) =
      fun t : ℝ ↦ Real.exp (-((n : ℝ) * ρ₂ / 2) * t ^ 2) from funext fun _ ↦ by ring_nf,
    integral_gaussian ((n : ℝ) * ρ₂ / 2),
    show π / ((n : ℝ) * ρ₂ / 2) = (2 * π) / ((n : ℝ) * ρ₂) by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_mul hn_pos.le,
    ← one_div_sqrt_re_iteratedDeriv_two_eq_exp_neg_re_richterMu hX hα hint hbound hmean hsq hτ]
  dsimp only [ρ₂]; rw [← saddleDerivCoeff_def]; have : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have : 0 < √(saddleDerivCoeff X μ (τ : ℂ) 2).re := Real.sqrt_pos.mpr hρ_pos; field_simp

/-- Asymptotic evaluation of the truncated saddle-point integral on $[-t_n, t_n]$. -/
theorem norm_intervalIntegral_exp_saddleQuadraticSeries_cutoff_sub_le {n : ℕ}
    (hn : (80 / α ^ 3) ^ 4 ≤ (n : ℝ)) {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    ‖(∫ t in -(saddleCutoff n)..(saddleCutoff n),
          Complex.exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t)) -
        ((∫ t in -(saddleCutoff n)..(saddleCutoff n),
          Real.exp (-(n : ℝ) * (saddleDerivCoeff X μ (τ : ℂ) 2).re * t ^ 2 / 2) : ℝ) : ℂ)‖ ≤
      (3 * 10 ^ 14 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) *
        ∫ t in -(saddleCutoff n)..(saddleCutoff n),
          Real.exp (-(n : ℝ) * (saddleDerivCoeff X μ (τ : ℂ) 2).re * t ^ 2 / 2) := by
  have hα1 := (alpha_pow_three_lt hX hα hint hbound hsq).1
  obtain ⟨hn4, hlog1, hcut, _, _⟩ := log_and_cutoff_bounds_of_pow_four_le hα hα1 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hτ_norm := norm_ofReal_le_of_mem_Icc hτ; set L : ℝ := Real.log (n : ℝ)
  set ρ := saddleDerivCoeff X μ (τ : ℂ); set ρ₂ : ℝ := (ρ 2).re; set r : ℝ := saddleCutoff n
  obtain ⟨him2, _, _⟩ := im_saddleDerivCoeff_two_ofReal_and_re_mem_Icc hX hα hint hbound hmean hsq
    hτ
  set a : ℝ → ℂ := fun t ↦ (n : ℂ) * ρ 3 * (I * (t : ℂ)) ^ 3 / 6
  set b : ℝ → ℂ := fun t ↦ (n : ℂ) * saddleQuarticRem X μ (τ : ℂ) t
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(n : ℝ) * ρ₂ * t ^ 2 / 2)
  have hlin_int : ∫ t in -r..r, ((g t : ℝ) : ℂ) * (1 + a t) = ((∫ t in -r..r, g t : ℝ) : ℂ) := by
    have hpt : ∀ t : ℝ, ((g t : ℝ) : ℂ) * a t =
        ((n : ℂ) * ρ 3 * (-I) / 6) * ((t ^ 3 * g t : ℝ) : ℂ) := fun t ↦ by
      dsimp only [a]; rw [mul_pow, show I ^ 3 = -I by rw [pow_succ, I_sq, neg_one_mul]]
      push_cast; ring
    have hzero : ∫ t in -r..r, t ^ 3 * g t = 0 := by
      simp_rw [g, show ∀ t : ℝ, -(n : ℝ) * ρ₂ * t ^ 2 / 2 = -((n : ℝ) * ρ₂ / 2) * t ^ 2 from fun _
        ↦ by ring]; exact intervalIntegral_cubic_mul_exp_eq_zero r ((n : ℝ) * ρ₂ / 2)
    simp_rw [mul_add, mul_one]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_ofReal]
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hzero,
      ofReal_zero, mul_zero, add_zero]
  have hi_u : IntervalIntegrable
      (fun t : ℝ ↦ exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t)) volume (-r) r := by
    refine (continuousOn_exp_mul_saddleQuadraticSeries hX hα hint hbound hmean hsq hτ_norm n
      (by linarith [hcut, pow_pos hα 3] : r ≤ α ^ 3 / 16)).mono ?_ |>.intervalIntegrable
    rw [uIcc_of_le (by linarith [saddleCutoff_nonneg n])]
  rw [← hlin_int, ← intervalIntegral.integral_sub hi_u (Continuous.intervalIntegrable (by fun_prop)
    _ _), ← intervalIntegral.integral_const_mul]
  set U : ℝ := α⁻¹ ^ 6 * L ^ 3 / (n : ℝ)
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith [saddleCutoff_nonneg n])
    (ae_of_all _ fun t ht ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have ht_abs : |t| ≤ r := abs_le.mpr ⟨ht.1.le, ht.2⟩
  have hexp_eq : exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t) =
      ((g t : ℝ) : ℂ) * exp (a t + b t) := by
    have hc2 : ρ 2 = (ρ₂ : ℂ) := Complex.ext rfl him2
    rw [saddleQuadraticSeries_eq_add_saddleQuarticRem hX hα hint hbound hmean hsq hτ_norm
      (by linarith [hcut, pow_pos hα 3]), show (n : ℂ) * (-ρ 2 * (t : ℂ) ^ 2 / 2 + ρ 3 *
      (I * (t : ℂ)) ^ 3 / 6 + saddleQuarticRem X μ (τ : ℂ) t) = ((-(n : ℝ) * ρ₂ * t ^ 2 / 2 : ℝ) :
      ℂ) + (a t + b t)
      by dsimp only [a, b]; rw [hc2]; push_cast; ring, Complex.exp_add, ofReal_exp]
  rw [hexp_eq, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  obtain ⟨hb_est, hb_7⟩ := norm_mul_saddleQuarticRem_le hX hα hint hbound hmean hsq hτ_norm hn
    ht_abs
  obtain ⟨ha_est, ha_7⟩ := norm_mul_saddleDerivCoeff_three_le hX hα hint hbound hmean hsq hτ_norm
    hn ht_abs
  change ‖b t‖ ≤ _ at hb_est hb_7; change ‖a t‖ ≤ _ at ha_est ha_7
  set x : ℂ := a t + b t; have hx_14 : ‖x‖ ≤ 14 := (norm_add_le (a t) (b t)).trans (by linarith)
  have hexp14 : Real.exp ‖x‖ ≤ 3 * 10 ^ 8 := (Real.exp_le_exp.mpr
    (by norm_num; exact hx_14 : ‖x‖ ≤ (28 : ℕ) * (1 / 2 : ℝ))).trans ((Real.exp_nat_mul (1 / 2)
    28).trans_le ((pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two 28).trans (by norm_num)))
  have hexp_rem : ‖exp x - (1 + x)‖ ≤ (3 * 10 ^ 8 : ℝ) * ‖x‖ ^ 2 := by
    have h := norm_exp_sub_sum_le_norm_mul_exp x 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [Nat.factorial, sub_eq_add_neg, add_assoc] at h
    exact (show ‖exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖
      by simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h).trans
      ((mul_le_mul_of_nonneg_left hexp14 (sq_nonneg _)).trans_eq (mul_comm _ _))
  have ha_sq : ‖a t‖ ^ 2 ≤ 1024 * U := by
    have hrpow_sq : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 :=
      (by rw [rpow_three_halves (by linarith), mul_pow, Real.sq_sqrt (by linarith)]; ring)
    exact (pow_le_pow_left₀ (norm_nonneg _) ha_est 2).trans_eq
      (by dsimp only [U, L]; rw [div_pow, mul_pow, mul_pow, hrpow_sq, Real.sq_sqrt hn_pos.le]; ring)
  have hb_u : ‖b t‖ ≤ 51840 * U := by
    have h1 : α⁻¹ ^ 4 ≤ α⁻¹ ^ 6 := pow_le_pow_right₀ (one_le_inv₀ hα |>.mpr hα1.le) (by omega)
    have h2 : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
    exact hb_est.trans ((by dsimp only [L] at h2 ⊢; gcongr :
      51840 * α⁻¹ ^ 4 * L ^ 2 / (n : ℝ) ≤ 51840 * α⁻¹ ^ 6 * L ^ 3 / (n : ℝ)).trans_eq
      (by dsimp only [U]; ring))
  have h2ab : ‖x‖ ^ 2 ≤ 2 * ‖a t‖ ^ 2 + 2 * ‖b t‖ ^ 2 := by
    have h := norm_add_le (a t) (b t); nlinarith [sq_nonneg (‖a t‖ - ‖b t‖), norm_nonneg x]
  rw [show exp x - (1 + a t) = (exp x - (1 + x)) + b t by dsimp only [x]; ring]
  nlinarith [norm_add_le (exp x - (1 + x)) (b t), mul_le_mul hb_7 hb_u (norm_nonneg _)
    (by positivity), show (3 * 10 ^ 14 : ℝ) * α⁻¹ ^ 6 * L ^ 3 / (n : ℝ) = (3 * 10 ^ 14 : ℝ) * U
    by dsimp only [U]; ring, (by positivity : 0 ≤ U)]

private lemma exp_neg_richterMu_ofReal {τ : ℝ} (hτ : τ ∈ Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    exp (-richterMu X μ (τ : ℂ)) = ((Real.exp (-(richterMu X μ (τ : ℂ)).re) : ℝ) : ℂ) := by
  have hre : richterMu X μ (τ : ℂ) = ((richterMu X μ (τ : ℂ)).re : ℂ) := Complex.ext rfl
    (im_richterMu_ofReal hX hα hint hbound hmean hsq hτ)
  (conv_lhs => rw [hre]); rw [← ofReal_neg, ← ofReal_exp]

/-- Complex-norm asymptotic approximation of the saddle-point Gaussian integral on
$[-\alpha^3 / 80, \alpha^3 / 80]$. -/
theorem norm_integral_exp_saddleQuadraticSeries_sub_le {n : ℕ} (hn : (80 / α ^ 3) ^ 4 ≤ (n : ℝ))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    ‖((Real.sqrt n / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t in -(α ^ 3 / 80)..(α ^ 3 / 80),
            Complex.exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t)) -
        Complex.exp (-richterMu X μ (τ : ℂ))‖ ≤
      (7 * 10 ^ 14 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) := by
  have hα1 := (alpha_pow_three_lt hX hα hint hbound hsq).1
  obtain ⟨hn4, hlog1, hcut, _, _⟩ := log_and_cutoff_bounds_of_pow_four_le hα hα1 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set ε : ℝ := α ^ 3 / 80; set r : ℝ := saddleCutoff n
  set ρ₂ := (saddleDerivCoeff X μ (τ : ℂ) 2).re; set μ₀ := (richterMu X μ (τ : ℂ)).re
  obtain ⟨_, hρ_lo, _⟩ := im_saddleDerivCoeff_two_ofReal_and_re_mem_Icc hX hα hint hbound hmean hsq
    hτ
  have h1_trunc := norm_intervalIntegral_exp_saddleQuadraticSeries_sub_min_le hX hα hint hbound
    hmean hsq (show 2 ≤ n by omega) hτ (le_refl ε)
  rw [min_eq_left hcut] at h1_trunc
  have h2_cut := norm_intervalIntegral_exp_saddleQuadraticSeries_cutoff_sub_le hX hα hint hbound
    hmean hsq hn hτ
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(n : ℝ) * ρ₂ * t ^ 2 / 2)
  have hg_int : Integrable g := (integrable_exp_neg_mul_sq
    (by nlinarith : 0 < (n : ℝ) * ρ₂ / 2)).congr (ae_of_all _ fun _ ↦ by dsimp only [g]; ring_nf)
  have hg_split : (∫ t in -r..r, g t) + (∫ t in {t : ℝ | r < |t|}, g t) = ∫ t : ℝ, g t := by
    rw [intervalIntegral.integral_of_le (by linarith [saddleCutoff_nonneg n]), ←
      integral_Icc_eq_integral_Ioc, show {t : ℝ | r < |t|} = (Icc (-r) r)ᶜ
      by ext t; simp [← abs_le]]
    exact integral_add_compl measurableSet_Icc hg_int
  have hg_nn : 0 ≤ ∫ t in {t : ℝ | r < |t|}, g t := setIntegral_nonneg (measurableSet_Ioi.preimage
    continuous_abs.measurable) fun _ _ ↦ (Real.exp_pos _).le
  have hg_full := integral_exp_saddleDerivCoeff_two_eq hX hα hint hbound hmean hsq (show 1 ≤ n
    by omega) hτ
  have hg_tail := setIntegral_exp_saddleDerivCoeff_two_tail_le hX hα hint hbound hmean hsq (show 2
    ≤ n by omega) hτ
  have hexp_mu_le : Real.exp (-μ₀) ≤ 2 := by
    dsimp only [μ₀]
    rw [← one_div_sqrt_re_iteratedDeriv_two_eq_exp_neg_re_richterMu hX hα hint hbound hmean hsq hτ,
      ← saddleDerivCoeff_def, div_le_iff₀ (Real.sqrt_pos.mpr (by linarith : 0 < ρ₂))]
    exact (by norm_num : (1 : ℝ) ≤ 2 * (1 / 2)).trans (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by linarith [hρ_lo])) zero_le_two)
  set s : ℝ := √(n : ℝ) / √(2 * π); have hs_pos : 0 < s := by positivity
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hs2pi : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hs_full : s * ∫ t : ℝ, g t = Real.exp (-μ₀) :=
    (by dsimp only [s, g, μ₀]; rw [hg_full]; field_simp)
  set I_full := ∫ t in -ε..ε, exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t)
  set I_cut := ∫ t in -r..r, exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t)
  rw [show (s : ℂ) * I_full - exp (-richterMu X μ (τ : ℂ)) =
      (s : ℂ) * (I_full - I_cut) + (s : ℂ) * (I_cut - ((∫ t in -r..r, g t : ℝ) : ℂ)) -
        ((s * ∫ t in {t : ℝ | r < |t|}, g t : ℝ) : ℂ) by
    rw [exp_neg_richterMu_ofReal hX hα hint hbound hmean hsq hτ, ← hs_full, ← hg_split]
    push_cast; ring]
  refine (norm_add_sub_le _ _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs_pos.le, norm_real, Real.norm_of_nonneg
    (mul_nonneg hs_pos.le hg_nn)]
  set U : ℝ := α⁻¹ ^ 6 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ)
  have h_dom1 : 1 / (n : ℝ) ≤ U := div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_inv₀ hα |>.mpr hα1.le)) (one_le_pow₀ hlog1)) hn_pos.le
  have hp1 : s * ‖I_full - I_cut‖ ≤ 2 * U := (mul_le_mul_of_nonneg_left h1_trunc hs_pos.le).trans
    (by linarith [h_dom1, show s * (2 * √(2 * π) / (n : ℝ) ^ (3 / 2 : ℝ)) = 2 * (1 / (n : ℝ))
      by dsimp only [s]; rw [rpow_three_halves hn_pos]; field_simp])
  have hp2 : s * ‖I_cut - ((∫ t in -r..r, g t : ℝ) : ℂ)‖ ≤ (6 * 10 ^ 14 : ℝ) * U := by
    have hs_g : s * ∫ t in -r..r, g t ≤ 2 := (mul_le_mul_of_nonneg_left (by linarith [hg_split])
      hs_pos.le).trans (hs_full.trans_le hexp_mu_le)
    have h2_u : ‖I_cut - ((∫ t in -r..r, g t : ℝ) : ℂ)‖ ≤ ((3 * 10 ^ 14 : ℝ) * U) * ∫ t in -r..r, g
      t := h2_cut.trans_eq (by dsimp only [U, r, g, ρ₂]; ring)
    nlinarith [mul_le_mul_of_nonneg_left h2_u hs_pos.le, mul_le_mul_of_nonneg_left hs_g (show 0 ≤
      (3 * 10 ^ 14 : ℝ) * U by positivity)]
  have hp3 : s * ∫ t in {t : ℝ | r < |t|}, g t ≤ 2 * U := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hs_le : s ≤ √(n : ℝ) / √π := div_le_div_of_nonneg_left hsn.le (Real.sqrt_pos.mpr pi_pos)
      (Real.sqrt_le_sqrt (by linarith [pi_pos]))
    have h_err3 : (√(n : ℝ) / √π) * (2 * √π / √(n : ℝ) * ((n : ℝ)⁻¹) ^ 2) ≤
        2 * (1 / (n : ℝ)) := by
      have : 0 < √π := Real.sqrt_pos.mpr pi_pos
      rw [show √(n : ℝ) / √π * (2 * √π / √(n : ℝ) * ((n : ℝ)⁻¹) ^ 2) = 2 / (n : ℝ) ^ 2
        by rw [inv_pow]; field_simp]
      exact (div_le_div_of_nonneg_left zero_le_two hn_pos (by nlinarith)).trans_eq (by ring)
    exact (mul_le_mul hs_le hg_tail hg_nn (by positivity)).trans (h_err3.trans (by linarith))
  linarith [show (7 * 10 ^ 14 : ℝ) * α⁻¹ ^ 6 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) = (7 * 10 ^ 14 : ℝ)
    * U by dsimp only [U]; ring, (by positivity : 0 ≤ U)]

/-- Real-part asymptotic approximation of the saddle-point Gaussian integral on
$[-\alpha^3 / 80, \alpha^3 / 80]$. -/
theorem abs_re_integral_exp_saddleQuadraticSeries_sub_le {n : ℕ} (hn : (80 / α ^ 3) ^ 4 ≤ (n : ℝ))
    {τ : ℝ} (hτ : τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32)) :
    |Real.sqrt n / Real.sqrt (2 * Real.pi) *
          (∫ t in -(α ^ 3 / 80)..(α ^ 3 / 80),
            Complex.exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t)).re -
        Real.exp (-(richterMu X μ (τ : ℂ)).re)| ≤
      (7 * 10 ^ 14 : ℝ) * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) := by
  have hmu := exp_neg_richterMu_ofReal hX hα hint hbound hmean hsq hτ
  set I_i := ∫ t in -(α ^ 3 / 80)..(α ^ 3 / 80), exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ)
    t)
  rw [show Real.sqrt n / Real.sqrt (2 * Real.pi) * I_i.re - Real.exp (-(richterMu X μ (τ : ℂ)).re)
    = (((Real.sqrt n / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * I_i - exp (-richterMu X μ (τ : ℂ))).re
    by simp only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hmu]]
  exact (abs_re_le_norm _).trans (norm_integral_exp_saddleQuadraticSeries_sub_le hX hα hint hbound
    hmean hsq hn hτ)

/-- Quantitative absorption of the saddle-point contour remainder into $\alpha^{-6} (\log n)^3 / n$
when $1 / 12 \le M$, $1 \le n_0$, $|\tau| \le 10^{-6} \alpha^3 / (M^2 n_0)$, and
$n \ge (3.2 \times 10^8)^2 M^4 n_0^2 \alpha^{-12}$. -/
theorem contour_remainder_absorption_le {M : ℝ} (hM : 1 / 12 ≤ M) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {τ : ℝ} (hτ : |τ| ≤ (1 / 1000000 : ℝ) * α ^ 3 / (M ^ 2 * (n₀ : ℝ)))
    {n : ℕ} (hn : (320000000 : ℝ) ^ 2 * M ^ 4 * (n₀ : ℝ) ^ 2 * α⁻¹ ^ 12 ≤ (n : ℝ)) :
    (|τ| ≤ (α ^ 3 / 80) / 2 ∧ 4 * n₀ ≤ n ∧ (80 / α ^ 3) ^ 4 ≤ (n : ℝ)) ∧
      (-((n : ℝ) * (α ^ 3 / 80) ^ 2) / (5200 * (n₀ : ℝ) * M ^ 2) + (n : ℝ) * τ ^ 2 ≤
        -(1 / 25000) * (α ^ 3 / 80) ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) ∧
      5 * M * Real.exp (-(1 / 25000) * (α ^ 3 / 80) ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) *
          Real.exp (-(n : ℝ) * τ ^ 3 * (cramerSeries X μ (τ : ℂ)).re +
            (richterMu X μ (τ : ℂ)).re) ≤
        α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) := by
  have hα1 := (alpha_pow_three_lt hX hα hint hbound hsq).1
  have hn₀_1 : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hn₀
  set D : ℝ := M ^ 2 * (n₀ : ℝ); set ε : ℝ := α ^ 3 / 80
  have hD_lo : 1 / 144 ≤ D :=
    (by dsimp only [D]; nlinarith only [show 1 / 144 ≤ M ^ 2 by nlinarith only [hM], hn₀_1])
  have hD_pos : 0 < D := (by linarith only [hD_lo]); have hα3_pos : 0 < α ^ 3 := pow_pos hα 3
  have hτ_5000 : |τ| ≤ (1 / 5000 : ℝ) * α ^ 3 := by
    linarith only [(le_div_iff₀ hD_pos).mp hτ, mul_le_mul_of_nonneg_left hD_lo (abs_nonneg τ),
      hα3_pos]
  have h2_τ2 : |τ| ^ 2 ≤ (1 / 5000000000 : ℝ) * (α ^ 6 / D) := (sq |τ|).trans_le ((mul_le_mul
    hτ_5000 hτ (abs_nonneg τ) (by positivity)).trans_eq (by ring))
  have hα6_1 : (1 : ℝ) ≤ α⁻¹ ^ 6 := one_le_pow₀ (one_le_inv₀ hα |>.mpr hα1.le)
  set R : ℝ := (320000000 : ℝ) * D * α⁻¹ ^ 6; have hR_pos : 0 < R := by positivity
  have hnR : R ^ 2 ≤ (n : ℝ) := by
    rwa [show R ^ 2 = (320000000 : ℝ) ^ 2 * M ^ 4 * (n₀ : ℝ) ^ 2 * α⁻¹ ^ 12
      by dsimp only [R, D]; rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring]
  have hn_pow4 : (80 / α ^ 3) ^ 4 ≤ (n : ℝ) := by
    have h6400 : 6400 * α⁻¹ ^ 6 ≤ R :=
      (by dsimp only [R]; nlinarith only [hD_lo, pow_pos (inv_pos.mpr hα) 6])
    rw [show (80 / α ^ 3) ^ 4 = (6400 * α⁻¹ ^ 6) ^ 2
      by rw [div_eq_mul_inv, mul_pow, inv_pow, ← pow_mul, mul_pow, ← pow_mul]; norm_num]
    exact (pow_le_pow_left₀ (by positivity) h6400 2).trans hnR
  have hMn : M * (n₀ : ℝ) ≤ 12 * D * α⁻¹ ^ 6 :=
    (by dsimp only [D]; nlinarith only [show M ≤ 12 * M ^ 2 by nlinarith only [hM], hn₀_1] :
      M * (n₀ : ℝ) ≤ 12 * D).trans (le_mul_of_one_le_right (by positivity) hα6_1)
  have hR_M : 2000000 * M * (n₀ : ℝ) ≤ R := by
    linarith only [hMn, show R = (320000000 : ℝ) * (D * α⁻¹ ^ 6)
      by dsimp only [R]; ring, (by positivity : 0 ≤ M * (n₀ : ℝ))]
  have hn_4n0 : 4 * n₀ ≤ n := by
    refine Nat.cast_le (α := ℝ).mp ?_; push_cast
    have hR4 : 4 * (n₀ : ℝ) ≤ R := by nlinarith only [hR_M, hM, hn₀_1]
    exact hR4.trans ((by nlinarith only [hR4, hn₀_1] : R ≤ R ^ 2).trans hnR)
  obtain ⟨_, hlog1, _, _, _⟩ := log_and_cutoff_bounds_of_pow_four_le hα hα1 hn_pow4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp_abs : -((n : ℝ) * ε ^ 2) / (5200 * (n₀ : ℝ) * M ^ 2) + (n : ℝ) * τ ^ 2 ≤
      -(1 / 25000) * ε ^ 2 * (n : ℝ) / D := by
    have hτ_sq : τ ^ 2 ≤ (1 / 10000 : ℝ) * (ε ^ 2 / D) := by
      rw [← sq_abs]
      exact (h2_τ2.trans_eq (by dsimp only [ε]; ring : (1 / 5000000000 : ℝ) * (α ^ 6 / D) =
        (6400 / 5000000000 : ℝ) * (ε ^ 2 / D))).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hτ_sq hn_pos.le
    have hq : 0 ≤ (n : ℝ) * ε ^ 2 / D := by positivity
    linarith only [hmul, hq, show -((n : ℝ) * ε ^ 2) / (5200 * (n₀ : ℝ) * M ^ 2) =
      -(1 / 5200 : ℝ) * ((n : ℝ) * ε ^ 2 / D) by dsimp only [D]; ring,
      show (n : ℝ) * ((1 / 10000 : ℝ) * (ε ^ 2 / D)) = (1 / 10000 : ℝ) * ((n : ℝ) * ε ^ 2 / D) by
        ring,
      show -(1 / 25000) * ε ^ 2 * (n : ℝ) / D = -(1 / 25000 : ℝ) * ((n : ℝ) * ε ^ 2 / D) by ring]
  refine ⟨⟨hτ_5000.trans (by dsimp only [ε]; linarith only [hα3_pos]), hn_4n0, hn_pow4⟩, hexp_abs,
    ?_⟩
  have hτ_32 : τ ∈ Icc (-(α ^ 3 / 32)) (α ^ 3 / 32) := abs_le.mp (hτ_5000.trans
    (by linarith only [hα3_pos]))
  set c₃ : ℝ := (cramerSeries X μ (τ : ℂ)).re; set μ₀ : ℝ := (richterMu X μ (τ : ℂ)).re
  have hcram := (abs_re_le_norm _).trans (norm_cramerSeries_le hX hα hint hbound hmean hsq
    (by rw [norm_real, Real.norm_eq_abs]; exact hτ_5000.trans (by linarith only [hα3_pos])))
  have hpsi_bd : -(τ ^ 3 * c₃) ≤ (1 / 320000000 : ℝ) * α ^ 6 / D := by
    have h1 : |τ| * |c₃| ≤ 7 / 50 := (mul_le_mul hτ_5000 hcram (abs_nonneg _)
      (by positivity)).trans_eq (by field_simp [hα.ne']; ring)
    have habs : |τ ^ 3 * c₃| ≤ (1 / 320000000 : ℝ) * α ^ 6 / D := by
      rw [abs_mul, abs_pow, mul_div_assoc, show |τ| ^ 3 * |c₃| = |τ| ^ 2 * (|τ| * |c₃|) by ring]
      exact ((mul_le_mul h2_τ2 h1 (by positivity) (by positivity)).trans_eq (by ring :
        (1 / 5000000000 : ℝ) * (α ^ 6 / D) * (7 / 50) =
          (7 / 250000000000 : ℝ) * (α ^ 6 / D))).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    linarith only [habs, neg_le_abs (τ ^ 3 * c₃)]
  set y : ℝ := (1 / 320000000 : ℝ) * α ^ 6 * (n : ℝ) / D; have hy_pos : 0 < y := by positivity
  have hexp_comb : Real.exp (-(1 / 25000) * ε ^ 2 * (n : ℝ) / D) *
      Real.exp (-(n : ℝ) * τ ^ 3 * c₃ + μ₀) ≤ Real.exp (-y) * Real.exp μ₀ := by
    rw [Real.exp_add, ← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left hpsi_bd hn_pos.le,
      show -(1 / 25000) * ε ^ 2 * (n : ℝ) / D = -2 * y by dsimp only [ε, y]; ring,
      show -(n : ℝ) * τ ^ 3 * c₃ = (n : ℝ) * -(τ ^ 3 * c₃) by ring,
      show (n : ℝ) * ((1 / 320000000 : ℝ) * α ^ 6 / D) = y by dsimp only [y]; ring]
  have hexp_mu_le2 : Real.exp μ₀ ≤ 2 := by
    obtain ⟨_, _, hρ_hi⟩ := im_saddleDerivCoeff_two_ofReal_and_re_mem_Icc hX hα hint hbound hmean
      hsq hτ_32
    have hid := one_div_sqrt_re_iteratedDeriv_two_eq_exp_neg_re_richterMu hX hα hint hbound hmean
      hsq hτ_32
    rw [← saddleDerivCoeff_def, Real.exp_neg, one_div] at hid
    rw [show μ₀ = (richterMu X μ (τ : ℂ)).re from rfl, inv_inj.mp hid.symm]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_two, by linarith only [hρ_hi]⟩
  have hexp_y_le : Real.exp (-y) ≤ 6 / y ^ 3 := by
    have hsum := Real.sum_le_exp_of_nonneg hy_pos.le 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [Real.exp_neg, le_div_iff₀ (pow_pos hy_pos 3), inv_mul_le_iff₀ (Real.exp_pos y)]
    nlinarith only [hsum, sq_nonneg y, hy_pos]
  have hyR : y * R = (n : ℝ) := by dsimp only [y, R]; field_simp [hD_pos.ne', hα.ne']
  have hRy : R ≤ y := le_of_mul_le_mul_right (by linarith only [hnR, hyR, sq R]) hR_pos
  have hy_60M : 60 * M ≤ y := (by nlinarith only [hR_M, hM, hn₀_1] : 60 * M ≤ R).trans hRy
  have hy2_inv : 1 / y ^ 2 ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos
    (by nlinarith only [hyR, hRy, hy_pos])
  calc 5 * M * Real.exp (-(1 / 25000) * ε ^ 2 * (n : ℝ) / D) *
          Real.exp (-(n : ℝ) * τ ^ 3 * c₃ + μ₀)
      ≤ 5 * M * ((6 / y ^ 3) * 2) := by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hexp_comb (by positivity)).trans (by gcongr)
    _ = (60 * M / y) * (1 / y ^ 2) := by ring
    _ ≤ 1 * (1 / (n : ℝ)) :=
        mul_le_mul ((div_le_one hy_pos).mpr hy_60M) hy2_inv (by positivity) zero_le_one
    _ ≤ α⁻¹ ^ 6 * (Real.log (n : ℝ)) ^ 3 / (n : ℝ) := by
        rw [one_mul]; exact div_le_div_of_nonneg_right
          (one_le_mul_of_one_le_of_one_le hα6_1 (one_le_pow₀ hlog1)) hn_pos.le
end StandingAssumptions

section ExistentialBounds
/-- Universal absolute-constant form of the saddle-point Gaussian integral asymptotic bound. -/
theorem exists_abs_re_integral_exp_saddleQuadraticSeries_sub_le :
    ∃ C_int > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ) {α : ℝ}, AEMeasurable X μ → 0 < α →
      Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ → ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2 →
      ∫ ω, X ω ∂μ = 0 → ∫ ω, X ω ^ 2 ∂μ = 1 → ∀ {n : ℕ}, (80 / α ^ 3) ^ 4 ≤ (n : ℝ) →
      ∀ {τ : ℝ}, τ ∈ Set.Icc (-(α ^ 3 / 32)) (α ^ 3 / 32) →
        |Real.sqrt n / Real.sqrt (2 * Real.pi) *
              (∫ t in -(α ^ 3 / 80)..(α ^ 3 / 80),
                Complex.exp ((n : ℂ) * saddleQuadraticSeries X μ (τ : ℂ) t)).re -
            Real.exp (-(richterMu X μ (τ : ℂ)).re)| ≤
          C_int * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) := by
  refine ⟨7 * 10 ^ 14, by positivity, ?_⟩
  intro Ω _ μ _ X α hX hα hint hbound hmean hsq n hn τ hτ
  exact abs_re_integral_exp_saddleQuadraticSeries_sub_le hX hα hint hbound hmean hsq hn hτ

/-- Universal existential-constant form of the saddle-point contour remainder absorption bound. -/
theorem exists_contour_remainder_absorption_le :
    ∃ c₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C_rem > (0 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
        {α M : ℝ} {n₀ : ℕ},
        AEMeasurable X μ → 0 < α → Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ →
        ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2 → ∫ ω, X ω ∂μ = 0 → ∫ ω, X ω ^ 2 ∂μ = 1 →
        1 / 12 ≤ M → 1 ≤ n₀ →
        ∀ {τ : ℝ}, |τ| ≤ c₀ * α ^ 3 / (M ^ 2 * (n₀ : ℝ)) →
        ∀ {n : ℕ}, C₁ * M ^ 4 * (n₀ : ℝ) ^ 2 * α⁻¹ ^ 12 ≤ (n : ℝ) →
          5 * M * Real.exp (-(1 / 25000) * (α ^ 3 / 80) ^ 2 * (n : ℝ) / (M ^ 2 * (n₀ : ℝ))) *
              Real.exp (-(n : ℝ) * τ ^ 3 * (cramerSeries X μ (τ : ℂ)).re +
                (richterMu X μ (τ : ℂ)).re) ≤
            C_rem * α⁻¹ ^ 6 * (Real.log n) ^ 3 / (n : ℝ) := by
  refine ⟨1 / 1000000, by positivity, (320000000 : ℝ) ^ 2, by positivity, 1, one_pos, ?_⟩
  intro Ω _ μ _ X α M n₀ hX hα hint hbound hmean hsq hM hn₀ τ hτ n hn
  simpa only [one_mul] using (contour_remainder_absorption_le hX hα hint hbound hmean hsq hM hn₀ hτ
    hn).2.2
end ExistentialBounds

end Papers.arxiv_2208_09534
