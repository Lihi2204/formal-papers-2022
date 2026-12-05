module

/- Source paper attribution (adapted work):
Keith Ball, "The functional equation for ζ", arXiv:2201.05822v1 (2022-01-15),
https://arxiv.org/abs/2201.05822v1.
Original paper copyright © 2022 Keith Ball (retained by the author under the license).
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.Contour.HigherOrderPole
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Ball's Contour Integral, Entireness, and Evaluation for $\mathrm{Re}(s) > 1$

Formalization of Keith Ball's contour integral
$$I(s) = \frac{1}{2\pi i} \int_C \frac{\pi^2 z^{1-s}}{\sin^2(\pi z)}\,dz$$
along the upward vertical line $C = \{\mathrm{Re}(z) = \tfrac{1}{2}\}$
(`main.tex`, lines 85–92):

1. **Definition and hyperbolic simplification**: `ballIntegrand`, `ballIntegral`, and the
   explicit vertical representation `ballIntegral_eq_half_pi_mul_integral_cosh`.
2. **Entireness**: differentiation under the integral sign establishes
   `differentiable_ballIntegral` (`Differentiable ℂ ballIntegral`) and `analyticOnNhd_ballIntegral`.
3. **Vertical contour invariance on $(0, 1)$**: `ballIntegral_eq_vertical_line` shifts the
   integration line from $\mathrm{Re}(z) = \tfrac{1}{2}$ to $\mathrm{Re}(z) = a \in (0, 1)$.
4. **Evaluation for $\mathrm{Re}(s) > 1$**: computing the double-pole residues $(1 - s)/n^s$ at
   $n \ge 1$ and passing the rectangle $[1/2, N + 1/2] \times [-Y, Y]$ to $Y \to \infty$ then
   $N \to \infty$ yields `ballIntegral_eq_sub_one_mul_zeta_of_one_lt_re`, showing
   $I(s) = (s - 1)\zeta(s)$ on $\{\mathrm{Re}(s) > 1\}$.

## Main declarations

- `Papers.arxiv_2201_05822.ballIntegrand`, `Papers.arxiv_2201_05822.ballIntegral`
- `Papers.arxiv_2201_05822.ballIntegral_eq_half_pi_mul_integral_cosh`
- `Papers.arxiv_2201_05822.differentiable_ballIntegral`,
  `Papers.arxiv_2201_05822.analyticOnNhd_ballIntegral`
- `Papers.arxiv_2201_05822.integrable_ballIntegrand_vertical`,
  `Papers.arxiv_2201_05822.ballIntegral_eq_vertical_line`
- `Papers.arxiv_2201_05822.residue_ballIntegrand_natCast`
- `Papers.arxiv_2201_05822.ballIntegral_eq_sub_one_mul_zeta_of_one_lt_re`

## Source correspondence

- Theorem proof, lines 85–87 (contour definition and entireness): `ballIntegrand`,
  `ballIntegral`, `differentiable_ballIntegral`.
- Theorem proof, lines 89–92 (residue evaluation for $s > 1$):
  `residue_ballIntegrand_natCast`, `ballIntegral_eq_sub_one_mul_zeta_of_one_lt_re`.
-/

public section

open MeasureTheory Set Filter Complex
open scoped Topology Interval

namespace Papers.arxiv_2201_05822

/-- Ball's contour integrand `z ↦ π ^ 2 * z ^ (1 - s) / sin (π * z) ^ 2`. -/
noncomputable def ballIntegrand (s z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * z ^ (1 - s) / Complex.sin ((Real.pi : ℂ) * z) ^ 2

/-- Function-level unfolding equation for `Papers.arxiv_2201_05822.ballIntegrand`. -/
theorem ballIntegrand_def (s : ℂ) :
    ballIntegrand s = fun z ↦
      (Real.pi : ℂ) ^ 2 * z ^ (1 - s) / Complex.sin ((Real.pi : ℂ) * z) ^ 2 := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2201_05822.ballIntegrand`. -/
@[simp, grind =]
theorem ballIntegrand_apply (s z : ℂ) :
    ballIntegrand s z =
      (Real.pi : ℂ) ^ 2 * z ^ (1 - s) / Complex.sin ((Real.pi : ℂ) * z) ^ 2 := by
  rfl

/-- Ball's contour integral
`(2 * π * I)⁻¹ * ∫_C (π ^ 2 * z ^ (1 - s) / sin (π * z) ^ 2) dz`
along the vertical line `Re z = 1 / 2` traversed upwards. -/
noncomputable def ballIntegral (s : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ∫ y : ℝ, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)

/-- Function-level unfolding equation for `Papers.arxiv_2201_05822.ballIntegral`. -/
theorem ballIntegral_def :
    ballIntegral = fun s ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y : ℝ, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2201_05822.ballIntegral`. -/
@[simp, grind =]
theorem ballIntegral_apply (s : ℂ) :
    ballIntegral s = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y : ℝ, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I) := by
  rfl

/-! ### Trigonometric, exponential, and power estimates -/

section Bounds

private lemma normSq_sin_pi_mul (z : ℂ) :
    Complex.normSq (Complex.sin ((Real.pi : ℂ) * z)) =
      Real.sin (Real.pi * z.re) ^ 2 + Real.sinh (Real.pi * z.im) ^ 2 := by
  have hz : (Real.pi : ℂ) * z =
      ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * I := by
    nth_rw 1 [← re_add_im z]
    push_cast
    ring
  rw [hz, Complex.sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh,
    ← ofReal_mul, ← ofReal_mul, Complex.normSq_add_mul_I]
  linear_combination Real.sin (Real.pi * z.re) ^ 2 * Real.cosh_sq_sub_sinh_sq (Real.pi * z.im) +
    Real.sinh (Real.pi * z.im) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * z.re)

private lemma sin_pi_mul_half_int_add_mul_I (N : ℕ) (y : ℝ) :
    Complex.sin ((Real.pi : ℂ) * (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I)) =
      (-1 : ℂ) ^ N * (Real.cosh (Real.pi * y) : ℂ) := by
  have hrew : (Real.pi : ℂ) * (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I) =
      (((Real.pi / 2 + (N : ℝ) * Real.pi : ℝ) : ℂ)) + (((Real.pi * y : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [hrew, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_sinh, ← ofReal_cosh, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two,
    Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]
  push_cast
  ring

private lemma sin_pi_mul_half_add_mul_I (y : ℝ) :
    Complex.sin ((Real.pi : ℂ) * ((1 / 2 : ℂ) + (y : ℂ) * I)) = (Real.cosh (Real.pi * y) : ℂ) := by
  simpa using sin_pi_mul_half_int_add_mul_I 0 y

private lemma sinh_pi_mul_ge_exp_div_four {y : ℝ} (hy : 1 ≤ |y|) :
    Real.exp (Real.pi * |y|) / 4 ≤ |Real.sinh (Real.pi * y)| := by
  have hpi : 1 ≤ Real.pi * |y| := by nlinarith [Real.two_le_pi]
  have h2 : (2 : ℝ) ≤ Real.exp (2 * (Real.pi * |y|)) := by
    have := Real.add_one_le_exp (2 * (Real.pi * |y|))
    linarith
  have hexp_neg : Real.exp (-(Real.pi * |y|)) = (Real.exp (Real.pi * |y|))⁻¹ := Real.exp_neg _
  have hpos : 0 < Real.exp (Real.pi * |y|) := Real.exp_pos _
  have hsq : Real.exp (Real.pi * |y|) * Real.exp (Real.pi * |y|) =
      Real.exp (2 * (Real.pi * |y|)) := by rw [← Real.exp_add]; ring_nf
  rw [Real.abs_sinh, Real.sinh_eq,
    show |Real.pi * y| = Real.pi * |y| by rw [abs_mul, abs_of_pos Real.pi_pos], hexp_neg]
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  have h1 :
      Real.exp (Real.pi * |y|) ≤ 2 * (Real.exp (Real.pi * |y|) - (Real.exp (Real.pi * |y|))⁻¹) := by
    nlinarith [mul_inv_cancel₀ hpos.ne', hsq]
  linarith

private lemma cosh_pi_mul_ge_exp_div_two (y : ℝ) :
    Real.exp (Real.pi * |y|) / 2 ≤ Real.cosh (Real.pi * y) := by
  rw [← Real.cosh_abs,
    show |Real.pi * y| = Real.pi * |y| by rw [abs_mul, abs_of_pos Real.pi_pos], Real.cosh_eq]
  have hpos : 0 < Real.exp (-(Real.pi * |y|)) := Real.exp_pos _
  linarith

private lemma norm_sin_pi_mul_sq_ge_exp_of_one_le_abs {z : ℂ} (hz : 1 ≤ |z.im|) :
    Real.exp (2 * Real.pi * |z.im|) / 16 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 := by
  have h1 := sinh_pi_mul_ge_exp_div_four hz
  have h2 : Real.exp (Real.pi * |z.im|) ^ 2 / 16 ≤ Real.sinh (Real.pi * z.im) ^ 2 := by
    calc Real.exp (Real.pi * |z.im|) ^ 2 / 16
        = (Real.exp (Real.pi * |z.im|) / 4) ^ 2 := by ring
      _ ≤ |Real.sinh (Real.pi * z.im)| ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.sinh (Real.pi * z.im) ^ 2 := sq_abs _
  have hexp2 : Real.exp (Real.pi * |z.im|) ^ 2 = Real.exp (2 * Real.pi * |z.im|) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [← Complex.normSq_eq_norm_sq, normSq_sin_pi_mul, ← hexp2]
  linarith [sq_nonneg (Real.sin (Real.pi * z.re))]

private lemma norm_cpow_le_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) (w : ℂ) :
    ‖z ^ w‖ ≤ Real.exp (Real.pi / 2 * |w.im|) * ‖z‖ ^ w.re := by
  have harg : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hz
  have hexp_arg : -(z.arg * w.im) ≤ Real.pi / 2 * |w.im| := by
    calc -(z.arg * w.im) ≤ |z.arg * w.im| := neg_le_abs _
      _ = |z.arg| * |w.im| := abs_mul _ _
      _ ≤ Real.pi / 2 * |w.im| := mul_le_mul_of_nonneg_right harg (abs_nonneg _)
  have hle := Complex.norm_cpow_le z w
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm (‖z‖ ^ w.re)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_arg)
    (Real.rpow_nonneg (norm_nonneg _) _))

private lemma norm_re_add_im_ge_re (x y : ℝ) (hx : 0 ≤ x) : x ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
  have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  calc x = |((x : ℂ) + (y : ℂ) * I).re| := by rw [hre, abs_of_nonneg hx]
    _ ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _

private lemma norm_re_add_im_le (x y : ℝ) : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ |x| + |y| := by
  calc ‖(x : ℂ) + (y : ℂ) * I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
    _ = |x| + |y| := by simp

private lemma rpow_le_one_add_abs_max {r a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    max (a ^ r) (b ^ r) ≤ max 1 (a ^ r) * (1 + b) ^ (max 0 r) := by
  have h1 : a ^ r ≤ max 1 (a ^ r) * (1 + b) ^ (max 0 r) := by
    have hge1 : 1 ≤ (1 + b) ^ (max 0 r) :=
      Real.one_le_rpow (by linarith) (le_max_left 0 r)
    calc a ^ r ≤ max 1 (a ^ r) := le_max_right _ _
      _ = max 1 (a ^ r) * 1 := (mul_one _).symm
      _ ≤ max 1 (a ^ r) * (1 + b) ^ (max 0 r) :=
          mul_le_mul_of_nonneg_left hge1 (le_trans zero_le_one (le_max_left _ _))
  have h2 : b ^ r ≤ max 1 (a ^ r) * (1 + b) ^ (max 0 r) := by
    have hm : 1 ≤ max 1 (a ^ r) := le_max_left _ _
    rcases le_or_gt r 0 with hr | hr
    · have hbr : b ^ r ≤ a ^ r := Real.rpow_le_rpow_of_nonpos ha hb hr
      exact hbr.trans h1
    · have hbr : b ^ r ≤ (1 + b) ^ (max 0 r) := by
        rw [max_eq_right hr.le]
        exact Real.rpow_le_rpow (ha.le.trans hb) (by linarith) hr.le
      calc b ^ r ≤ 1 * (1 + b) ^ (max 0 r) := by simpa using hbr
        _ ≤ max 1 (a ^ r) * (1 + b) ^ (max 0 r) :=
            mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg (by linarith) _)
  exact max_le h1 h2

private lemma integrable_one_add_abs_rpow_mul_exp_neg_abs (k : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ k * Real.exp (-c * |y|)) := by
  let f : ℝ → ℝ := fun y ↦ (1 + |y|) ^ k * Real.exp (-c * |y|)
  have hf_cont : Continuous f :=
    ((continuous_const.add continuous_abs).rpow_const
      fun y ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg y)).ne').mul
      ((continuous_const.mul continuous_abs).rexp)
  have hIoi : IntegrableOn f (Ioi 0) := by
    have h01 : IntegrableOn f (Ioc 0 1) :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h1inf : IntegrableOn f (Ioi 1) := by
      let m : ℝ := max 0 k
      have hm : 0 ≤ m := le_max_left 0 k
      have hgam : IntegrableOn (fun y : ℝ ↦ (2 : ℝ) ^ m * (y ^ m * Real.exp (-c * y ^ (1 : ℝ))))
          (Ioi 1) :=
        ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < m) zero_lt_one
          hc).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
      refine hgam.mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      have hy0 : 0 < y := zero_lt_one.trans hy
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le)]
      have h1y : 1 ≤ 1 + y := by linarith
      have hpow1 : (1 + y) ^ k ≤ (1 + y) ^ m :=
        Real.rpow_le_rpow_of_exponent_le h1y (le_max_right 0 k)
      have hpow2 : (1 + y) ^ m ≤ (2 * y) ^ m :=
        Real.rpow_le_rpow (by linarith) (by linarith) hm
      rw [Real.mul_rpow (by norm_num) hy0.le] at hpow2
      calc f y = (1 + y) ^ k * Real.exp (-c * y) := by simp [f, abs_of_pos hy0]
        _ ≤ (2 ^ m * y ^ m) * Real.exp (-c * y) := by
            gcongr; exact hpow1.trans hpow2
        _ = (2 : ℝ) ^ m * (y ^ m * Real.exp (-c * y ^ (1 : ℝ))) := by
            simp only [Real.rpow_one]; ring
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    exact h01.union h1inf
  have hIic : IntegrableOn f (Iic 0) := by
    have hm : MeasurableEmbedding (fun y : ℝ ↦ -y) := (Homeomorph.neg ℝ).measurableEmbedding
    have hmap : IntegrableOn (fun y : ℝ ↦ f (-y)) (Ioi 0) := by
      refine hIoi.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
      simp [f]
    rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hmap
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ), hm.integrableOn_map_iff]
    simpa [Function.comp_def] using hmap
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

end Bounds

/-! ### Explicit vertical representation and entireness -/

section Entireness

/-- On the line `Re z = 1 / 2`, `ballIntegral` simplifies to
`(π / 2) * ∫ y : ℝ, ((1 / 2 : ℂ) + y * I) ^ (1 - s) / (Real.cosh (π * y)) ^ 2`. -/
theorem ballIntegral_eq_half_pi_mul_integral_cosh (s : ℂ) :
    ballIntegral s =
      ((Real.pi : ℂ) / 2) *
        ∫ y : ℝ, ((1 / 2 : ℂ) + (y : ℂ) * I) ^ (1 - s) / (Real.cosh (Real.pi * y) : ℂ) ^ 2 := by
  rw [ballIntegral_apply]
  have hrew : (fun y : ℝ ↦ Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ ↦ (Complex.I * (Real.pi : ℂ) ^ 2) *
        (((1 / 2 : ℂ) + (y : ℂ) * I) ^ (1 - s) / (Real.cosh (Real.pi * y) : ℂ) ^ 2) := by
    ext y
    rw [ballIntegrand_apply, sin_pi_mul_half_add_mul_I]
    ring
  rw [hrew, integral_const_mul, ← mul_assoc]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]

private lemma integrable_ballIntegrand_vertical_of_ne_int (s : ℂ) {a : ℝ} (ha : 0 < a)
    (hsin : Real.sin (Real.pi * a) ≠ 0) :
    Integrable (fun y : ℝ ↦ ballIntegrand s ((a : ℂ) + (y : ℂ) * I)) := by
  let k : ℝ := max 0 (1 - s.re)
  let Cpow : ℝ := Real.exp (Real.pi / 2 * |s.im|) * max 1 (a ^ (1 - s.re)) * (1 + a) ^ k
  let Csin : ℝ := max ((Real.sin (Real.pi * a) ^ 2)⁻¹ * Real.exp (2 * Real.pi)) 16
  let Ctot : ℝ := Real.pi ^ 2 * Cpow * Csin
  have hsin_sq_pos : 0 < Real.sin (Real.pi * a) ^ 2 := sq_pos_of_ne_zero hsin
  have hCpow : 0 ≤ Cpow := by dsimp only [Cpow]; positivity
  have hcont : Continuous (fun y : ℝ ↦ ballIntegrand s ((a : ℂ) + (y : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hz_slit : (a : ℂ) + (y : ℂ) * I ∈ slitPlane :=
      Or.inl (by simpa using ha)
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * ((a : ℂ) + (y : ℂ) * I)) ≠ 0 := by
      intro h0
      have hnsq := congrArg Complex.normSq h0
      rw [Complex.normSq_zero, normSq_sin_pi_mul] at hnsq
      have hre : ((a : ℂ) + (y : ℂ) * I).re = a := by simp
      rw [hre] at hnsq
      nlinarith [sq_nonneg (Real.sinh (Real.pi * y))]
    have hbase : ContinuousAt (fun t : ℝ ↦ (a : ℂ) + (t : ℂ) * I) y := by fun_prop
    have hnum : ContinuousAt (fun t : ℝ ↦ (Real.pi : ℂ) ^ 2 * ((a : ℂ) + (t : ℂ) * I) ^ (1 - s))
        y := continuousAt_const.mul (hbase.cpow continuousAt_const hz_slit)
    have hden : ContinuousAt
        (fun t : ℝ ↦ Complex.sin ((Real.pi : ℂ) * ((a : ℂ) + (t : ℂ) * I)) ^ 2) y := by fun_prop
    exact hnum.div hden (pow_ne_zero 2 hsin_ne)
  have hbound_int :
      Integrable (fun y : ℝ ↦ Ctot * ((1 + |y|) ^ k * Real.exp (-2 * Real.pi * |y|))) := by
    simpa only [neg_mul] using
      (integrable_one_add_abs_rpow_mul_exp_neg_abs k (by positivity : 0 < 2 * Real.pi)).const_mul
        Ctot
  refine hbound_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  set z : ℂ := (a : ℂ) + (y : ℂ) * I
  have hz_re : 0 ≤ z.re := by simp [z, ha.le]
  have hz_norm_lo : a ≤ ‖z‖ := norm_re_add_im_ge_re a y ha.le
  have hz_norm_hi : ‖z‖ ≤ a + |y| := by
    simpa [z, abs_of_pos ha] using norm_re_add_im_le a y
  have hcpow_norm : ‖z ^ (1 - s)‖ ≤ Cpow * (1 + |y|) ^ k := by
    have h1 := norm_cpow_le_of_re_nonneg hz_re (1 - s)
    have h2 : ‖z‖ ^ (1 - s).re ≤ max (a ^ (1 - s).re) ((a + |y|) ^ (1 - s).re) := by
      rcases le_or_gt 0 (1 - s).re with hr | hr
      · exact (Real.rpow_le_rpow (norm_nonneg _) hz_norm_hi hr).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha hz_norm_lo hr.le).trans (le_max_left _ _)
    have h3 : max (a ^ (1 - s).re) ((a + |y|) ^ (1 - s).re) ≤
        max 1 (a ^ (1 - s).re) * (1 + (a + |y|)) ^ k :=
      rpow_le_one_add_abs_max ha (by linarith [abs_nonneg y])
    have h4 : (1 + (a + |y|)) ^ k ≤ ((1 + a) * (1 + |y|)) ^ k := by
      refine Real.rpow_le_rpow (by positivity) ?_ (le_max_left _ _)
      nlinarith [ha.le, abs_nonneg y]
    rw [Real.mul_rpow (by positivity) (by positivity)] at h4
    have hre1 : (1 - s).re = 1 - s.re := by simp
    have him1 : (1 - s).im = -s.im := by simp
    rw [hre1, him1, abs_neg] at h1
    rw [hre1] at h2 h3
    calc ‖z ^ (1 - s)‖
        ≤ Real.exp (Real.pi / 2 * |s.im|) * ‖z‖ ^ (1 - s.re) := h1
      _ ≤ Real.exp (Real.pi / 2 * |s.im|) *
            (max 1 (a ^ (1 - s.re)) * ((1 + a) ^ k * (1 + |y|) ^ k)) := by
          gcongr
          calc ‖z‖ ^ (1 - s.re)
              ≤ max (a ^ (1 - s.re)) ((a + |y|) ^ (1 - s.re)) := h2
            _ ≤ max 1 (a ^ (1 - s.re)) * (1 + (a + |y|)) ^ k := h3
            _ ≤ max 1 (a ^ (1 - s.re)) * ((1 + a) ^ k * (1 + |y|) ^ k) := by gcongr
      _ = Cpow * (1 + |y|) ^ k := by dsimp only [Cpow]; ring
  have hsin_inv : (‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2)⁻¹ ≤
      Csin * Real.exp (-2 * Real.pi * |y|) := by
    have hz_im : z.im = y := by simp [z]
    have hz_re' : z.re = a := by simp [z]
    rcases le_or_gt 1 |y| with hy | hy
    · have hy_im : 1 ≤ |z.im| := by simpa [hz_im] using hy
      have hs_ge := norm_sin_pi_mul_sq_ge_exp_of_one_le_abs hy_im
      rw [hz_im] at hs_ge
      calc (‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2)⁻¹
          ≤ (Real.exp (2 * Real.pi * |y|) / 16)⁻¹ := inv_anti₀ (by positivity) hs_ge
        _ = 16 * Real.exp (-2 * Real.pi * |y|) := by
            rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
        _ ≤ Csin * Real.exp (-2 * Real.pi * |y|) := by
            gcongr; exact le_max_right _ _
    · have hs_ge : Real.sin (Real.pi * a) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, normSq_sin_pi_mul, hz_re']
        linarith [sq_nonneg (Real.sinh (Real.pi * z.im))]
      have hexp_ge : Real.exp (-2 * Real.pi) ≤ Real.exp (-2 * Real.pi * |y|) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_pos, hy]
      calc (‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2)⁻¹
          ≤ (Real.sin (Real.pi * a) ^ 2)⁻¹ := inv_anti₀ hsin_sq_pos hs_ge
        _ = ((Real.sin (Real.pi * a) ^ 2)⁻¹ * Real.exp (2 * Real.pi)) *
              Real.exp (-2 * Real.pi) := by
            rw [mul_assoc, ← Real.exp_add, show 2 * Real.pi + -2 * Real.pi = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ Csin * Real.exp (-2 * Real.pi * |y|) := by
            gcongr
            exact le_max_left _ _
  rw [ballIntegrand_apply, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, div_eq_mul_inv]
  calc Real.pi ^ 2 * ‖z ^ (1 - s)‖ * (‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2)⁻¹
      ≤ Real.pi ^ 2 * (Cpow * (1 + |y|) ^ k) * (Csin * Real.exp (-2 * Real.pi * |y|)) := by
        gcongr
    _ = Ctot * ((1 + |y|) ^ k * Real.exp (-2 * Real.pi * |y|)) := by
        dsimp only [Ctot]; ring

/-- On every vertical line `Re z = a` with `0 < a` and `a ∉ ℤ` (`Real.sin (π * a) ≠ 0`),
the vertical integrand `y ↦ ballIntegrand s (a + y * I)` is integrable on `ℝ`. -/
theorem integrable_ballIntegrand_vertical (s : ℂ) {a : ℝ} (ha : 0 < a) (ha_int : ∀ n : ℤ, a ≠ n) :
    Integrable (fun y : ℝ ↦ ballIntegrand s ((a : ℂ) + (y : ℂ) * I)) := by
  refine integrable_ballIntegrand_vertical_of_ne_int s ha ?_
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  exact ha_int k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))

private lemma norm_log_half_add_mul_I_le (y : ℝ) :
    ‖Complex.log ((1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ 3 * (1 + |y|) := by
  set z : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
  have hz_eq : ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I = z := by push_cast [z]; rfl
  have hz_lo : (1 / 2 : ℝ) ≤ ‖z‖ := by
    rw [← hz_eq]
    exact norm_re_add_im_ge_re (1 / 2) y (by norm_num)
  have hz_hi : ‖z‖ ≤ 1 + |y| := by
    have h := norm_re_add_im_le (1 / 2) y
    rw [hz_eq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith
  have hlog_abs : |Real.log ‖z‖| ≤ 1 + |y| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -Real.log 2 ≤ Real.log ‖z‖ := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by norm_num) (by norm_num at hz_lo ⊢; exact hz_lo)
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      linarith [abs_nonneg y]
    · exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have harg : |z.arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by simp [z])
  have hlog_eq : Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * I := rfl
  have hpi_le : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  calc ‖Complex.log z‖
      ≤ ‖(Real.log ‖z‖ : ℂ)‖ + ‖(z.arg : ℂ) * I‖ := norm_add_le _ _
    _ = |Real.log ‖z‖| + |z.arg| := by simp
    _ ≤ (1 + |y|) + Real.pi / 2 := by gcongr
    _ ≤ (1 + |y|) + 2 * (1 + |y|) := by nlinarith [abs_nonneg y]
    _ = 3 * (1 + |y|) := by ring

/-- **Entireness of Ball's integral**: `ballIntegral` is complex differentiable on all of `ℂ`. -/
theorem differentiable_ballIntegral : Differentiable ℂ ballIntegral := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s y ↦
    ((1 / 2 : ℂ) + (y : ℂ) * I) ^ (1 - s) / (Real.cosh (Real.pi * y) : ℂ) ^ 2
  let F' : ℂ → ℝ → ℂ := fun s y ↦
    (-Complex.log ((1 / 2 : ℂ) + (y : ℂ) * I) *
      ((1 / 2 : ℂ) + (y : ℂ) * I) ^ (1 - s)) / (Real.cosh (Real.pi * y) : ℂ) ^ 2
  let R : ℝ := ‖s₀‖ + 2
  have hR_pos : 0 ≤ R := by positivity
  let C : ℝ := 12 * Real.exp (Real.pi / 2 * R) * (2 : ℝ) ^ R
  let bound : ℝ → ℝ := fun y ↦ C * ((1 + |y|) ^ (R + 1) * Real.exp (-2 * Real.pi * |y|))
  have hball_mem : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) volume := by
    refine Eventually.of_forall fun s ↦ Continuous.aestronglyMeasurable ?_
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hz_slit : (1 / 2 : ℂ) + (y : ℂ) * I ∈ slitPlane := Or.inl (by simp)
    have hcosh_ne : (Real.cosh (Real.pi * y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have hbase : ContinuousAt (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * I) y := by fun_prop
    have hnum : ContinuousAt (fun t : ℝ ↦ ((1 / 2 : ℂ) + (t : ℂ) * I) ^ (1 - s)) y :=
      hbase.cpow continuousAt_const hz_slit
    have hden : ContinuousAt (fun t : ℝ ↦ (Real.cosh (Real.pi * t) : ℂ) ^ 2) y := by fun_prop
    exact hnum.div hden (pow_ne_zero 2 hcosh_ne)
  have hF_int : Integrable (F s₀) volume := by
    have hsin_half : Real.sin (Real.pi * (1 / 2 : ℝ)) ≠ 0 := by
      rw [← mul_div_assoc, mul_one, Real.sin_pi_div_two]
      exact one_ne_zero
    have hint := (integrable_ballIntegrand_vertical_of_ne_int s₀ (by norm_num : (0 : ℝ) < 1 / 2)
      hsin_half).const_mul (Real.pi ^ 2 : ℂ)⁻¹
    refine hint.congr (Eventually.of_forall fun y ↦ ?_)
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    dsimp only [F]
    rw [hhalf, ballIntegrand_apply, sin_pi_mul_half_add_mul_I]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  have hF'_meas : AEStronglyMeasurable (F' s₀) volume := by
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    have hz_slit : (1 / 2 : ℂ) + (y : ℂ) * I ∈ slitPlane := Or.inl (by simp)
    have hcosh_ne : (Real.cosh (Real.pi * y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have hbase : ContinuousAt (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * I) y := by fun_prop
    have hlog := hbase.clog hz_slit
    have hpow : ContinuousAt (fun t : ℝ ↦ ((1 / 2 : ℂ) + (t : ℂ) * I) ^ (1 - s₀)) y :=
      hbase.cpow continuousAt_const hz_slit
    have hden : ContinuousAt (fun t : ℝ ↦ (Real.cosh (Real.pi * t) : ℂ) ^ 2) y := by fun_prop
    exact ((hlog.neg).mul hpow).div hden (pow_ne_zero 2 hcosh_ne)
  have h_bound : ∀ᵐ y : ℝ, ∀ s ∈ Metric.ball s₀ 1, ‖F' s y‖ ≤ bound y := by
    refine Eventually.of_forall fun y s hs ↦ ?_
    set z : ℂ := (1 / 2 : ℂ) + (y : ℂ) * I
    have hz_eq : ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I = z := by push_cast [z]; rfl
    have hz_lo : 1 / 2 ≤ ‖z‖ := by
      rw [← hz_eq]
      exact norm_re_add_im_ge_re (1 / 2) y (by norm_num)
    have hz_hi : ‖z‖ ≤ 1 + |y| := by
      have h := norm_re_add_im_le (1 / 2) y
      rw [hz_eq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
      linarith
    have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
    have hs_ball : ‖s‖ ≤ ‖s₀‖ + 1 := by
      linarith [norm_le_norm_add_norm_sub' s s₀]
    have hs_norm : ‖1 - s‖ ≤ R := by
      calc ‖1 - s‖ ≤ 1 + ‖s‖ := by simpa using norm_sub_le (1 : ℂ) s
        _ ≤ 1 + (‖s₀‖ + 1) := by linarith
        _ = R := by ring
    have hre_abs : |1 - s.re| ≤ R := by
      calc |1 - s.re| = |(1 - s).re| := by simp
        _ ≤ ‖1 - s‖ := Complex.abs_re_le_norm _
        _ ≤ R := hs_norm
    have him_neg : |(-s).im| ≤ R := by
      calc |(-s).im| = |s.im| := by simp
        _ ≤ ‖s‖ := Complex.abs_im_le_norm _
        _ ≤ ‖s₀‖ + 1 := hs_ball
        _ ≤ R := by simp only [R]; linarith
    have hcpow_le :
        ‖z ^ (1 - s)‖ ≤ Real.exp (Real.pi / 2 * R) * (2 : ℝ) ^ R * (1 + |y|) ^ R := by
      have h1 := norm_cpow_le_of_re_nonneg (by simp [z] : 0 ≤ z.re) (1 - s)
      have hre_le : |(1 - s).re| ≤ R := by simpa using hre_abs
      have him_le : |(1 - s).im| ≤ R := by simpa using him_neg
      have h2 : ‖z‖ ^ (1 - s).re ≤ (2 : ℝ) ^ R * (1 + |y|) ^ R := by
        rcases le_or_gt 0 (1 - s).re with hr | hr
        · have ha : ‖z‖ ^ (1 - s).re ≤ (1 + |y|) ^ R :=
            (Real.rpow_le_rpow (norm_nonneg _) hz_hi hr).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y])
                (le_trans (le_abs_self _) hre_le))
          have hb : (1 : ℝ) ≤ (2 : ℝ) ^ R := Real.one_le_rpow (by norm_num) hR_pos
          nlinarith [Real.rpow_nonneg (by linarith [abs_nonneg y] : 0 ≤ 1 + |y|) R]
        · have ha : ‖z‖ ^ (1 - s).re ≤ (1 / 2 : ℝ) ^ (1 - s).re :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hz_lo hr.le
          have hb : (1 / 2 : ℝ) ^ (1 - s).re = (2 : ℝ) ^ (-(1 - s).re) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          have hc : (2 : ℝ) ^ (-(1 - s).re) ≤ (2 : ℝ) ^ R :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [neg_le_abs ((1 - s).re)])
          have hd : (1 : ℝ) ≤ (1 + |y|) ^ R :=
            Real.one_le_rpow (by linarith [abs_nonneg y]) hR_pos
          calc ‖z‖ ^ (1 - s).re ≤ (2 : ℝ) ^ R := ha.trans (hb ▸ hc)
            _ = (2 : ℝ) ^ R * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ R * (1 + |y|) ^ R := mul_le_mul_of_nonneg_left hd (by positivity)
      calc ‖z ^ (1 - s)‖
          ≤ Real.exp (Real.pi / 2 * |(1 - s).im|) * ‖z‖ ^ (1 - s).re := h1
        _ ≤ Real.exp (Real.pi / 2 * R) * ((2 : ℝ) ^ R * (1 + |y|) ^ R) := by gcongr
        _ = Real.exp (Real.pi / 2 * R) * (2 : ℝ) ^ R * (1 + |y|) ^ R := by ring
    have hcosh_inv : (Real.cosh (Real.pi * y) ^ 2)⁻¹ ≤ 4 * Real.exp (-2 * Real.pi * |y|) := by
      have hge := cosh_pi_mul_ge_exp_div_two y
      have hsq : Real.exp (Real.pi * |y|) ^ 2 / 4 ≤ Real.cosh (Real.pi * y) ^ 2 := by
        calc Real.exp (Real.pi * |y|) ^ 2 / 4 = (Real.exp (Real.pi * |y|) / 2) ^ 2 := by ring
          _ ≤ Real.cosh (Real.pi * y) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
      have hexp2 : Real.exp (Real.pi * |y|) ^ 2 = Real.exp (2 * Real.pi * |y|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc (Real.cosh (Real.pi * y) ^ 2)⁻¹
          ≤ (Real.exp (2 * Real.pi * |y|) / 4)⁻¹ := inv_anti₀ (by positivity) (hexp2 ▸ hsq)
        _ = 4 * Real.exp (-2 * Real.pi * |y|) := by
            rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
    have hlog_le := norm_log_half_add_mul_I_le y
    have hpow_mul : (1 + |y|) * (1 + |y|) ^ R = (1 + |y|) ^ (R + 1) := by
      calc (1 + |y|) * (1 + |y|) ^ R
          = (1 + |y|) ^ (1 : ℝ) * (1 + |y|) ^ R := by rw [Real.rpow_one]
        _ = (1 + |y|) ^ (1 + R) := (Real.rpow_add (by positivity) 1 R).symm
        _ = (1 + |y|) ^ (R + 1) := by ring_nf
    rw [show F' s y = (-Complex.log z * z ^ (1 - s)) / (Real.cosh (Real.pi * y) : ℂ) ^ 2 from rfl,
      norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos _).le, div_eq_mul_inv]
    calc ‖Complex.log z‖ * ‖z ^ (1 - s)‖ * (Real.cosh (Real.pi * y) ^ 2)⁻¹
        ≤ (3 * (1 + |y|)) * (Real.exp (Real.pi / 2 * R) * (2 : ℝ) ^ R * (1 + |y|) ^ R) *
            (4 * Real.exp (-2 * Real.pi * |y|)) := by gcongr
      _ = C * ((1 + |y|) * (1 + |y|) ^ R * Real.exp (-2 * Real.pi * |y|)) := by
          dsimp only [C]; ring
      _ = bound y := by rw [hpow_mul]
  have hbound_int : Integrable bound volume := by
    simpa only [bound, neg_mul] using
      (integrable_one_add_abs_rpow_mul_exp_neg_abs (R + 1)
        (by positivity : 0 < 2 * Real.pi)).const_mul C
  have hdiff : ∀ᵐ y : ℝ, ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (fun w ↦ F w y) (F' s y) s := by
    refine Eventually.of_forall fun y s _ ↦ ?_
    have hz_ne : (1 / 2 : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have hcp : HasDerivAt (fun w : ℂ ↦ ((1 / 2 : ℂ) + (y : ℂ) * I) ^ (1 - w))
        (((1 / 2 : ℂ) + (y : ℂ) * I) ^ (1 - s) * Complex.log ((1 / 2 : ℂ) + (y : ℂ) * I) * (-1))
        s := by
      simpa using ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s)).const_cpow (Or.inl hz_ne)
    refine (hcp.div_const ((Real.cosh (Real.pi * y) : ℂ) ^ 2)).congr_deriv ?_
    simp only [F']
    ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_mem hF_meas hF_int hF'_meas
    h_bound hbound_int hdiff).2
  have hball_eq : ballIntegral = fun s ↦ ((Real.pi : ℂ) / 2) * ∫ y : ℝ, F s y :=
    funext ballIntegral_eq_half_pi_mul_integral_cosh
  rw [hball_eq]
  exact (hmain.const_mul ((Real.pi : ℂ) / 2)).differentiableAt

/-- `ballIntegral` is analytic on neighborhoods everywhere on `ℂ`. -/
theorem analyticOnNhd_ballIntegral : AnalyticOnNhd ℂ ballIntegral univ :=
  differentiable_ballIntegral.differentiableOn.analyticOnNhd isOpen_univ

end Entireness

/-! ### Horizontal edge decay and vertical contour invariance -/

section ContourShift

private lemma sin_pi_mul_ne_zero_of_not_int {z : ℂ} (hz : ∀ n : ℤ, z ≠ (n : ℂ)) :
    Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
  intro h0
  have hsq := congrArg Complex.normSq h0
  rw [Complex.normSq_zero, normSq_sin_pi_mul] at hsq
  have hsinh : Real.sinh (Real.pi * z.im) = 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * z.re))]
  have him : z.im = 0 := by
    simpa [Real.pi_ne_zero] using Real.sinh_eq_zero.mp hsinh
  have hsin : Real.sin (Real.pi * z.re) = 0 := by nlinarith [hsinh]
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hre : z.re = n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  exact hz n (Complex.ext hre him)

private lemma ballIntegrand_differentiableOn_openStrip (s : ℂ) :
    DifferentiableOn ℂ (ballIntegrand s) {z : ℂ | 0 < z.re ∧ ∀ n : ℤ, z ≠ (n : ℂ)} := by
  intro z hz
  have hslit : z ∈ slitPlane := Or.inl hz.1
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 :=
    sin_pi_mul_ne_zero_of_not_int hz.2
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ 2 * w ^ (1 - s)) z :=
    ((differentiableAt_id.cpow_const hslit).const_mul _)
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w) ^ 2) z :=
    ((Complex.differentiable_sin.comp ((differentiable_const _).mul differentiable_id)) z).pow 2
  exact (h1.div h2 (pow_ne_zero 2 hsin_ne)).differentiableWithinAt

private lemma ballIntegrand_meromorphicOn_rightHalf (s : ℂ) {z : ℂ} (hz : 0 < z.re) :
    MeromorphicAt (ballIntegrand s) z := by
  have hcpow_an : AnalyticAt ℂ (fun w : ℂ ↦ w ^ (1 - s)) z :=
    (differentiableOn_id.cpow_const fun _ hw ↦ Or.inl hw).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ 2 * w ^ (1 - s)) z :=
    analyticAt_const.mul hcpow_an
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w) ^ 2) z :=
    ((Complex.analyticAt_sin.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl).pow 2)
  exact h1.meromorphicAt.div h2.meromorphicAt

private lemma tendsto_integral_horiz_ballIntegrand (s : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun Y : ℝ ↦ ∫ x in a..b, ballIntegrand s ((x : ℂ) + (sgn * Y : ℂ) * I))
      atTop (𝓝 0) := by
  let k : ℝ := max 0 (1 - s.re)
  let Cpow : ℝ := Real.exp (Real.pi / 2 * |s.im|) * max 1 (a ^ (1 - s.re))
  let C : ℝ := 16 * Real.pi ^ 2 * Cpow * |b - a|
  have hk0 : 0 ≤ k := le_max_left 0 (1 - s.re)
  have hCpow0 : 0 ≤ Cpow := by dsimp only [Cpow]; positivity
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hlim : Tendsto (fun Y : ℝ ↦ C * ((1 + b + Y) ^ k * Real.exp (-2 * Real.pi * Y)))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun Y : ℝ ↦
        (2 : ℝ) ^ k * (Y ^ k * Real.exp (-2 * Real.pi * Y))) atTop (𝓝 0) := by
      simpa only [neg_mul, mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (2 * Real.pi) (by positivity)).const_mul
          ((2 : ℝ) ^ k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hmul.const_mul C) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 + b)] with Y hY
      have h0 : 0 ≤ 1 + b + Y := by linarith
      exact mul_nonneg hC0 (mul_nonneg (Real.rpow_nonneg h0 _) (Real.exp_pos _).le)
    · filter_upwards [eventually_ge_atTop (1 + b)] with Y hY
      have hY0 : 0 < Y := by linarith
      have hle : 1 + b + Y ≤ 2 * Y := by linarith
      have hpow_le : (1 + b + Y) ^ k ≤ 2 ^ k * Y ^ k := by
        rw [← Real.mul_rpow (by norm_num) hY0.le]
        exact Real.rpow_le_rpow (by linarith) hle hk0
      calc C * ((1 + b + Y) ^ k * Real.exp (-2 * Real.pi * Y))
          ≤ C * ((2 ^ k * Y ^ k) * Real.exp (-2 * Real.pi * Y)) := by gcongr
        _ = C * (2 ^ k * (Y ^ k * Real.exp (-2 * Real.pi * Y))) := by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y (hY : 1 ≤ Y)
  have hY_abs : 1 ≤ |sgn * Y| := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hY)]
    rcases hsgn with rfl | rfl <;> simpa using hY
  have hle_const : ∀ x ∈ uIoc a b,
      ‖ballIntegrand s ((x : ℂ) + (sgn * Y : ℂ) * I)‖ ≤
        16 * Real.pi ^ 2 * Cpow * ((1 + b + Y) ^ k * Real.exp (-2 * Real.pi * Y)) := by
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hx0 : a ≤ x := hx.1.le
    have hxb : x ≤ b := hx.2
    have hxa : 0 < x := ha.trans_le hx0
    set z : ℂ := (x : ℂ) + (sgn * Y : ℂ) * I
    have hz_re : z.re = x := by simp [z]
    have hz_im : z.im = sgn * Y := by simp [z]
    have hz_lo : a ≤ ‖z‖ := hx0.trans (by simpa [z] using norm_re_add_im_ge_re x (sgn * Y) hxa.le)
    have hz_hi : ‖z‖ ≤ b + Y := by
      have h1 := norm_re_add_im_le x (sgn * Y)
      have h2 : |sgn * Y| = Y := by
        rw [abs_mul]; rcases hsgn with rfl | rfl <;> simp [le_trans zero_le_one hY]
      rw [abs_of_pos hxa, h2] at h1
      exact (show ‖z‖ = ‖(x : ℂ) + ((sgn * Y : ℝ) : ℂ) * I‖ by push_cast [z]; rfl) ▸
        (h1.trans (by linarith))
    have hcpow : ‖z ^ (1 - s)‖ ≤ Cpow * (1 + b + Y) ^ k := by
      have h1 := norm_cpow_le_of_re_nonneg (hz_re ▸ hxa.le) (1 - s)
      have hre1 : (1 - s).re = 1 - s.re := by simp
      have him1 : (1 - s).im = -s.im := by simp
      have h2 : ‖z‖ ^ (1 - s).re ≤ max (a ^ (1 - s).re) ((b + Y) ^ (1 - s).re) := by
        rcases le_or_gt 0 (1 - s).re with hr | hr
        · exact (Real.rpow_le_rpow (norm_nonneg _) hz_hi hr).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos ha hz_lo hr.le).trans (le_max_left _ _)
      have h3 := rpow_le_one_add_abs_max (r := (1 - s).re) ha (by linarith : a ≤ b + Y)
      rw [hre1, him1, abs_neg] at h1
      rw [hre1] at h2 h3
      calc ‖z ^ (1 - s)‖
          ≤ Real.exp (Real.pi / 2 * |s.im|) * ‖z‖ ^ (1 - s.re) := h1
        _ ≤ Real.exp (Real.pi / 2 * |s.im|) * (max 1 (a ^ (1 - s.re)) * (1 + (b + Y)) ^ k) := by
            gcongr; exact h2.trans h3
        _ = Cpow * (1 + b + Y) ^ k := by dsimp only [Cpow]; ring_nf
    have hsin_inv : (‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2)⁻¹ ≤
        16 * Real.exp (-2 * Real.pi * Y) := by
      have hge := norm_sin_pi_mul_sq_ge_exp_of_one_le_abs (hz_im ▸ hY_abs)
      have h2 : |z.im| = Y := by
        rw [hz_im, abs_mul]; rcases hsgn with rfl | rfl <;> simp [le_trans zero_le_one hY]
      rw [h2] at hge
      calc (‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2)⁻¹
          ≤ (Real.exp (2 * Real.pi * Y) / 16)⁻¹ := inv_anti₀ (by positivity) hge
        _ = 16 * Real.exp (-2 * Real.pi * Y) := by
            rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
    have hk_nn : 0 ≤ (1 + b + Y) ^ k := Real.rpow_nonneg (by linarith) k
    rw [ballIntegrand_apply, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, div_eq_mul_inv]
    calc Real.pi ^ 2 * ‖z ^ (1 - s)‖ * (‖Complex.sin ((Real.pi : ℂ) * z)‖ ^ 2)⁻¹
        ≤ Real.pi ^ 2 * (Cpow * (1 + b + Y) ^ k) * (16 * Real.exp (-2 * Real.pi * Y)) := by
          gcongr
      _ = 16 * Real.pi ^ 2 * Cpow * ((1 + b + Y) ^ k * Real.exp (-2 * Real.pi * Y)) := by ring
  calc ‖∫ x in a..b, ballIntegrand s ((x : ℂ) + (sgn * Y : ℂ) * I)‖
      ≤ (16 * Real.pi ^ 2 * Cpow * ((1 + b + Y) ^ k * Real.exp (-2 * Real.pi * Y))) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hle_const
    _ = C * ((1 + b + Y) ^ k * Real.exp (-2 * Real.pi * Y)) := by
        dsimp only [C]; ring

private lemma continuousOn_ballIntegrand_of_re_pos_ne_int (s : ℂ) {K : Set ℂ}
    (hK : ∀ z ∈ K, 0 < z.re ∧ ∀ n : ℤ, z ≠ (n : ℂ)) :
    ContinuousOn (ballIntegrand s) K :=
  (ballIntegrand_differentiableOn_openStrip s).continuousOn.mono hK

/-- **Vertical contour shift inside `(0, 1)`**: for any `a ∈ (0, 1)` and any `s : ℂ`,
`ballIntegral s = (2 * π * I)⁻¹ * ∫ y : ℝ, Complex.I * ballIntegrand s (a + y * I)`. -/
theorem ballIntegral_eq_vertical_line {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (s : ℂ) :
    ballIntegral s = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y : ℝ, Complex.I * ballIntegrand s ((a : ℂ) + (y : ℂ) * I) := by
  have ha_int : ∀ n : ℤ, a ≠ n := fun n h ↦ by
    have hn0 : (0 : ℝ) < n := h ▸ ha0
    have hn1 : (n : ℝ) < 1 := h ▸ ha1
    have i1 : (0 : ℤ) < n := by exact_mod_cast hn0
    have i2 : n < 1 := by exact_mod_cast hn1
    omega
  have h12_int : ∀ n : ℤ, (1 / 2 : ℝ) ≠ n := fun n h ↦ by
    have i1 : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have i2 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  let xa : ℝ := min a (1 / 2)
  let xb : ℝ := max a (1 / 2)
  have hxa0 : 0 < xa := lt_min ha0 (by norm_num)
  have hxb1 : xb < 1 := max_lt ha1 (by norm_num)
  have hxab : xa ≤ xb := min_le_max
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_sub : U ⊆ {z : ℂ | 0 < z.re ∧ ∀ n : ℤ, z ≠ (n : ℂ)} := fun z hz ↦
    ⟨hz.1, fun n hzn ↦ by
      have hr : (n : ℝ) = z.re := by simpa using congrArg Complex.re hzn.symm
      have i1 : 0 < n := by exact_mod_cast (hr ▸ hz.1)
      have i2 : n < 1 := by exact_mod_cast (hr ▸ hz.2)
      omega⟩
  have hrect_eq : ∀ Y : ℝ, 0 < Y →
      (∫ y in -Y..Y, Complex.I * ballIntegrand s ((xb : ℂ) + (y : ℂ) * I)) -
        (∫ y in -Y..Y, Complex.I * ballIntegrand s ((xa : ℂ) + (y : ℂ) * I)) =
      (∫ x in xa..xb, ballIntegrand s ((x : ℂ) + (Y : ℂ) * I)) -
        ∫ x in xa..xb, ballIntegrand s ((x : ℂ) + (-Y : ℂ) * I) := by
    intro Y hY
    let z₀ : ℂ := (xa : ℂ) - (Y : ℂ) * I
    let w₀ : ℂ := (xb : ℂ) + (Y : ℂ) * I
    have hrect_sub : Rectangle z₀ w₀ ⊆ U := fun z hz ↦ by
      have hre : z.re ∈ uIcc xa xb := by simpa [z₀, w₀, Rectangle, mem_reProdIm] using hz.1
      rw [uIcc_of_le hxab] at hre
      exact ⟨lt_of_lt_of_le hxa0 hre.1, lt_of_le_of_lt hre.2 hxb1⟩
    have hcont_fr : ContinuousOn (ballIntegrand s) (frontier (Rectangle z₀ w₀)) :=
      continuousOn_ballIntegrand_of_re_pos_ne_int s fun z hz ↦
        hU_sub (hrect_sub (isClosed_rectangle z₀ w₀ |>.frontier_subset hz))
    have hcauchy := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      (S := ∅) hU_open ((ballIntegrand_differentiableOn_openStrip s).mono (by
        intro z hz; exact hU_sub hz.1))
      (fun x hx _ ↦ False.elim (Finset.notMem_empty x hx))
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
      (by simp) (by simp) (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    simp only [Finset.sum_empty, mul_zero] at hcauchy
    rw [Complex.integral_rectBoundary hcont_fr] at hcauchy
    have hre_z0 : z₀.re = xa := by simp [z₀]
    have hre_w0 : w₀.re = xb := by simp [w₀]
    have him_z0 : z₀.im = -Y := by simp [z₀]
    have him_w0 : w₀.im = Y := by simp [w₀]
    rw [hre_z0, hre_w0, him_z0, him_w0] at hcauchy
    have h1 : Complex.I • (∫ y in -Y..Y, ballIntegrand s ((xb : ℂ) + (y : ℂ) * I)) =
        ∫ y in -Y..Y, Complex.I * ballIntegrand s ((xb : ℂ) + (y : ℂ) * I) := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have h2 : Complex.I • (∫ y in -Y..Y, ballIntegrand s ((xa : ℂ) + (y : ℂ) * I)) =
        ∫ y in -Y..Y, Complex.I * ballIntegrand s ((xa : ℂ) + (y : ℂ) * I) := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    rw [h1, h2] at hcauchy
    simp only [ofReal_neg] at hcauchy
    linear_combination hcauchy
  have hint_xa : Integrable (fun y : ℝ ↦ Complex.I * ballIntegrand s ((xa : ℂ) + (y : ℂ) * I)) :=
    (integrable_ballIntegrand_vertical s hxa0 (fun n h ↦ by
      rcases min_choice a (1 / 2) with hmin | hmin
      · exact ha_int n (hmin.symm.trans h)
      · exact h12_int n (hmin.symm.trans h))).const_mul _
  have hint_xb : Integrable (fun y : ℝ ↦ Complex.I * ballIntegrand s ((xb : ℂ) + (y : ℂ) * I)) :=
    (integrable_ballIntegrand_vertical s (lt_of_lt_of_le hxa0 hxab) (fun n h ↦ by
      rcases max_choice a (1 / 2) with hmax | hmax
      · exact ha_int n (hmax.symm.trans h)
      · exact h12_int n (hmax.symm.trans h))).const_mul _
  have hlim_lhs : Tendsto (fun Y : ℝ ↦
      (∫ y in -Y..Y, Complex.I * ballIntegrand s ((xb : ℂ) + (y : ℂ) * I)) -
        ∫ y in -Y..Y, Complex.I * ballIntegrand s ((xa : ℂ) + (y : ℂ) * I))
      atTop
      (𝓝 ((∫ y : ℝ, Complex.I * ballIntegrand s ((xb : ℂ) + (y : ℂ) * I)) -
        ∫ y : ℝ, Complex.I * ballIntegrand s ((xa : ℂ) + (y : ℂ) * I))) :=
    (intervalIntegral_tendsto_integral hint_xb tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hint_xa tendsto_neg_atTop_atBot tendsto_id)
  have hlim_rhs : Tendsto (fun Y : ℝ ↦
      (∫ x in xa..xb, ballIntegrand s ((x : ℂ) + (Y : ℂ) * I)) -
        ∫ x in xa..xb, ballIntegrand s ((x : ℂ) + (-Y : ℂ) * I))
      atTop (𝓝 0) := by
    have hpos := tendsto_integral_horiz_ballIntegrand s hxa0 hxab 1 (Or.inl rfl)
    have hneg := tendsto_integral_horiz_ballIntegrand s hxa0 hxab (-1) (Or.inr rfl)
    simpa only [ofReal_one, ofReal_neg, one_mul, neg_one_mul, sub_zero] using hpos.sub hneg
  have hlim_ev : Tendsto (fun Y : ℝ ↦
      (∫ x in xa..xb, ballIntegrand s ((x : ℂ) + (Y : ℂ) * I)) -
        ∫ x in xa..xb, ballIntegrand s ((x : ℂ) + (-Y : ℂ) * I))
      atTop
      (𝓝 ((∫ y : ℝ, Complex.I * ballIntegrand s ((xb : ℂ) + (y : ℂ) * I)) -
        ∫ y : ℝ, Complex.I * ballIntegrand s ((xa : ℂ) + (y : ℂ) * I))) :=
    hlim_lhs.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      exact hrect_eq Y hY)
  have heq_ab : ∫ y : ℝ, Complex.I * ballIntegrand s ((xb : ℂ) + (y : ℂ) * I) =
      ∫ y : ℝ, Complex.I * ballIntegrand s ((xa : ℂ) + (y : ℂ) * I) :=
    sub_eq_zero.mp (tendsto_nhds_unique hlim_ev hlim_rhs)
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  rw [ballIntegral_apply]
  congr 1
  rcases le_total a (1 / 2) with hle | hle
  · have h1 : xa = a := min_eq_left hle
    have h2 : xb = 1 / 2 := max_eq_right hle
    rw [h1, h2, hhalf] at heq_ab
    exact heq_ab
  · have h1 : xa = 1 / 2 := min_eq_right hle
    have h2 : xb = a := max_eq_left hle
    rw [h1, h2, hhalf] at heq_ab
    exact heq_ab.symm

end ContourShift

/-! ### Double-pole residues and evaluation for $\mathrm{Re}(s) > 1$ -/

section RightHalfPlane

/-- Residue of `ballIntegrand s` at every positive integer `n : ℕ` (`1 ≤ n`):
`residue (ballIntegrand s) n = (1 - s) / (n : ℂ) ^ s`. -/
theorem residue_ballIntegrand_natCast (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.Contour.residue (ballIntegrand s) (n : ℂ) = (1 - s) / (n : ℂ) ^ s := by
  let g : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) ^ 2 * z ^ (1 - s)
  let h : ℂ → ℂ := fun z ↦ Complex.sin ((Real.pi : ℂ) * z) ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnslit : (n : ℂ) ∈ slitPlane := Or.inl (by simpa using hn_pos)
  have hg_an : AnalyticAt ℂ g (n : ℂ) :=
    analyticAt_const.mul ((differentiableOn_id.cpow_const fun _ hw ↦ Or.inl hw).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hn_pos)))
  have hh_an : AnalyticAt ℂ h (n : ℂ) :=
    (Complex.analyticAt_sin.comp_of_eq (analyticAt_const.mul analyticAt_id) rfl).pow 2
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh0 : h (n : ℂ) = 0 := by
    simp [h, mul_comm (Real.pi : ℂ) (n : ℂ), Complex.sin_nat_mul_pi]
  have hd_h : deriv h = fun z : ℂ ↦ (Real.pi : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * z) := by
    ext z
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w))
        (Complex.cos ((Real.pi : ℂ) * z) * (Real.pi : ℂ)) z :=
      ((Complex.hasDerivAt_sin ((Real.pi : ℂ) * z)).comp z
        ((hasDerivAt_id z).const_mul (Real.pi : ℂ))).congr_deriv (by ring)
    have h2 : HasDerivAt h (2 * Complex.sin ((Real.pi : ℂ) * z) *
        (Complex.cos ((Real.pi : ℂ) * z) * (Real.pi : ℂ))) z := by
      have hsq : (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w) ^ 2) = h := rfl
      rw [← hsq]
      exact (h1.pow 2).congr_deriv (by ring)
    rw [h2.deriv, show 2 * (Real.pi : ℂ) * z = 2 * ((Real.pi : ℂ) * z) by ring,
      Complex.sin_two_mul]
    ring
  have hd2_h : iteratedDeriv 2 h =
      fun z : ℂ ↦ 2 * (Real.pi : ℂ) ^ 2 * Complex.cos (2 * (Real.pi : ℂ) * z) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd_h]
    ext z
    have hd : HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * Complex.sin (2 * (Real.pi : ℂ) * w))
        ((Real.pi : ℂ) * (Complex.cos (2 * (Real.pi : ℂ) * z) * (2 * (Real.pi : ℂ)))) z :=
      ((((Complex.hasDerivAt_sin (2 * (Real.pi : ℂ) * z)).comp z
        ((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ)))).const_mul (Real.pi : ℂ))).congr_deriv
        (by ring)
    rw [hd.deriv]
    ring
  have hd3_h : iteratedDeriv 3 h =
      fun z : ℂ ↦ -4 * (Real.pi : ℂ) ^ 3 * Complex.sin (2 * (Real.pi : ℂ) * z) := by
    conv_lhs => rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2_h]
    ext z
    have hd : HasDerivAt
        (fun w : ℂ ↦ 2 * (Real.pi : ℂ) ^ 2 * Complex.cos (2 * (Real.pi : ℂ) * w))
        (2 * (Real.pi : ℂ) ^ 2 * (-Complex.sin (2 * (Real.pi : ℂ) * z) * (2 * (Real.pi : ℂ))))
        z :=
      ((((Complex.hasDerivAt_cos (2 * (Real.pi : ℂ) * z)).comp z
        ((hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ)))).const_mul
        (2 * (Real.pi : ℂ) ^ 2))).congr_deriv (by ring)
    rw [hd.deriv]
    ring
  have hmul : 2 * (Real.pi : ℂ) * (n : ℂ) = ((2 * n : ℕ) : ℂ) * (Real.pi : ℂ) := by
    push_cast; ring
  have hh1 : deriv h (n : ℂ) = 0 := by
    rw [hd_h]; dsimp only
    rw [hmul, Complex.sin_nat_mul_pi, mul_zero]
  have hh2 : iteratedDeriv 2 h (n : ℂ) = 2 * (Real.pi : ℂ) ^ 2 := by
    rw [hd2_h]; dsimp only
    rw [hmul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      Real.cos_nat_mul_pi]
    simp [pow_mul]
  have hh3 : iteratedDeriv 3 h (n : ℂ) = 0 := by
    rw [hd3_h]; dsimp only
    rw [hmul, Complex.sin_nat_mul_pi, mul_zero]
  have hh2_ne : iteratedDeriv 2 h (n : ℂ) ≠ 0 := by
    rw [hh2]
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hpi_ne)
  have hd_g : deriv g (n : ℂ) = (Real.pi : ℂ) ^ 2 * (1 - s) * (n : ℂ) ^ (-s) := by
    have hd : HasDerivAt g ((Real.pi : ℂ) ^ 2 * ((1 - s) * (n : ℂ) ^ (1 - s - 1))) (n : ℂ) :=
      (((hasDerivAt_id (n : ℂ)).cpow_const (c := 1 - s) hnslit).const_mul
        ((Real.pi : ℂ) ^ 2)).congr_deriv (by simp only [id_eq]; ring)
    rw [hd.deriv, show (1 - s - 1 : ℂ) = -s by ring]
    ring
  change TauCeti.Contour.residue (fun z ↦ g z / h z) (n : ℂ) = (1 - s) / (n : ℂ) ^ s
  rw [TauCeti.Contour.residue_div_of_double_zero hg_an hh_an hh0 hh1 hh2_ne, hh2, hh3, hd_g,
    Complex.cpow_neg]
  field_simp [hpi_ne]
  ring

private lemma ballIntegral_sub_right_edge_eq_sum (s : ℂ) (N : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ y : ℝ, Complex.I * ballIntegrand s (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I)) -
      ballIntegral s =
      ∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s := by
  let xR : ℝ := (N : ℝ) + 1 / 2
  have hxR_pos : 0 < xR := by positivity
  have hxL_le : (1 / 2 : ℝ) ≤ xR := by dsimp [xR]; linarith [Nat.cast_nonneg (α := ℝ) N]
  let S : Finset ℂ := (Finset.range N).image fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < (N : ℝ) + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hxR_int : ∀ m : ℤ, xR ≠ m := fun m hm ↦ by
    have h1 : ((2 * (N : ℤ) + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
      push_cast; linarith [show (N : ℝ) + 1 / 2 = m from hm]
    have hi : 2 * (N : ℤ) + 1 = 2 * m := Int.cast_injective h1
    omega
  have h12_int : ∀ m : ℤ, (1 / 2 : ℝ) ≠ m := fun m hm ↦ by
    have h1 : ((1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have hi : (1 : ℤ) = 2 * m := Int.cast_injective h1
    omega
  have hrect_eq : ∀ Y : ℝ, 0 < Y →
      (∫ y in -Y..Y, Complex.I * ballIntegrand s ((xR : ℂ) + (y : ℂ) * I)) -
        (∫ y in -Y..Y, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * Complex.I) *
          (∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s) =
      (∫ x in (1 / 2 : ℝ)..xR, ballIntegrand s ((x : ℂ) + (Y : ℂ) * I)) -
        ∫ x in (1 / 2 : ℝ)..xR, ballIntegrand s ((x : ℂ) + (-Y : ℂ) * I) := by
    intro Y hY
    let z₀ : ℂ := (1 / 2 : ℂ) - (Y : ℂ) * I
    let w₀ : ℂ := (xR : ℂ) + (Y : ℂ) * I
    have hz0_re : z₀.re = 1 / 2 := by simp [z₀]
    have hw0_re : w₀.re = xR := by simp [w₀]
    have hz0_im : z₀.im = -Y := by simp [z₀]
    have hw0_im : w₀.im = Y := by simp [w₀]
    have hrect_sub : Rectangle z₀ w₀ ⊆ U := fun z hz ↦ by
      have hre : z.re ∈ uIcc (1 / 2 : ℝ) xR := by
        simpa [z₀, w₀, Rectangle, mem_reProdIm] using hz.1
      rw [uIcc_of_le hxL_le] at hre
      exact ⟨lt_of_lt_of_le (by norm_num) hre.1, by dsimp [xR] at hre; linarith [hre.2]⟩
    have hS_in : ∀ p ∈ S, p ∈ Ioo z₀.re w₀.re ×ℂ Ioo z₀.im w₀.im := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      have hkN : k < N := Finset.mem_range.mp hk
      have hre_k : (((k + 1 : ℕ) : ℂ)).re = (k : ℝ) + 1 := by simp
      have him_k : (((k + 1 : ℕ) : ℂ)).im = 0 := by simp
      have hkn : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
      rw [mem_reProdIm, mem_Ioo, mem_Ioo, hz0_re, hw0_re, hz0_im, hw0_im, hre_k, him_k]
      exact ⟨⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [xR]; linarith⟩,
        ⟨by linarith, by linarith⟩⟩
    have hoff : ∀ t ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary z₀ w₀ t ∉ (↑S : Set ℂ) := by
      intro t _ htS
      have hfr : Complex.rectBoundary z₀ w₀ t ∈ frontier (Rectangle z₀ w₀) :=
        Complex.rectBoundary_mem_frontier t
      have hint : Complex.rectBoundary z₀ w₀ t ∈ interior (Rectangle z₀ w₀) := by
        rw [Complex.interior_rectangle (by rw [hz0_re, hw0_re]; exact hxL_le)
          (by rw [hz0_im, hw0_im]; linarith)]
        exact hS_in _ (Finset.mem_coe.mp htS)
      exact disjoint_left.mp disjoint_interior_frontier hint hfr
    have hdiff_on : DifferentiableOn ℂ (ballIntegrand s) (U \ (↑S : Set ℂ)) := by
      refine (ballIntegrand_differentiableOn_openStrip s).mono ?_
      rintro z ⟨hzU, hzS⟩
      refine ⟨hzU.1, fun m hzm ↦ ?_⟩
      apply hzS
      rw [Finset.mem_coe, Finset.mem_image]
      have hm_re : (m : ℝ) = z.re := by simpa using congrArg Complex.re hzm.symm
      have hm1 : 0 < m := by exact_mod_cast (hm_re ▸ hzU.1)
      have hm2 : m < (N : ℤ) + 1 := by exact_mod_cast (hm_re ▸ hzU.2)
      refine ⟨(m - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      have hnat : ((m - 1).toNat + 1 : ℤ) = m := by omega
      calc (((m - 1).toNat + 1 : ℕ) : ℂ) = (((m - 1).toNat + 1 : ℤ) : ℂ) := by push_cast; rfl
        _ = (m : ℂ) := by rw [hnat]
        _ = z := hzm.symm
    have hcont_fr : ContinuousOn (ballIntegrand s) (frontier (Rectangle z₀ w₀)) := by
      refine continuousOn_ballIntegrand_of_re_pos_ne_int s fun z hz ↦ ?_
      have hrect_z := (isClosed_rectangle z₀ w₀).frontier_subset hz
      refine ⟨(hrect_sub hrect_z).1, fun m hzm ↦ ?_⟩
      rw [Complex.frontier_rectangle, hz0_re, hw0_re, hz0_im, hw0_im, uIcc_of_le hxL_le,
        uIcc_of_le (by linarith : -Y ≤ Y)] at hz
      rcases hz with ⟨_, him⟩ | ⟨hre, _⟩
      · have h0 : z.im = 0 := by rw [hzm]; simp
        rw [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at him
        rcases him with h1 | h2 <;> linarith
      · have hm_re : z.re = m := by rw [hzm]; simp
        rw [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hre
        rcases hre with h1 | h2
        · exact h12_int m (h1.symm.trans hm_re)
        · exact hxR_int m (h2.symm.trans hm_re)
    have hres_sum :
        ∑ p ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 p *
            TauCeti.Contour.residue (ballIntegrand s) p =
          ∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s := by
      have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
          ((a + 1 : ℕ) : ℂ) = ((b + 1 : ℕ) : ℂ) → a = b := by
        intro a _ b _ hab
        have : a + 1 = b + 1 := Nat.cast_injective hab
        omega
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hp_mem : ((k + 1 : ℕ) : ℂ) ∈ S :=
        Finset.mem_image_of_mem _ hk
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (hS_in _ hp_mem), one_mul,
        residue_ballIntegrand_natCast s (by omega : 1 ≤ k + 1)]
    have hcauchy := TauCeti.Contour.classicalResidueTheorem_nullHomologous
      hU_open hdiff_on (fun p _ hpU ↦ ballIntegrand_meromorphicOn_rightHalf s hpU.1)
      (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
      (by simp) hoff (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
    rw [hres_sum, Complex.integral_rectBoundary hcont_fr, hz0_re, hw0_re, hz0_im, hw0_im] at hcauchy
    have hhalf_eq : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    rw [hhalf_eq] at hcauchy
    have h1 : Complex.I • (∫ y in -Y..Y, ballIntegrand s ((xR : ℂ) + (y : ℂ) * I)) =
        ∫ y in -Y..Y, Complex.I * ballIntegrand s ((xR : ℂ) + (y : ℂ) * I) := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    have h2 : Complex.I • (∫ y in -Y..Y, ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I)) =
        ∫ y in -Y..Y, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I) := by
      rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    rw [h1, h2] at hcauchy
    simp only [ofReal_neg] at hcauchy
    linear_combination hcauchy
  have hint_R :
      Integrable (fun y : ℝ ↦ Complex.I * ballIntegrand s ((xR : ℂ) + (y : ℂ) * I)) :=
    (integrable_ballIntegrand_vertical s hxR_pos hxR_int).const_mul _
  have hint_L :
      Integrable (fun y : ℝ ↦ Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I)) := by
    have hhalf_eq : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
    simpa only [hhalf_eq] using
      (integrable_ballIntegrand_vertical s (by norm_num) h12_int).const_mul Complex.I
  have hlim_lhs : Tendsto (fun Y : ℝ ↦
      (∫ y in -Y..Y, Complex.I * ballIntegrand s ((xR : ℂ) + (y : ℂ) * I)) -
        (∫ y in -Y..Y, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * Complex.I) *
          (∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s))
      atTop
      (𝓝 ((∫ y : ℝ, Complex.I * ballIntegrand s ((xR : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * Complex.I) *
          (∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s))) :=
    ((intervalIntegral_tendsto_integral hint_R tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hint_L tendsto_neg_atTop_atBot tendsto_id)).sub_const _
  have hlim_rhs : Tendsto (fun Y : ℝ ↦
      (∫ x in (1 / 2 : ℝ)..xR, ballIntegrand s ((x : ℂ) + (Y : ℂ) * I)) -
        ∫ x in (1 / 2 : ℝ)..xR, ballIntegrand s ((x : ℂ) + (-Y : ℂ) * I))
      atTop (𝓝 0) := by
    have hpos := tendsto_integral_horiz_ballIntegrand s (by norm_num) hxL_le 1 (Or.inl rfl)
    have hneg := tendsto_integral_horiz_ballIntegrand s (by norm_num) hxL_le (-1) (Or.inr rfl)
    simpa only [ofReal_one, ofReal_neg, one_mul, neg_one_mul, sub_zero] using hpos.sub hneg
  have hlim_ev : Tendsto (fun Y : ℝ ↦
      (∫ x in (1 / 2 : ℝ)..xR, ballIntegrand s ((x : ℂ) + (Y : ℂ) * I)) -
        ∫ x in (1 / 2 : ℝ)..xR, ballIntegrand s ((x : ℂ) + (-Y : ℂ) * I))
      atTop
      (𝓝 ((∫ y : ℝ, Complex.I * ballIntegrand s ((xR : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * Complex.I) *
          (∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s))) :=
    hlim_lhs.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
      exact hrect_eq Y hY)
  have hdiff_eq :
      (∫ y : ℝ, Complex.I * ballIntegrand s ((xR : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I)) =
      (2 * (Real.pi : ℂ) * Complex.I) *
        (∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s) :=
    sub_eq_zero.mp (tendsto_nhds_unique hlim_ev hlim_rhs)
  rw [ballIntegral_apply]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hxR_eq : ((xR : ℂ)) = ((N : ℝ) + 1 / 2 : ℂ) := by push_cast [xR]; rfl
  rw [← hxR_eq]
  calc (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ y : ℝ, Complex.I * ballIntegrand s ((xR : ℂ) + (y : ℂ) * I)) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ y : ℝ, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I))
      = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ((∫ y : ℝ, Complex.I * ballIntegrand s ((xR : ℂ) + (y : ℂ) * I)) -
            (∫ y : ℝ, Complex.I * ballIntegrand s ((1 / 2 : ℂ) + (y : ℂ) * I))) := by ring
    _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((2 * (Real.pi : ℂ) * Complex.I) *
          ∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s) := by rw [hdiff_eq]
    _ = ∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s :=
        inv_mul_cancel_left₀ h2piI _

private lemma tendsto_right_edge_ballIntegral_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ y : ℝ, Complex.I * ballIntegrand s (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I))
      atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun y ↦ (Real.cosh (Real.pi * y) ^ 2)⁻¹
  have hg_int : Integrable g volume := by
    have h4 : Integrable (fun y : ℝ ↦ 4 * ((1 + |y|) ^ (0 : ℝ) * Real.exp (-2 * Real.pi * |y|)))
        volume := by
      simpa only [neg_mul] using
        (integrable_one_add_abs_rpow_mul_exp_neg_abs 0 (by positivity : 0 < 2 * Real.pi)).const_mul
          4
    refine h4.mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2).inv₀
        (fun y ↦ pow_ne_zero 2 (Real.cosh_pos _).ne') |>.aestronglyMeasurable
    · have hge := cosh_pi_mul_ge_exp_div_two y
      have hsq : Real.exp (Real.pi * |y|) ^ 2 / 4 ≤ Real.cosh (Real.pi * y) ^ 2 := by
        calc Real.exp (Real.pi * |y|) ^ 2 / 4 = (Real.exp (Real.pi * |y|) / 2) ^ 2 := by ring
          _ ≤ Real.cosh (Real.pi * y) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
      have hexp2 : Real.exp (Real.pi * |y|) ^ 2 = Real.exp (2 * Real.pi * |y|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      calc (Real.cosh (Real.pi * y) ^ 2)⁻¹
          ≤ (Real.exp (2 * Real.pi * |y|) / 4)⁻¹ := inv_anti₀ (by positivity) (hexp2 ▸ hsq)
        _ = 4 * ((1 + |y|) ^ (0 : ℝ) * Real.exp (-2 * Real.pi * |y|)) := by
            rw [Real.rpow_zero, one_mul, inv_div, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
  let Ig : ℝ := ∫ y : ℝ, g y
  have hIg_nn : 0 ≤ Ig := integral_nonneg fun y ↦ inv_nonneg.mpr (sq_nonneg _)
  let C : ℝ := ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
    (Real.pi ^ 2 * Real.exp (Real.pi / 2 * |s.im|)) * Ig
  have hpow_lim : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1 / 2) ^ (1 - s.re)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 - s.re)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s.re)) |>.congr (fun x ↦ by ring_nf)
    exact h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hpow_lim.const_mul C)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards with N
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hbound : ∀ y : ℝ,
      ‖Complex.I * ballIntegrand s (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
        (Real.pi ^ 2 * Real.exp (Real.pi / 2 * |s.im|) * ((N : ℝ) + 1 / 2) ^ (1 - s.re)) * g y := by
    intro y
    set z : ℂ := ((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I
    have hrew : ((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I = z := rfl
    have hrew2 : (((N : ℝ) + 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I = z := by push_cast [z]; rfl
    have hz_re : z.re = (N : ℝ) + 1 / 2 := by simp [z]
    have hz_lo : (N : ℝ) + 1 / 2 ≤ ‖z‖ := by
      rw [← hrew2]
      exact norm_re_add_im_ge_re ((N : ℝ) + 1 / 2) y hN_pos.le
    have hcpow :
        ‖z ^ (1 - s)‖ ≤ Real.exp (Real.pi / 2 * |s.im|) * ((N : ℝ) + 1 / 2) ^ (1 - s.re) := by
      have h1 := norm_cpow_le_of_re_nonneg (hz_re ▸ hN_pos.le) (1 - s)
      have hre1 : (1 - s).re = 1 - s.re := by simp
      have him1 : (1 - s).im = -s.im := by simp
      have h2 : ‖z‖ ^ (1 - s.re) ≤ ((N : ℝ) + 1 / 2) ^ (1 - s.re) :=
        Real.rpow_le_rpow_of_nonpos hN_pos hz_lo (by linarith)
      rw [hre1, him1, abs_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    have hsin : ‖Complex.sin ((Real.pi : ℂ) * z) ^ 2‖ = Real.cosh (Real.pi * y) ^ 2 := by
      rw [norm_pow]
      have hs1 := sin_pi_mul_half_int_add_mul_I N y
      rw [hrew] at hs1
      rw [hs1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.cosh_pos _).le]
    rw [norm_mul, Complex.norm_I, one_mul, ballIntegrand_apply, norm_div, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hsin, div_eq_mul_inv]
    change Real.pi ^ 2 * ‖z ^ (1 - s)‖ * g y ≤ _
    have hg_nn : 0 ≤ g y := inv_nonneg.mpr (sq_nonneg _)
    calc Real.pi ^ 2 * ‖z ^ (1 - s)‖ * g y
        ≤ Real.pi ^ 2 * (Real.exp (Real.pi / 2 * |s.im|) * ((N : ℝ) + 1 / 2) ^ (1 - s.re)) *
            g y := by gcongr
      _ = (Real.pi ^ 2 * Real.exp (Real.pi / 2 * |s.im|) * ((N : ℝ) + 1 / 2) ^ (1 - s.re)) *
            g y := by ring
  have hint_norm :
      ‖∫ y : ℝ, Complex.I * ballIntegrand s (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I)‖ ≤
        (Real.pi ^ 2 * Real.exp (Real.pi / 2 * |s.im|) * ((N : ℝ) + 1 / 2) ^ (1 - s.re)) * Ig := by
    calc ‖∫ y : ℝ, Complex.I * ballIntegrand s (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y : ℝ, ‖Complex.I * ballIntegrand s (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (Real.pi ^ 2 * Real.exp (Real.pi / 2 * |s.im|) *
            ((N : ℝ) + 1 / 2) ^ (1 - s.re)) * g y :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hg_int.const_mul _) (Eventually.of_forall hbound)
      _ = (Real.pi ^ 2 * Real.exp (Real.pi / 2 * |s.im|) * ((N : ℝ) + 1 / 2) ^ (1 - s.re)) * Ig :=
          integral_const_mul _ _
  rw [norm_mul]
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
          ‖∫ y : ℝ, Complex.I * ballIntegrand s (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I)‖
      ≤ ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
          ((Real.pi ^ 2 * Real.exp (Real.pi / 2 * |s.im|) * ((N : ℝ) + 1 / 2) ^ (1 - s.re)) * Ig) :=
        mul_le_mul_of_nonneg_left hint_norm (norm_nonneg _)
    _ = C * ((N : ℝ) + 1 / 2) ^ (1 - s.re) := by dsimp only [C]; ring

/-- **Ball's residue evaluation on `1 < s.re`**: for every `s : ℂ` with `1 < s.re`,
`ballIntegral s = (s - 1) * riemannZeta s`. -/
theorem ballIntegral_eq_sub_one_mul_zeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ballIntegral s = (s - 1) * riemannZeta s := by
  have hsum : Summable (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ s) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  have hlim_sum :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (1 - s) / ((k + 1 : ℕ) : ℂ) ^ s)
        atTop (𝓝 ((1 - s) * riemannZeta s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat.const_mul (1 - s)
    rw [← zeta_eq_tsum_one_div_nat_add_one_cpow hs] at h1
    refine h1.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  have hlim_lhs :
      Tendsto (fun N : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ y : ℝ, Complex.I * ballIntegrand s (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I)) -
        ballIntegral s) atTop (𝓝 (0 - ballIntegral s)) :=
    (tendsto_right_edge_ballIntegral_zero hs).sub_const _
  have hlim_lhs' :
      Tendsto (fun N : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∫ y : ℝ, Complex.I * ballIntegrand s (((N : ℝ) + 1 / 2 : ℂ) + (y : ℂ) * I)) -
        ballIntegral s) atTop (𝓝 ((1 - s) * riemannZeta s)) :=
    hlim_sum.congr fun N ↦ (ballIntegral_sub_right_edge_eq_sum s N).symm
  have heq := tendsto_nhds_unique hlim_lhs hlim_lhs'
  linear_combination -heq

end RightHalfPlane

end Papers.arxiv_2201_05822
