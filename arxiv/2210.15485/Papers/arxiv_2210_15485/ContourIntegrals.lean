module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "A Double
   Chebyshev Series: Derivation And Evaluation", arXiv:2210.15485 (v1),
   https://arxiv.org/abs/2210.15485. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15485.SpecialFunctions
public import PaperLib.Analysis.OrthogonalPolynomials.Chebyshev.GeneratingFunction
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Chebyshev Generating Functions and Contour Integral Representations

Formalization of Sections 1, 2, and 4 (`eq:cheby_contour`, `intro:cauchy`, `eq:lhsci`, and
`eq:igf`) of `arXiv:2210.15485v1` (*A Double Chebyshev Series: Derivation And Evaluation*, by
Robert Reynolds and Allan Stauffer), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-2210.15485».chebySingleGenFun_hasSum` & `chebySingleGenFun_tsum` — univariate
  Chebyshev generating function `∑ T_n(α) w^n = (1 - α w) / (w^2 - 2 α w + 1)` (DLMF 18.12.8).
* `Papers.«arxiv-2210.15485».chebyDoubleGenFun_hasSum` & `chebyDoubleGenFun_tsum` — bivariate
  double Chebyshev generating function `∑ T_n(α) T_p(β) w^{n+p}`.
* `Papers.«arxiv-2210.15485».chebyContourIntegral_eq` — contour integral identity
  (`eq:cheby_contour`, `main.tex:112-116`).
* `Papers.«arxiv-2210.15485».cauchy_exp_circleIntegral` & `cauchy_exp_circleIntegral_int` —
  Cauchy integral evaluation for `exp(w y) / w^{m + 1}` (`intro:cauchy`, `main.tex:122-124`).
* `Papers.«arxiv-2210.15485».chebyLeftHandContour_eq` & `chebyLeftHandContour_four_eq` —
  termwise contour integration and four-way equality (`eq:lhsci`, `main.tex:133-141`).
* `Papers.«arxiv-2210.15485».cauchy_incompleteGamma_circleIntegral` — incomplete gamma contour
  integral representation (`eq:igf`, `main.tex:173-176`).
-/

public section

noncomputable section

open Complex Finset Filter MeasureTheory
open scoped Topology BigOperators Nat Real

namespace Papers.arxiv_2210_15485

/-! ### Univariate and Bivariate Chebyshev Generating Functions -/

/-- Univariate Chebyshev generating function (DLMF 18.12.8):
`∑_{n=0}^∞ T_n(α) w^n = (1 - α w) / (w^2 - 2 α w + 1)` inside the convergence disk. -/
theorem chebySingleGenFun_hasSum {α w : ℂ}
    (h₁ : ‖(α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (h₂ : ‖(α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.Chebyshev.T ℂ n).eval α * w ^ n)
      ((1 - α * w) / (w ^ 2 - 2 * α * w + 1)) :=
  Polynomial.Chebyshev.hasSum_T_complex_mul_pow h₁ h₂

/-- `tsum` form of `chebySingleGenFun_hasSum`. -/
theorem chebySingleGenFun_tsum {α w : ℂ}
    (h₁ : ‖(α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (h₂ : ‖(α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1) :
    (∑' n : ℕ, (Polynomial.Chebyshev.T ℂ n).eval α * w ^ n) =
      (1 - α * w) / (w ^ 2 - 2 * α * w + 1) :=
  Polynomial.Chebyshev.tsum_T_complex_mul_pow h₁ h₂

/-- Bivariate double Chebyshev generating function over `ℕ × ℕ`:
`∑_{(n,p)} T_n(α) T_p(β) w^{n+p} = ((1 - α w)(1 - β w)) / ((w^2 - 2 α w + 1)(w^2 - 2 β w + 1))`. -/
theorem chebyDoubleGenFun_hasSum {α β w : ℂ}
    (hα₁ : ‖(α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hα₂ : ‖(α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hβ₁ : ‖(β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hβ₂ : ‖(β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ chebyshevDoubleProd α β p.1 p.2 * w ^ (p.1 + p.2))
      (((1 - α * w) * (1 - β * w)) /
        ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1))) := by
  simpa [chebyshevDoubleProd_def] using
    Polynomial.Chebyshev.hasSum_T_complex_mul_T_complex_mul_pow hα₁ hα₂ hβ₁ hβ₂

/-- `tsum` form of `chebyDoubleGenFun_hasSum`. -/
theorem chebyDoubleGenFun_tsum {α β w : ℂ}
    (hα₁ : ‖(α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hα₂ : ‖(α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hβ₁ : ‖(β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1)
    (hβ₂ : ‖(β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)) * w‖ < 1) :
    (∑' p : ℕ × ℕ, chebyshevDoubleProd α β p.1 p.2 * w ^ (p.1 + p.2)) =
      ((1 - α * w) * (1 - β * w)) /
        ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1)) :=
  (chebyDoubleGenFun_hasSum hα₁ hα₂ hβ₁ hβ₂).tsum_eq

/-! ### Section 1 & Section 2: Contour Integral and Cauchy Formulae -/

/-- Contour integral identity (`eq:cheby_contour`, `main.tex:112-116`) on a circle `C(0, R)`
inside the joint convergence disk. -/
theorem chebyContourIntegral_eq {a k α β : ℂ} {R : ℝ} (hR : 0 < R)
    (hα₁ : ‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hα₂ : ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hβ₁ : ‖β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hβ₂ : ‖β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, R), ∑' p : ℕ × ℕ,
        chebyshevDoubleProd α β p.1 p.2 * a ^ w *
          w ^ (-k + (p.1 : ℂ) + (p.2 : ℂ) - 1)) =
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, R),
        (a ^ w * w ^ (-k - 1) * (1 - α * w) * (1 - β * w)) /
          ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1))) := by
  congr 1
  refine circleIntegral.integral_congr hR.le fun w hw ↦ ?_
  rw [Metric.mem_sphere, dist_zero_right] at hw
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; linarith
  have hterm :
      (fun p : ℕ × ℕ ↦
        chebyshevDoubleProd α β p.1 p.2 * a ^ w * w ^ (-k + (p.1 : ℂ) + (p.2 : ℂ) - 1)) =
      fun p : ℕ × ℕ ↦
        (a ^ w * w ^ (-k - 1)) * (chebyshevDoubleProd α β p.1 p.2 * w ^ (p.1 + p.2)) := by
    ext p
    have hexp : -k + (p.1 : ℂ) + (p.2 : ℂ) - 1 = (-k - 1) + ((p.1 + p.2 : ℕ) : ℂ) := by
      push_cast; ring
    rw [hexp, Complex.cpow_add _ _ hw0, Complex.cpow_natCast]; ring
  rw [hterm, tsum_mul_left, chebyDoubleGenFun_tsum
    (by rw [norm_mul, hw]; exact hα₁) (by rw [norm_mul, hw]; exact hα₂)
    (by rw [norm_mul, hw]; exact hβ₁) (by rw [norm_mul, hw]; exact hβ₂)]; ring

/-- Cauchy's integral formula for derivatives (`intro:cauchy` at integer order `k = m : ℕ`,
`main.tex:122-124`): `(2 π i)⁻¹ ∮_{|w|=R} exp(w y) / w^{m + 1} dw = y^m / Γ(m + 1)`. -/
theorem cauchy_exp_circleIntegral (y : ℂ) (m : ℕ) {R : ℝ} (hR : 0 < R) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, R), Complex.exp (w * y) / w ^ (m + 1)) =
      y ^ m / Complex.Gamma ((m : ℂ) + 1) := by
  let f : ℂ → ℂ := fun w ↦ Complex.exp (y * w)
  have hc : DiffContOnCl ℂ f (Metric.ball 0 R) :=
    (Complex.differentiable_exp.comp
      ((differentiable_const y).mul differentiable_id)).differentiableOn.diffContOnCl
  have hcit := DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR m hc
  have hfun : (fun w : ℂ ↦ Complex.exp (w * y) / w ^ (m + 1)) =
      fun w : ℂ ↦ (1 / (w - 0) ^ (m + 1)) • f w := by
    ext w; simp only [f, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm y w]; ring
  rw [hfun, hcit]
  have hderiv : iteratedDeriv m f 0 = y ^ m := by
    have h := congrFun (iteratedDeriv_cexp_const_mul m y) 0; simp [f]
  rw [hderiv, smul_eq_mul, Complex.Gamma_nat_eq_factorial]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  field_simp [h2pi]

/-- Integer-order Cauchy contour integral `(2 π i)⁻¹ ∮_{|w|=R} exp(w y) w^{-m - 1} dw`,
evaluating to `y^m / Γ(m + 1)` for `0 ≤ m` and `0` for `m < 0`. -/
theorem cauchy_exp_circleIntegral_int (y : ℂ) (m : ℤ) {R : ℝ} (hR : 0 < R) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ w in C(0, R), Complex.exp (w * y) * w ^ (-m - 1)) =
      if 0 ≤ m then y ^ m.natAbs / Complex.Gamma ((m : ℂ) + 1) else 0 := by
  split_ifs with hm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have hfun : (fun w : ℂ ↦ Complex.exp (w * y) * w ^ (-(n : ℤ) - 1)) =
        fun w : ℂ ↦ Complex.exp (w * y) / w ^ (n + 1) := by
      ext w
      rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [hfun, Int.natAbs_natCast, Int.cast_natCast, cauchy_exp_circleIntegral y n hR]
  · push Not at hm
    let r : ℕ := (-m - 1).natAbs
    have hr : -m - 1 = (r : ℤ) := (Int.natAbs_of_nonneg (by omega)).symm
    have hdiff : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (w * y) * w ^ r) :=
      (Complex.differentiable_exp.comp (differentiable_id.mul (differentiable_const y))).mul
        (differentiable_id.pow r)
    have hfun : (fun w : ℂ ↦ Complex.exp (w * y) * w ^ (-m - 1)) =
        fun w : ℂ ↦ Complex.exp (w * y) * w ^ r := by ext w; rw [hr, zpow_natCast]
    rw [hfun, hdiff.diffContOnCl.circleIntegral_eq_zero hR.le, mul_zero]

private lemma cauchy_exp_circleIntegral_nat_sub (y : ℂ) (N m : ℕ) {R : ℝ} (hR : 0 < R) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, R), Complex.exp (w * y) * w ^ (-((N : ℂ) + 1) + (m : ℂ) - 1)) =
      y ^ (((N : ℂ) + 1) - (m : ℂ)) / Complex.Gamma (((N : ℂ) + 1) - (m : ℂ) + 1) := by
  have hfun :
      (fun w : ℂ ↦ Complex.exp (w * y) * w ^ (-((N : ℂ) + 1) + (m : ℂ) - 1)) =
        fun w : ℂ ↦ Complex.exp (w * y) * w ^ (-((N : ℤ) + 1 - (m : ℤ)) - 1) := by
    ext w
    rw [show -((N : ℂ) + 1) + (m : ℂ) - 1 = ((-((N : ℤ) + 1 - (m : ℤ)) - 1 : ℤ) : ℂ) by
      push_cast; ring, Complex.cpow_intCast]
  rw [hfun, cauchy_exp_circleIntegral_int y ((N : ℤ) + 1 - (m : ℤ)) hR]
  split_ifs with hm
  · have hle : m ≤ N + 1 := by omega
    have hsub : ((N : ℂ) + 1) - (m : ℂ) = ((N + 1 - m : ℕ) : ℂ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [show ((N : ℤ) + 1 - (m : ℤ)).natAbs = N + 1 - m by omega,
      show (((N : ℤ) + 1 - (m : ℤ) : ℤ) : ℂ) = ((N + 1 - m : ℕ) : ℂ) by
        rw [Nat.cast_sub hle]; push_cast; ring, hsub, Complex.cpow_natCast]
  · push Not at hm
    let r : ℕ := m - (N + 2)
    have hneg : ((N : ℂ) + 1) - (m : ℂ) + 1 = -(r : ℂ) := by
      dsimp [r]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hneg, Complex.Gamma_neg_nat_eq_zero, div_zero]

private lemma norm_cpow_of_norm_eq_of_im_eq_zero {w s : ℂ} {R : ℝ}
    (hR : 0 < R) (hw : ‖w‖ = R) (hsim : s.im = 0) : ‖w ^ s‖ = R ^ s.re := by
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; linarith
  rw [Complex.cpow_def_of_ne_zero hw0, Complex.norm_exp, Real.rpow_def_of_pos hR]
  congr 1; simp only [Complex.mul_re, Complex.log_re, hw, hsim, mul_zero, sub_zero]

private lemma chebyLeftHandContour_tsum_integral (b α β : ℂ) (N : ℕ) {R : ℝ} (hR : 0 < R)
    (hα₁ : ‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hα₂ : ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hβ₁ : ‖β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hβ₂ : ‖β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1) :
    (∮ w in C(0, R), ∑' p : ℕ × ℕ,
      Complex.exp (w * (b * (Real.pi : ℂ))) * chebyshevDoubleProd α β p.1 p.2 *
        w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) =
    ∑' p : ℕ × ℕ,
      ∮ w in C(0, R),
        Complex.exp (w * (b * (Real.pi : ℂ))) * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1) := by
  let bp : ℂ := b * (Real.pi : ℂ)
  let F : ℕ × ℕ → ℂ → ℂ := fun p w ↦
    Complex.exp (w * bp) * chebyshevDoubleProd α β p.1 p.2 *
      w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)
  let G : ℕ × ℕ → ℝ → ℂ := fun p θ ↦ deriv (circleMap 0 R) θ • F p (circleMap 0 R θ)
  let μ : Measure ℝ := Measure.restrict volume (Set.Ioc 0 (2 * Real.pi))
  have hG_int : ∀ p : ℕ × ℕ, Integrable (G p) μ := by
    intro p
    let s : ℂ := -((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1
    have hmeas : AEStronglyMeasurable (fun θ : ℝ ↦ F p (circleMap 0 R θ)) volume := by
      have hrew : (fun θ : ℝ ↦ F p (circleMap 0 R θ)) = fun θ : ℝ ↦
          Complex.exp (circleMap 0 R θ * bp) * chebyshevDoubleProd α β p.1 p.2 *
            Complex.exp (Complex.log (circleMap 0 R θ) * s) := by
        ext θ; dsimp only [F, s]; rw [Complex.cpow_def_of_ne_zero (circleMap_ne_center hR.ne')]
      rw [hrew]
      exact (((Complex.continuous_exp.measurable.comp
        ((measurable_circleMap 0 R).mul measurable_const)).mul measurable_const).mul
        (Complex.continuous_exp.measurable.comp
          ((Complex.measurable_log.comp (measurable_circleMap 0 R)).mul
            measurable_const))).aestronglyMeasurable
    let C_p : ℝ := Real.exp (R * ‖bp‖) * ‖chebyshevDoubleProd α β p.1 p.2‖ * R ^ s.re
    have hci : CircleIntegrable (F p) 0 R := by
      refine (intervalIntegrable_const (c := C_p)).mono_fun' hmeas.restrict
        (Filter.Eventually.of_forall fun θ ↦ ?_)
      set w : ℂ := circleMap 0 R θ
      have hw_norm : ‖w‖ = R := by simp [w, abs_of_pos hR]
      have hexp_le : ‖Complex.exp (w * bp)‖ ≤ Real.exp (R * ‖bp‖) := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        calc (w * bp).re ≤ ‖w * bp‖ := Complex.re_le_norm _
          _ = R * ‖bp‖ := by rw [norm_mul, hw_norm]
      dsimp only [F, C_p]
      rw [norm_mul, norm_mul, norm_cpow_of_norm_eq_of_im_eq_zero hR hw_norm (by simp)]
      gcongr
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hci.out
  set u₁ : ℂ := α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  set u₂ : ℂ := α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  set v₁ : ℂ := β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  set v₂ : ℂ := β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  let C0 : ℝ := R * Real.exp (R * ‖bp‖) * R ^ (-(N : ℝ) - 2) / 4
  let B : ℕ × ℕ → ℝ := fun p ↦
    (2 * Real.pi * C0) *
      (((‖u₁‖ * R) ^ p.1 + (‖u₂‖ * R) ^ p.1) * ((‖v₁‖ * R) ^ p.2 + (‖v₂‖ * R) ^ p.2))
  have hB_sum : Summable B :=
    (((summable_geometric_of_lt_one (by positivity) hα₁).add
      (summable_geometric_of_lt_one (by positivity) hα₂)).mul_of_nonneg
      ((summable_geometric_of_lt_one (by positivity) hβ₁).add
        (summable_geometric_of_lt_one (by positivity) hβ₂))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  have hG_norm : ∀ p : ℕ × ℕ, ∫ θ, ‖G p θ‖ ∂μ ≤ B p := by
    intro p
    have hpt : ∀ θ : ℝ, ‖G p θ‖ ≤
        C0 * (((‖u₁‖ * R) ^ p.1 + (‖u₂‖ * R) ^ p.1) *
          ((‖v₁‖ * R) ^ p.2 + (‖v₂‖ * R) ^ p.2)) := by
      intro θ
      set w : ℂ := circleMap 0 R θ
      have hw_norm : ‖w‖ = R := by simp [w, abs_of_pos hR]
      have hd_norm : ‖deriv (circleMap 0 R) θ‖ = R := by
        rw [deriv_circleMap, norm_mul, norm_I, mul_one]; simp [abs_of_pos hR]
      have hexp_le : ‖Complex.exp (w * bp)‖ ≤ Real.exp (R * ‖bp‖) := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        calc (w * bp).re ≤ ‖w * bp‖ := Complex.re_le_norm _
          _ = R * ‖bp‖ := by rw [norm_mul, hw_norm]
      have hcpow_norm :
          ‖w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)‖ =
            R ^ (-(N : ℝ) - 2) * R ^ p.1 * R ^ p.2 := by
        rw [norm_cpow_of_norm_eq_of_im_eq_zero hR hw_norm (by simp),
          show (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1).re =
            (-(N : ℝ) - 2) + (p.1 : ℝ) + (p.2 : ℝ) by simp; ring,
          Real.rpow_add hR, Real.rpow_add hR, Real.rpow_natCast, Real.rpow_natCast]
      have hprod_le :
          ‖chebyshevDoubleProd α β p.1 p.2‖ ≤
            ((‖u₁‖ ^ p.1 + ‖u₂‖ ^ p.1) * (‖v₁‖ ^ p.2 + ‖v₂‖ ^ p.2)) / 4 := by
        rw [chebyshevDoubleProd_def, norm_mul]
        have h1 := Polynomial.Chebyshev.norm_eval_T_complex_le α p.1
        have h2 := Polynomial.Chebyshev.norm_eval_T_complex_le β p.2
        have hnn1 : 0 ≤ ‖(Polynomial.Chebyshev.T ℂ p.1).eval α‖ := norm_nonneg _
        have hnn2 : 0 ≤ (‖v₁‖ ^ p.2 + ‖v₂‖ ^ p.2) / 2 := by positivity
        nlinarith
      rw [show G p θ = deriv (circleMap 0 R) θ • F p w from rfl, norm_smul, hd_norm]
      dsimp only [F, C0]; rw [norm_mul, norm_mul, hcpow_norm]
      have h2 :
          R * (‖Complex.exp (w * bp)‖ * ‖chebyshevDoubleProd α β p.1 p.2‖ *
            (R ^ (-(N : ℝ) - 2) * R ^ p.1 * R ^ p.2)) ≤
          R * (Real.exp (R * ‖bp‖) *
            (((‖u₁‖ ^ p.1 + ‖u₂‖ ^ p.1) * (‖v₁‖ ^ p.2 + ‖v₂‖ ^ p.2)) / 4) *
            (R ^ (-(N : ℝ) - 2) * R ^ p.1 * R ^ p.2)) := by gcongr
      refine h2.trans_eq ?_; simp only [mul_pow]; ring
    refine (integral_mono (hG_int p).norm (integrable_const _) hpt).trans_eq ?_
    rw [integral_const]
    simp only [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
    dsimp only [B]; ring
  have hinter := integral_tsum_of_summable_integral_norm hG_int
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hG_norm hB_sum)
  have htsum_pt : ∀ θ : ℝ, ∑' p : ℕ × ℕ, G p θ =
      deriv (circleMap 0 R) θ • ∑' p : ℕ × ℕ, F p (circleMap 0 R θ) := by
    intro θ
    set w : ℂ := circleMap 0 R θ
    have hw_norm : ‖w‖ = R := by simp [w, abs_of_pos hR]
    have hsum_F : Summable fun p : ℕ × ℕ ↦ F p w := by
      have hrew : (fun p : ℕ × ℕ ↦ F p w) = fun p : ℕ × ℕ ↦
          (Complex.exp (w * bp) * w ^ (-((N : ℂ) + 1) - 1)) *
            (chebyshevDoubleProd α β p.1 p.2 * w ^ (p.1 + p.2)) := by
        ext p; dsimp only [F]
        have hexp : -((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1 =
            (-((N : ℂ) + 1) - 1) + ((p.1 + p.2 : ℕ) : ℂ) := by push_cast; ring
        rw [hexp, Complex.cpow_add _ _ (circleMap_ne_center hR.ne'), Complex.cpow_natCast]; ring
      rw [hrew]
      exact (chebyDoubleGenFun_hasSum
        (by rw [norm_mul, hw_norm]; exact hα₁) (by rw [norm_mul, hw_norm]; exact hα₂)
        (by rw [norm_mul, hw_norm]; exact hβ₁)
        (by rw [norm_mul, hw_norm]; exact hβ₂)).summable.mul_left _
    simpa [G, smul_eq_mul] using hsum_F.tsum_mul_left (deriv (circleMap 0 R) θ)
  simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  calc
    (∫ θ in Set.Ioc 0 (2 * Real.pi),
        deriv (circleMap 0 R) θ • ∑' p : ℕ × ℕ, F p (circleMap 0 R θ))
        = ∫ θ, ∑' p : ℕ × ℕ, G p θ ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ (htsum_pt θ).symm)
    _ = ∑' p : ℕ × ℕ, ∫ θ, G p θ ∂μ := hinter.symm

/-- Termwise contour integral identity (`eq:lhsci`, `main.tex:133-141`) at `k = N + 1` and
`log(a) = b π` for all `b : ℂ` (including `b = 0`). -/
theorem chebyLeftHandContour_eq (b α β : ℂ) (N : ℕ) {R : ℝ} (hR : 0 < R)
    (hα₁ : ‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hα₂ : ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hβ₁ : ‖β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hβ₂ : ‖β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, R), ∑' p : ℕ × ℕ,
        Complex.exp (w * (b * (Real.pi : ℂ))) * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) =
    ∑' p : ℕ × ℕ,
      (chebyshevDoubleProd α β p.1 p.2 *
        (b * (Real.pi : ℂ)) ^ (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ))) /
        Complex.Gamma (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) + 1) := by
  rw [chebyLeftHandContour_tsum_integral b α β N hR hα₁ hα₂ hβ₁ hβ₂, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hconst :
      (∮ w in C(0, R),
        Complex.exp (w * (b * (Real.pi : ℂ))) * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) =
      chebyshevDoubleProd α β p.1 p.2 *
        (∮ w in C(0, R), Complex.exp (w * (b * (Real.pi : ℂ))) *
          w ^ (-((N : ℂ) + 1) + ((p.1 + p.2 : ℕ) : ℂ) - 1)) := by
    have hexp : -((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1 =
        -((N : ℂ) + 1) + ((p.1 + p.2 : ℕ) : ℂ) - 1 := by push_cast; ring
    simp only [circleIntegral, hexp]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; simp only [smul_eq_mul]; ring
  rw [hconst, mul_left_comm (2 * Real.pi * Complex.I)⁻¹ (chebyshevDoubleProd α β p.1 p.2),
    cauchy_exp_circleIntegral_nat_sub (b * (Real.pi : ℂ)) N (p.1 + p.2) hR, Nat.cast_add]
  have hsub : ((N : ℂ) + 1) - ((p.1 : ℂ) + (p.2 : ℂ)) = ((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) := by
    ring
  rw [hsub]; ring

/-- All four expressions of `eq:lhsci` (`main.tex:133-141`) at `k = N + 1` and `a ≠ 0`, using
the principal logarithm `Complex.log a` (`a ^ w = Complex.exp (w * Complex.log a)`). -/
theorem chebyLeftHandContour_four_eq {a α β : ℂ} (ha : a ≠ 0) (N : ℕ) {R : ℝ} (hR : 0 < R)
    (hα₁ : ‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hα₂ : ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hβ₁ : ‖β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hβ₂ : ‖β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1) :
    (∑' p : ℕ × ℕ,
      (chebyshevDoubleProd α β p.1 p.2 *
        (Complex.log a) ^ (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ))) /
        Complex.Gamma (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) + 1)) =
    ((2 * Real.pi * Complex.I)⁻¹ *
      ∑' p : ℕ × ℕ, ∮ w in C(0, R),
        a ^ w * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) ∧
    ((2 * Real.pi * Complex.I)⁻¹ *
      ∑' p : ℕ × ℕ, ∮ w in C(0, R),
        a ^ w * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) =
    ((2 * Real.pi * Complex.I)⁻¹ *
      ∮ w in C(0, R), ∑' p : ℕ × ℕ,
        a ^ w * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) ∧
    ((2 * Real.pi * Complex.I)⁻¹ *
      ∮ w in C(0, R), ∑' p : ℕ × ℕ,
        a ^ w * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) =
    ((2 * Real.pi * Complex.I)⁻¹ *
      ∮ w in C(0, R),
        (a ^ w * w ^ (-((N : ℂ) + 1) - 1) * (1 - α * w) * (1 - β * w)) /
          ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1))) := by
  let b : ℂ := Complex.log a / (Real.pi : ℂ)
  have hbpi : b * (Real.pi : ℂ) = Complex.log a :=
    div_mul_cancel₀ _ (by exact_mod_cast Real.pi_ne_zero)
  have haw : ∀ w : ℂ, a ^ w = Complex.exp (w * (b * (Real.pi : ℂ))) := fun w ↦ by
    rw [hbpi, Complex.cpow_def_of_ne_zero ha, mul_comm]
  have h23 :
      ((2 * Real.pi * Complex.I)⁻¹ * ∑' p : ℕ × ℕ, ∮ w in C(0, R),
        a ^ w * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) =
      ((2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R), ∑' p : ℕ × ℕ,
        a ^ w * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) := by
    simp only [haw]; rw [chebyLeftHandContour_tsum_integral b α β N hR hα₁ hα₂ hβ₁ hβ₂]
  have h13 :
      (∑' p : ℕ × ℕ, (chebyshevDoubleProd α β p.1 p.2 *
        (Complex.log a) ^ (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ))) /
        Complex.Gamma (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) + 1)) =
      ((2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R), ∑' p : ℕ × ℕ,
        a ^ w * chebyshevDoubleProd α β p.1 p.2 *
          w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) := by
    simp only [haw, ← hbpi]; exact (chebyLeftHandContour_eq b α β N hR hα₁ hα₂ hβ₁ hβ₂).symm
  refine ⟨h13.trans h23.symm, h23, ?_⟩
  have hcomm :
      (fun w : ℂ ↦ ∑' p : ℕ × ℕ, a ^ w * chebyshevDoubleProd α β p.1 p.2 *
        w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1)) =
      fun w : ℂ ↦ ∑' p : ℕ × ℕ, chebyshevDoubleProd α β p.1 p.2 * a ^ w *
        w ^ (-((N : ℂ) + 1) + (p.1 : ℂ) + (p.2 : ℂ) - 1) := by
    ext w; refine tsum_congr fun p ↦ by ring
  rw [hcomm]; exact chebyContourIntegral_eq hR hα₁ hα₂ hβ₁ hβ₂

/-! ### Section 4: Incomplete Gamma Contour Integral (`eq:igf`) -/

private lemma inv_pow_mul_add_partial_fraction (N : ℕ) {w x : ℂ}
    (hw : w ≠ 0) (hx : x ≠ 0) (hwx : w + x ≠ 0) :
    (w ^ (N + 1) * (w + x))⁻¹ =
      ((-1 : ℂ) ^ (N + 1) / x ^ (N + 1)) * (w + x)⁻¹ +
        ∑ j ∈ Finset.range (N + 1), ((-1 : ℂ) ^ j / x ^ (j + 1)) * (w ^ (N + 1 - j))⁻¹ := by
  have hpow_neg_div : ∀ k : ℕ, (-w / x) ^ k = (-1 : ℂ) ^ k * w ^ k / x ^ k := fun k ↦ by
    rw [neg_div, neg_pow, div_pow]; ring
  have h1 :
      ((-1 : ℂ) ^ (N + 1) / x ^ (N + 1)) * (w + x)⁻¹ +
        ∑ j ∈ Finset.range (N + 1), ((-1 : ℂ) ^ j / x ^ (j + 1)) * (w ^ (N + 1 - j))⁻¹ =
      (w ^ (N + 1) * (w + x))⁻¹ *
        (((-w / x) ^ (N + 1)) + ((w + x) / x) * ∑ j ∈ Finset.range (N + 1), (-w / x) ^ j) := by
    rw [mul_add]; refine congrArg₂ (· + ·) ?_ ?_
    · rw [hpow_neg_div]; field_simp [pow_ne_zero (N + 1) hx, pow_ne_zero (N + 1) hw, hwx]
    · rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hw_split : w ^ (N + 1) = w ^ (N + 1 - j) * w ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow_neg_div, hw_split]
      field_simp [pow_ne_zero (j + 1) hx, pow_ne_zero (N + 1 - j) hw, hwx]; ring
  have hgeom := geom_sum_mul (-w / x) (N + 1)
  have h1sub : 1 - (-w / x) = (w + x) / x := by field_simp [hx]; ring
  rw [h1, ← h1sub, show ((-w / x) ^ (N + 1)) + (1 - (-w / x)) * ∑ j ∈ Finset.range (N + 1),
    (-w / x) ^ j = 1 by linear_combination -hgeom, mul_one]

/-- Cauchy contour integral representation for the upper incomplete gamma function (`eq:igf`,
`main.tex:173-176`) at integer order `k = N : ℕ` on a circle `C(0, R)` with `0 < R < ‖x‖`:
`-(2 π i)⁻¹ ∮_{|w|=R} exp(w y) w^{-N - 1} / (w + x) dw =
  exp(-x y) (-x)^{-N - 1} Γ(N + 1, -x y) / Γ(N + 1)`. -/
theorem cauchy_incompleteGamma_circleIntegral (N : ℕ) (y x : ℂ) {R : ℝ}
    (hR : 0 < R) (hRx : R < ‖x‖) :
    -(2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, R), Complex.exp (w * y) * w ^ (-(N : ℂ) - 1) / (w + x)) =
      (Complex.exp (-x * y) * (-x) ^ (-(N : ℂ) - 1) *
        Complex.incompleteGamma ((N : ℂ) + 1) (-x * y)) /
        Complex.Gamma ((N : ℂ) + 1) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hRx; linarith
  have h_not_mem : ∀ w ∈ Metric.closedBall (0 : ℂ) R, w + x ≠ 0 := by
    intro w hw hwx; rw [Metric.mem_closedBall, dist_zero_right] at hw
    have heq : x = -w := eq_neg_of_add_eq_zero_right hwx; rw [heq, norm_neg] at hRx; linarith
  have h_pole_zero : (∮ w in C(0, R), Complex.exp (w * y) / (w + x)) = 0 := by
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (w * y) / (w + x))
        {w : ℂ | w + x ≠ 0} := fun w hw ↦
      ((Complex.differentiable_exp.comp
        (differentiable_id.mul (differentiable_const y))).differentiableAt.div
        (differentiableAt_id.add (differentiableAt_const x)) hw).differentiableWithinAt
    exact (hdiff.mono fun w hw ↦
      h_not_mem w (Metric.closure_ball_subset_closedBall hw)).diffContOnCl.circleIntegral_eq_zero
      hR.le
  have hci_pole : CircleIntegrable
      (fun w : ℂ ↦ ((-1 : ℂ) ^ (N + 1) / x ^ (N + 1)) * (Complex.exp (w * y) / (w + x))) 0 R :=
    ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul
      ((Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.div
        (continuousOn_id.add continuousOn_const) fun w hw ↦
          h_not_mem w (Metric.sphere_subset_closedBall hw)))
  have hci_term : ∀ j ∈ Finset.range (N + 1), CircleIntegrable
      (fun w : ℂ ↦ ((-1 : ℂ) ^ j / x ^ (j + 1)) *
        (Complex.exp (w * y) / w ^ ((N - j) + 1))) 0 R := fun j _ ↦
    ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul
      ((Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.div
        (continuousOn_id.pow _) fun w hw ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hw
          exact pow_ne_zero _ (fun h0 ↦ by rw [h0, norm_zero] at hw; linarith)))
  have hci_sum : CircleIntegrable
      (fun w : ℂ ↦ ∑ j ∈ Finset.range (N + 1),
        ((-1 : ℂ) ^ j / x ^ (j + 1)) * (Complex.exp (w * y) / w ^ ((N - j) + 1))) 0 R := by
    convert CircleIntegrable.sum (Finset.range (N + 1)) hci_term using 1; ext w; simp
  have hcongr :
      (∮ w in C(0, R), Complex.exp (w * y) * w ^ (-(N : ℂ) - 1) / (w + x)) =
      ∮ w in C(0, R),
        (((-1 : ℂ) ^ (N + 1) / x ^ (N + 1)) * (Complex.exp (w * y) / (w + x)) +
          ∑ j ∈ Finset.range (N + 1),
            ((-1 : ℂ) ^ j / x ^ (j + 1)) * (Complex.exp (w * y) / w ^ ((N - j) + 1))) := by
    refine circleIntegral.integral_congr hR.le fun w hw ↦ ?_
    have hwx : w + x ≠ 0 := h_not_mem w (Metric.sphere_subset_closedBall hw)
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; linarith
    have hlhs : Complex.exp (w * y) * w ^ (-(N : ℂ) - 1) / (w + x) =
        Complex.exp (w * y) * (w ^ (N + 1) * (w + x))⁻¹ := by
      rw [show -(N : ℂ) - 1 = -(((N + 1 : ℕ)) : ℂ) by push_cast; ring,
        Complex.cpow_neg, Complex.cpow_natCast, div_eq_mul_inv, mul_inv]; ring
    rw [hlhs, inv_pow_mul_add_partial_fraction N hw0 hx0 hwx, mul_add, Finset.mul_sum]
    congr 1
    · rw [div_eq_mul_inv]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show N + 1 - j = (N - j) + 1 by omega, div_eq_mul_inv]; ring
  rw [hcongr, circleIntegral.integral_add hci_pole hci_sum,
    circleIntegral.integral_const_mul, h_pole_zero, mul_zero, zero_add,
    circleIntegral.integral_fun_sum hci_term, Finset.mul_sum]
  have hsum_eval :
      (∑ j ∈ Finset.range (N + 1), -(2 * Real.pi * Complex.I)⁻¹ *
        ∮ w in C(0, R), ((-1 : ℂ) ^ j / x ^ (j + 1)) *
          (Complex.exp (w * y) / w ^ ((N - j) + 1))) =
      (-x) ^ (-(N : ℂ) - 1) * ∑ r ∈ Finset.range (N + 1), (-x * y) ^ r / (r.factorial : ℂ) := by
    have hterm_eq : ∀ j ∈ Finset.range (N + 1),
        -(2 * Real.pi * Complex.I)⁻¹ *
          (∮ w in C(0, R), ((-1 : ℂ) ^ j / x ^ (j + 1)) *
            (Complex.exp (w * y) / w ^ ((N - j) + 1))) =
        (-x) ^ (-(N : ℂ) - 1) * ((-x * y) ^ (N - j) / ((N - j).factorial : ℂ)) := by
      intro j hj
      have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [circleIntegral.integral_const_mul,
        show -(2 * Real.pi * Complex.I)⁻¹ * (((-1 : ℂ) ^ j / x ^ (j + 1)) *
            ∮ w in C(0, R), Complex.exp (w * y) / w ^ ((N - j) + 1)) =
          -((-1 : ℂ) ^ j / x ^ (j + 1)) * ((2 * Real.pi * Complex.I)⁻¹ *
            ∮ w in C(0, R), Complex.exp (w * y) / w ^ ((N - j) + 1)) by ring,
        cauchy_exp_circleIntegral y (N - j) hR, Complex.Gamma_nat_eq_factorial]
      have hnegx_pow : (-x) ^ (-(N : ℂ) - 1) = ((-1 : ℂ) ^ (N + 1) * x ^ (N + 1))⁻¹ := by
        rw [show -(N : ℂ) - 1 = -(((N + 1 : ℕ)) : ℂ) by push_cast; ring,
          Complex.cpow_neg, Complex.cpow_natCast, neg_pow]
      have hpar : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (N + 1) = -(-1 : ℂ) ^ (N - j) := by
        have h1 : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N - j) = -1 := by
          rw [← pow_add, ← pow_add, show j + (N + 1) + (N - j) = 2 * N + 1 by omega,
            pow_add, pow_mul]; norm_num
        calc (-1 : ℂ) ^ j * (-1 : ℂ) ^ (N + 1)
              = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N - j)) *
                  (-1 : ℂ) ^ (N - j) := by
                rw [mul_assoc, ← sq, ← pow_mul, mul_comm (N - j) 2, pow_mul]; norm_num
          _ = -(-1 : ℂ) ^ (N - j) := by rw [h1]; ring
      have hx_split : x ^ (N + 1) = x ^ (j + 1) * x ^ (N - j) := by
        rw [← pow_add, show j + 1 + (N - j) = N + 1 by omega]
      have hfac : ((N - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsgn : (-1 : ℂ) ^ (N + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hnegx_pow, neg_mul, neg_pow, mul_pow, hx_split]
      field_simp [pow_ne_zero (j + 1) hx0, pow_ne_zero (N - j) hx0, hfac, hsgn]
      linear_combination -(y ^ (N - j) * x ^ (N - j)) * hpar
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ N - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂; omega)
      (fun r hr ↦ ⟨N - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
        by have := Finset.mem_range.mp hr; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eval]
  by_cases hy : y = 0
  · subst hy; simp only [mul_zero, Complex.exp_zero, one_mul]
    have hre : 0 < (((N : ℂ) + 1)).re := by
      simp only [add_re, natCast_re, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hGN : Complex.Gamma ((N : ℂ) + 1) ≠ 0 := by
      rw [Complex.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    rw [Complex.incompleteGamma_zero_right_of_re_pos hre, mul_div_cancel_right₀ _ hGN,
      Finset.sum_range_succ']; simp
  · rw [Complex.incompleteGamma_nat_add_one N (-x * y), Complex.Gamma_nat_eq_factorial]
    have hexp_inv : Complex.exp (-x * y) * Complex.exp (-(-x * y)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    calc (-x) ^ (-(N : ℂ) - 1) * ∑ r ∈ Finset.range (N + 1), (-x * y) ^ r / (r.factorial : ℂ)
        = (Complex.exp (-x * y) * Complex.exp (-(-x * y))) * (-x) ^ (-(N : ℂ) - 1) *
            ((N.factorial : ℂ) / (N.factorial : ℂ)) *
            ∑ r ∈ Finset.range (N + 1), (-x * y) ^ r / (r.factorial : ℂ) := by
          rw [hexp_inv, div_self hNfac]; ring
      _ = (Complex.exp (-x * y) * (-x) ^ (-(N : ℂ) - 1) *
            ((N.factorial : ℂ) * Complex.exp (-(-x * y)) *
              ∑ r ∈ Finset.range (N + 1), (-x * y) ^ r / (r.factorial : ℂ))) /
            (N.factorial : ℂ) := by ring

/-- Direct complex-power form of `eq:igf` (`main.tex:173-176`) at integer order `k = N : ℕ`
for any nonzero `a : ℂ` (`a ^ w = exp (w * log a)` on the principal branch):
`-(2 π i)⁻¹ ∮_{|w|=R} a^w w^{-N - 1} / (w + x) dw =`
`  a^{-x} (-x)^{-N - 1} Γ(N + 1, -x log a) / Γ(N + 1)`. -/
theorem cauchy_incompleteGamma_circleIntegral_cpow (N : ℕ) {a : ℂ} (ha : a ≠ 0) (x : ℂ)
    {R : ℝ} (hR : 0 < R) (hRx : R < ‖x‖) :
    -(2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, R), a ^ w * w ^ (-(N : ℂ) - 1) / (w + x)) =
      (a ^ (-x) * (-x) ^ (-(N : ℂ) - 1) *
        Complex.incompleteGamma ((N : ℂ) + 1) (-x * Complex.log a)) /
        Complex.Gamma ((N : ℂ) + 1) := by
  have hcongr :
      (∮ w in C(0, R), a ^ w * w ^ (-(N : ℂ) - 1) / (w + x)) =
      ∮ w in C(0, R), Complex.exp (w * Complex.log a) * w ^ (-(N : ℂ) - 1) / (w + x) :=
    circleIntegral.integral_congr hR.le fun w _ ↦ by
      rw [Complex.cpow_def_of_ne_zero ha, mul_comm (Complex.log a) w]
  rw [hcongr, Complex.cpow_def_of_ne_zero ha, mul_comm (Complex.log a) (-x)]
  exact cauchy_incompleteGamma_circleIntegral N (Complex.log a) x hR hRx

end Papers.arxiv_2210_15485

end
