module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Nathan Walsh, "Norms of
   polynomials of the Volterra operator", arXiv:2206.09947, https://arxiv.org/abs/2206.09947,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126626. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09947.LinearNorm
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Small- and Large-Parameter Asymptotics of $\|I + r e^{i\theta} V\|$

Formalization of , `\eqref{E:nearI}`, and its large-parameter counterpart in
Section 2 of Thomas Ransford and Nathan Walsh, *Norms of polynomials of the
Volterra operator* (`arXiv:2206.09947v2`, `manuscript2.tex`).

## Main declarations

- `Papers.arxiv_2206_09947.norm_one_add_smul_volterraL2CLM_sub_isBigO_sq`,
- `Papers.arxiv_2206_09947.norm_one_add_mul_exp_I_mul_volterraL2CLM_sub_isBigO_sq`,
- `Papers.arxiv_2206_09947.norm_one_add_mul_exp_I_mul_volterraL2CLM_sub_isBigO_sq_of_ne_zero`,
- `Papers.arxiv_2206_09947.norm_volterraL2CLM_add_mul_exp_I_mul_sub_isBigO_inv`.

## Source correspondence

- `manuscript2.tex`, Section 2:
  - , `\eqref{E:nearI}`: all declarations above.

## Formalization notes

None.
-/

public section

open scoped Topology Asymptotics

namespace Papers.arxiv_2206_09947

open MeasureTheory

section NearIdentityAsymptotics

private lemma cos_neg_of_mem_Ioo_pi_div_two_pi_asymp {x : ℝ}
    (hx : x ∈ Set.Ioo (Real.pi / 2) Real.pi) : Real.cos x < 0 := by
  have hpos := Real.cos_pos_of_mem_Ioo (x := Real.pi - x)
    ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1]⟩
  rw [Real.cos_pi_sub] at hpos; linarith

private lemma hasDerivAt_cot_asymp {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    HasDerivAt Real.cot (-1 / Real.sin φ ^ 2) φ := by
  have hsin : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).ne'
  have hcot : Real.cot = fun x ↦ Real.cos x / Real.sin x :=
    funext fun x ↦ Real.cot_eq_cos_div_sin x
  rw [hcot]
  convert (Real.hasDerivAt_cos φ).div (Real.hasDerivAt_sin φ) hsin using 1
  linear_combination (Real.sin_sq_add_cos_sq φ) / Real.sin φ ^ 2

private lemma abs_sub_le_abs_cot_sub {x y : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi)
    (hy : y ∈ Set.Ioo 0 Real.pi) : |x - y| ≤ |Real.cot x - Real.cot y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (Real.cot x) (Real.cot y)]
    exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hcont : ContinuousOn Real.cot (Set.Icc x y) := fun z hz ↦
    (hasDerivAt_cot_asymp ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩)
      |>.continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.cot _ hlt hcont
    fun z hz ↦ hasDerivAt_cot_asymp ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  have hsin_pos : 0 < Real.sin c ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (hx.1.trans hc.1) (hc.2.trans hy.2))
  have hsin_le : Real.sin c ^ 2 ≤ 1 := Real.sin_sq_le_one c
  have hval : Real.cot y - Real.cot x = -(y - x) / Real.sin c ^ 2 := by
    have h := (div_eq_iff (sub_ne_zero.2 hlt.ne')).1 hslope.symm; rw [h]; ring
  rw [abs_sub_comm x y, abs_sub_comm (Real.cot x) (Real.cot y), hval, abs_div, abs_neg,
    abs_of_pos (sub_pos.2 hlt), abs_of_pos hsin_pos, le_div_iff₀ hsin_pos]
  nlinarith [sub_pos.2 hlt]

private lemma norm_one_add_mul_exp_I_mul_volterraL2CLM_eq {θ r : ℝ} (hr : 0 < r) :
    let V := volterraL2CLM ℂ
    let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
    let μ : ℂ := ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
    ‖Iop + ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • V‖ =
      Real.sqrt (Real.cos θ ^ 2 + r ^ 2 / volterraLinearRadius μ ^ 2) := by
  intro V Iop μ
  let ν : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hν_norm : ‖ν‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hμ_eq : μ = ν⁻¹ := by
    dsimp only [μ, ν]; rw [mul_inv, ← Complex.ofReal_inv, ← Complex.exp_neg, neg_mul]
  have hfac : Iop + ν • V = ν • (V + μ • Iop) := by
    have hν0 : ν ≠ 0 := norm_pos_iff.1 (by rw [hν_norm]; exact hr)
    rw [smul_add, smul_smul, hμ_eq, mul_inv_cancel₀ hν0, one_smul, add_comm]
  have hre : μ.re = r⁻¹ * Real.cos θ := by
    dsimp only [μ]
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by rw [Complex.ofReal_neg]; ring,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, Real.cos_neg]
  rw [hfac, norm_smul, hν_norm, norm_volterraL2CLM_add_smul_one μ, hre,
    ← Real.sqrt_sq hr.le, ← Real.sqrt_mul (by positivity)]
  congr 1; rw [Real.sqrt_sq hr.le]; field_simp [hr.ne']

private lemma tan_sub_self_le_cube {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    0 < Real.tan x - x ∧ Real.tan x - x ≤ x ^ 3 := by
  have hxpi : x < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hcos_gt : 7 / 8 ≤ Real.cos x := by
    have := Real.one_sub_sq_div_two_le_cos (x := x); nlinarith
  have hcos_pos : 0 < Real.cos x := by linarith
  refine ⟨sub_pos.2 (Real.lt_tan hx0 hxpi), ?_⟩
  rw [Real.tan_eq_sin_div_cos, sub_le_iff_le_add, div_le_iff₀ hcos_pos]
  nlinarith [Real.sin_le hx0.le, Real.one_sub_sq_div_two_le_cos (x := x), pow_pos hx0 3]

/-- Small-parameter asymptotic at $\theta = 0$:
$\|I + r V\| = 1 + \frac{r}{2} + O(r^2)$ as $r \to 0^+$. -/
theorem norm_one_add_smul_volterraL2CLM_sub_isBigO_sq :
    (fun r : ℝ ↦
      ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) + (r : ℂ) • volterraL2CLM ℂ‖ -
        (1 + r / 2)) =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 2 := by
  refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with r hr
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 / 4 := hr.2
  let ρ : ℝ := volterraLinearRadius ((r⁻¹ : ℝ) : ℂ)
  have h_eq : ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
      (r : ℂ) • volterraL2CLM ℂ‖ = Real.sqrt (1 + r ^ 2 / ρ ^ 2) := by
    simpa [ρ] using norm_one_add_mul_exp_I_mul_volterraL2CLM_eq (θ := 0) hr0
  have hρ0 : 0 < ρ := volterraLinearRadius_pos _
  have hρ_mem : ρ ∈ Set.Ioo 0 Real.pi := by
    simpa [ρ] using volterraLinearRadius_angle_mem_Ioo ((r⁻¹ : ℝ) : ℂ)
  have hcot : Real.cot ρ = r⁻¹ * ρ := by
    simpa [ρ] using cot_volterraLinearRadius_angle_eq ((r⁻¹ : ℝ) : ℂ)
  have hρ_lt_pi2 : ρ < Real.pi / 2 := by
    by_contra! hle
    rcases hle.eq_or_lt with heq | hgt
    · rw [← heq, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div] at hcot
      linarith [mul_pos (inv_pos.2 hr0) Real.pi_div_two_pos]
    · have hcot_neg : Real.cot ρ < 0 := by
        rw [Real.cot_eq_cos_div_sin]
        exact div_neg_of_neg_of_pos (cos_neg_of_mem_Ioo_pi_div_two_pi_asymp ⟨hgt, hρ_mem.2⟩)
          (Real.sin_pos_of_pos_of_lt_pi hρ_mem.1 hρ_mem.2)
      linarith [mul_pos (inv_pos.2 hr0) hρ0]
  have htan : ρ * Real.tan ρ = r := by
    rw [← Real.cot_inv_eq_tan, hcot]; field_simp [hr0.ne', hρ0.ne']
  have hρ_sq_lt : ρ ^ 2 < r := by nlinarith [Real.lt_tan hρ0 hρ_lt_pi2]
  have hr_diff : |r - ρ ^ 2| ≤ ρ ^ 4 := by
    have htan_bd := (tan_sub_self_le_cube hρ0 (by nlinarith [hr1] : ρ ≤ 1 / 2)).2
    rw [abs_of_nonneg (sub_nonneg.2 hρ_sq_lt.le),
      show r - ρ ^ 2 = ρ * (Real.tan ρ - ρ) by rw [← htan]; ring]
    nlinarith
  have hratio : |r ^ 2 / ρ ^ 2 - r| ≤ r ^ 2 := by
    rw [show r ^ 2 / ρ ^ 2 - r = r * ((r - ρ ^ 2) / ρ ^ 2) by field_simp [hρ0.ne'],
      abs_mul, abs_of_pos hr0, abs_div, abs_of_pos (sq_pos_of_pos hρ0)]
    have hdiv : |r - ρ ^ 2| / ρ ^ 2 ≤ ρ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hρ0)).2 (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hdiv hr0.le]
  let N : ℝ := ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
    (r : ℂ) • volterraL2CLM ℂ‖
  have hN_ge : 1 ≤ N := by
    dsimp only [N]; rw [h_eq]
    exact Real.one_le_sqrt.2 (by linarith [div_nonneg (sq_nonneg r) (sq_nonneg ρ)])
  have hN_sq : N ^ 2 = 1 + r ^ 2 / ρ ^ 2 := by
    dsimp only [N]; rw [h_eq, Real.sq_sqrt (by positivity)]
  have hmul : (N - (1 + r / 2)) * (N + (1 + r / 2)) = (r ^ 2 / ρ ^ 2 - r) - r ^ 2 / 4 := by
    linear_combination hN_sq
  have hdiff : N - (1 + r / 2) = ((r ^ 2 / ρ ^ 2 - r) - r ^ 2 / 4) / (N + (1 + r / 2)) :=
    (eq_div_iff (by linarith)).2 hmul
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), one_mul]
  change |N - (1 + r / 2)| ≤ r ^ 2
  rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < N + (1 + r / 2))]
  have hnum : |(r ^ 2 / ρ ^ 2 - r) - r ^ 2 / 4| ≤ 2 * r ^ 2 := by
    calc |(r ^ 2 / ρ ^ 2 - r) - r ^ 2 / 4|
        ≤ |r ^ 2 / ρ ^ 2 - r| + |r ^ 2 / 4| := abs_sub _ _
      _ ≤ r ^ 2 + r ^ 2 / 4 := by gcongr; rw [abs_of_nonneg (by positivity)]
      _ ≤ 2 * r ^ 2 := by linarith [sq_nonneg r]
  exact div_le_of_le_mul₀ (by linarith) (by positivity) (by nlinarith)

private lemma norm_one_sub_smul_volterraL2CLM_sub_isBigO_sq :
    (fun r : ℝ ↦
      ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
          ((r : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ))) • volterraL2CLM ℂ‖ - 1)
      =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 2 := by
  refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let ρ : ℝ := volterraLinearRadius ((-r⁻¹ : ℝ) : ℂ)
  have h_eq : ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
      ((r : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ))) • volterraL2CLM ℂ‖ =
      Real.sqrt (1 + r ^ 2 / ρ ^ 2) := by
    simpa [ρ, Real.cos_pi, Complex.exp_pi_mul_I, mul_comm Complex.I] using
      norm_one_add_mul_exp_I_mul_volterraL2CLM_eq (θ := Real.pi) hr
  have hρ0 : 0 < ρ := volterraLinearRadius_pos _
  have hρ_mem : ρ ∈ Set.Ioo 0 Real.pi := by
    simpa [ρ] using volterraLinearRadius_angle_mem_Ioo ((-r⁻¹ : ℝ) : ℂ)
  have hcot : Real.cot ρ = -r⁻¹ * ρ := by
    simpa [ρ] using cot_volterraLinearRadius_angle_eq ((-r⁻¹ : ℝ) : ℂ)
  have hρ_gt_one : 1 < ρ := by
    have hpi2_lt : Real.pi / 2 < ρ := by
      by_contra! hle
      have hcot_nn : 0 ≤ Real.cot ρ := by
        rw [Real.cot_eq_cos_div_sin]
        exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hρ_mem.1], hle⟩)
          (Real.sin_pos_of_pos_of_lt_pi hρ_mem.1 hρ_mem.2).le
      linarith [mul_neg_of_neg_of_pos (neg_lt_zero.2 (inv_pos.2 hr)) hρ0]
    linarith [Real.pi_gt_three]
  let N : ℝ := ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
    ((r : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ))) • volterraL2CLM ℂ‖
  have hN_ge : 1 ≤ N := by
    dsimp only [N]; rw [h_eq]
    exact Real.one_le_sqrt.2 (by linarith [div_nonneg (sq_nonneg r) (sq_nonneg ρ)])
  have hN_sq : N ^ 2 = 1 + r ^ 2 / ρ ^ 2 := by
    dsimp only [N]; rw [h_eq, Real.sq_sqrt (by positivity)]
  have hdiff : N - 1 = (r ^ 2 / ρ ^ 2) / (N + 1) :=
    (eq_div_iff (by linarith)).2 (by linear_combination hN_sq)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), one_mul]
  change |N - 1| ≤ r ^ 2
  rw [hdiff, abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) (by linarith)).trans (div_le_self (sq_nonneg r) (by nlinarith))

private lemma abs_norm_sq_sub_one_sub_sinc_le {θ r : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hr_bd : r ≤ θ * Real.sin θ ^ 3 / 6) :
    |‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • volterraL2CLM ℂ‖ ^ 2 -
        (1 + r * (Real.sin θ / θ))| ≤
      (6 / (θ * Real.sin θ) + 12 / (θ ^ 2 * Real.sin θ ^ 2)) * r ^ 2 := by
  have hθ0 : 0 < θ := hθ.1
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2
  let V := volterraL2CLM ℂ
  let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  let ν : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  let μ : ℂ := ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  let ρ : ℝ := volterraLinearRadius μ
  have hρ0 : 0 < ρ := volterraLinearRadius_pos μ
  have hμ_re : μ.re = r⁻¹ * Real.cos θ := by
    dsimp only [μ]
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by rw [Complex.ofReal_neg]; ring,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, Real.cos_neg]
  have hμ_im : μ.im = -r⁻¹ * Real.sin θ := by
    dsimp only [μ]
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by rw [Complex.ofReal_neg]; ring,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, Real.sin_neg]
    ring
  let φ : ℝ := ρ / (1 - μ.im ^ 2 * ρ ^ 2)
  have hφ_mem : φ ∈ Set.Ioo 0 Real.pi := volterraLinearRadius_angle_mem_Ioo μ
  have hφ0 : 0 < φ := hφ_mem.1
  have hden_pos : 0 < 1 - μ.im ^ 2 * ρ ^ 2 := sub_pos.2 (volterraLinearRadius_sq_mul_im_sq_lt_one μ)
  have hcot : Real.cot φ = (ρ / r) * Real.cos θ := by
    have := cot_volterraLinearRadius_angle_eq μ
    dsimp only [φ]; rw [this, hμ_re]; ring
  let N : ℝ := ‖Iop + ν • V‖
  have hN_eq : N = Real.sqrt (Real.cos θ ^ 2 + r ^ 2 / ρ ^ 2) :=
    norm_one_add_mul_exp_I_mul_volterraL2CLM_eq hr0
  have hN_ge : 1 ≤ N := (one_lt_norm_one_add_smul_volterraL2CLM (by
    dsimp only [ν]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne')
      (Complex.exp_ne_zero _))).le
  have hN_le : N ≤ 1 + r := by
    have hV_norm : ‖V‖ ≤ 1 := by
      rw [norm_volterraL2CLM]; exact (div_le_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
    have hν_norm : ‖ν‖ = r := by
      dsimp only [ν]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    calc N ≤ ‖Iop‖ + ‖ν • V‖ := norm_add_le _ _
      _ ≤ 1 + ‖ν‖ * ‖V‖ := add_le_add ContinuousLinearMap.norm_id_le (norm_smul ν V).le
      _ ≤ 1 + r * 1 := by rw [hν_norm]; gcongr
      _ = 1 + r := by ring
  have hN_sq_sub : N ^ 2 - 1 = r ^ 2 / ρ ^ 2 - Real.sin θ ^ 2 := by
    rw [hN_eq, Real.sq_sqrt (by positivity)]; linarith [Real.cos_sq_add_sin_sq θ]
  have hN_sq_sub_alt : N ^ 2 - 1 = (r / φ) * (r / ρ) := by
    rw [hN_sq_sub]; dsimp only [φ]; rw [hμ_im]; field_simp [hr0.ne', hρ0.ne', hden_pos.ne']
  have hN_sq_bd : 0 < N ^ 2 - 1 ∧ N ^ 2 - 1 ≤ 3 * r := by
    refine ⟨by rw [hN_sq_sub_alt]; exact mul_pos (div_pos hr0 hφ0) (div_pos hr0 hρ0), ?_⟩
    have : N ^ 2 - 1 = (N - 1) * (N + 1) := by ring
    rw [this]; nlinarith
  have hr_div_ρ_gt : Real.sin θ < r / ρ := by
    have hsq : Real.sin θ ^ 2 < (r / ρ) ^ 2 := by rw [div_pow]; linarith [hN_sq_bd.1, hN_sq_sub]
    nlinarith [hsin_pos, div_pos hr0 hρ0]
  have hr_div_ρ_sub : |r / ρ - Real.sin θ| ≤ (3 / Real.sin θ) * r := by
    rw [abs_of_pos (sub_pos.2 hr_div_ρ_gt)]
    have hfac : (r / ρ - Real.sin θ) * (r / ρ + Real.sin θ) = N ^ 2 - 1 := by
      rw [hN_sq_sub]; ring
    calc r / ρ - Real.sin θ = (N ^ 2 - 1) / (r / ρ + Real.sin θ) := by
          rw [eq_div_iff (by linarith)]; exact hfac
      _ ≤ (3 * r) / Real.sin θ := div_le_div₀ (by positivity) hN_sq_bd.2 hsin_pos (by linarith)
      _ = (3 / Real.sin θ) * r := by ring
  have hcot_diff : |Real.cot φ - Real.cot θ| ≤ (3 / Real.sin θ ^ 3) * r := by
    have heq : Real.cot φ - Real.cot θ =
        Real.cos θ * ((Real.sin θ - r / ρ) / ((r / ρ) * Real.sin θ)) := by
      rw [hcot, Real.cot_eq_cos_div_sin]; field_simp [hr0.ne', hρ0.ne', hsin_pos.ne']
    rw [heq, abs_mul, abs_div, abs_sub_comm (Real.sin θ) (r / ρ),
      abs_of_pos (mul_pos (div_pos hr0 hρ0) hsin_pos)]
    have hden_ge : Real.sin θ ^ 2 ≤ (r / ρ) * Real.sin θ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hr_div_ρ_gt.le hsin_pos.le
    calc |Real.cos θ| * (|r / ρ - Real.sin θ| / ((r / ρ) * Real.sin θ))
        ≤ 1 * (((3 / Real.sin θ) * r) / Real.sin θ ^ 2) := by
          gcongr; exact Real.abs_cos_le_one θ
      _ = (3 / Real.sin θ ^ 3) * r := by ring
  have hφ_diff : |φ - θ| ≤ (3 / Real.sin θ ^ 3) * r :=
    (abs_sub_le_abs_cot_sub hφ_mem hθ).trans hcot_diff
  have hφ_ge : θ / 2 ≤ φ := by
    have hbd : |φ - θ| ≤ θ / 2 := by
      calc |φ - θ| ≤ (3 / Real.sin θ ^ 3) * r := hφ_diff
        _ ≤ (3 / Real.sin θ ^ 3) * (θ * Real.sin θ ^ 3 / 6) := by gcongr
        _ = θ / 2 := by field_simp [hsin_pos.ne']; ring
    linarith [(abs_le.1 hbd).1]
  have heq : N ^ 2 - (1 + r * (Real.sin θ / θ)) =
      r * ((r / ρ - Real.sin θ) / φ + Real.sin θ * (θ - φ) / (φ * θ)) := by
    rw [show N ^ 2 - (1 + r * (Real.sin θ / θ)) = (N ^ 2 - 1) - r * (Real.sin θ / θ) by ring,
      hN_sq_sub_alt]
    field_simp [φ, hφ0.ne', hθ0.ne']; ring
  change |N ^ 2 - (1 + r * (Real.sin θ / θ))| ≤ _
  rw [heq, abs_mul, abs_of_pos hr0]
  have hterm1 : |(r / ρ - Real.sin θ) / φ| ≤ (6 / (θ * Real.sin θ)) * r := by
    rw [abs_div, abs_of_pos hφ0]
    calc |r / ρ - Real.sin θ| / φ
        ≤ ((3 / Real.sin θ) * r) / (θ / 2) :=
          div_le_div₀ (by positivity) hr_div_ρ_sub (half_pos hθ0) hφ_ge
      _ = (6 / (θ * Real.sin θ)) * r := by ring
  have hterm2 : |Real.sin θ * (θ - φ) / (φ * θ)| ≤ (12 / (θ ^ 2 * Real.sin θ ^ 2)) * r := by
    rw [abs_div, abs_mul, abs_of_pos hsin_pos, abs_of_pos (mul_pos hφ0 hθ0), abs_sub_comm θ φ]
    have hφθ : θ ^ 2 / 2 ≤ φ * θ := by nlinarith
    calc Real.sin θ * |φ - θ| / (φ * θ)
        ≤ Real.sin θ * ((3 / Real.sin θ ^ 3) * r) / (θ ^ 2 / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hφ_diff hsin_pos.le)
            (half_pos (sq_pos_of_pos hθ0)) hφθ
      _ = (6 / (θ ^ 2 * Real.sin θ ^ 2)) * r := by field_simp [hsin_pos.ne', hθ0.ne']; ring
      _ ≤ (12 / (θ ^ 2 * Real.sin θ ^ 2)) * r := by gcongr; norm_num
  have hbr : |(r / ρ - Real.sin θ) / φ + Real.sin θ * (θ - φ) / (φ * θ)| ≤
      (6 / (θ * Real.sin θ) + 12 / (θ ^ 2 * Real.sin θ ^ 2)) * r :=
    (abs_add_le _ _).trans (by linarith)
  calc r * |(r / ρ - Real.sin θ) / φ + Real.sin θ * (θ - φ) / (φ * θ)|
      ≤ r * ((6 / (θ * Real.sin θ) + 12 / (θ ^ 2 * Real.sin θ ^ 2)) * r) :=
        mul_le_mul_of_nonneg_left hbr hr0.le
    _ = (6 / (θ * Real.sin θ) + 12 / (θ ^ 2 * Real.sin θ ^ 2)) * r ^ 2 := by ring

private lemma norm_one_add_mul_exp_I_mul_volterraL2CLM_sub_isBigO_sq_Ioo {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    (fun r : ℝ ↦
      ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • volterraL2CLM ℂ‖ -
        (1 + r * (Real.sin θ / (2 * θ)))) =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 2 := by
  have hθ0 : 0 < θ := hθ.1
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2
  let r₀ : ℝ := min 1 (θ * Real.sin θ ^ 3 / 6)
  have hr₀_pos : 0 < r₀ :=
    lt_min one_pos (div_pos (mul_pos hθ0 (pow_pos hsin_pos 3)) (by norm_num))
  let C₃ : ℝ := 6 / (θ * Real.sin θ) + 12 / (θ ^ 2 * Real.sin θ ^ 2)
  let L : ℝ := Real.sin θ / (2 * θ)
  let C : ℝ := (C₃ + L ^ 2) / 2
  refine Asymptotics.isBigO_iff.2 ⟨max C 1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr₀_pos] with r hr
  have hr0 : 0 < r := hr.1
  have hsq_asymp := abs_norm_sq_sub_one_sub_sinc_le hθ hr0 (hr.2.trans (min_le_left _ _))
    (hr.2.trans (min_le_right _ _))
  let N : ℝ := ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
    ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • volterraL2CLM ℂ‖
  have hN_ge : 1 ≤ N := (one_lt_norm_one_add_smul_volterraL2CLM
    (mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (Complex.exp_ne_zero _))).le
  have hL_nn : 0 ≤ L := div_nonneg hsin_pos.le (mul_pos two_pos hθ0).le
  have hden_pos : 0 < N + (1 + r * L) := by nlinarith
  have h2L : 2 * L = Real.sin θ / θ := by dsimp only [L]; field_simp [hθ0.ne']
  have hN_diff : N - (1 + r * L) =
      ((N ^ 2 - (1 + r * (Real.sin θ / θ))) - r ^ 2 * L ^ 2) / (N + (1 + r * L)) := by
    refine (eq_div_iff hden_pos.ne').2 ?_; rw [← h2L]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
  change |N - (1 + r * L)| ≤ max C 1 * r ^ 2
  rw [hN_diff, abs_div, abs_of_pos hden_pos]
  have hnum_le : |(N ^ 2 - (1 + r * (Real.sin θ / θ))) - r ^ 2 * L ^ 2| ≤ 2 * C * r ^ 2 := by
    calc |(N ^ 2 - (1 + r * (Real.sin θ / θ))) - r ^ 2 * L ^ 2|
        ≤ |N ^ 2 - (1 + r * (Real.sin θ / θ))| + |r ^ 2 * L ^ 2| := abs_sub _ _
      _ ≤ C₃ * r ^ 2 + r ^ 2 * L ^ 2 := by gcongr; rw [abs_of_nonneg (by positivity)]
      _ = 2 * C * r ^ 2 := by dsimp only [C]; ring
  have hden_ge2 : 2 ≤ N + (1 + r * L) := by nlinarith
  calc |(N ^ 2 - (1 + r * (Real.sin θ / θ))) - r ^ 2 * L ^ 2| / (N + (1 + r * L))
      ≤ (2 * C * r ^ 2) / 2 := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge2
    _ ≤ max C 1 * r ^ 2 := by
        rw [show (2 * C * r ^ 2) / 2 = C * r ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg r)

/-- Ransford–Walsh small-parameter asymptotic: for every
$\theta \in [-\pi, \pi]$,
$$\|I + r e^{i\theta} V\| = 1 + r \frac{\mathrm{sinc}\,\theta}{2} + O(r^2) \qquad (r \to 0^+).$$ -/
theorem norm_one_add_mul_exp_I_mul_volterraL2CLM_sub_isBigO_sq {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    (fun r : ℝ ↦
      ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • volterraL2CLM ℂ‖ -
        (1 + r * (Real.sinc θ / 2))) =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 2 := by
  wlog hθ_nn : 0 ≤ θ generalizing θ
  · have h_opp : -θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    refine (this h_opp (by linarith)).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    let V := volterraL2CLM ℂ
    let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
    let ν₁ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (-θ : ℂ))
    let ν₂ : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hν₁_ne : ν₁ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
    have hν₂_ne : ν₂ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
    have hstar_inv : star (ν₂⁻¹) = ν₁⁻¹ := by
      dsimp only [ν₁, ν₂]
      rw [mul_inv, mul_inv, ← Complex.ofReal_inv, ← Complex.exp_neg, ← Complex.exp_neg,
        Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [Complex.conj_I]
    have hnorm_eq : ‖Iop + ν₁ • V‖ = ‖Iop + ν₂ • V‖ := by
      have h1 : Iop + ν₁ • V = ν₁ • (V + ν₁⁻¹ • Iop) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hν₁_ne, one_smul, add_comm]
      have h2 : Iop + ν₂ • V = ν₂ • (V + ν₂⁻¹ • Iop) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hν₂_ne, one_smul, add_comm]
      have hn1 : ‖ν₁‖ = r := by
        dsimp only [ν₁]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          show Complex.I * (-θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by simp,
          Complex.norm_exp_I_mul_ofReal, mul_one]
      have hn2 : ‖ν₂‖ = r := by
        dsimp only [ν₂]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          Complex.norm_exp_I_mul_ofReal, mul_one]
      rw [h1, h2, norm_smul, norm_smul, hn1, hn2, ← hstar_inv,
        norm_volterraL2CLM_add_star_smul_one]
    dsimp only [Iop, V, ν₁, ν₂] at hnorm_eq
    simp only [← Complex.ofReal_neg] at hnorm_eq
    rw [hnorm_eq, Real.sinc_neg]
  rcases hθ_nn.eq_or_lt with rfl | hθ_pos
  · refine norm_one_add_smul_volterraL2CLM_sub_isBigO_sq.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards with r
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Real.sinc_zero]
    ring_nf
  · rcases hθ.2.eq_or_lt with rfl | hθ_lt
    · refine norm_one_sub_smul_volterraL2CLM_sub_isBigO_sq.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards with r
      rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div, zero_div, mul_zero,
        add_zero]
    · refine (norm_one_add_mul_exp_I_mul_volterraL2CLM_sub_isBigO_sq_Ioo ⟨hθ_pos, hθ_lt⟩).congr'
        ?_ Filter.EventuallyEq.rfl
      filter_upwards with r; rw [Real.sinc_of_ne_zero hθ_pos.ne']; ring_nf

/-- Specialization of `T:nearI` for nonzero $\theta \in [-\pi, \pi] \setminus \{0\}$ with
explicit $\frac{\sin \theta}{2 \theta}$ coefficient. -/
theorem norm_one_add_mul_exp_I_mul_volterraL2CLM_sub_isBigO_sq_of_ne_zero {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (hθ0 : θ ≠ 0) :
    (fun r : ℝ ↦
      ‖(1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) +
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) • volterraL2CLM ℂ‖ -
        (1 + r * (Real.sin θ / (2 * θ)))) =O[𝓝[>] (0 : ℝ)] fun r ↦ r ^ 2 := by
  convert norm_one_add_mul_exp_I_mul_volterraL2CLM_sub_isBigO_sq hθ using 3 with r
  rw [Real.sinc_of_ne_zero hθ0]; ring

/-- Large-parameter asymptotic counterpart of `T:nearI`: for every $\theta \in [-\pi, \pi]$,
$$\|V + R e^{i\theta} I\| = R + \frac{\mathrm{sinc}\,\theta}{2} + O(R^{-1})
\qquad (R \to +\infty).$$ -/
theorem norm_volterraL2CLM_add_mul_exp_I_mul_sub_isBigO_inv {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    (fun R : ℝ ↦
      ‖volterraL2CLM ℂ + ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) •
          (1 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)‖ -
        (R + Real.sinc θ / 2)) =O[Filter.atTop] fun R ↦ R⁻¹ := by
  let V := volterraL2CLM ℂ
  let Iop : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure := 1
  have hneg : -θ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hnear := (norm_one_add_mul_exp_I_mul_volterraL2CLM_sub_isBigO_sq hneg).comp_tendsto
    tendsto_inv_atTop_nhdsGT_zero
  refine ((Asymptotics.isBigO_refl (fun R : ℝ ↦ R) Filter.atTop).mul hnear).congr' ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    let z : ℂ := (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Complex.exp_ne_zero _)
    have hz_norm : ‖z‖ = R := by
      dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
        Complex.norm_exp_I_mul_ofReal, mul_one]
    have hz_inv : z⁻¹ = ((R⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
      dsimp only [z]; rw [mul_inv, ← Complex.ofReal_inv, ← Complex.exp_neg]; simp [mul_neg]
    have hfac : V + z • Iop = z • (Iop + z⁻¹ • V) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hz_ne, one_smul, add_comm]
    have heq : ‖V + z • Iop‖ =
        R * ‖Iop + (((R⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) • V‖ := by
      rw [hfac, norm_smul, hz_norm, ← hz_inv]
    dsimp only [Function.comp_apply]
    simp only [Complex.ofReal_inv, Complex.ofReal_neg] at heq ⊢
    rw [heq, Real.sinc_neg, mul_sub, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    dsimp only [Function.comp_apply]; field_simp [hR.ne']

end NearIdentityAsymptotics

end Papers.arxiv_2206_09947

end
