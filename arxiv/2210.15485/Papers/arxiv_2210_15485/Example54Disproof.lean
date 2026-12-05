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

public import Papers.arxiv_2210_15485.NonSummability
public import Papers.arxiv_2210_15485.Section5Examples

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Literal Disproof of Example 5.4 in `arXiv:2210.15485v1`

Formal disproof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
compiled identity in Example 5.4 (`main.tex:416-430`) of `arXiv:2210.15485v1` (*A Double Chebyshev
Series: Derivation And Evaluation*, by Robert Reynolds and Allan Stauffer).

Example 5.4 fixes `k = -1 / 2`, `a = exp 4 / π`, `α = π / 2`, `β = π / 4`. Because `k ∉ ℤ_{≥ 1}`,
the double series on the left-hand side diverges (`example_5_4_lhs_not_summable`) and evaluates to
`0` under Mathlib's `tsum` convention, whereas the right-hand closed form satisfies
`‖RHS - (-2)‖ < 1` and is strictly nonzero (`example_5_4_ne`).

## Main results

* `Papers.«arxiv-2210.15485».example_5_4_ne` — literal disproof of the compiled equation of
  Example 5.4 (`main.tex:419-428`).
* `Papers.«arxiv-2210.15485».example_5_4_chebyDoubleSeries_ne_prodCosClosedForm` — disproof in
  terms of `chebyDoubleSeries` and `prodCosClosedForm`.
-/

public section

noncomputable section

open Complex Finset Filter
open scoped Topology BigOperators Nat

namespace Papers.arxiv_2210_15485

private lemma exp_ofReal_mul_I_cpow {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi) (s : ℂ) :
    (Complex.exp ((θ : ℂ) * Complex.I)) ^ s = Complex.exp ((θ : ℂ) * Complex.I * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simpa using hlo) (by simpa using hhi)]

private lemma neg_one_cpow_eq_exp (s : ℂ) :
    (-1 : ℂ) ^ s = Complex.exp ((Real.pi : ℂ) * Complex.I * s) := by
  have h1 : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := Complex.exp_pi_mul_I.symm
  rw [h1, exp_ofReal_mul_I_cpow (by linarith [Real.pi_pos]) le_rfl s]

private lemma exp_I_pi_div_two :
    Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast; ring

private lemma norm_sqrt_pi_mul_exp_sq_mul_erfc_sub_one_le {z : ℂ} (hz : 0 < z.re) :
    ‖(Real.sqrt Real.pi : ℂ) * z * Complex.exp (z ^ 2) * Complex.erfc z - 1‖ ≤
      1 / (2 * z.re ^ 2) := by
  set c : ℝ := 2 * z.re
  have hc : 0 < c := by positivity
  let G : ℝ → ℝ := fun t ↦ -((t / c + 1 / c ^ 2) * Real.exp (-c * t))
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (t * Real.exp (-c * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / c + 1 / c ^ 2) (1 / c) t := by
      simpa using ((hasDerivAt_id t).div_const c).add_const (1 / c ^ 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-c * x)) (Real.exp (-c * t) * (-c)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-c)).exp
    refine ((h1.mul h2).neg).congr_deriv ?_; field_simp [hc.ne']; ring
  have hG_top : Filter.Tendsto G Filter.atTop (𝓝 0) := by
    have hct : Filter.Tendsto (fun t : ℝ ↦ c * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop hc
    have ht1 : Filter.Tendsto (fun t : ℝ ↦ (c * t) * Real.exp (-(c * t))) Filter.atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hct
    have ht2 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) Filter.atTop (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hct)
      simpa [Function.comp_def, neg_mul] using h
    have h0 : -(1 / c ^ 2 * (0 : ℝ) + 1 / c ^ 2 * 0) = 0 := by ring
    rw [← h0]
    refine (((ht1.const_mul (1 / c ^ 2)).add (ht2.const_mul (1 / c ^ 2))).neg).congr'
      (Eventually.of_forall fun t ↦ ?_)
    dsimp [G]; field_simp [hc.ne']
  have hint_real : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c * t)) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun t _ ↦ hG_deriv t)
      (fun t ht ↦ mul_nonneg (le_of_lt ht) (Real.exp_pos _).le) hG_top
  have heq_real : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-c * t) = 1 / c ^ 2 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t _ ↦ hG_deriv t) hint_real hG_top]
    simp [G]
  let g : ℝ → ℂ := fun t ↦ 2 * (t : ℂ) * Complex.exp (-(z + (t : ℂ)) ^ 2)
  let h : ℝ → ℂ := fun t ↦ 2 * (z + (t : ℂ)) * Complex.exp (-(z + (t : ℂ)) ^ 2)
  have hnorm_g : ∀ t : ℝ, 0 < t →
      ‖g t‖ ≤ (2 * Real.exp (z.im ^ 2 - z.re ^ 2)) * (t * Real.exp (-c * t)) := fun t ht ↦ by
    have hre : (-(z + (t : ℂ)) ^ 2).re = z.im ^ 2 - (z.re + t) ^ 2 := by
      rw [Complex.neg_re, sq, Complex.mul_re]; simp; ring
    have hexp_le : Real.exp (z.im ^ 2 - (z.re + t) ^ 2) ≤
        Real.exp (z.im ^ 2 - z.re ^ 2) * Real.exp (-c * t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t; dsimp [c]; linarith
    dsimp [g]
    rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg ht.le,
      Complex.norm_exp, hre]
    exact (mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * t)).trans_eq (by ring)
  have hint_g : MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
    (hint_real.const_mul (2 * Real.exp (z.im ^ 2 - z.re ^ 2))).mono' (by fun_prop)
      (by filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
          exact hnorm_g t ht)
  have hint_h : MeasureTheory.IntegrableOn h (Set.Ioi 0) :=
    (((Complex.integrableOn_exp_neg_add_ofReal_sq z 0).const_mul (2 * z)).add hint_g).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp [g, h]; ring)
  have heq_h : ∫ t in Set.Ioi (0 : ℝ), h t = Complex.exp (-z ^ 2) := by
    let H : ℝ → ℂ := fun t ↦ -Complex.exp (-(z + (t : ℂ)) ^ 2)
    have hderiv_H : ∀ t : ℝ, HasDerivAt H (h t) t := fun t ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ z + (x : ℂ)) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_add z
      refine (((hlin.pow 2).neg).cexp.neg).congr_deriv ?_; dsimp [h]; ring
    have htop_H : Filter.Tendsto H Filter.atTop (𝓝 0) := by
      have hsq : Filter.Tendsto (fun t : ℝ ↦ (z.re + t) ^ 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (Filter.tendsto_atTop_add_const_left Filter.atTop z.re Filter.tendsto_id)
      have hexp :
          Filter.Tendsto (fun t : ℝ ↦ Real.exp (z.im ^ 2 - (z.re + t) ^ 2)) Filter.atTop (𝓝 0) := by
        have h0 := Real.tendsto_exp_atBot.comp
          ((tendsto_const_nhds (x := z.im ^ 2)).add_atBot
            (Filter.tendsto_neg_atTop_atBot.comp hsq))
        simpa [Function.comp_def, sub_eq_add_neg] using h0
      refine squeeze_zero_norm (fun t ↦ ?_) hexp
      have hre : (-(z + (t : ℂ)) ^ 2).re = z.im ^ 2 - (z.re + t) ^ 2 := by
        rw [Complex.neg_re, sq, Complex.mul_re]; simp; ring
      dsimp [H]; rw [norm_neg, Complex.norm_exp, hre]
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv_H t) hint_h htop_H]
    simp [H]
  have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have herfc_eq :
      (Real.sqrt Real.pi : ℂ) * z * Complex.exp (z ^ 2) * Complex.erfc z - 1 =
        -(Complex.exp (z ^ 2) * ∫ t in Set.Ioi (0 : ℝ), g t) := by
    rw [Complex.erfc_eq_integral_Ioi z]
    have hpref :
        (Real.sqrt Real.pi : ℂ) * z * Complex.exp (z ^ 2) *
          ((2 / Real.sqrt Real.pi : ℂ) *
            ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(z + (t : ℂ)) ^ 2)) =
          Complex.exp (z ^ 2) *
            ∫ t in Set.Ioi (0 : ℝ), 2 * z * Complex.exp (-(z + (t : ℂ)) ^ 2) := by
      rw [← MeasureTheory.integral_const_mul (2 / Real.sqrt Real.pi : ℂ),
        ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      field_simp [hpi_ne]
    have hsub_eq :
        ∫ t in Set.Ioi (0 : ℝ), 2 * z * Complex.exp (-(z + (t : ℂ)) ^ 2) =
          (∫ t in Set.Ioi (0 : ℝ), h t) - ∫ t in Set.Ioi (0 : ℝ), g t := by
      rw [← MeasureTheory.integral_sub hint_h hint_g]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [g, h]; ring
    have hexp_cancel : Complex.exp (z ^ 2) * Complex.exp (-z ^ 2) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hpref, hsub_eq, heq_h, mul_sub, hexp_cancel]; ring
  rw [herfc_eq, norm_neg, norm_mul]
  have hnorm_exp_z2 : ‖Complex.exp (z ^ 2)‖ = Real.exp (z.re ^ 2 - z.im ^ 2) := by
    rw [Complex.norm_exp, sq, Complex.mul_re]; ring_nf
  have hint_norm_le :
      ∫ t in Set.Ioi (0 : ℝ), ‖g t‖ ≤ (2 * Real.exp (z.im ^ 2 - z.re ^ 2)) * (1 / c ^ 2) := by
    have hmono := MeasureTheory.setIntegral_mono_on hint_g.norm
      (hint_real.const_mul (2 * Real.exp (z.im ^ 2 - z.re ^ 2))) measurableSet_Ioi hnorm_g
    rwa [MeasureTheory.integral_const_mul, heq_real] at hmono
  have hexp1 : Real.exp (z.re ^ 2 - z.im ^ 2) * Real.exp (z.im ^ 2 - z.re ^ 2) = 1 := by
    rw [← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero]
  calc ‖Complex.exp (z ^ 2)‖ * ‖∫ t in Set.Ioi (0 : ℝ), g t‖
      ≤ Real.exp (z.re ^ 2 - z.im ^ 2) * ∫ t in Set.Ioi (0 : ℝ), ‖g t‖ := by
        rw [hnorm_exp_z2]
        exact mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _)
          (Real.exp_pos _).le
    _ ≤ Real.exp (z.re ^ 2 - z.im ^ 2) *
          ((2 * Real.exp (z.im ^ 2 - z.re ^ 2)) * (1 / c ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_norm_le (Real.exp_pos _).le
    _ = 2 * (Real.exp (z.re ^ 2 - z.im ^ 2) * Real.exp (z.im ^ 2 - z.re ^ 2)) *
          (1 / (2 * z.re) ^ 2) := by dsimp [c]; ring
    _ = 1 / (2 * z.re ^ 2) := by rw [hexp1]; ring

private lemma zeta_zpow_mul_exp2_re_gt_two {m : ℤ} (hm : |m| ≤ 2) :
    let ζ : ℂ := Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)
    2 < (ζ ^ m * Complex.exp 2).re := by
  intro ζ
  have hζm : ζ ^ m = Complex.exp ((((m : ℝ) * Real.pi / 8 : ℝ) : ℂ) * Complex.I) := by
    dsimp [ζ]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
  have hre : (ζ ^ m * Complex.exp 2).re = Real.cos ((m : ℝ) * Real.pi / 8) * Real.exp 2 := by
    have h2 : Complex.exp 2 = ((Real.exp 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hζm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h2]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero]; ring
  rw [hre]
  have hm_real : |(m : ℝ)| ≤ 2 := by exact_mod_cast hm
  have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos ((m : ℝ) * Real.pi / 8) := by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs ((m : ℝ) * Real.pi / 8)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    nlinarith [Real.pi_pos]
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  nlinarith

/-- Literal disproof of Example 5.4 (`main.tex:419-428`): the divergent left-hand side
evaluates to `0` under Mathlib's `tsum` convention, whereas the right-hand side satisfies
`‖RHS - (-2)‖ < 1` and is therefore nonzero. -/
theorem example_5_4_ne :
    (∑' p : ℕ × ℕ,
      (Complex.exp (-4 * ((p.1 + p.2 : ℕ) : ℂ)) *
          Complex.cos ((Real.pi : ℂ) * (p.1 : ℂ) / 2) *
          Complex.cos ((Real.pi : ℂ) * (p.2 : ℂ) / 4)) /
        Hypergeometric.bilateralPochhammer (-(1 / 2 : ℂ)) (1 - ((p.1 + p.2 : ℕ) : ℤ))) ≠
      ((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * (Real.sqrt Real.pi : ℂ) *
        ((2 + Complex.I * (Real.sqrt 2 : ℂ)) * Complex.exp (-Complex.I * Complex.exp 4) *
            (Complex.erf ((-1 : ℂ) ^ ((3 : ℂ) / 4) * Complex.exp 2) + 1) +
          2 * (-1 : ℂ) ^ ((7 : ℂ) / 8) *
            Complex.exp (-((-1 : ℂ) ^ ((3 : ℂ) / 4)) * Complex.exp 4) *
            (Complex.erf ((-1 : ℂ) ^ ((7 : ℂ) / 8) * Complex.exp 2) + 1) +
          2 * (-1 : ℂ) ^ ((5 : ℂ) / 8) *
            Complex.exp ((-1 : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp 4) *
            Complex.erfc ((-1 : ℂ) ^ ((1 : ℂ) / 8) * Complex.exp 2) -
          ((Real.sqrt 2 : ℂ) + 2 * Complex.I) * Complex.exp (Complex.I * Complex.exp 4) *
            Complex.erfc ((-1 : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp 2)) := by
  rw [tsum_eq_zero_of_not_summable example_5_4_lhs_not_summable]
  intro hzero
  set ζ : ℂ := Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I)
  have hζ : ζ ≠ 0 := Complex.exp_ne_zero _
  have hI : Complex.I = ζ ^ 4 := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    rw [show (4 : ℕ) * (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
      (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; ring, exp_I_pi_div_two]
  have hζ8 : ζ ^ 8 = -1 := by calc ζ ^ 8 = (ζ ^ 4) ^ 2 := by ring
                                _ = -1 := by rw [← hI, Complex.I_sq]
  have hpow8 : ∀ n : ℕ, (-1 : ℂ) ^ ((n : ℂ) / 8) = ζ ^ n := fun n ↦ by
    rw [neg_one_cpow_eq_exp]; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz_m1 : ζ ^ (-1 : ℤ) = -ζ ^ 7 := by
    rw [zpow_neg, zpow_one]; exact inv_eq_of_mul_eq_one_right (by linear_combination -hζ8)
  have hz_m2 : ζ ^ (-2 : ℤ) = -ζ ^ 6 := by
    rw [zpow_neg, zpow_ofNat]; exact inv_eq_of_mul_eq_one_right (by linear_combination -hζ8)
  have hsqrt2 : (Real.sqrt 2 : ℂ) = ζ ^ 2 - ζ ^ 6 := by
    have hp : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = ζ ^ 2 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hn : Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = ζ ^ (-2 : ℤ) := by
      dsimp [ζ]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [← show ζ ^ 2 + ζ ^ (-2 : ℤ) = ζ ^ 2 - ζ ^ 6 by rw [hz_m2]; ring,
      ← hp, ← hn, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast; ring
  set z₁ : ℂ := ζ ^ (-2 : ℤ) * Complex.exp 2; set z₂ : ℂ := ζ ^ (-1 : ℤ) * Complex.exp 2
  set z₃ : ℂ := ζ ^ (1 : ℤ) * Complex.exp 2; set z₄ : ℂ := ζ ^ (2 : ℤ) * Complex.exp 2
  set c₁ : ℂ := (-1 + Complex.I * (Real.sqrt 2 : ℂ)) / 2; set c₂ : ℂ := (-1 - Complex.I) / 2
  set c₃ : ℂ := (-1 + Complex.I) / 2; set c₄ : ℂ := (-1 - Complex.I * (Real.sqrt 2 : ℂ)) / 2
  have hz₁_re : 2 < z₁.re := zeta_zpow_mul_exp2_re_gt_two (by norm_num)
  have hz₂_re : 2 < z₂.re := zeta_zpow_mul_exp2_re_gt_two (by norm_num)
  have hz₃_re : 2 < z₃.re := zeta_zpow_mul_exp2_re_gt_two (by norm_num)
  have hz₄_re : 2 < z₄.re := zeta_zpow_mul_exp2_re_gt_two (by norm_num)
  have hw34 : (-1 : ℂ) ^ ((3 : ℂ) / 4) = ζ ^ 6 := by
    rw [show ((3 : ℂ) / 4) = ((6 : ℕ) : ℂ) / 8 by norm_num]; exact hpow8 6
  have hw78 : (-1 : ℂ) ^ ((7 : ℂ) / 8) = ζ ^ 7 := by
    rw [show ((7 : ℂ) / 8) = ((7 : ℕ) : ℂ) / 8 by norm_num]; exact hpow8 7
  have hw58 : (-1 : ℂ) ^ ((5 : ℂ) / 8) = ζ ^ 5 := by
    rw [show ((5 : ℂ) / 8) = ((5 : ℕ) : ℂ) / 8 by norm_num]; exact hpow8 5
  have hw18 : (-1 : ℂ) ^ ((1 : ℂ) / 8) = ζ ^ 1 := by
    rw [show ((1 : ℂ) / 8) = ((1 : ℕ) : ℂ) / 8 by norm_num]; exact hpow8 1
  have hw14 : (-1 : ℂ) ^ ((1 : ℂ) / 4) = ζ ^ 2 := by
    rw [show ((1 : ℂ) / 4) = ((2 : ℕ) : ℂ) / 8 by norm_num]; exact hpow8 2
  have hz₁_eq : ζ ^ 6 * Complex.exp 2 = -z₁ := by dsimp [z₁]; rw [hz_m2]; ring
  have hz₂_eq : ζ ^ 7 * Complex.exp 2 = -z₂ := by dsimp [z₂]; rw [hz_m1]; ring
  have hexp22 : Complex.exp ((2 : ℕ) * (2 : ℂ)) = Complex.exp 4 := by norm_num
  have hz₁_sq : z₁ ^ 2 = -Complex.I * Complex.exp 4 := by
    dsimp [z₁]; rw [mul_pow, ← Complex.exp_nat_mul, hexp22, hz_m2,
      show (-ζ ^ 6) ^ 2 = ζ ^ 8 * ζ ^ 4 by ring, hζ8, ← hI]; ring
  have hz₂_sq : z₂ ^ 2 = -ζ ^ 6 * Complex.exp 4 := by
    dsimp [z₂]; rw [mul_pow, ← Complex.exp_nat_mul, hexp22, hz_m1,
      show (-ζ ^ 7) ^ 2 = ζ ^ 8 * ζ ^ 6 by ring, hζ8]; ring
  have hz₃_sq : z₃ ^ 2 = ζ ^ 2 * Complex.exp 4 := by
    dsimp [z₃]; rw [mul_pow, ← Complex.exp_nat_mul, hexp22, zpow_one]
  have hz₄_sq : z₄ ^ 2 = Complex.I * Complex.exp 4 := by
    dsimp [z₄]; rw [mul_pow, ← Complex.exp_nat_mul, hexp22, zpow_ofNat,
      show (ζ ^ 2) ^ 2 = ζ ^ 4 by ring, ← hI]
  have hζ9 : ζ ^ 9 = -ζ := by rw [show ζ ^ 9 = ζ ^ 8 * ζ by ring, hζ8]; ring
  have hζ10 : ζ ^ 10 = -ζ ^ 2 := by rw [show ζ ^ 10 = ζ ^ 8 * ζ ^ 2 by ring, hζ8]; ring
  have hζ12 : ζ ^ 12 = -ζ ^ 4 := by rw [show ζ ^ 12 = ζ ^ 8 * ζ ^ 4 by ring, hζ8]; ring
  have hζ14 : ζ ^ 14 = -ζ ^ 6 := by rw [show ζ ^ 14 = ζ ^ 8 * ζ ^ 6 by ring, hζ8]; ring
  have hζ16 : ζ ^ 16 = 1 := by rw [show ζ ^ 16 = (ζ ^ 8) ^ 2 by ring, hζ8]; norm_num
  have hc₁_eq :
      ((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * (2 + Complex.I * (Real.sqrt 2 : ℂ)) =
        c₁ * z₁ := by
    have hp : ((1 / 4 : ℂ) + ζ ^ 4 / 4) * (2 + ζ ^ 4 * (ζ ^ 2 - ζ ^ 6)) =
        (-1 + ζ ^ 4 * (ζ ^ 2 - ζ ^ 6)) / 2 * (-ζ ^ 6) := by
      ring_nf; simp only [hζ12, hζ14, hζ16]; ring
    dsimp [c₁, z₁]; rw [hI, hsqrt2, hz_m2]
    calc _ = (((1 / 4 : ℂ) + ζ ^ 4 / 4) * (2 + ζ ^ 4 * (ζ ^ 2 - ζ ^ 6))) * Complex.exp 2 := by ring
      _ = ((-1 + ζ ^ 4 * (ζ ^ 2 - ζ ^ 6)) / 2 * (-ζ ^ 6)) * Complex.exp 2 := by rw [hp]
      _ = _ := by ring
  have hc₂_eq : ((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * (2 * ζ ^ 7) = c₂ * z₂ := by
    dsimp [c₂, z₂]; rw [hI, hz_m1]; ring
  have hc₃_eq : ((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * (2 * ζ ^ 5) = c₃ * z₃ := by
    have hp : ((1 / 4 : ℂ) + ζ ^ 4 / 4) * (2 * ζ ^ 5) = (-1 + ζ ^ 4) / 2 * ζ := by
      ring_nf; simp only [hζ9]; ring
    dsimp [c₃, z₃]; rw [hI, zpow_one]
    calc _ = (((1 / 4 : ℂ) + ζ ^ 4 / 4) * (2 * ζ ^ 5)) * Complex.exp 2 := by ring
      _ = ((-1 + ζ ^ 4) / 2 * ζ) * Complex.exp 2 := by rw [hp]
      _ = _ := by ring
  have hc₄_eq :
      -(((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * ((Real.sqrt 2 : ℂ) + 2 * Complex.I)) =
        c₄ * z₄ := by
    have hp : -(((1 / 4 : ℂ) + ζ ^ 4 / 4) * ((ζ ^ 2 - ζ ^ 6) + 2 * ζ ^ 4)) =
        (-1 - ζ ^ 4 * (ζ ^ 2 - ζ ^ 6)) / 2 * ζ ^ 2 := by
      ring_nf; simp only [hζ8, hζ10, hζ12]; ring
    dsimp [c₄, z₄]; rw [hI, hsqrt2, zpow_ofNat]
    calc _ = (-(((1 / 4 : ℂ) + ζ ^ 4 / 4) * ((ζ ^ 2 - ζ ^ 6) + 2 * ζ ^ 4))) * Complex.exp 2 := by
            ring
      _ = ((-1 - ζ ^ 4 * (ζ ^ 2 - ζ ^ 6)) / 2 * ζ ^ 2) * Complex.exp 2 := by rw [hp]
      _ = _ := by ring
  let E : ℂ → ℂ := fun z ↦ (Real.sqrt Real.pi : ℂ) * z * Complex.exp (z ^ 2) * Complex.erfc z - 1
  have hrhs_eq :
      ((1 / 4 : ℂ) + Complex.I / 4) * Complex.exp 2 * (Real.sqrt Real.pi : ℂ) *
        ((2 + Complex.I * (Real.sqrt 2 : ℂ)) * Complex.exp (-Complex.I * Complex.exp 4) *
            (Complex.erf ((-1 : ℂ) ^ ((3 : ℂ) / 4) * Complex.exp 2) + 1) +
          2 * (-1 : ℂ) ^ ((7 : ℂ) / 8) *
            Complex.exp (-((-1 : ℂ) ^ ((3 : ℂ) / 4)) * Complex.exp 4) *
            (Complex.erf ((-1 : ℂ) ^ ((7 : ℂ) / 8) * Complex.exp 2) + 1) +
          2 * (-1 : ℂ) ^ ((5 : ℂ) / 8) *
            Complex.exp ((-1 : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp 4) *
            Complex.erfc ((-1 : ℂ) ^ ((1 : ℂ) / 8) * Complex.exp 2) -
          ((Real.sqrt 2 : ℂ) + 2 * Complex.I) * Complex.exp (Complex.I * Complex.exp 4) *
            Complex.erfc ((-1 : ℂ) ^ ((1 : ℂ) / 4) * Complex.exp 2)) - (-2) =
      c₁ * E z₁ + c₂ * E z₂ + c₃ * E z₃ + c₄ * E z₄ := by
    rw [hw34, hw78, hw58, hw18, hw14, hz₁_eq, hz₂_eq,
      show ζ ^ 1 * Complex.exp 2 = z₃ by dsimp [z₃]; rw [pow_one, zpow_one],
      show ζ ^ 2 * Complex.exp 2 = z₄ by dsimp [z₄]; rw [zpow_ofNat],
      show -Complex.I * Complex.exp 4 = z₁ ^ 2 from hz₁_sq.symm,
      show -ζ ^ 6 * Complex.exp 4 = z₂ ^ 2 from hz₂_sq.symm,
      show ζ ^ 2 * Complex.exp 4 = z₃ ^ 2 from hz₃_sq.symm,
      show Complex.I * Complex.exp 4 = z₄ ^ 2 from hz₄_sq.symm,
      show Complex.erf (-z₁) + 1 = Complex.erfc z₁ by rw [Complex.erf_neg, Complex.erfc_def]; ring,
      show Complex.erf (-z₂) + 1 = Complex.erfc z₂ by rw [Complex.erf_neg, Complex.erfc_def]; ring]
    dsimp [E]
    linear_combination
      (Real.sqrt Real.pi : ℂ) * Complex.exp (z₁ ^ 2) * Complex.erfc z₁ * hc₁_eq +
      (Real.sqrt Real.pi : ℂ) * Complex.exp (z₂ ^ 2) * Complex.erfc z₂ * hc₂_eq +
      (Real.sqrt Real.pi : ℂ) * Complex.exp (z₃ ^ 2) * Complex.erfc z₃ * hc₃_eq +
      (Real.sqrt Real.pi : ℂ) * Complex.exp (z₄ ^ 2) * Complex.erfc z₄ * hc₄_eq
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnorm_ir2 : ‖Complex.I * (Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hc₁_norm : ‖c₁‖ < 2 := by
    dsimp [c₁]; rw [norm_div, Complex.norm_two]
    linarith [(norm_add_le (-1 : ℂ) (Complex.I * (Real.sqrt 2 : ℂ))).trans_eq
      (by rw [norm_neg, norm_one, hnorm_ir2])]
  have hc₄_norm : ‖c₄‖ < 2 := by
    dsimp [c₄]; rw [norm_div, Complex.norm_two]
    linarith [(norm_sub_le (-1 : ℂ) (Complex.I * (Real.sqrt 2 : ℂ))).trans_eq
      (by rw [norm_neg, norm_one, hnorm_ir2])]
  have hc₂_norm : ‖c₂‖ < 2 := by
    dsimp [c₂]; rw [norm_div, Complex.norm_two]
    have hle := norm_sub_le (-1 : ℂ) Complex.I; rw [norm_neg, norm_one, Complex.norm_I] at hle
    linarith
  have hc₃_norm : ‖c₃‖ < 2 := by
    dsimp [c₃]; rw [norm_div, Complex.norm_two]
    have hle := norm_add_le (-1 : ℂ) Complex.I; rw [norm_neg, norm_one, Complex.norm_I] at hle
    linarith
  have hterm_lt : ∀ c z : ℂ, ‖c‖ < 2 → 2 < z.re → ‖c * E z‖ < 1 / 4 := fun c z hc hz ↦ by
    have he : ‖E z‖ < 1 / 8 :=
      (norm_sqrt_pi_mul_exp_sq_mul_erfc_sub_one_le (by linarith)).trans_lt
        (by rw [one_div_lt_one_div (by positivity) (by norm_num)]; nlinarith)
    rw [norm_mul]
    calc ‖c‖ * ‖E z‖ ≤ 2 * ‖E z‖ := mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)
      _ < 2 * (1 / 8) := mul_lt_mul_of_pos_left he (by norm_num)
      _ = 1 / 4 := by norm_num
  have h2_eq : ‖c₁ * E z₁ + c₂ * E z₂ + c₃ * E z₃ + c₄ * E z₄‖ = 2 := by
    rw [← hrhs_eq, ← hzero]; norm_num
  have hlt1 : (2 : ℝ) < 1 := by
    have h1 := norm_add_le (c₁ * E z₁ + c₂ * E z₂ + c₃ * E z₃) (c₄ * E z₄)
    have h2 := norm_add_le (c₁ * E z₁ + c₂ * E z₂) (c₃ * E z₃)
    linarith [h1, h2, norm_add_le (c₁ * E z₁) (c₂ * E z₂), hterm_lt c₁ z₁ hc₁_norm hz₁_re,
      hterm_lt c₂ z₂ hc₂_norm hz₂_re, hterm_lt c₃ z₃ hc₃_norm hz₃_re,
        hterm_lt c₄ z₄ hc₄_norm hz₄_re]
  norm_num at hlt1

/-- Literal disproof of Example 5.4 (`main.tex:419-428`) in terms of `chebyDoubleSeries` and
`prodCosClosedForm`. -/
theorem example_5_4_chebyDoubleSeries_ne_prodCosClosedForm :
    chebyDoubleSeries (Complex.exp 4 / (Real.pi : ℂ)) (-(1 / 2 : ℂ))
        (Complex.cos ((Real.pi : ℂ) / 2)) (Complex.cos ((Real.pi : ℂ) / 4)) ≠
      prodCosClosedForm (Complex.exp 4 / (Real.pi : ℂ)) (-(1 / 2 : ℂ))
        ((Real.pi : ℂ) / 2) ((Real.pi : ℂ) / 4) := by
  rw [chebyDoubleSeries_def, example_5_4_rhs_eq]
  refine ne_of_eq_of_ne (tsum_congr fun p ↦ ?_) example_5_4_ne
  rw [chebyDoubleSeriesTerm_def, chebyshevDoubleProd_cos,
    div_mul_cancel₀ _ (by exact_mod_cast Real.pi_ne_zero), ← Complex.exp_nat_mul,
    div_eq_mul_inv _ (_ * _), mul_inv, ← Complex.exp_neg,
    show -(((p.1 + p.2 : ℕ) : ℂ) * 4) = -4 * ((p.1 + p.2 : ℕ) : ℂ) by ring,
    show (p.1 : ℂ) * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) * (p.1 : ℂ) / 2 by ring,
    show (p.2 : ℂ) * ((Real.pi : ℂ) / 4) = (Real.pi : ℂ) * (p.2 : ℂ) / 4 by ring,
    div_eq_mul_inv]
  ring

end Papers.arxiv_2210_15485

end
