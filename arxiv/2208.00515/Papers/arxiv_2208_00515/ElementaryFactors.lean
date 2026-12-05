module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kondratiev, "Random zeros entire
   functions", arXiv:2208.00515, https://arxiv.org/abs/2208.00515. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HadamardFactorization.WeierstrassFactor

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Weierstrass Elementary Factors and Rudin–Levin Bounds

This module formalizes Section 1 (Definition 1.1) and the elementary-factor estimates of Section 2
(Lemma 2.1 / Rudin's sharp bound and Lemma 2.2 / Levin's logarithmic bound) from Yuri Kondratiev,
*Random zeros entire functions* (`arXiv:2208.00515`), using the canonical genus-`p` Weierstrass
elementary factor `Complex.weierstrassFactorWeierstrassFactor`.

## Main declarations

- `Papers.arxiv_2208_00515.elementaryFactor_zero`,
  `Papers.arxiv_2208_00515.elementaryFactor_eq`: verification of Definition 1.1.
- `Papers.arxiv_2208_00515.norm_one_sub_weierstrassFactor_le_of_norm_le_one`,
  `Papers.arxiv_2208_00515.lemma_rudin_bound`: Rudin's sharp estimate
  `‖1 - E_p(z)‖ ≤ ‖z‖ ^ (p + 1)` on the unit disc (Lemma 2.1).
- `Papers.arxiv_2208_00515.lemma_levin_strict_false_at_zero`,
  `Papers.arxiv_2208_00515.lemma_levin_false_at_genus_zero`: counterexamples documenting the
  boundary discrepancies at `z = 0` and `p = 0` in Lemma 2.2.
- `Papers.arxiv_2208_00515.lemma_levin_bound_le`,
  `Papers.arxiv_2208_00515.lemma_levin_bound_strict_of_ne_zero`,
  `Papers.arxiv_2208_00515.lemma_levin_norm_bound`: sharp repaired Levin estimates for `p ≥ 1`.
- `Papers.arxiv_2208_00515.norm_clog_weierstrassFactor_le`: complex-logarithm estimate on
  `‖z‖ ≤ 1 / 2` for the logarithmic infinite-product proofs.
-/

public section

namespace Papers.arxiv_2208_00515

open Complex Finset MeasureTheory

/-! ### Definition 1.1: Weierstrass elementary factors -/

/-- Definition 1.1 (`main.tex:185`): at genus `0`, the elementary factor is `E_0(z) = 1 - z`. -/
theorem elementaryFactor_zero (z : ℂ) :
    Complex.weierstrassFactorWeierstrassFactor 0 z = 1 - z :=
  Complex.weierstrassFactor_zero_left_weierstrass_factor z

/-- Definition 1.1 (`main.tex:187`): for any `p : ℕ`,
`E_p(z) = (1 - z) * exp (∑ k ∈ Finset.Icc 1 p, z ^ k / k)`. -/
theorem elementaryFactor_eq (p : ℕ) (z : ℂ) :
    Complex.weierstrassFactorWeierstrassFactor p z =
      (1 - z) * Complex.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)) :=
  Complex.weierstrassFactor_def_weierstrass_factor p z

/-! ### Lemma 2.1: Rudin's sharp unit-disc bound -/

private lemma hasDerivAt_real_neg_weierstrassFactor (p : ℕ) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ -(1 - u) * Real.exp (∑ k ∈ Finset.Icc 1 p, u ^ k / (k : ℝ)))
      (t ^ p * Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ))) t := by
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ k ∈ Finset.Icc 1 p, u ^ k / (k : ℝ))
      (∑ k ∈ Finset.Icc 1 p, t ^ (k - 1)) t := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hk).1])
    convert (hasDerivAt_pow k t).div_const (k : ℝ) using 1
    field_simp [hk_ne]
  have hprod : HasDerivAt
      (fun u : ℝ ↦ -(1 - u) * Real.exp (∑ k ∈ Finset.Icc 1 p, u ^ k / (k : ℝ)))
      ((-(0 - 1)) * Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ)) +
        -(1 - t) * (Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ)) *
          ∑ k ∈ Finset.Icc 1 p, t ^ (k - 1))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).neg.mul hsum.exp
  have htelesc : (1 - t) * ∑ k ∈ Finset.Icc 1 p, t ^ (k - 1) = 1 - t ^ p := by
    have hsum' : ∑ k ∈ Finset.Icc 1 p, t ^ (k - 1) = ∑ j ∈ Finset.range p, t ^ j := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp
    rw [hsum']
    linear_combination -(mul_geom_sum t p)
  convert hprod using 1
  linear_combination Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ)) * htelesc

private lemma integral_pow_exp_sum_zero_one (p : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ p * Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ)) = 1 := by
  have hcont : Continuous
      (fun t : ℝ ↦ t ^ p * Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ))) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_real_neg_weierstrassFactor p t) (hcont.intervalIntegrable 0 1)]
  have hsum0 : ∑ k ∈ Finset.Icc 1 p, (0 : ℝ) ^ k / (k : ℝ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk0 : k ≠ 0 := by linarith [(Finset.mem_Icc.mp hk).1]
      simp [zero_pow hk0]
  simp [hsum0]

private lemma hasDerivAt_neg_weierstrassFactor_ray (p : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -Complex.weierstrassFactorWeierstrassFactor p ((u : ℂ) * z))
      (z ^ (p + 1) * (t : ℂ) ^ p *
        Complex.exp (∑ k ∈ Finset.Icc 1 p, ((t : ℂ) * z) ^ k / (k : ℂ))) t := by
  have hray : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * z) z t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  have hcomp : HasDerivAt (fun u : ℝ ↦ -Complex.weierstrassFactorWeierstrassFactor p ((u : ℂ) * z))
      (-(z • (-((t : ℂ) * z) ^ p *
        Complex.exp (∑ k ∈ Finset.Icc 1 p, ((t : ℂ) * z) ^ k / (k : ℂ))))) t :=
    ((Complex.hasDerivAt_weierstrassFactor_weierstrass_factor p ((t : ℂ) * z)).scomp t hray).neg
  exact hcomp.congr_deriv (by simp only [smul_eq_mul, mul_pow, pow_succ]; ring)

/-- Sharp unit-disc estimate: for all `p : ℕ` and `z : ℂ` with `‖z‖ ≤ 1`,
`‖1 - Complex.weierstrassFactorWeierstrassFactor p z‖ ≤ ‖z‖ ^ (p + 1)`.

Proof via the ray fundamental theorem of calculus: writing
`1 - E_p(z) = ∫ t in 0..1, z ^ (p + 1) * t ^ p * exp (∑_{k=1}^p (t * z)^k / k)` and bounding
`Re ((t * z)^k / k) ≤ t ^ k / k` for `t ∈ [0, 1]` and `‖z‖ ≤ 1`, the majorant integral evaluates
exactly to `‖z‖ ^ (p + 1) * (1 - E_p(1)) = ‖z‖ ^ (p + 1)`. -/
theorem norm_one_sub_weierstrassFactor_le_of_norm_le_one (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - Complex.weierstrassFactorWeierstrassFactor p z‖ ≤ ‖z‖ ^ (p + 1) := by
  have hcont : Continuous (fun t : ℝ ↦
      z ^ (p + 1) * (t : ℂ) ^ p *
        Complex.exp (∑ k ∈ Finset.Icc 1 p, ((t : ℂ) * z) ^ k / (k : ℂ))) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ hasDerivAt_neg_weierstrassFactor_ray p z t)
    (hcont.intervalIntegrable 0 1)
  have hrep : 1 - Complex.weierstrassFactorWeierstrassFactor p z =
      ∫ t in (0 : ℝ)..1, z ^ (p + 1) * (t : ℂ) ^ p *
        Complex.exp (∑ k ∈ Finset.Icc 1 p, ((t : ℂ) * z) ^ k / (k : ℂ)) := by
    rw [hftc]
    simp [Complex.weierstrassFactor_zero_right, sub_eq_add_neg, add_comm]
  rw [hrep]
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ ↦ z ^ (p + 1) * (t : ℂ) ^ p *
      Complex.exp (∑ k ∈ Finset.Icc 1 p, ((t : ℂ) * z) ^ k / (k : ℂ))) zero_le_one
  have hmaj_cont : Continuous
      (fun t : ℝ ↦ ‖z‖ ^ (p + 1) * (t ^ p * Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ)))) :=
    by fun_prop
  have hmono :
      ∫ t in (0 : ℝ)..1,
          ‖z ^ (p + 1) * (t : ℂ) ^ p *
            Complex.exp (∑ k ∈ Finset.Icc 1 p, ((t : ℂ) * z) ^ k / (k : ℂ))‖ ≤
        ∫ t in (0 : ℝ)..1,
          ‖z‖ ^ (p + 1) * (t ^ p * Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ))) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont.norm.intervalIntegrable 0 1) (hmaj_cont.intervalIntegrable 0 1) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0, Complex.norm_exp, mul_assoc]
    gcongr
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hre : (((t : ℂ) * z) ^ k / (k : ℂ)).re ≤ ‖((t : ℂ) * z) ^ k / (k : ℂ)‖ :=
      Complex.re_le_norm _
    refine hre.trans ?_
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0,
      Complex.norm_natCast]
    have htz : (t * ‖z‖) ^ k ≤ t ^ k := by
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right ht0 hz) k
    exact div_le_div_of_nonneg_right htz hk_pos.le
  calc
    ‖∫ t in (0 : ℝ)..1, z ^ (p + 1) * (t : ℂ) ^ p *
        Complex.exp (∑ k ∈ Finset.Icc 1 p, ((t : ℂ) * z) ^ k / (k : ℂ))‖
      ≤ ∫ t in (0 : ℝ)..1,
          ‖z ^ (p + 1) * (t : ℂ) ^ p *
            Complex.exp (∑ k ∈ Finset.Icc 1 p, ((t : ℂ) * z) ^ k / (k : ℂ))‖ := hnorm_le
    _ ≤ ∫ t in (0 : ℝ)..1,
          ‖z‖ ^ (p + 1) * (t ^ p * Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ))) := hmono
    _ = ‖z‖ ^ (p + 1) *
          ∫ t in (0 : ℝ)..1, t ^ p * Real.exp (∑ k ∈ Finset.Icc 1 p, t ^ k / (k : ℝ)) :=
      intervalIntegral.integral_const_mul _ _
    _ = ‖z‖ ^ (p + 1) := by rw [integral_pow_exp_sum_zero_one p, mul_one]

/-- Lemma 2.1 (`\label{RUD}`, `main.tex:267–277`, citing Rudin):
for `‖z‖ < 1`, `‖1 - E_p(z)‖ ≤ ‖z‖ ^ (p + 1)`. -/
theorem lemma_rudin_bound (p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖1 - Complex.weierstrassFactorWeierstrassFactor p z‖ ≤ ‖z‖ ^ (p + 1) :=
  norm_one_sub_weierstrassFactor_le_of_norm_le_one p hz.le

/-! ### Lemma 2.2: Counterexamples and sharp repaired Levin bounds -/

/-- Counterexample for the literal strict inequality of Lemma 2.2 (`main.tex:280–287`) at `z = 0`:
both sides vanish at `z = 0` for every genus `p : ℕ` and constant `A : ℝ`. -/
theorem lemma_levin_strict_false_at_zero (p : ℕ) (A : ℝ) :
    ¬ (Real.log ‖Complex.weierstrassFactorWeierstrassFactor p 0‖ <
        A * ‖(0 : ℂ)‖ ^ (p + 1) / (1 + ‖(0 : ℂ)‖)) := by
  simp

/-- Counterexample showing Lemma 2.2 (`main.tex:280–287`) fails at genus `p = 0` even in non-strict
form: `Real.log ‖1 - z‖` is unbounded while `A * ‖z‖ / (1 + ‖z‖)` is bounded by `max A 0`. -/
theorem lemma_levin_false_at_genus_zero (A : ℝ) :
    ∃ z : ℂ, z ≠ 0 ∧
      A * ‖z‖ ^ (0 + 1) / (1 + ‖z‖) <
        Real.log ‖Complex.weierstrassFactorWeierstrassFactor 0 z‖ := by
  set R : ℝ := Real.exp (max A 0 + 1) with hR_def
  refine ⟨((-R : ℝ) : ℂ), ?_, ?_⟩
  · have hR_pos : 0 < R := Real.exp_pos _
    exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hR_pos.ne')
  · have hR_pos : 0 < R := Real.exp_pos _
    have hnorm : ‖((-R : ℝ) : ℂ)‖ = R := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR_pos]
    have hfactor : ‖Complex.weierstrassFactorWeierstrassFactor 0 ((-R : ℝ) : ℂ)‖ = 1 + R := by
      rw [Complex.weierstrassFactor_zero_left_weierstrass_factor]
      have h1 : (1 : ℂ) - ((-R : ℝ) : ℂ) = ((1 + R : ℝ) : ℂ) := by push_cast; ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hnorm, hfactor, zero_add, pow_one]
    have hrhs_gt : max A 0 + 1 < Real.log (1 + R) := by
      calc
        max A 0 + 1 = Real.log R := by rw [hR_def, Real.log_exp]
        _ < Real.log (1 + R) := Real.log_lt_log hR_pos (by linarith)
    have hlhs_le : A * R / (1 + R) ≤ max A 0 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : A * R ≤ max A 0 * R := mul_le_mul_of_nonneg_right (le_max_left A 0) hR_pos.le
      have h2 : 0 ≤ max A 0 := le_max_right A 0
      nlinarith
    linarith

/-- Explicit repaired norm/exponential form of Lemma 2.2 for genus `p ≥ 1`:
for all `z : ℂ`, `‖E_p(z)‖ ≤ exp (2 * (p + 1) * ‖z‖ ^ (p + 1) / (1 + ‖z‖))`, with strict
inequality whenever `z ≠ 0`. -/
theorem norm_weierstrassFactor_le_exp_levin {p : ℕ} (hp : 1 ≤ p) (z : ℂ) :
    ‖Complex.weierstrassFactorWeierstrassFactor p z‖ ≤
      Real.exp ((2 * ((p : ℝ) + 1)) * ‖z‖ ^ (p + 1) / (1 + ‖z‖)) := by
  set A : ℝ := 2 * ((p : ℝ) + 1)
  have hA_ge2 : (2 : ℝ) ≤ A := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hden : 0 < 1 + ‖z‖ := by positivity
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have htri : ‖Complex.weierstrassFactorWeierstrassFactor p z‖ ≤
        1 + ‖1 - Complex.weierstrassFactorWeierstrassFactor p z‖ := by
      have hsub := norm_sub_le (1 : ℂ) (1 - Complex.weierstrassFactorWeierstrassFactor p z)
      simpa using hsub
    have h1 : ‖Complex.weierstrassFactorWeierstrassFactor p z‖ ≤ 1 + ‖z‖ ^ (p + 1) :=
      htri.trans (add_le_add_right (norm_one_sub_weierstrassFactor_le_of_norm_le_one p hz) 1)
    have h2 : 1 + ‖z‖ ^ (p + 1) ≤ Real.exp (‖z‖ ^ (p + 1)) := by
      simpa [add_comm] using Real.add_one_le_exp (‖z‖ ^ (p + 1))
    have h3 : ‖z‖ ^ (p + 1) ≤ A * ‖z‖ ^ (p + 1) / (1 + ‖z‖) := by
      rw [le_div_iff₀ hden]
      have hpow0 : 0 ≤ ‖z‖ ^ (p + 1) := by positivity
      have h1z : 1 + ‖z‖ ≤ A := by linarith
      nlinarith
    exact (h1.trans h2).trans (Real.exp_le_exp.mpr h3)
  · have hz_pos : 0 < ‖z‖ := by linarith
    have hz_pow : ‖z‖ ≤ ‖z‖ ^ p := by
      simpa using pow_le_pow_right₀ hz.le hp
    have h1z : ‖(1 : ℂ) - z‖ ≤ Real.exp (‖z‖ ^ p) := by
      have htri : ‖(1 : ℂ) - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le (1 : ℂ) z
      have hexp : 1 + ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
      exact (htri.trans hexp).trans (Real.exp_le_exp.mpr hz_pow)
    have hsum_re : (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)).re ≤ (p : ℝ) * ‖z‖ ^ p := by
      rw [Complex.re_sum]
      calc
        ∑ k ∈ Finset.Icc 1 p, (z ^ k / (k : ℂ)).re
          ≤ ∑ _k ∈ Finset.Icc 1 p, ‖z‖ ^ p := Finset.sum_le_sum fun k hk ↦ by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hkp : k ≤ p := (Finset.mem_Icc.mp hk).2
              have hre : (z ^ k / (k : ℂ)).re ≤ ‖z ^ k / (k : ℂ)‖ := Complex.re_le_norm _
              refine hre.trans ?_
              rw [norm_div, norm_pow, Complex.norm_natCast]
              have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              exact (div_le_self (by positivity) hk_ge1).trans (pow_le_pow_right₀ hz.le hkp)
        _ = (p : ℝ) * ‖z‖ ^ p := by simp [Finset.sum_const, Nat.card_Icc]
    rw [Complex.weierstrassFactor_def_weierstrass_factor, norm_mul, Complex.norm_exp]
    have hmul : ‖1 - z‖ * Real.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)).re ≤
        Real.exp (((p : ℝ) + 1) * ‖z‖ ^ p) := by
      calc
        ‖1 - z‖ * Real.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)).re
          ≤ Real.exp (‖z‖ ^ p) * Real.exp ((p : ℝ) * ‖z‖ ^ p) := by
              gcongr
        _ = Real.exp (((p : ℝ) + 1) * ‖z‖ ^ p) := by
              rw [← Real.exp_add]; congr 1; ring
    refine hmul.trans (Real.exp_le_exp.mpr ?_)
    rw [le_div_iff₀ hden, pow_succ]
    have h1z2 : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
    have hp0 : 0 ≤ ((p : ℝ) + 1) * ‖z‖ ^ p := by positivity
    nlinarith

/-- Strict repaired norm/exponential form of Lemma 2.2 for `p ≥ 1` and `z ≠ 0`:
`‖E_p(z)‖ < exp (2 * (p + 1) * ‖z‖ ^ (p + 1) / (1 + ‖z‖))`. -/
theorem norm_weierstrassFactor_lt_exp_levin {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz0 : z ≠ 0) :
    ‖Complex.weierstrassFactorWeierstrassFactor p z‖ <
      Real.exp ((2 * ((p : ℝ) + 1)) * ‖z‖ ^ (p + 1) / (1 + ‖z‖)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hden : 0 < 1 + ‖z‖ := by positivity
  set A : ℝ := 2 * ((p : ℝ) + 1)
  have hA_gt2 : (2 : ℝ) < A := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · have htri : ‖Complex.weierstrassFactorWeierstrassFactor p z‖ ≤
        1 + ‖1 - Complex.weierstrassFactorWeierstrassFactor p z‖ := by
      simpa using norm_sub_le (1 : ℂ) (1 - Complex.weierstrassFactorWeierstrassFactor p z)
    have h1 : ‖Complex.weierstrassFactorWeierstrassFactor p z‖ ≤ 1 + ‖z‖ ^ (p + 1) :=
      htri.trans (add_le_add_right (norm_one_sub_weierstrassFactor_le_of_norm_le_one p hz) 1)
    have h2 : 1 + ‖z‖ ^ (p + 1) < Real.exp (‖z‖ ^ (p + 1)) := by
      have hpos : 0 < ‖z‖ ^ (p + 1) := pow_pos hz_pos _
      linarith [Real.add_one_lt_exp hpos.ne']
    have h3 : ‖z‖ ^ (p + 1) ≤ A * ‖z‖ ^ (p + 1) / (1 + ‖z‖) := by
      rw [le_div_iff₀ hden]
      have hpow0 : 0 ≤ ‖z‖ ^ (p + 1) := by positivity
      have h1z : 1 + ‖z‖ ≤ A := by linarith
      nlinarith
    exact (h1.trans_lt h2).trans_le (Real.exp_le_exp.mpr h3)
  · have hz_pow : ‖z‖ ≤ ‖z‖ ^ p := by simpa using pow_le_pow_right₀ hz.le hp
    have h1z : ‖(1 : ℂ) - z‖ < Real.exp (‖z‖ ^ p) := by
      have htri : ‖(1 : ℂ) - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le (1 : ℂ) z
      have hexp : 1 + ‖z‖ < Real.exp ‖z‖ := by linarith [Real.add_one_lt_exp hz_pos.ne']
      exact (htri.trans_lt hexp).trans_le (Real.exp_le_exp.mpr hz_pow)
    have hsum_re : (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)).re ≤ (p : ℝ) * ‖z‖ ^ p := by
      rw [Complex.re_sum]
      calc
        ∑ k ∈ Finset.Icc 1 p, (z ^ k / (k : ℂ)).re
          ≤ ∑ _k ∈ Finset.Icc 1 p, ‖z‖ ^ p := Finset.sum_le_sum fun k hk ↦ by
              have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              have hkp : k ≤ p := (Finset.mem_Icc.mp hk).2
              have hre : (z ^ k / (k : ℂ)).re ≤ ‖z ^ k / (k : ℂ)‖ := Complex.re_le_norm _
              refine hre.trans ?_
              rw [norm_div, norm_pow, Complex.norm_natCast]
              have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              exact (div_le_self (by positivity) hk_ge1).trans (pow_le_pow_right₀ hz.le hkp)
        _ = (p : ℝ) * ‖z‖ ^ p := by simp [Finset.sum_const, Nat.card_Icc]
    rw [Complex.weierstrassFactor_def_weierstrass_factor, norm_mul, Complex.norm_exp]
    have hmul : ‖1 - z‖ * Real.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)).re <
        Real.exp (((p : ℝ) + 1) * ‖z‖ ^ p) := by
      calc
        ‖1 - z‖ * Real.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)).re
          < Real.exp (‖z‖ ^ p) * Real.exp ((p : ℝ) * ‖z‖ ^ p) := by
              have hre_pos : 0 < Real.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)).re :=
                Real.exp_pos _
              calc
                ‖1 - z‖ * Real.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)).re
                  < Real.exp (‖z‖ ^ p) * Real.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ)).re :=
                    mul_lt_mul_of_pos_right h1z hre_pos
                _ ≤ Real.exp (‖z‖ ^ p) * Real.exp ((p : ℝ) * ‖z‖ ^ p) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_re) (Real.exp_pos _).le
        _ = Real.exp (((p : ℝ) + 1) * ‖z‖ ^ p) := by
              rw [← Real.exp_add]; congr 1; ring
    refine hmul.trans_le (Real.exp_le_exp.mpr ?_)
    rw [le_div_iff₀ hden, pow_succ]
    have h1z2 : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
    have hp0 : 0 ≤ ((p : ℝ) + 1) * ‖z‖ ^ p := by positivity
    nlinarith

/-- Sharp repaired non-strict Lemma 2.2 (`\label{bound+}`, `main.tex:280–287`, citing Levin):
for every genus `p ≥ 1`, there exists `A > 0` such that for all `z : ℂ`,
`Real.log ‖E_p(z)‖ ≤ A * ‖z‖ ^ (p + 1) / (1 + ‖z‖)`. -/
theorem lemma_levin_bound_le {p : ℕ} (hp : 1 ≤ p) :
    ∃ A > 0, ∀ z : ℂ,
      Real.log ‖Complex.weierstrassFactorWeierstrassFactor p z‖ ≤
        A * ‖z‖ ^ (p + 1) / (1 + ‖z‖) := by
  refine ⟨2 * ((p : ℝ) + 1), by positivity, fun z ↦ ?_⟩
  by_cases h0 : Complex.weierstrassFactorWeierstrassFactor p z = 0
  · rw [h0, norm_zero, Real.log_zero]
    positivity
  · have hpos : 0 < ‖Complex.weierstrassFactorWeierstrassFactor p z‖ := norm_pos_iff.mpr h0
    exact (Real.log_le_iff_le_exp hpos).mpr (norm_weierstrassFactor_le_exp_levin hp z)

/-- Sharp repaired strict Lemma 2.2 (`\label{bound+}`, `main.tex:280–287`, citing Levin):
for every genus `p ≥ 1`, there exists `A > 0` such that for all `z ≠ 0`,
`Real.log ‖E_p(z)‖ < A * ‖z‖ ^ (p + 1) / (1 + ‖z‖)`. -/
theorem lemma_levin_bound_strict_of_ne_zero {p : ℕ} (hp : 1 ≤ p) :
    ∃ A > 0, ∀ z : ℂ, z ≠ 0 →
      Real.log ‖Complex.weierstrassFactorWeierstrassFactor p z‖ <
        A * ‖z‖ ^ (p + 1) / (1 + ‖z‖) := by
  refine ⟨2 * ((p : ℝ) + 1), by positivity, fun z hz ↦ ?_⟩
  have hpos_rhs : 0 < 2 * ((p : ℝ) + 1) * ‖z‖ ^ (p + 1) / (1 + ‖z‖) := by
    have : 0 < ‖z‖ := norm_pos_iff.mpr hz
    positivity
  by_cases h0 : Complex.weierstrassFactorWeierstrassFactor p z = 0
  · rw [h0, norm_zero, Real.log_zero]
    exact hpos_rhs
  · have hpos : 0 < ‖Complex.weierstrassFactorWeierstrassFactor p z‖ := norm_pos_iff.mpr h0
    exact (Real.log_lt_iff_lt_exp hpos).mpr (norm_weierstrassFactor_lt_exp_levin hp hz)

/-- Repaired norm/exponential form of Lemma 2.2 without `Real.log`
totalization at `z = 1`. -/
theorem lemma_levin_norm_bound {p : ℕ} (hp : 1 ≤ p) :
    ∃ A > 0, (∀ z : ℂ, ‖Complex.weierstrassFactorWeierstrassFactor p z‖ ≤
        Real.exp (A * ‖z‖ ^ (p + 1) / (1 + ‖z‖))) ∧
      (∀ z : ℂ, z ≠ 0 → ‖Complex.weierstrassFactorWeierstrassFactor p z‖ <
        Real.exp (A * ‖z‖ ^ (p + 1) / (1 + ‖z‖))) :=
  ⟨2 * ((p : ℝ) + 1), by positivity,
    norm_weierstrassFactor_le_exp_levin hp,
    fun _ hz ↦ norm_weierstrassFactor_lt_exp_levin hp hz⟩

/-! ### Complex-logarithm bound on `‖z‖ ≤ 1 / 2` for logarithmic infinite-product proofs -/

/-- For `‖z‖ ≤ 1 / 2` and any `p : ℕ`, `Complex.weierstrassFactorWeierstrassFactor p z` is
nonzero and its principal complex logarithm satisfies
`‖Complex.log (E_p(z))‖ ≤ 2 * ‖z‖ ^ (p + 1)`. -/
theorem norm_clog_weierstrassFactor_le (p : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (Complex.weierstrassFactorWeierstrassFactor p z)‖ ≤ 2 * ‖z‖ ^ (p + 1) := by
  have h1 : ‖Complex.weierstrassFactorWeierstrassFactor p z - 1‖ ≤ ‖z‖ ^ (p + 1) := by
    rw [norm_sub_rev]
    exact norm_one_sub_weierstrassFactor_le_of_norm_le_one p (hz.trans (by norm_num))
  have hpow_le : ‖z‖ ^ (p + 1) ≤ 1 / 2 :=
    (pow_le_pow_left₀ (norm_nonneg z) hz (p + 1)).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos p)).trans_eq (pow_one _))
  set w : ℂ := Complex.weierstrassFactorWeierstrassFactor p z - 1
  have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt (h1.trans hpow_le) (by norm_num)
  have hlog := Complex.norm_log_one_add_le (z := w) hw_lt
  have h1w : 1 + w = Complex.weierstrassFactorWeierstrassFactor p z := by simp [w]
  rw [h1w] at hlog
  have hden : (1 / 2 : ℝ) ≤ 1 - ‖w‖ := by linarith
  have hterm : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ ‖w‖ / 2 := by
    have heq : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 = ‖w‖ ^ 2 / (2 * (1 - ‖w‖)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [heq, div_le_div_iff₀ (by linarith) zero_lt_two]
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
    have hw12 : ‖w‖ ≤ 1 / 2 := h1.trans hpow_le
    nlinarith
  linarith [norm_nonneg w]

end Papers.arxiv_2208_00515
