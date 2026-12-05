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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.MellinTransform.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hyperbolic-Sine Integral Representation of $\Gamma(s)\zeta(s)$

Formalization of the preliminary Lemma in Keith Ball, *The functional equation for $\zeta$*
(`arXiv:2201.05822v1`, 2022-01-15; `main.tex`, lines 67–76):

$$\Gamma(s)\zeta(s) = \frac{1}{4s} \int_0^\infty \frac{t^s}{\sinh^2(t/2)}\,dt$$

for $\mathrm{Re}(s) > 1$, together with the Bose–Einstein Mellin integral intermediate identity
$\Gamma(s)\zeta(s) = \int_0^\infty \frac{t^{s-1}}{e^t - 1}\,dt$ and the real specialization for
$s \in (1, \infty)$.

## Main declarations

- `Papers.arxiv_2201_05822.integrableOn_cpow_div_sinh_half_sq`: Lebesgue integrability of
  `t ↦ (t : ℂ) ^ s / Complex.sinh ((t : ℂ) / 2) ^ 2` on `Set.Ioi 0` for `1 < s.re`.
- `Papers.arxiv_2201_05822.gamma_mul_zeta_eq_integral_exp_sub_one`: the intermediate Mellin identity
  `Complex.Gamma s * riemannZeta s = ∫ t in Set.Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp t - 1)`
  for `1 < s.re`.
- `Papers.arxiv_2201_05822.gamma_mul_zeta_eq_integral_of_one_lt_re`: complex half-plane version of
  Ball's Lemma for `1 < s.re`.
- `Papers.arxiv_2201_05822.gamma_mul_zeta_eq_integral`: real-argument version of Ball's Lemma for
  `s : ℝ` with `1 < s`.

## Source correspondence

- Lemma (`lem`, `main.tex` lines 67–69) and proof (lines 71–76):
  `Papers.arxiv_2201_05822.gamma_mul_zeta_eq_integral_exp_sub_one`,
  `Papers.arxiv_2201_05822.gamma_mul_zeta_eq_integral_of_one_lt_re`,
  `Papers.arxiv_2201_05822.gamma_mul_zeta_eq_integral`.
-/

public section

open MeasureTheory Set Filter Complex
open scoped Topology

namespace Papers.arxiv_2201_05822

private lemma four_mul_sinh_half_sq_eq (t : ℝ) :
    (4 : ℂ) * Complex.sinh ((t : ℂ) / 2) ^ 2 =
      (Complex.exp (t : ℂ) - 1) ^ 2 / Complex.exp (t : ℂ) := by
  have hexp_half : Complex.exp ((t : ℂ) / 2) * Complex.exp ((t : ℂ) / 2) = Complex.exp (t : ℂ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hinv : Complex.exp (-((t : ℂ) / 2)) = (Complex.exp ((t : ℂ) / 2))⁻¹ :=
    Complex.exp_neg _
  have hne : Complex.exp ((t : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  have hne' : Complex.exp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have htwo := Complex.two_sinh ((t : ℂ) / 2)
  have h4 : (4 : ℂ) * Complex.sinh ((t : ℂ) / 2) ^ 2 =
      (2 * Complex.sinh ((t : ℂ) / 2)) ^ 2 := by ring
  rw [h4, htwo, hinv]
  field_simp [hne, hne']
  rw [← hexp_half]
  ring

private lemma real_sinh_half_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh (t / 2) :=
  Real.sinh_pos_iff.mpr (half_pos ht)

private lemma complex_sinh_half_ne_zero {t : ℝ} (ht : 0 < t) :
    Complex.sinh ((t : ℂ) / 2) ≠ 0 := by
  have h := (real_sinh_half_pos ht).ne'
  rw [show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sinh]
  exact Complex.ofReal_ne_zero.mpr h

private lemma exp_sub_one_ne_zero {t : ℝ} (ht : 0 < t) :
    Complex.exp (t : ℂ) - 1 ≠ 0 := by
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht).ne')

private lemma exp_mul_cpow_div_sq_eq_sinh (s : ℂ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2 =
      (1 / 4 : ℂ) * ((t : ℂ) ^ s / Complex.sinh ((t : ℂ) / 2) ^ 2) := by
  have h4 := four_mul_sinh_half_sq_eq t
  have hsinh : Complex.sinh ((t : ℂ) / 2) ≠ 0 := complex_sinh_half_ne_zero ht
  have hexp : Complex.exp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hmul : (Complex.exp (t : ℂ) - 1) ^ 2 =
      4 * Complex.sinh ((t : ℂ) / 2) ^ 2 * Complex.exp (t : ℂ) := by
    rw [h4, div_mul_cancel₀ _ hexp]
  rw [hmul]
  field_simp [hsinh, hexp]

private lemma one_le_exp_sub_one_div {t : ℝ} (ht : 0 < t) : t ≤ Real.exp t - 1 := by
  linarith [Real.add_one_lt_exp ht.ne']

private lemma half_exp_le_exp_sub_one {t : ℝ} (ht : 1 ≤ t) : Real.exp t / 2 ≤ Real.exp t - 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp t := by
    calc (2 : ℝ) = 1 + 1 := by norm_num
      _ ≤ t + 1 := by linarith
      _ ≤ Real.exp t := Real.add_one_le_exp t
  linarith

private lemma integrableOn_cpow_mul_exp_div_exp_sub_one_sq {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2)
      (Ioi 0) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2)
      (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun t ht ↦ by
      have hne := exp_sub_one_ne_zero ht
      have hexp_ca : ContinuousAt (fun x : ℝ ↦ Complex.exp (x : ℂ)) t :=
        Complex.continuous_exp.continuousAt.comp Complex.continuous_ofReal.continuousAt
      exact (hexp_ca.mul (Complex.continuousAt_ofReal_cpow_const t s (Or.inr ht.ne'))).div
        ((hexp_ca.sub continuousAt_const).pow 2) (pow_ne_zero 2 hne)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2)
      (volume.restrict (Ioi 0)) := hcont.aestronglyMeasurable measurableSet_Ioi
  have h01 : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2)
      (Ioc 0 1) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ Real.exp 1 * t ^ (s.re - 2)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 2))).const_mul _
    refine hpow.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hsub : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht0]
    have hle1 : t ≤ Real.exp t - 1 := one_le_exp_sub_one_div ht0
    have hexp_le : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
    rw [norm_div, norm_mul, norm_pow, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos t).le, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hsub.le]
    calc Real.exp t * t ^ s.re / (Real.exp t - 1) ^ 2
        ≤ Real.exp 1 * t ^ s.re / t ^ 2 := by
          gcongr
      _ = Real.exp 1 * t ^ (s.re - 2) := by
          rw [mul_div_assoc, ← Real.rpow_two, ← Real.rpow_sub ht0]
  have h1inf : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2)
      (Ioi 1) := by
    have hgam :
        IntegrableOn (fun t : ℝ ↦ 4 * (t ^ s.re * Real.exp (-1 * t ^ (1 : ℝ)))) (Ioi 1) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < s.re) zero_lt_one
        zero_lt_one).mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 4
    refine hgam.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hsub : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht0]
    have hhalf := half_exp_le_exp_sub_one ht.le
    rw [norm_div, norm_mul, norm_pow, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos t).le, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hsub.le]
    have hdiv_le : Real.exp t / (Real.exp t - 1) ^ 2 ≤ 4 * Real.exp (-t) := by
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hsub 2) hexp_pos]
      have hsq : (Real.exp t) ^ 2 / 4 ≤ (Real.exp t - 1) ^ 2 := by
        calc (Real.exp t) ^ 2 / 4 = (Real.exp t / 2) ^ 2 := by ring
          _ ≤ (Real.exp t - 1) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
      nlinarith
    calc Real.exp t * t ^ s.re / (Real.exp t - 1) ^ 2
        = t ^ s.re * (Real.exp t / (Real.exp t - 1) ^ 2) := by ring
      _ ≤ t ^ s.re * (4 * Real.exp (-t)) := by gcongr
      _ = 4 * (t ^ s.re * Real.exp (-1 * t ^ (1 : ℝ))) := by
          simp only [Real.rpow_one, neg_one_mul]; ring
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact h01.union h1inf

/-- Lebesgue integrability of `t ↦ (t : ℂ) ^ s / Complex.sinh ((t : ℂ) / 2) ^ 2` on `(0, ∞)`
whenever `1 < s.re`. -/
theorem integrableOn_cpow_div_sinh_half_sq {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s / Complex.sinh ((t : ℂ) / 2) ^ 2) (Ioi 0) := by
  have h : IntegrableOn
      (fun t : ℝ ↦ (4 : ℂ) * (Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2))
      (Ioi 0) := (integrableOn_cpow_mul_exp_div_exp_sub_one_sq hs).const_mul (4 : ℂ)
  refine IntegrableOn.congr_fun h (fun t ht ↦ ?_) measurableSet_Ioi
  rw [exp_mul_cpow_div_sq_eq_sinh s ht]
  ring

/-- Intermediate Bose–Einstein Mellin identity from Keith Ball's Lemma (`1 < s.re`):
`Complex.Gamma s * riemannZeta s = ∫ t in Set.Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp t - 1)`. -/
theorem gamma_mul_zeta_eq_integral_exp_sub_one {s : ℂ} (hs : 1 < s.re) :
    Complex.Gamma s * riemannZeta s =
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp (t : ℂ) - 1) := by
  rw [← mellin_exp_sub_one_inv hs, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_eq_mul, div_eq_mul_inv, Complex.ofReal_exp]

private lemma tendsto_cpow_div_exp_sub_one_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ t ^ (s.re - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by linarith : s.re - 1 ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (s.re - 1)
        (Or.inr (by linarith : 0 ≤ s.re - 1))).tendsto.mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hsub : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht]
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht, ← Complex.ofReal_exp, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hsub.le]
  calc t ^ s.re / (Real.exp t - 1)
      ≤ t ^ s.re / t := div_le_div_of_nonneg_left (Real.rpow_nonneg ht.le _) ht
        (one_le_exp_sub_one_div ht)
    _ = t ^ (s.re - 1) := by nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_sub ht]

private lemma tendsto_cpow_div_exp_sub_one_atTop {s : ℂ} :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ 2 * (t ^ s.re * Real.exp (-1 * t))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re 1 zero_lt_one).const_mul 2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hsub : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht0]
  have hhalf := half_exp_le_exp_sub_one ht
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_exp, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hsub.le]
  calc t ^ s.re / (Real.exp t - 1)
      ≤ t ^ s.re / (Real.exp t / 2) := div_le_div_of_nonneg_left (Real.rpow_nonneg ht0.le _)
        (by positivity) hhalf
    _ = 2 * (t ^ s.re * Real.exp (-1 * t)) := by rw [neg_one_mul, Real.exp_neg]; ring

/-- **Ball's Lemma (complex half-plane form)**: for every `s : ℂ` with `1 < s.re`,
`Complex.Gamma s * riemannZeta s =
(1 / (4 * s)) * ∫ t in Set.Ioi 0, (t : ℂ) ^ s / sinh (t / 2) ^ 2`. -/
theorem gamma_mul_zeta_eq_integral_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Complex.Gamma s * riemannZeta s =
      (1 / (4 * s)) *
        ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s / Complex.sinh ((t : ℂ) / 2) ^ 2 := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs; linarith
  let F : ℝ → ℂ := fun t ↦ (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1)
  let F' : ℝ → ℂ := fun t ↦
    s * ((t : ℂ) ^ (s - 1) / (Complex.exp (t : ℂ) - 1)) -
      Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2
  have hF0 : F 0 = 0 := by simp [F]
  have hcont0 : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hF0]
    exact tendsto_cpow_div_exp_sub_one_zero hs
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F' t) t := by
    intro t ht
    have hpow : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t :=
      hasDerivAt_ofReal_cpow_const ht.ne' hs0
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (x : ℂ) - 1) (Complex.exp (t : ℂ)) t := by
      simpa using ((Complex.hasDerivAt_exp (t : ℂ)).comp_ofReal).sub_const (1 : ℂ)
    have hne := exp_sub_one_ne_zero ht
    refine (hpow.div hexp hne).congr_deriv ?_
    dsimp only [F']
    field_simp [hne]
  have hA_int :
      IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) / (Complex.exp (t : ℂ) - 1)) (Ioi 0) :=
    IntegrableOn.congr_fun (hasMellin_exp_sub_one_inv hs).1
      (fun t _ ↦ by dsimp only; rw [smul_eq_mul, div_eq_mul_inv, Complex.ofReal_exp])
      measurableSet_Ioi
  have hB_int : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2) (Ioi 0) :=
    integrableOn_cpow_mul_exp_div_exp_sub_one_sq hs
  have hF'_int : IntegrableOn F' (Ioi 0) := (hA_int.const_mul s).sub hB_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0 hderiv hF'_int
    tendsto_cpow_div_exp_sub_one_atTop
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ t : ℝ in Ioi 0, F' t =
      s * (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp (t : ℂ) - 1)) -
        ∫ t : ℝ in Ioi 0, Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2 := by
    rw [integral_sub (hA_int.const_mul s) hB_int, integral_const_mul]
  rw [hsplit] at hftc
  have heq_ibp :
      s * (Complex.Gamma s * riemannZeta s) =
        ∫ t : ℝ in Ioi 0, Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2 := by
    rw [gamma_mul_zeta_eq_integral_exp_sub_one hs]
    exact sub_eq_zero.mp hftc
  have heq_sinh :
      (∫ t : ℝ in Ioi 0, Complex.exp (t : ℂ) * (t : ℂ) ^ s / (Complex.exp (t : ℂ) - 1) ^ 2) =
        (1 / 4 : ℂ) * ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s / Complex.sinh ((t : ℂ) / 2) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ exp_mul_cpow_div_sq_eq_sinh s ht
  rw [heq_sinh] at heq_ibp
  calc Complex.Gamma s * riemannZeta s
      = s⁻¹ * (s * (Complex.Gamma s * riemannZeta s)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    _ = s⁻¹ * ((1 / 4 : ℂ) *
          ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s / Complex.sinh ((t : ℂ) / 2) ^ 2) := by rw [heq_ibp]
    _ = (1 / (4 * s)) * ∫ t : ℝ in Ioi 0, (t : ℂ) ^ s / Complex.sinh ((t : ℂ) / 2) ^ 2 := by
          ring

/-- **Ball's Lemma**: for real `s > 1`,
`(Real.Gamma s : ℂ) * riemannZeta s =
((1 / (4 * s) * ∫ t in Set.Ioi 0, t ^ s / Real.sinh (t / 2) ^ 2 : ℝ) : ℂ)`. -/
theorem gamma_mul_zeta_eq_integral {s : ℝ} (hs : 1 < s) :
    (Real.Gamma s : ℂ) * riemannZeta s =
      ((1 / (4 * s) * ∫ t : ℝ in Ioi 0, t ^ s / Real.sinh (t / 2) ^ 2 : ℝ) : ℂ) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have h := gamma_mul_zeta_eq_integral_of_one_lt_re hsC
  rw [Complex.Gamma_ofReal] at h
  have hcongr :
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s : ℂ) / Complex.sinh ((t : ℂ) / 2) ^ 2 =
        ∫ t : ℝ in Ioi 0, @RCLike.ofReal ℂ _ (t ^ s / Real.sinh (t / 2) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [← Complex.ofReal_cpow (le_of_lt ht), show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sinh]
    change ((t ^ s : ℝ) : ℂ) / ((Real.sinh (t / 2) : ℂ) ^ 2) =
      ((t ^ s / Real.sinh (t / 2) ^ 2 : ℝ) : ℂ)
    push_cast
    rfl
  rw [hcongr, _root_.integral_ofReal] at h
  rw [h]
  push_cast
  rfl

end Papers.arxiv_2201_05822
