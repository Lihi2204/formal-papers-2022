module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Pijnenburg, Giulia Cusin, Cyril
   Pitrou, Jean-Philippe Uzan, "Rutherford scattering of quantum and classical fields",
   arXiv:2211.14113 (v1), https://arxiv.org/abs/2211.14113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.LegendrePowerExpansion
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2211_14113.Defs

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ImaginaryAsymptotics
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Multipole Series, Exact Partial-Wave Convergence, and Asymptotic Divergence

Formalizes the Legendre power resummation identities and convergence regimes of Appendix B
together with the Section 4.2 analysis of exact
partial-wave absolute summability and large-$\ell$ asymptotics versus ordinary divergence of the
asymptotic plane-wave and Rutherford multipole series (`arXiv:2211.14113v1`), under standard Lean
axioms.

## Main declarations
- `legendrePowerCoeff_eq_gamma_ratio`, `legendrePowerCoeff_eq_legendre_integral`,
  `legendrePowerCoeff_eq_rodrigues_beta_integral`, `legendrePower_tendsto_of_one_fourth_lt_re`,
  `legendrePower_summable_norm_of_three_fourths_lt_re`,
  `legendrePower_hasSum_of_three_fourths_lt_re`,
  `legendrePower_tendsto_neg_one_of_one_half_lt_re`,
  `legendrePower_tendstoUniformlyOn_of_one_lt_re`,
  `legendrePower_counterexample_one_eighth_zero`
- `exp_I_mul_log_two_div_angularVar`, `hasSum_legendre_coulomb_inter`,
  `tendsto_legendre_coulomb_inter`, `tendsto_legendre_coulomb_inter_pi`
- `factorial_two_mul_div_two_pow_mul_factorial`, `coulombPartialWave_eq_euler_integral`,
  `norm_coulombPartialWave_le`, `summable_norm_coulombPartialWave_mul_legendre`,
  `tendsto_norm_coulombPartialWave_asymp`, `tendsto_norm_coulombPartialWave_doubleFactorial`
- `legendre_quadratic_darboux_sum`, `asymptoticPlaneWaveTerm`, `asymptoticPlaneWaveTerm_def`,
  `exists_tendsto_sum_asymptoticPlaneWaveTerm_iff`,
  `not_exists_tendsto_sum_asymptoticPlaneWaveTerm`,
  `not_exists_tendsto_sum_rutherfordMultipoleTerm`
- `nat_add_one_sub_I_ne`, `nat_add_two_sub_I_ne`, `nat_add_one_add_I_ne`,
  `nat_add_one_ne`, `nat_add_two_ne`, `legendre_rec_complex`,
  `norm_two_mul_nat_add_one`, `exists_coulombPhaseFactor_pair_ge_one`

## Formalization Notes
- Appendix B (`arXiv:2211.14113v1`, eq. `Magic1`) states $(1 - \mu)^{a - 1} = \sum_\ell c_\ell
  P_\ell(\mu)$ for $\mathrm{Re}(a) > 0$; ordinary convergence requires $\mathrm{Re}(a) > 1/4$
  pointwise on $(-1, 1)$, $\mathrm{Re}(a) > 3/4$ absolutely on $(-1, 1)$, $\mathrm{Re}(a) > 1/2$
  at $\mu = -1$, and $\mathrm{Re}(a) > 1$ uniformly on $[-1, 1]$, and fails at $a = 1/8$, $\mu = 0$
  (`legendrePower_counterexample_one_eighth_zero`). At $a = 1 - i\gamma$, convergence holds.
-/

public section

namespace Papers.arxiv_2211_14113

open Complex Filter MeasureTheory Real Set
open scoped Nat Real Topology

private lemma nat_add_re_pos_sub_I_ne (n : ℕ) {c : ℂ} (hc : 0 < c.re) (γ : ℝ) :
    (n : ℂ) + c - Complex.I * (γ : ℂ) ≠ 0 := fun h ↦ by
  have hr := congr_arg Complex.re h
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
    zero_mul, mul_zero, sub_zero] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Nonvanishing of `(n : ℂ) + 1 - Complex.I * (γ : ℂ)` for `n : ℕ` and `γ : ℝ`. -/
lemma nat_add_one_sub_I_ne (n : ℕ) (γ : ℝ) : (n : ℂ) + 1 - Complex.I * (γ : ℂ) ≠ 0 :=
  nat_add_re_pos_sub_I_ne n (by simp only [Complex.one_re]; exact zero_lt_one) γ

/-- Nonvanishing of `(n : ℂ) + 2 - Complex.I * (γ : ℂ)` for `n : ℕ` and `γ : ℝ`. -/
lemma nat_add_two_sub_I_ne (n : ℕ) (γ : ℝ) : (n : ℂ) + 2 - Complex.I * (γ : ℂ) ≠ 0 :=
  nat_add_re_pos_sub_I_ne n (by simp only [Complex.re_ofNat]; exact two_pos) γ

/-- Nonvanishing of `(n : ℂ) + 1 + Complex.I * (γ : ℂ)` for `n : ℕ` and `γ : ℝ`. -/
lemma nat_add_one_add_I_ne (n : ℕ) (γ : ℝ) : (n : ℂ) + 1 + Complex.I * (γ : ℂ) ≠ 0 := by
  simpa [sub_eq_add_neg] using nat_add_one_sub_I_ne n (-γ)

/-- Nonvanishing of `(n : ℂ) + 1` for `n : ℕ`. -/
lemma nat_add_one_ne (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  simpa using nat_add_one_sub_I_ne n 0

/-- Nonvanishing of `(n : ℂ) + 2` for `n : ℕ`. -/
lemma nat_add_two_ne (n : ℕ) : (n : ℂ) + 2 ≠ 0 := by
  simpa using nat_add_two_sub_I_ne n 0

private lemma legendre_rec_real (n : ℕ) (μ : ℝ) :
    ((n : ℝ) + 2) * (Polynomial.legendre (n + 2)).eval μ -
      (2 * (n : ℝ) + 3) * μ * (Polynomial.legendre (n + 1)).eval μ +
      ((n : ℝ) + 1) * (Polynomial.legendre n).eval μ = 0 := by
  simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_zero] using
    congr_arg (Polynomial.eval μ) (Polynomial.legendre_three_term_recurrence n)

/-- Complexified three-term Bonnet recurrence for classical Legendre polynomials. -/
lemma legendre_rec_complex (n : ℕ) (μ : ℝ) :
    ((n : ℂ) + 2) * (((Polynomial.legendre (n + 2)).eval μ : ℝ) : ℂ) -
      (2 * (n : ℂ) + 3) * (μ : ℂ) * (((Polynomial.legendre (n + 1)).eval μ : ℝ) : ℂ) +
      ((n : ℂ) + 1) * (((Polynomial.legendre n).eval μ : ℝ) : ℂ) = 0 := by
  exact_mod_cast legendre_rec_real n μ

/-- Norm evaluation `‖2 * (ℓ : ℂ) + 1‖ = 2 * (ℓ : ℝ) + 1`. -/
lemma norm_two_mul_nat_add_one (ℓ : ℕ) : ‖2 * (ℓ : ℂ) + 1‖ = 2 * (ℓ : ℝ) + 1 := by
  rw [show 2 * (ℓ : ℂ) + 1 = ((2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_mul_real (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  simpa [neg_mul] using norm_exp_I_mul_real (-x)

/-! ### Legendre Power Resummation and Convergence Regimes -/

/-- Gamma-ratio formula for the $\ell$-th Legendre coefficient of $(1 - \mu)^{a - 1}$ away from
poles $1 - a \in -\mathbb{N}$. -/
theorem legendrePowerCoeff_eq_gamma_ratio {a : ℂ} (ha : ∀ k : ℕ, 1 - a + (k : ℂ) ≠ 0) (ℓ : ℕ) :
    Polynomial.legendrePowerCoeff a ℓ =
      (2 : ℂ) ^ (a - 1) * (2 * (ℓ : ℂ) + 1) *
        (Complex.Gamma a * Complex.Gamma ((ℓ : ℂ) + 1 - a)) /
          (Complex.Gamma (1 - a) * Complex.Gamma ((ℓ : ℂ) + 1 + a)) :=
  Polynomial.legendrePowerCoeff_eq_gamma_div ha ℓ

/-- Extraction of the $\ell$-th Legendre power coefficient from the projection integral of
$(1 - x)^{a - 1} P_\ell(x)$ on $[-1, 1]$ for $\mathrm{Re}(a) > 0$. -/
theorem legendrePowerCoeff_eq_legendre_integral {a : ℂ} (ha : 0 < a.re) (ℓ : ℕ) :
    (((2 * (ℓ : ℝ) + 1) / 2 : ℝ) : ℂ) *
      (∫ x in (-1 : ℝ)..1,
        ((1 - x : ℝ) : ℂ) ^ (a - 1) * (((Polynomial.legendre ℓ).eval x : ℝ) : ℂ)) =
      Polynomial.legendrePowerCoeff a ℓ :=
  Polynomial.integral_one_sub_cpow_mul_legendre ha ℓ

/-- Rodrigues integration-by-parts representation of the $\ell$-th Legendre power coefficient in
terms of the Euler beta integral $\int_{-1}^1 (1 + x)^\ell (1 - x)^{a - 1}\,dx$. -/
theorem legendrePowerCoeff_eq_rodrigues_beta_integral {a : ℂ} (ha : 0 < a.re)
    (hpole : ∀ k : ℕ, 1 - a + (k : ℂ) ≠ 0) (ℓ : ℕ) :
    (∫ x in (-1 : ℝ)..1,
      (((2 * (ℓ : ℂ) + 1) * Complex.Gamma ((ℓ : ℂ) + 1 - a)) /
        ((2 : ℂ) ^ (ℓ + 1) * Complex.Gamma ((ℓ : ℂ) + 1) * Complex.Gamma (1 - a))) *
        (((1 + x) ^ ℓ : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ) ^ (a - 1)) =
      Polynomial.legendrePowerCoeff a ℓ := by
  have hs := intervalIntegral.integral_comp_add_right (a := (-1 : ℝ)) (b := (1 : ℝ))
    (fun u : ℝ ↦ (u : ℂ) ^ (((ℓ : ℂ) + 1) - 1) * (((2 : ℝ) : ℂ) - (u : ℂ)) ^ (a - 1)) 1
  rw [show (-1 : ℝ) + 1 = 0 by ring, show (1 : ℝ) + 1 = 2 by ring] at hs
  have hcongr : (∫ x in (-1 : ℝ)..1, (((1 + x) ^ ℓ : ℝ) : ℂ) * ((1 - x : ℝ) : ℂ) ^ (a - 1)) =
      ∫ u in (0 : ℝ)..2,
        (u : ℂ) ^ (((ℓ : ℂ) + 1) - 1) * (((2 : ℝ) : ℂ) - (u : ℂ)) ^ (a - 1) := by
    rw [← hs]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [show ((1 - x : ℝ) : ℂ) = ((2 : ℝ) : ℂ) - ((x + 1 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℝ) + x = x + 1 by ring, add_sub_cancel_right, Complex.cpow_natCast]
    push_cast; ring
  have h2pow : (2 : ℂ) ^ ((ℓ : ℂ) + a) = (2 : ℂ) ^ (ℓ + 1) * (2 : ℂ) ^ (a - 1) := by
    rw [show (ℓ : ℂ) + a = ((ℓ + 1 : ℕ) : ℂ) + (a - 1) by push_cast; ring,
      Complex.cpow_add _ _ two_ne_zero, Complex.cpow_natCast]
  have hGℓ : Complex.Gamma ((ℓ : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
  have hG1a : Complex.Gamma (1 - a) ≠ 0 :=
    Complex.Gamma_ne_zero fun k hk ↦ hpole k (by linear_combination hk)
  have hGℓa : Complex.Gamma ((ℓ : ℂ) + 1 + a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.add_re, Complex.add_re, Complex.natCast_re, Complex.one_re]; linarith)
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, hcongr,
    Complex.betaIntegral_scaled ((ℓ : ℂ) + 1) a (by norm_num : (0 : ℝ) < 2),
    Complex.betaIntegral_eq_Gamma_mul_div ((ℓ : ℂ) + 1) a
      (by rw [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity) ha,
    Complex.ofReal_ofNat, show (ℓ : ℂ) + 1 + a - 1 = (ℓ : ℂ) + a by ring, h2pow,
    Polynomial.legendrePowerCoeff_eq_gamma_div hpole ℓ]
  field_simp [hGℓ, hG1a, hGℓa, pow_ne_zero (ℓ + 1) two_ne_zero]

/-- Pointwise convergence on $(-1, 1)$ of the Legendre power expansion of $(1 - \mu)^{a - 1}$
whenever $\mathrm{Re}(a) > 1 / 4$. -/
theorem legendrePower_tendsto_of_one_fourth_lt_re {a : ℂ} (ha : 1 / 4 < a.re)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N,
        Polynomial.legendrePowerCoeff a ℓ * (((Polynomial.legendre ℓ).eval μ : ℝ) : ℂ))
      atTop (𝓝 (((1 - μ : ℝ) : ℂ) ^ (a - 1))) :=
  Polynomial.tendsto_sum_legendrePowerCoeff_of_one_fourth_lt_re ha hμ

/-- Absolute summability on $(-1, 1)$ of the Legendre power expansion of $(1 - \mu)^{a - 1}$
whenever $\mathrm{Re}(a) > 3 / 4$. -/
theorem legendrePower_summable_norm_of_three_fourths_lt_re {a : ℂ} (ha : 3 / 4 < a.re)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    Summable fun ℓ : ℕ ↦
      ‖Polynomial.legendrePowerCoeff a ℓ * (((Polynomial.legendre ℓ).eval μ : ℝ) : ℂ)‖ :=
  Polynomial.summable_norm_legendrePowerCoeff_mul_legendre_of_three_fourths_lt_re ha hμ

/-- Unconditional summability (`HasSum`) on $(-1, 1)$ of the Legendre power expansion of
$(1 - \mu)^{a - 1}$ whenever $\mathrm{Re}(a) > 3 / 4$. -/
theorem legendrePower_hasSum_of_three_fourths_lt_re {a : ℂ} (ha : 3 / 4 < a.re)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun ℓ : ℕ ↦
        Polynomial.legendrePowerCoeff a ℓ * (((Polynomial.legendre ℓ).eval μ : ℝ) : ℂ))
      (((1 - μ : ℝ) : ℂ) ^ (a - 1)) :=
  Polynomial.hasSum_legendrePowerCoeff_of_three_fourths_lt_re ha hμ

/-- Endpoint convergence at $\mu = -1$ of the Legendre power expansion of $(1 - \mu)^{a - 1}$ to
$2^{a - 1}$ whenever $\mathrm{Re}(a) > 1 / 2$. -/
theorem legendrePower_tendsto_neg_one_of_one_half_lt_re {a : ℂ} (ha : 1 / 2 < a.re) :
    Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N,
        Polynomial.legendrePowerCoeff a ℓ * (((Polynomial.legendre ℓ).eval (-1 : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((2 : ℂ) ^ (a - 1))) :=
  Polynomial.tendsto_sum_legendrePowerCoeff_neg_one_of_one_half_lt_re ha

/-- Uniform convergence on $[-1, 1]$ of the Legendre power expansion of $(1 - \mu)^{a - 1}$
whenever $\mathrm{Re}(a) > 1$. -/
theorem legendrePower_tendstoUniformlyOn_of_one_lt_re {a : ℂ} (ha : 1 < a.re) :
    TendstoUniformlyOn
      (fun (N : ℕ) (μ : ℝ) ↦ ∑ ℓ ∈ Finset.range N,
        Polynomial.legendrePowerCoeff a ℓ * (((Polynomial.legendre ℓ).eval μ : ℝ) : ℂ))
      (fun μ : ℝ ↦ ((1 - μ : ℝ) : ℂ) ^ (a - 1)) atTop (Set.Icc (-1 : ℝ) 1) :=
  Polynomial.tendstoUniformlyOn_legendrePowerCoeff_of_one_lt_re ha

/-- Counterexample showing that $\mathrm{Re}(a) > 0$ alone does not suffice for convergence of
the Legendre series of $(1 - \mu)^{a - 1}$ on $(-1, 1)$: at $a = 1 / 8$ and $\mu = 0$, the partial
sums diverge even though $\mathrm{Re}(a) = 1 / 8 > 0$ and $\mu \in (-1, 1)$. -/
theorem legendrePower_counterexample_one_eighth_zero :
    0 < (1 / 8 : ℂ).re ∧ ((-1 : ℝ) < 0 ∧ (0 : ℝ) < 1) ∧
      ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N,
          Polynomial.legendrePowerCoeff (1 / 8 : ℂ) ℓ *
            (((Polynomial.legendre ℓ).eval 0 : ℝ) : ℂ))
        atTop (𝓝 L) :=
  ⟨by norm_num, ⟨by norm_num, by norm_num⟩,
    Polynomial.not_exists_tendsto_sum_legendrePowerCoeff_one_eighth_zero⟩

/-- Equivalence of the logarithmic Coulomb angular phase $e^{i\gamma\ln(2 / s(\theta))}$ and the
complex power $(s(\theta) / 2)^{-i\gamma}$ away from the forward direction $\cos\theta = 1$. -/
theorem exp_I_mul_log_two_div_angularVar (γ : ℝ) {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    Complex.exp (Complex.I * ((γ * Real.log (2 / angularVar θ) : ℝ) : ℂ)) =
      ((angularVar θ / 2 : ℝ) : ℂ) ^ (-Complex.I * (γ : ℂ)) := by
  have hs := angularVar_pos_of_cos_ne_one hθ
  have hs2_ne : ((angularVar θ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.cpow_def_of_ne_zero hs2_ne, ← Complex.ofReal_log (by positivity),
    show 2 / angularVar θ = (angularVar θ / 2)⁻¹ by field_simp [hs.ne'], Real.log_inv]
  congr 1; push_cast; ring

private lemma inv_two_cpow_mul_legendrePowerCoeff {γ : ℝ} (hγ : γ ≠ 0) (ℓ : ℕ) :
    ((2 : ℂ) ^ (-Complex.I * (γ : ℂ)))⁻¹ *
        Polynomial.legendrePowerCoeff (1 - Complex.I * (γ : ℂ)) ℓ =
      -Complex.I * (γ : ℂ) * (2 * (ℓ : ℂ) + 1) *
        (Complex.Gamma ((ℓ : ℂ) + Complex.I * (γ : ℂ)) * Complex.Gamma (-Complex.I * (γ : ℂ)) /
          (Complex.Gamma ((ℓ : ℂ) + 2 - Complex.I * (γ : ℂ)) *
            Complex.Gamma (Complex.I * (γ : ℂ)))) := by
  have hpole : ∀ k : ℕ, 1 - (1 - Complex.I * (γ : ℂ)) + (k : ℂ) ≠ 0 := fun k hk ↦ by
    rcases eq_zero_or_pos k with rfl | hk_pos
    · simp [hγ] at hk
    · have hre := congr_arg Complex.re hk; simp at hre
      linarith [show (0 : ℝ) < (k : ℝ) by exact_mod_cast hk_pos]
  have hIγ : -Complex.I * (γ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hγ)
  have h2_ne : (2 : ℂ) ^ (-Complex.I * (γ : ℂ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  have hG1 : Complex.Gamma (1 - Complex.I * (γ : ℂ)) =
      (-Complex.I * (γ : ℂ)) * Complex.Gamma (-Complex.I * (γ : ℂ)) := by
    rw [show (1 : ℂ) - Complex.I * (γ : ℂ) = (-Complex.I * (γ : ℂ)) + 1 by ring,
      Complex.Gamma_add_one _ hIγ]
  rw [Polynomial.legendrePowerCoeff_eq_gamma_div hpole ℓ,
    show (1 : ℂ) - Complex.I * (γ : ℂ) - 1 = -Complex.I * (γ : ℂ) by ring,
    show (1 : ℂ) - (1 - Complex.I * (γ : ℂ)) = Complex.I * (γ : ℂ) by ring,
    show (ℓ : ℂ) + 1 - (1 - Complex.I * (γ : ℂ)) = (ℓ : ℂ) + Complex.I * (γ : ℂ) by ring,
    show (ℓ : ℂ) + 1 + (1 - Complex.I * (γ : ℂ)) = (ℓ : ℂ) + 2 - Complex.I * (γ : ℂ) by ring,
    hG1]
  field_simp [h2_ne]

/-- Unconditional Legendre expansion (`HasSum`) of the Coulomb logarithmic phase
$e^{i\gamma\ln(2 / s(\theta))} = (s(\theta) / 2)^{-i\gamma}$ for $\gamma \neq 0$ and
$\cos\theta \in (-1, 1)$. -/
theorem hasSum_legendre_coulomb_inter {γ : ℝ} (hγ : γ ≠ 0) {θ : ℝ}
    (hθ : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun ℓ : ℕ ↦
        -Complex.I * (γ : ℂ) * (2 * (ℓ : ℂ) + 1) *
          (Complex.Gamma ((ℓ : ℂ) + Complex.I * (γ : ℂ)) *
              Complex.Gamma (-Complex.I * (γ : ℂ)) /
            (Complex.Gamma ((ℓ : ℂ) + 2 - Complex.I * (γ : ℂ)) *
              Complex.Gamma (Complex.I * (γ : ℂ)))) *
          (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ))
      (Complex.exp (Complex.I * ((γ * Real.log (2 / angularVar θ) : ℝ) : ℂ))) := by
  have hs := angularVar_pos_of_cos_ne_one hθ.2.ne
  have hsum := (Polynomial.hasSum_legendrePowerCoeff_of_three_fourths_lt_re
    (a := 1 - Complex.I * (γ : ℂ)) (by simp; norm_num) hθ).mul_left
    ((2 : ℂ) ^ (-Complex.I * (γ : ℂ)))⁻¹
  have hlim : ((2 : ℂ) ^ (-Complex.I * (γ : ℂ)))⁻¹ *
      ((1 - Real.cos θ : ℝ) : ℂ) ^ (1 - Complex.I * (γ : ℂ) - 1) =
      Complex.exp (Complex.I * ((γ * Real.log (2 / angularVar θ) : ℝ) : ℂ)) := by
    rw [show (1 : ℂ) - Complex.I * (γ : ℂ) - 1 = -Complex.I * (γ : ℂ) by ring, ← angularVar_def,
      exp_I_mul_log_two_div_angularVar γ hθ.2.ne,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.cpow_def_of_ne_zero (by norm_num),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'),
      Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (by positivity : angularVar θ / 2 ≠ 0)),
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), ← Complex.ofReal_log hs.le,
      ← Complex.ofReal_log (by positivity : 0 ≤ angularVar θ / 2), ← Complex.exp_neg,
      ← Complex.exp_add, Real.log_div hs.ne' (by norm_num)]
    congr 1; push_cast; ring
  rw [hlim] at hsum
  exact hsum.congr_fun fun ℓ ↦ by rw [← mul_assoc, inv_two_cpow_mul_legendrePowerCoeff hγ ℓ]

/-- Ordinary partial-sum convergence of the Legendre expansion of $e^{i\gamma\ln(2 / s(\theta))}$
for all $\gamma \neq 0$ and all non-forward angles $\cos\theta \neq 1$, including $\theta = \pi$. -/
theorem tendsto_legendre_coulomb_inter {γ : ℝ} (hγ : γ ≠ 0) {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N,
        -Complex.I * (γ : ℂ) * (2 * (ℓ : ℂ) + 1) *
          (Complex.Gamma ((ℓ : ℂ) + Complex.I * (γ : ℂ)) *
              Complex.Gamma (-Complex.I * (γ : ℂ)) /
            (Complex.Gamma ((ℓ : ℂ) + 2 - Complex.I * (γ : ℂ)) *
              Complex.Gamma (Complex.I * (γ : ℂ)))) *
          (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ))
      atTop (𝓝 (Complex.exp (Complex.I * ((γ * Real.log (2 / angularVar θ) : ℝ) : ℂ)))) := by
  rcases eq_or_lt_of_le (Real.neg_one_le_cos θ) with hneg | hgt
  · have hlim := Polynomial.tendsto_sum_legendrePowerCoeff_neg_one_of_one_half_lt_re
      (a := 1 - Complex.I * (γ : ℂ)) (by simp; norm_num)
    have h2_ne : (2 : ℂ) ^ (-Complex.I * (γ : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
    have hang : angularVar θ = 2 := by rw [angularVar_def, ← hneg]; ring
    have hmul := (tendsto_const_nhds (x := ((2 : ℂ) ^ (-Complex.I * (γ : ℂ)))⁻¹)).mul hlim
    have hexp1 : Complex.exp (Complex.I * ((γ * Real.log (2 / angularVar θ) : ℝ) : ℂ)) = 1 := by
      rw [hang, div_self two_ne_zero, Real.log_one, mul_zero, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero]
    rw [show (1 : ℂ) - Complex.I * (γ : ℂ) - 1 = -Complex.I * (γ : ℂ) by ring,
      inv_mul_cancel₀ h2_ne] at hmul
    rw [hexp1]
    refine hmul.congr fun N ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← hneg, ← mul_assoc, inv_two_cpow_mul_legendrePowerCoeff hγ ℓ]
  · exact (hasSum_legendre_coulomb_inter hγ
      ⟨hgt, lt_of_le_of_ne (Real.cos_le_one θ) hθ⟩).tendsto_sum_nat

/-- Antipodal specialization at $\theta = \pi$ of the Legendre partial-sum expansion of
$e^{i\gamma\ln(2 / s(\pi))} = 1$ for $\gamma \neq 0$. -/
theorem tendsto_legendre_coulomb_inter_pi {γ : ℝ} (hγ : γ ≠ 0) :
    Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N,
        -Complex.I * (γ : ℂ) * (2 * (ℓ : ℂ) + 1) *
          (Complex.Gamma ((ℓ : ℂ) + Complex.I * (γ : ℂ)) *
              Complex.Gamma (-Complex.I * (γ : ℂ)) /
            (Complex.Gamma ((ℓ : ℂ) + 2 - Complex.I * (γ : ℂ)) *
              Complex.Gamma (Complex.I * (γ : ℂ)))) *
          (((Polynomial.legendre ℓ).eval (Real.cos π) : ℝ) : ℂ))
      atTop (𝓝 (Complex.exp (Complex.I * ((γ * Real.log (2 / angularVar π) : ℝ) : ℂ)))) :=
  tendsto_legendre_coulomb_inter hγ (by rw [Real.cos_pi]; norm_num)

/-! ### Exact Partial-Wave Convergence vs. Asymptotic Multipole Divergence -/

private lemma factorial_two_mul_eq (ℓ : ℕ) :
    (2 * ℓ).factorial = 2 ^ ℓ * ℓ.factorial * (2 * ℓ - 1)‼ := by
  rcases ℓ with _ | m
  · simp
  · have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul (m + 1)] at h1
    simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using h1

private lemma factorial_le_doubleFactorial_two_mul_sub_one :
    ∀ ℓ : ℕ, ℓ.factorial ≤ (2 * ℓ - 1)‼
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
      have ih := factorial_le_doubleFactorial_two_mul_sub_one (m + 1)
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at ih
      rw [show 2 * (m + 2) - 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
        Nat.factorial_succ (m + 1)]
      exact Nat.mul_le_mul (by omega) ih

/-- Factorial identity $(2\ell)! / (2^\ell \ell!) = (2\ell - 1)!!$ for all $\ell \in \mathbb{N}$
(with $(2 \cdot 0 - 1)!! = 0!! = 1$). -/
theorem factorial_two_mul_div_two_pow_mul_factorial (ℓ : ℕ) :
    ((2 * ℓ).factorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) = ((2 * ℓ - 1)‼ : ℝ) := by
  have h := congr_arg (Nat.cast : ℕ → ℝ) (factorial_two_mul_eq ℓ)
  push_cast at h
  rw [h, mul_div_cancel_left₀ _ (mul_ne_zero (by positivity)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)))]

/-- Exact Euler integral representation of the regular Coulomb partial wave $\psi_\ell(\rho)$ for
all $\ell \in \mathbb{N}$ and $\gamma, \rho \in \mathbb{R}$. -/
theorem coulombPartialWave_eq_euler_integral (ℓ : ℕ) (γ ρ : ℝ) :
    coulombPartialWave ℓ γ ρ =
      ((2 * (ℓ : ℂ) + 1) * (2 * Complex.I) ^ ℓ *
          Complex.exp (-(π * (γ : ℂ) / 2)) /
          Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ))) *
        (ρ : ℂ) ^ ℓ * Complex.exp (-Complex.I * (ρ : ℂ)) *
        ∫ t in (0 : ℝ)..1,
          Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
            (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
            (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ)) := by
  have ha : 0 < ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)).re := by
    simp [add_pos_of_nonneg_of_pos (Nat.cast_nonneg ℓ) zero_lt_one]
  have hba : 0 < ((2 * (ℓ : ℂ) + 2) - ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ))).re := by
    rw [show (2 * (ℓ : ℂ) + 2) - ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) =
      (ℓ : ℂ) + 1 + Complex.I * (γ : ℂ) by ring]
    simp [add_pos_of_nonneg_of_pos (Nat.cast_nonneg ℓ) zero_lt_one]
  rw [coulombPartialWave_def, coulombNormConst_def,
    Complex.kummerM_eq_euler_integral_of_re_pos ha hba (2 * Complex.I * (ρ : ℂ)),
    show (2 * (ℓ : ℂ) + 2) - ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) =
      (ℓ : ℂ) + 1 + Complex.I * (γ : ℂ) by ring,
    show (ℓ : ℂ) + 1 - Complex.I * (γ : ℂ) - 1 = (ℓ : ℂ) - Complex.I * (γ : ℂ) by ring,
    show (ℓ : ℂ) + 1 + Complex.I * (γ : ℂ) - 1 = (ℓ : ℂ) + Complex.I * (γ : ℂ) by ring]
  have hG2 : Complex.Gamma (2 * (ℓ : ℂ) + 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    rw [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]; positivity)
  have hG2' : Complex.Gamma (2 * ((ℓ : ℂ) + 1)) ≠ 0 := by simpa [mul_add] using hG2
  field_simp [hG2, hG2', Gamma_nat_add_one_add_I_mul_ne_zero ℓ γ,
    Gamma_nat_add_one_sub_I_mul_ne_zero ℓ γ]

private lemma integral_pow_mul_one_sub_pow (ℓ : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ ℓ * (1 - t) ^ ℓ =
      (ℓ.factorial : ℝ) ^ 2 / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).factorial : ℝ)) := by
  apply Complex.ofReal_injective; rw [← intervalIntegral.integral_ofReal]
  have hcongr : (∫ t in (0 : ℝ)..1, ((t ^ ℓ * (1 - t) ^ ℓ : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (((ℓ : ℂ) + 1) - 1) * (((1 : ℝ) : ℂ) - (t : ℂ)) ^ (((ℓ : ℂ) + 1) - 1) :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [add_sub_cancel_right, Complex.cpow_natCast]
  have hpos : 0 < ((ℓ : ℂ) + 1).re := by
    rw [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity
  rw [hcongr, Complex.betaIntegral_scaled ((ℓ : ℂ) + 1) ((ℓ : ℂ) + 1) zero_lt_one,
    Complex.ofReal_one, Complex.one_cpow, one_mul,
    Complex.betaIntegral_eq_Gamma_mul_div ((ℓ : ℂ) + 1) ((ℓ : ℂ) + 1) hpos hpos,
    show Complex.Gamma ((ℓ : ℂ) + 1) = (ℓ.factorial : ℂ) by
      simpa using Complex.Gamma_nat_eq_factorial ℓ,
    show (ℓ : ℂ) + 1 + ((ℓ : ℂ) + 1) = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial (2 * ℓ + 1), Nat.factorial_succ (2 * ℓ)]
  push_cast; ring

private lemma factorial_mul_norm_gamma_le :
    ∀ ℓ : ℕ, ∀ γ : ℝ,
      (ℓ.factorial : ℝ) * ‖Complex.Gamma (1 - Complex.I * (γ : ℂ))‖ ≤
        ‖Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ))‖
  | 0, _ => by simp
  | m + 1, γ => by
      have hnorm : ((m : ℝ) + 1) ≤ ‖(m : ℂ) + 1 - Complex.I * (γ : ℂ)‖ :=
        (le_abs_self ((m : ℝ) + 1)).trans (by
          simpa using Complex.abs_re_le_norm ((m : ℂ) + 1 - Complex.I * (γ : ℂ)))
      rw [show ((m + 1 : ℕ) : ℂ) + 1 - Complex.I * (γ : ℂ) =
          ((m : ℂ) + 1 - Complex.I * (γ : ℂ)) + 1 by push_cast; ring,
        Complex.Gamma_add_one _ (nat_add_one_sub_I_ne m γ), norm_mul, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc]
      exact mul_le_mul hnorm (factorial_mul_norm_gamma_le m γ) (by positivity) (norm_nonneg _)

private lemma norm_coulombEulerIntegrand (ℓ : ℕ) (γ ρ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
        (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
        (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))‖ =
      t ^ ℓ * (1 - t) ^ ℓ := by
  rw [norm_mul, norm_mul, show (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) =
      Complex.I * ((2 * ρ * t : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_real, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1,
    show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
  simp [Real.rpow_natCast]

private lemma continuousAt_ofReal_cpow_const {f : ℝ → ℝ} {t₀ : ℝ} (hf : ContinuousAt f t₀)
    (hpos : 0 < f t₀) (w : ℂ) : ContinuousAt (fun t ↦ ((f t : ℝ) : ℂ) ^ w) t₀ := by
  have hev : (fun t ↦ ((f t : ℝ) : ℂ) ^ w) =ᶠ[𝓝 t₀]
      fun t ↦ Complex.exp (((Real.log (f t) : ℝ) : ℂ) * w) := by
    filter_upwards [hf.eventually (Ioi_mem_nhds hpos)] with t (ht : 0 < f t)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      ← Complex.ofReal_log ht.le]
  exact (((Complex.continuous_ofReal.continuousAt.comp (hf.log hpos.ne')).mul
    continuousAt_const).cexp).congr hev.symm

private lemma intervalIntegrable_coulombEulerIntegrand (ℓ : ℕ) (γ ρ : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
        (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
        (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))) volume 0 1 := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
        (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
        (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))) (Set.Ioo 0 1) := fun t ht ↦ by
    have h1 : ContinuousAt (fun s : ℝ ↦ Complex.exp (2 * Complex.I * (ρ : ℂ) * (s : ℂ))) t :=
      (by fun_prop : Continuous fun s : ℝ ↦
        Complex.exp (2 * Complex.I * (ρ : ℂ) * (s : ℂ))).continuousAt
    have h2 : ContinuousAt (fun s : ℝ ↦ (s : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ))) t :=
      continuousAt_ofReal_cpow_const continuousAt_id ht.1 _
    have h3 : ContinuousAt (fun s : ℝ ↦ (1 - (s : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))) t := by
      simpa using continuousAt_ofReal_cpow_const (f := fun s ↦ 1 - s)
        (continuousAt_const.sub continuousAt_id) (sub_pos.mpr ht.2)
        ((ℓ : ℂ) + Complex.I * (γ : ℂ))
    exact ((h1.mul h2).mul h3).continuousWithinAt
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ((by fun_prop : Continuous fun t : ℝ ↦ t ^ ℓ * (1 - t) ^ ℓ).continuousOn.integrableOn_Icc
    |>.mono_set Ioc_subset_Icc_self).mono' ?_ ?_
  · have hmeas : ContinuousOn
        (fun t : ℝ ↦ Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
          (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
          (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))) (Set.Ioo 0 1) := hcont
    exact (hmeas.aestronglyMeasurable measurableSet_Ioo).mono_measure (by
      rw [← restrict_Ioo_eq_restrict_Ioc])
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (1 : ℝ)))] with t
      hm ht1
    exact (norm_coulombEulerIntegrand ℓ γ ρ
      ⟨hm.1, lt_of_le_of_ne hm.2 (by simpa using ht1)⟩).le

/-- Uniform double-factorial upper bound on the regular Coulomb partial wave $\psi_\ell(\rho)$ for
all $\ell \in \mathbb{N}$ and $\gamma, \rho \in \mathbb{R}$. -/
theorem norm_coulombPartialWave_le (ℓ : ℕ) (γ ρ : ℝ) :
    ‖coulombPartialWave ℓ γ ρ‖ ≤
      (Real.exp (-(π * γ / 2)) / ‖Complex.Gamma (1 - Complex.I * (γ : ℂ))‖) *
        (|ρ| ^ ℓ / ((2 * ℓ - 1)‼ : ℝ)) := by
  rw [coulombPartialWave_eq_euler_integral, norm_mul, norm_mul, norm_mul, norm_div, norm_mul,
    norm_mul, norm_pow, norm_pow, norm_two_mul_nat_add_one, show ‖(2 : ℂ) * Complex.I‖ = 2 by simp,
    Complex.norm_exp, show (-(π * (γ : ℂ) / 2)).re = -(π * γ / 2) by simp [div_eq_mul_inv],
    norm_exp_neg_I_mul_real, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hint_le : ‖∫ t in (0 : ℝ)..1,
      Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
        (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
        (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))‖ ≤
      (ℓ.factorial : ℝ) ^ 2 / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).factorial : ℝ)) := by
    rw [← integral_pow_mul_one_sub_pow ℓ]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ ℓ * (1 - t) ^ ℓ).intervalIntegrable 0 1)
    filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (1 : ℝ))] with t ht1 hm
    exact (norm_coulombEulerIntegrand ℓ γ ρ
      ⟨hm.1, lt_of_le_of_ne hm.2 (by simpa using ht1)⟩).le
  have hG0_pos : 0 < ‖Complex.Gamma (1 - Complex.I * (γ : ℂ))‖ :=
    norm_pos_iff.mpr (by simpa using Gamma_nat_add_one_sub_I_mul_ne_zero 0 γ)
  have hfac_pos : 0 < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
  have hdiv_le := div_le_div_of_nonneg_left
    (show 0 ≤ (2 * (ℓ : ℝ) + 1) * 2 ^ ℓ * Real.exp (-(π * γ / 2)) by positivity)
    (mul_pos hfac_pos hG0_pos) (factorial_mul_norm_gamma_le ℓ γ)
  calc (((2 * (ℓ : ℝ) + 1) * 2 ^ ℓ * Real.exp (-(π * γ / 2))) /
          ‖Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ))‖) * |ρ| ^ ℓ * _
      ≤ (((2 * (ℓ : ℝ) + 1) * 2 ^ ℓ * Real.exp (-(π * γ / 2))) /
          ((ℓ.factorial : ℝ) * ‖Complex.Gamma (1 - Complex.I * (γ : ℂ))‖)) * |ρ| ^ ℓ *
          ((ℓ.factorial : ℝ) ^ 2 / ((2 * (ℓ : ℝ) + 1) * ((2 * ℓ).factorial : ℝ))) := by gcongr
    _ = (Real.exp (-(π * γ / 2)) / ‖Complex.Gamma (1 - Complex.I * (γ : ℂ))‖) *
          (|ρ| ^ ℓ / (((2 * ℓ).factorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)))) := by
        field_simp [hfac_pos.ne', hG0_pos.ne', (by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * ℓ))]
    _ = _ := by rw [factorial_two_mul_div_two_pow_mul_factorial]

/-- Absolute summability of the exact partial-wave series $\sum_{\ell=0}^\infty \psi_\ell(\rho)
P_\ell(\cos\theta)$ for all coupling parameters $\gamma$, radii $\rho$, and angles $\theta$. -/
theorem summable_norm_coulombPartialWave_mul_legendre (γ ρ θ : ℝ) :
    Summable fun ℓ : ℕ ↦
      ‖coulombPartialWave ℓ γ ρ * (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ)‖ := by
  let C : ℝ := Real.exp (-(π * γ / 2)) / ‖Complex.Gamma (1 - Complex.I * (γ : ℂ))‖
  refine ((Real.summable_pow_div_factorial |ρ|).mul_left C).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun ℓ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hdf : (ℓ.factorial : ℝ) ≤ ((2 * ℓ - 1)‼ : ℝ) := by
    exact_mod_cast factorial_le_doubleFactorial_two_mul_sub_one ℓ
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Polynomial.abs_legendre_eval_le_one ℓ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)).trans
    ((norm_coulombPartialWave_le ℓ γ ρ).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos ℓ)) hdf)
      (by positivity)))

private lemma tendsto_factorial_div_norm_gamma_coulomb (γ : ℝ) :
    Tendsto (fun ℓ : ℕ ↦
        (ℓ.factorial : ℝ) / ‖Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ))‖)
      atTop (𝓝 1) := by
  obtain ⟨N₀, C, _, hbound⟩ :=
    Complex.exists_norm_gamma_ratio_div_cpow_sub_one_le zero_le_one (abs_nonneg γ)
  have hlim_sub : Tendsto (fun ℓ : ℕ ↦
      Complex.Gamma ((ℓ : ℂ) + 1) / Complex.Gamma ((ℓ : ℂ) + (1 - Complex.I * (γ : ℂ))) /
        ((ℓ : ℂ) ^ ((1 : ℂ) - (1 - Complex.I * (γ : ℂ)))) - 1) atTop (𝓝 0) :=
    squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨N₀, fun ℓ hℓ ↦
        hbound ℓ hℓ 1 (1 - Complex.I * (γ : ℂ)) (by simp) (by simp) (by simp) (by simp)⟩)
      ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop)
  have hnorm : Tendsto (fun ℓ : ℕ ↦
      ‖Complex.Gamma ((ℓ : ℂ) + 1) / Complex.Gamma ((ℓ : ℂ) + (1 - Complex.I * (γ : ℂ))) /
        ((ℓ : ℂ) ^ ((1 : ℂ) - (1 - Complex.I * (γ : ℂ))))‖) atTop (𝓝 1) := by
    simpa using (hlim_sub.add (tendsto_const_nhds (x := (1 : ℂ)))).norm
  refine hnorm.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [norm_div, norm_div, show ((1 : ℂ) - (1 - Complex.I * (γ : ℂ))) = Complex.I * (γ : ℂ) by ring,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hℓ_pos]
  simp [← add_sub_assoc, Complex.Gamma_nat_eq_factorial ℓ]

private lemma beta_pow_one_sub_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (ℓ : ℕ) :
    δ * (1 / 4 - δ ^ 2 / 4) ^ ℓ ≤ ∫ t in (0 : ℝ)..1, t ^ ℓ * (1 - t) ^ ℓ := by
  let a₁ := 1 / 2 - δ / 2; let b₁ := 1 / 2 + δ / 2; let q₂ := 1 / 4 - δ ^ 2 / 4
  have hq₂ : 0 ≤ q₂ := by dsimp [q₂]; nlinarith
  have hf : Continuous fun t : ℝ ↦ t ^ ℓ * (1 - t) ^ ℓ := by fun_prop
  have hsub := intervalIntegral.integral_mono_interval (μ := volume) (a := a₁) (b := b₁)
    (c := 0) (d := 1) (by dsimp [a₁]; linarith) (by dsimp [a₁, b₁]; linarith)
    (by dsimp [b₁]; linarith)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (sub_nonneg.mpr ht.2) _))
    (hf.intervalIntegrable 0 1)
  have hi : δ * q₂ ^ ℓ ≤ ∫ t in a₁..b₁, t ^ ℓ * (1 - t) ^ ℓ := by
    rw [show δ * q₂ ^ ℓ = ∫ _ in a₁..b₁, q₂ ^ ℓ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; congr 1; dsimp [a₁, b₁]; ring]
    refine intervalIntegral.integral_mono_on (by dsimp [a₁, b₁]; linarith)
      intervalIntegrable_const (hf.intervalIntegrable a₁ b₁) fun t ht ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ hq₂ (by dsimp [q₂]; dsimp [a₁, b₁] at ht; nlinarith [ht.1, ht.2]) ℓ
  exact hi.trans hsub

private lemma coulombEulerIntegrand_mul_exp_eq (ℓ : ℕ) (γ ρ : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Complex.exp (-Complex.I * (ρ : ℂ)) *
        (Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
          (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
          (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))) =
      ((t ^ ℓ * (1 - t) ^ ℓ : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((ρ * (2 * t - 1) : ℝ) : ℂ)) *
          (((1 - t) / t : ℝ) : ℂ) ^ (Complex.I * (γ : ℂ))) := by
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have ht1_ne : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht1.ne'
  have hp3 : (t : ℂ) ^ (-Complex.I * (γ : ℂ)) * ((1 - t : ℝ) : ℂ) ^ (Complex.I * (γ : ℂ)) =
      (((1 - t) / t : ℝ) : ℂ) ^ (Complex.I * (γ : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.cpow_def_of_ne_zero ht1_ne,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos ht1 ht.1).ne'),
      ← Complex.ofReal_log ht.1.le, ← Complex.ofReal_log ht1.le,
      ← Complex.ofReal_log (div_pos ht1 ht.1).le, ← Complex.exp_add,
      Real.log_div ht1.ne' ht.1.ne']
    congr 1; push_cast; ring
  have hexp : Complex.exp (-Complex.I * (ρ : ℂ)) *
      Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * ((ρ * (2 * t - 1) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [show (ℓ : ℂ) - Complex.I * (γ : ℂ) = (ℓ : ℂ) + -Complex.I * (γ : ℂ) by ring,
    Complex.cpow_add _ _ ht_ne, Complex.cpow_natCast,
    show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    Complex.cpow_add _ _ ht1_ne, Complex.cpow_natCast]
  calc Complex.exp (-Complex.I * (ρ : ℂ)) *
        (Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
          ((t : ℂ) ^ ℓ * (t : ℂ) ^ (-Complex.I * (γ : ℂ))) *
          (((1 - t : ℝ) : ℂ) ^ ℓ * ((1 - t : ℝ) : ℂ) ^ (Complex.I * (γ : ℂ))))
      = ((t : ℂ) ^ ℓ * ((1 - t : ℝ) : ℂ) ^ ℓ) *
          ((Complex.exp (-Complex.I * (ρ : ℂ)) *
            Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ))) *
            ((t : ℂ) ^ (-Complex.I * (γ : ℂ)) * ((1 - t : ℝ) : ℂ) ^ (Complex.I * (γ : ℂ)))) := by
          ring
    _ = _ := by rw [hexp, hp3]; push_cast; ring

private lemma tendsto_coulombEulerIntegral_div_beta (γ ρ : ℝ) :
    Tendsto (fun ℓ : ℕ ↦
        ‖∫ t in (0 : ℝ)..1,
          Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
            (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
            (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))‖ /
          (∫ t in (0 : ℝ)..1, t ^ ℓ * (1 - t) ^ ℓ))
      atTop (𝓝 1) := by
  let g : ℝ → ℂ := fun t ↦
    Complex.exp (Complex.I * ((ρ * (2 * t - 1) : ℝ) : ℂ)) *
      (((1 - t) / t : ℝ) : ℂ) ^ (Complex.I * (γ : ℂ))
  let B : ℕ → ℝ := fun ℓ ↦ ∫ t in (0 : ℝ)..1, t ^ ℓ * (1 - t) ^ ℓ
  have hB_pos (ℓ : ℕ) : 0 < B ℓ := by
    dsimp only [B]; rw [integral_pow_mul_one_sub_pow]
    have h1 := Nat.factorial_pos ℓ; have h2 := Nat.factorial_pos (2 * ℓ); positivity
  have hg_cont : ContinuousAt g (1 / 2) :=
    ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (Complex.I * ((ρ * (2 * t - 1) : ℝ) : ℂ))).continuousAt).mul
      (continuousAt_ofReal_cpow_const
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id (by norm_num))
        (by norm_num) (Complex.I * (γ : ℂ)))
  have hlim_c : Tendsto (fun ℓ : ℕ ↦
      (Complex.exp (-Complex.I * (ρ : ℂ)) *
        ∫ t in (0 : ℝ)..1,
          Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
            (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
            (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))) / (B ℓ : ℂ))
      atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.continuousAt_iff.mp hg_cont (ε / 2) (by positivity)
    let δ := min δ₀ (1 / 4); let q₁ := 1 / 4 - δ ^ 2; let q₂ := 1 / 4 - δ ^ 2 / 4
    have hδ_pos : 0 < δ := lt_min hδ₀ (by norm_num)
    have hq₁_pos : 0 < q₁ := by dsimp [q₁]; nlinarith [min_le_right δ₀ (1 / 4)]
    have hq₂_pos : 0 < q₂ := by dsimp [q₂]; nlinarith [min_le_right δ₀ (1 / 4)]
    have hgeom : Tendsto (fun ℓ : ℕ ↦ (2 / δ) * (q₁ / q₂) ^ ℓ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hq₂_pos).mpr (by dsimp [q₁, q₂]; nlinarith))).const_mul (2 / δ)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (hgeom.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
    refine ⟨N₀, fun ℓ hℓ ↦ ?_⟩
    have hdiff_norm : ‖Complex.exp (-Complex.I * (ρ : ℂ)) *
        (∫ t in (0 : ℝ)..1,
          Complex.exp (2 * Complex.I * (ρ : ℂ) * (t : ℂ)) *
            (t : ℂ) ^ ((ℓ : ℂ) - Complex.I * (γ : ℂ)) *
            (1 - (t : ℂ)) ^ ((ℓ : ℂ) + Complex.I * (γ : ℂ))) - (B ℓ : ℂ)‖ ≤
        (ε / 2) * B ℓ + 2 * q₁ ^ ℓ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_sub
          ((intervalIntegrable_coulombEulerIntegrand ℓ γ ρ).const_mul _)
          ((by fun_prop : Continuous fun t : ℝ ↦
            ((t ^ ℓ * (1 - t) ^ ℓ : ℝ) : ℂ)).intervalIntegrable 0 1)]
      have hbound_int : (∫ t in (0 : ℝ)..1,
          ((ε / 2) * (t ^ ℓ * (1 - t) ^ ℓ) + 2 * q₁ ^ ℓ)) = (ε / 2) * B ℓ + 2 * q₁ ^ ℓ := by
        rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous _).intervalIntegrable 0 1) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        dsimp only [B]; simp [smul_eq_mul]
      rw [← hbound_int]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (1 : ℝ))] with t ht1 hm
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm.1, lt_of_le_of_ne hm.2 (by simpa using ht1)⟩
      have hw_nn : 0 ≤ t ^ ℓ * (1 - t) ^ ℓ :=
        mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (sub_pos.mpr ht.2).le _)
      rw [coulombEulerIntegrand_mul_exp_eq ℓ γ ρ ht, show ((t ^ ℓ * (1 - t) ^ ℓ : ℝ) : ℂ) * g t -
          ((t ^ ℓ * (1 - t) ^ ℓ : ℝ) : ℂ) = ((t ^ ℓ * (1 - t) ^ ℓ : ℝ) : ℂ) * (g t - 1) by
          dsimp [g]; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
      rcases lt_or_ge |t - 1 / 2| δ with hlt | hge
      · have hd := hclose (by simpa [Real.dist_eq] using hlt.trans_le (min_le_left _ _))
        rw [show g (1 / 2) = 1 by dsimp [g]; norm_num, dist_eq_norm] at hd
        exact (mul_le_mul_of_nonneg_left hd.le hw_nn).trans (by nlinarith [pow_nonneg hq₁_pos.le ℓ])
      · have hprod_le : t ^ ℓ * (1 - t) ^ ℓ ≤ q₁ ^ ℓ := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (mul_nonneg ht.1.le (sub_pos.mpr ht.2).le)
            (by dsimp [q₁]; nlinarith [sq_abs (t - 1 / 2), pow_le_pow_left₀ hδ_pos.le hge 2]) ℓ
        have hgn : ‖g t - 1‖ ≤ 2 := by
          have h1 : ‖g t‖ = 1 := by
            dsimp only [g]; rw [norm_mul, norm_exp_I_mul_real, one_mul,
              Complex.norm_cpow_eq_rpow_re_of_pos (div_pos (sub_pos.mpr ht.2) ht.1)]; simp
          exact (norm_sub_le _ _).trans (by rw [h1, norm_one]; norm_num)
        have h2 := mul_le_mul hprod_le hgn (norm_nonneg _) (pow_nonneg hq₁_pos.le ℓ)
        linarith [mul_nonneg (show (0 : ℝ) ≤ ε / 2 by positivity) hw_nn]
    rw [dist_eq_norm, div_sub_one (Complex.ofReal_ne_zero.mpr (hB_pos ℓ).ne'), norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB_pos ℓ)]
    have htail_le : 2 * q₁ ^ ℓ / B ℓ ≤ (2 / δ) * (q₁ / q₂) ^ ℓ := by
      calc 2 * q₁ ^ ℓ / B ℓ
          ≤ 2 * q₁ ^ ℓ / (δ * q₂ ^ ℓ) := div_le_div_of_nonneg_left (by positivity) (by positivity)
              (beta_pow_one_sub_lower hδ_pos (min_le_right _ _) ℓ)
        _ = (2 / δ) * (q₁ / q₂) ^ ℓ := by rw [div_pow]; field_simp [hδ_pos.ne', hq₂_pos.ne']
    have hstep1 : ((ε / 2) * B ℓ + 2 * q₁ ^ ℓ) / B ℓ = ε / 2 + 2 * q₁ ^ ℓ / B ℓ := by
      field_simp [(hB_pos ℓ).ne']
    linarith [div_le_div_of_nonneg_right hdiff_norm (hB_pos ℓ).le, hN₀ ℓ hℓ]
  have hnorm_lim := hlim_c.norm; rw [norm_one] at hnorm_lim
  exact hnorm_lim.congr fun ℓ ↦ by
    rw [norm_div, norm_mul, norm_exp_neg_I_mul_real, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hB_pos ℓ)]

/-- Large-$\ell$ asymptotic equivalence $|\psi_\ell(\rho)| \sim \rho^\ell e^{-\pi\gamma/2} /
((2\ell)! / (2^\ell \ell!))$ for all $\gamma \in \mathbb{R}$ and $\rho > 0$. -/
theorem tendsto_norm_coulombPartialWave_asymp (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ℓ : ℕ ↦
        ‖coulombPartialWave ℓ γ ρ‖ /
          (ρ ^ ℓ * Real.exp (-(π * γ / 2)) /
            (((2 * ℓ).factorial : ℝ) / ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)))))
      atTop (𝓝 1) := by
  have hprod := (tendsto_factorial_div_norm_gamma_coulomb γ).mul
    (tendsto_coulombEulerIntegral_div_beta γ ρ)
  rw [mul_one] at hprod
  refine hprod.congr fun ℓ ↦ ?_
  rw [coulombPartialWave_eq_euler_integral, integral_pow_mul_one_sub_pow, norm_mul, norm_mul,
    norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_two_mul_nat_add_one,
    show ‖(2 : ℂ) * Complex.I‖ = 2 by simp, Complex.norm_exp,
    show (-(π * (γ : ℂ) / 2)).re = -(π * γ / 2) by simp [div_eq_mul_inv],
    norm_exp_neg_I_mul_real, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  field_simp [norm_ne_zero_iff.mpr (Gamma_nat_add_one_sub_I_mul_ne_zero ℓ γ),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * ℓ)),
    (by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0), pow_ne_zero ℓ hρ.ne',
    (Real.exp_pos (-(π * γ / 2))).ne']

/-- Double-factorial form of the large-$\ell$ asymptotic $|\psi_\ell(\rho)| \sim
\rho^\ell e^{-\pi\gamma/2} / (2\ell - 1)!!$ for all $\gamma \in \mathbb{R}$ and $\rho > 0$. -/
theorem tendsto_norm_coulombPartialWave_doubleFactorial (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun ℓ : ℕ ↦
        ‖coulombPartialWave ℓ γ ρ‖ /
          (ρ ^ ℓ * Real.exp (-(π * γ / 2)) / ((2 * ℓ - 1)‼ : ℝ)))
      atTop (𝓝 1) := by
  simpa only [factorial_two_mul_div_two_pow_mul_factorial] using
    tendsto_norm_coulombPartialWave_asymp γ hρ

/-- Quadratic Legendre Darboux identity
$(n + 1)^2 (P_n(\mu)^2 - 2\mu P_n(\mu) P_{n+1}(\mu) + P_{n+1}(\mu)^2) =
(1 - \mu^2) \sum_{k=0}^n (2k + 1) P_k(\mu)^2$. -/
theorem legendre_quadratic_darboux_sum (n : ℕ) (μ : ℝ) :
    ((n : ℝ) + 1) ^ 2 *
        ((Polynomial.legendre n).eval μ ^ 2 -
          2 * μ * (Polynomial.legendre n).eval μ * (Polynomial.legendre (n + 1)).eval μ +
          (Polynomial.legendre (n + 1)).eval μ ^ 2) =
      (1 - μ ^ 2) *
        ∑ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1) * (Polynomial.legendre k).eval μ ^ 2 := by
  induction n with
  | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, mul_zero,
        Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.eval_one, Polynomial.eval_X]
      ring
  | succ m ih =>
      rw [Finset.sum_range_succ _ (m + 1), mul_add (1 - μ ^ 2), ← ih]
      have hP2 : ((m : ℝ) + 2) * (Polynomial.legendre (m + 2)).eval μ =
          (2 * (m : ℝ) + 3) * μ * (Polynomial.legendre (m + 1)).eval μ -
            ((m : ℝ) + 1) * (Polynomial.legendre m).eval μ := by
        linarith [legendre_rec_real m μ]
      rw [Nat.cast_add, Nat.cast_one, show ((m : ℝ) + 1 + 1) ^ 2 *
          ((Polynomial.legendre (m + 1)).eval μ ^ 2 -
            2 * μ * (Polynomial.legendre (m + 1)).eval μ * (Polynomial.legendre (m + 2)).eval μ +
            (Polynomial.legendre (m + 2)).eval μ ^ 2) =
          (((m : ℝ) + 2) * (Polynomial.legendre (m + 1)).eval μ) ^ 2 -
            2 * μ * ((m : ℝ) + 2) * (Polynomial.legendre (m + 1)).eval μ *
              (((m : ℝ) + 2) * (Polynomial.legendre (m + 2)).eval μ) +
            (((m : ℝ) + 2) * (Polynomial.legendre (m + 2)).eval μ) ^ 2 by ring, hP2]
      ring

private lemma exists_ge_norm_legendre_pair (θ : ℝ) :
    ∃ δ > 0, ∀ N : ℕ,
      δ ≤ max ((2 * (N : ℝ) + 1) * |(Polynomial.legendre N).eval (Real.cos θ)|)
        ((2 * (N : ℝ) + 3) * |(Polynomial.legendre (N + 1)).eval (Real.cos θ)|) := by
  rcases eq_or_lt_of_le (Real.neg_one_le_cos θ) with hneg | hgt
  · refine ⟨1, zero_lt_one, fun N ↦ le_trans ?_ (le_max_left _ _)⟩
    rw [← hneg, Polynomial.legendre_eval_neg_one, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  rcases eq_or_lt_of_le (Real.cos_le_one θ) with hpos | hlt
  · refine ⟨1, zero_lt_one, fun N ↦ le_trans ?_ (le_max_left _ _)⟩
    rw [hpos, Polynomial.legendre_eval_one, abs_one, mul_one]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  let μ := Real.cos θ
  have h1μ : 0 < 1 - μ ^ 2 := by dsimp [μ]; nlinarith
  refine ⟨Real.sqrt (1 - μ ^ 2) / 2, by positivity, fun N ↦ ?_⟩
  let a := |(Polynomial.legendre N).eval μ|; let b := |(Polynomial.legendre (N + 1)).eval μ|
  let M := max ((2 * (N : ℝ) + 1) * a) ((2 * (N : ℝ) + 3) * b)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hcross : -2 * μ * (Polynomial.legendre N).eval μ * (Polynomial.legendre (N + 1)).eval μ ≤
      a ^ 2 + b ^ 2 := by
    have h1 : -2 * μ * (Polynomial.legendre N).eval μ * (Polynomial.legendre (N + 1)).eval μ ≤
        2 * |μ| * (a * b) :=
      (le_abs_self _).trans_eq
        (by simp only [a, b, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring)
    have h2 := mul_le_mul_of_nonneg_right (abs_cos_le_one θ) (by positivity : 0 ≤ 2 * (a * b))
    nlinarith [sq_nonneg (a - b)]
  have ha2 : ((N : ℝ) + 1) ^ 2 * a ^ 2 ≤ M ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) N]) (abs_nonneg _)).trans (le_max_left _ _)) 2
  have hb2 : ((N : ℝ) + 1) ^ 2 * b ^ 2 ≤ M ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) N]) (abs_nonneg _)).trans (le_max_right _ _)) 2
  have hsum_ge : 1 ≤ ∑ k ∈ Finset.range (N + 1),
      (2 * (k : ℝ) + 1) * (Polynomial.legendre k).eval μ ^ 2 := by
    rw [Finset.sum_range_succ' _ N]
    have hnn : 0 ≤ ∑ k ∈ Finset.range N,
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * (Polynomial.legendre (k + 1)).eval μ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    simp only [Nat.cast_zero, mul_zero, zero_add, Polynomial.legendre_zero,
      Polynomial.eval_one, one_pow, mul_one]; linarith
  have hdarb := legendre_quadratic_darboux_sum N μ
  have hsq : (Real.sqrt (1 - μ ^ 2) / 2) ^ 2 ≤ M ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1μ.le]
    nlinarith [mul_le_mul_of_nonneg_left hsum_ge h1μ.le, sq_nonneg ((N : ℝ) + 1),
      sq_abs ((Polynomial.legendre N).eval μ), sq_abs ((Polynomial.legendre (N + 1)).eval μ)]
  nlinarith [Real.sqrt_nonneg (1 - μ ^ 2)]

/-- The $\ell$-th term of the asymptotic spherical-wave decomposition of the incoming plane wave:
$\frac{2\ell+1}{2i\rho}((-1)^{\ell+1} e^{-i\rho} + e^{i\rho}) P_\ell(\cos\theta)$. -/
noncomputable def asymptoticPlaneWaveTerm (ρ θ : ℝ) (ℓ : ℕ) : ℂ :=
  ((2 * (ℓ : ℂ) + 1) / (2 * Complex.I * (ρ : ℂ))) *
    ((-1 : ℂ) ^ (ℓ + 1) * Complex.exp (-Complex.I * (ρ : ℂ)) +
      Complex.exp (Complex.I * (ρ : ℂ))) *
    (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ)

lemma asymptoticPlaneWaveTerm_def (ρ θ : ℝ) (ℓ : ℕ) :
    asymptoticPlaneWaveTerm ρ θ ℓ =
      ((2 * (ℓ : ℂ) + 1) / (2 * Complex.I * (ρ : ℂ))) *
        ((-1 : ℂ) ^ (ℓ + 1) * Complex.exp (-Complex.I * (ρ : ℂ)) +
          Complex.exp (Complex.I * (ρ : ℂ))) *
        (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ) := by rfl

private lemma one_le_four_mul_add_one_abs_legendre_even_zero :
    ∀ m : ℕ, 1 ≤ (4 * (m : ℝ) + 1) * |(Polynomial.legendre (2 * m)).eval 0|
  | 0 => by simp
  | m + 1 => by
      have ih := one_le_four_mul_add_one_abs_legendre_even_zero m
      have hr := legendre_rec_real (2 * m) 0
      rw [mul_zero, zero_mul] at hr
      have hstep : (Polynomial.legendre (2 * (m + 1))).eval 0 =
          -((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * (Polynomial.legendre (2 * m)).eval 0 := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega]
        field_simp [show (2 * (m : ℝ) + 2) ≠ 0 by positivity]; push_cast at hr; linarith
      rw [hstep, abs_mul, abs_neg, abs_of_pos (by positivity), Nat.cast_add, Nat.cast_one]
      have hge : (4 * (m : ℝ) + 1) ≤
          (4 * ((m : ℝ) + 1) + 1) * ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      exact ih.trans ((mul_le_mul_of_nonneg_right hge (abs_nonneg _)).trans_eq (by ring))

private lemma tendsto_ratio_mul_zero {c f : ℕ → ℝ} (hc0 : ∀ m, 0 ≤ c m) (hc1 : ∀ m, c m ≤ 1)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto (fun m ↦ c m * f m) atTop (𝓝 0) :=
  squeeze_zero_norm' (Eventually.of_forall fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 m)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc1 m))
    (tendsto_zero_iff_norm_tendsto_zero.mp hf)

private lemma tendsto_legendre_parity_shift {μ : ℝ} (hμ : μ ≠ 0) (r : ℕ)
    (h : Tendsto (fun m : ℕ ↦
        (2 * ((2 * m + r : ℕ) : ℝ) + 1) * (Polynomial.legendre (2 * m + r)).eval μ)
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦
        (2 * ((2 * m + r + 1 : ℕ) : ℝ) + 1) * (Polynomial.legendre (2 * m + r + 1)).eval μ)
      atTop (𝓝 0) := by
  have hb1 := tendsto_ratio_mul_zero
    (c := fun m : ℕ ↦
      (((2 * m + r : ℕ) : ℝ) + 2) / (2 * ((2 * (m + 1) + r : ℕ) : ℝ) + 1))
    (f := fun m : ℕ ↦
      (2 * ((2 * (m + 1) + r : ℕ) : ℝ) + 1) * (Polynomial.legendre (2 * (m + 1) + r)).eval μ)
    (fun m ↦ by positivity)
    (fun m ↦ (div_le_one (by positivity)).mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]))
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr h)
  have hb2 := tendsto_ratio_mul_zero
    (c := fun m : ℕ ↦
      (((2 * m + r : ℕ) : ℝ) + 1) / (2 * ((2 * m + r : ℕ) : ℝ) + 1))
    (f := fun m : ℕ ↦
      (2 * ((2 * m + r : ℕ) : ℝ) + 1) * (Polynomial.legendre (2 * m + r)).eval μ)
    (fun m ↦ by positivity)
    (fun m ↦ (div_le_one (by positivity)).mpr (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]))
    h
  have hlin : Tendsto (fun m : ℕ ↦
      ((((2 * m + r : ℕ) : ℝ) + 2) / (2 * ((2 * (m + 1) + r : ℕ) : ℝ) + 1) *
          ((2 * ((2 * (m + 1) + r : ℕ) : ℝ) + 1) *
            (Polynomial.legendre (2 * (m + 1) + r)).eval μ) +
        (((2 * m + r : ℕ) : ℝ) + 1) / (2 * ((2 * m + r : ℕ) : ℝ) + 1) *
          ((2 * ((2 * m + r : ℕ) : ℝ) + 1) *
            (Polynomial.legendre (2 * m + r)).eval μ)) / μ) atTop (𝓝 0) := by
    simpa using (hb1.add hb2).div_const μ
  refine hlin.congr fun m ↦ ?_
  have hr := legendre_rec_real (2 * m + r) μ
  rw [show 2 * (m + 1) + r = (2 * m + r) + 2 by omega]
  field_simp [hμ, (by positivity : 2 * ((2 * m + r + 2 : ℕ) : ℝ) + 1 ≠ 0),
    (by positivity : 2 * ((2 * m + r : ℕ) : ℝ) + 1 ≠ 0)]
  push_cast at hr ⊢; linarith

/-- Exact characterization of ordinary partial-sum convergence of `asymptoticPlaneWaveTerm` for
$\rho \neq 0$: the series fails to converge except on the simultaneous nodal locus
$\cos\theta = 0 \wedge \sin\rho = 0$, where every term vanishes identically. -/
theorem exists_tendsto_sum_asymptoticPlaneWaveTerm_iff {ρ : ℝ} (hρ : ρ ≠ 0) (θ : ℝ) :
    (∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N, asymptoticPlaneWaveTerm ρ θ ℓ)
        atTop (𝓝 L)) ↔
      Real.cos θ = 0 ∧ Real.sin ρ = 0 := by
  have hexp_pos : Complex.exp (Complex.I * (ρ : ℂ)) = Real.cos ρ + Real.sin ρ * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; simp
  have hexp_neg : Complex.exp (-Complex.I * (ρ : ℂ)) = Real.cos ρ - Real.sin ρ * Complex.I := by
    rw [show -Complex.I * (ρ : ℂ) = ((-ρ : ℝ) : ℂ) * Complex.I by simp [mul_comm],
      Complex.exp_mul_I]; simp [sub_eq_add_neg]
  have heven_osc (m : ℕ) : (-1 : ℂ) ^ (2 * m + 1) * Complex.exp (-Complex.I * (ρ : ℂ)) +
      Complex.exp (Complex.I * (ρ : ℂ)) = 2 * Complex.I * (Real.sin ρ : ℂ) := by
    rw [pow_succ, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul, hexp_pos,
      hexp_neg]; ring
  have hodd_osc (m : ℕ) : (-1 : ℂ) ^ (2 * m + 1 + 1) * Complex.exp (-Complex.I * (ρ : ℂ)) +
      Complex.exp (Complex.I * (ρ : ℂ)) = 2 * (Real.cos ρ : ℂ) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
      one_pow, one_mul, hexp_pos, hexp_neg]; ring
  constructor
  · rintro ⟨L, hL⟩
    have hterm : Tendsto (asymptoticPlaneWaveTerm ρ θ) atTop (𝓝 0) := by
      simpa [Finset.sum_range_succ, sub_self] using
        ((Filter.tendsto_add_atTop_iff_nat 1).mpr hL).sub hL
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
    have heven_t : Tendsto (fun m : ℕ ↦ (Real.sin ρ / ρ) *
        ((2 * ((2 * m : ℕ) : ℝ) + 1) * (Polynomial.legendre (2 * m)).eval (Real.cos θ)))
        atTop (𝓝 0) := by
      have h2 := (Complex.continuous_re.tendsto 0).comp
        (hterm.comp (tendsto_atTop_mono (fun m : ℕ ↦ show m ≤ 2 * m by omega) tendsto_id))
      simp only [Complex.zero_re] at h2
      refine h2.congr fun m ↦ ?_
      dsimp only [Function.comp_apply]; rw [asymptoticPlaneWaveTerm_def, heven_osc m]
      have halg : ((2 * ((2 * m : ℕ) : ℂ) + 1) / (2 * Complex.I * (ρ : ℂ))) *
          (2 * Complex.I * (Real.sin ρ : ℂ)) *
          (((Polynomial.legendre (2 * m)).eval (Real.cos θ) : ℝ) : ℂ) =
          (((Real.sin ρ / ρ) * ((2 * ((2 * m : ℕ) : ℝ) + 1) *
            (Polynomial.legendre (2 * m)).eval (Real.cos θ)) : ℝ) : ℂ) := by
        push_cast; field_simp [hρC, Complex.I_ne_zero]
      rw [halg, Complex.ofReal_re]
    have hodd_t : Tendsto (fun m : ℕ ↦ -(Real.cos ρ / ρ) *
        ((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) *
          (Polynomial.legendre (2 * m + 1)).eval (Real.cos θ))) atTop (𝓝 0) := by
      have h2 := (Complex.continuous_im.tendsto 0).comp
        (hterm.comp (tendsto_atTop_mono (fun m : ℕ ↦ show m ≤ 2 * m + 1 by omega) tendsto_id))
      simp only [Complex.zero_im] at h2
      refine h2.congr fun m ↦ ?_
      dsimp only [Function.comp_apply]; rw [asymptoticPlaneWaveTerm_def, hodd_osc m]
      have halg : ((2 * ((2 * m + 1 : ℕ) : ℂ) + 1) / (2 * Complex.I * (ρ : ℂ))) *
          (2 * (Real.cos ρ : ℂ)) *
          (((Polynomial.legendre (2 * m + 1)).eval (Real.cos θ) : ℝ) : ℂ) =
          Complex.I * (((-(Real.cos ρ / ρ)) * ((2 * ((2 * m + 1 : ℕ) : ℝ) + 1) *
            (Polynomial.legendre (2 * m + 1)).eval (Real.cos θ)) : ℝ) : ℂ) := by
        push_cast; field_simp [hρC, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      rw [halg, Complex.I_mul_im, Complex.ofReal_re]
    by_cases hcosθ : Real.cos θ = 0
    · refine ⟨hcosθ, ?_⟩
      by_contra hsinρ
      have he0 : Tendsto (fun m : ℕ ↦
          (4 * (m : ℝ) + 1) * (Polynomial.legendre (2 * m)).eval 0) atTop (𝓝 0) := by
        have h := heven_t.const_mul (Real.sin ρ / ρ)⁻¹; rw [mul_zero, hcosθ] at h
        exact h.congr fun m ↦ by push_cast; field_simp [div_ne_zero hsinρ hρ]; ring
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
        ((tendsto_zero_iff_norm_tendsto_zero.mp he0).eventually
          (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      have hm' := hm m le_rfl
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)] at hm'
      linarith [one_le_four_mul_add_one_abs_legendre_even_zero m]
    · exfalso
      have hboth : Tendsto (fun m : ℕ ↦ (2 * ((2 * m : ℕ) : ℝ) + 1) *
            (Polynomial.legendre (2 * m)).eval (Real.cos θ)) atTop (𝓝 0) ∧
          Tendsto (fun m : ℕ ↦ (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) *
            (Polynomial.legendre (2 * m + 1)).eval (Real.cos θ)) atTop (𝓝 0) := by
        have hsc : Real.sin ρ ≠ 0 ∨ Real.cos ρ ≠ 0 := by
          by_contra h0; push Not at h0
          have h1 := Real.sin_sq_add_cos_sq ρ; rw [h0.1, h0.2] at h1; norm_num at h1
        rcases hsc with hsin_ne | hcos_ne
        · have he0 : Tendsto (fun m : ℕ ↦ (2 * ((2 * m : ℕ) : ℝ) + 1) *
              (Polynomial.legendre (2 * m)).eval (Real.cos θ)) atTop (𝓝 0) := by
            have h := heven_t.const_mul (Real.sin ρ / ρ)⁻¹; rw [mul_zero] at h
            exact h.congr fun m ↦ by field_simp [div_ne_zero hsin_ne hρ]
          exact ⟨he0, by simpa using tendsto_legendre_parity_shift hcosθ 0 (by simpa using he0)⟩
        · have ho0 : Tendsto (fun m : ℕ ↦ (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) *
              (Polynomial.legendre (2 * m + 1)).eval (Real.cos θ)) atTop (𝓝 0) := by
            have h := hodd_t.const_mul (-(Real.cos ρ / ρ))⁻¹; rw [mul_zero] at h
            exact h.congr fun m ↦ by field_simp [neg_ne_zero.mpr (div_ne_zero hcos_ne hρ)]
          refine ⟨?_, ho0⟩
          rw [← Filter.tendsto_add_atTop_iff_nat 1]
          exact (tendsto_legendre_parity_shift hcosθ 1 ho0).congr fun m ↦ by
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      obtain ⟨δ, hδ, hpair⟩ := exists_ge_norm_legendre_pair θ
      obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
        ((tendsto_zero_iff_norm_tendsto_zero.mp hboth.1).eventually
          (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)))
      obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
        ((tendsto_zero_iff_norm_tendsto_zero.mp hboth.2).eventually
          (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)))
      let m := max M₁ M₂
      have he_lt := hM₁ m (le_max_left _ _); have ho_lt := hM₂ m (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)] at he_lt ho_lt
      rw [Nat.cast_add, Nat.cast_one] at ho_lt
      have ho_lt' : (2 * ((2 * m : ℕ) : ℝ) + 3) *
          |(Polynomial.legendre (2 * m + 1)).eval (Real.cos θ)| < δ / 2 := by linarith
      linarith [hpair (2 * m), max_lt he_lt ho_lt']
  · rintro ⟨hcosθ, hsinρ⟩
    refine ⟨0, tendsto_const_nhds.congr fun N ↦ (Finset.sum_eq_zero fun ℓ _ ↦ ?_).symm⟩
    rw [asymptoticPlaneWaveTerm_def, hcosθ]
    rcases Nat.even_or_odd' ℓ with ⟨m, rfl | rfl⟩
    · rw [heven_osc m, hsinρ, Complex.ofReal_zero, mul_zero, mul_zero, zero_mul]
    · have hp := Polynomial.legendre_eval_neg (2 * m + 1) 0
      rw [neg_zero, pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul,
        neg_one_mul] at hp
      rw [show (Polynomial.legendre (2 * m + 1)).eval 0 = 0 by linarith, Complex.ofReal_zero,
        mul_zero]

/-- Divergence of the ordinary partial sums of the asymptotic incoming-wave multipole expansion
whenever $\rho \neq 0$ and $\cos\theta \neq 0 \vee \sin\rho \neq 0$. -/
theorem not_exists_tendsto_sum_asymptoticPlaneWaveTerm {ρ : ℝ} (hρ : ρ ≠ 0) {θ : ℝ}
    (h : Real.cos θ ≠ 0 ∨ Real.sin ρ ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N, asymptoticPlaneWaveTerm ρ θ ℓ)
      atTop (𝓝 L) := by
  rw [exists_tendsto_sum_asymptoticPlaneWaveTerm_iff hρ θ]
  rintro ⟨hc, hs⟩; rcases h with h | h <;> exact h ‹_›

/-- For any $\gamma \neq 0$ and threshold $M \in \mathbb{N}$, there exists $N \ge M$ such that
both consecutive Coulomb phase factors satisfy $\|e^{2i\delta_N} - 1\| \ge 1$ and
$\|e^{2i\delta_{N+1}} - 1\| \ge 1$. -/
lemma exists_coulombPhaseFactor_pair_ge_one {γ : ℝ} (hγ : γ ≠ 0) (M : ℕ) :
    ∃ N ≥ M, 1 ≤ ‖coulombPhaseFactor N γ - 1‖ ∧ 1 ≤ ‖coulombPhaseFactor (N + 1) γ - 1‖ := by
  classical
  obtain ⟨N₁, C, _, hst⟩ :=
    Complex.exists_norm_gamma_ratio_div_cpow_sub_one_le (α := 0) (β := |γ|) le_rfl (abs_nonneg γ)
  let ψ : ℕ → ℝ := fun n ↦ 2 * |γ| * Real.log ((n : ℝ) + 1)
  have hψ_mono : Monotone ψ := fun a b hab ↦ mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)) (by positivity)
  have hψ_step (n : ℕ) : ψ (n + 1) - ψ n ≤ 2 * |γ| / ((n : ℝ) + 1) := by
    dsimp only [ψ]
    rw [← mul_sub, ← Real.log_div (by positivity) (by positivity), Nat.cast_add, Nat.cast_one]
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) by positivity)
    rw [show ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) by
      field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]; ring] at hlog
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring)
  let N₀ : ℕ := max M (max N₁ (max ⌈2 * C⌉₊ ⌈8 * |γ| / π⌉₊))
  have hN₀_M : M ≤ N₀ := le_max_left _ _
  have hN₀_1 : N₁ ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hN₀_C : 2 * C ≤ (N₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hN₀_γ : 8 * |γ| / π ≤ (N₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hphase_err (n : ℕ) (hn : N₀ ≤ n) :
      ‖coulombPhaseFactor n γ -
        Complex.exp (Complex.I * ((2 * γ * Real.log ((n : ℝ) + 1) : ℝ) : ℂ))‖ ≤ 1 / 2 := by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hb := hst (n + 1) ((hN₀_1.trans hn).trans (Nat.le_succ n))
      (Complex.I * (γ : ℂ)) (-Complex.I * (γ : ℂ)) (by simp) (by simp) (by simp) (by simp)
    have hcpow : (((n + 1 : ℕ) : ℂ) ^ (Complex.I * (γ : ℂ) - -Complex.I * (γ : ℂ))) =
        Complex.exp (Complex.I * ((2 * γ * Real.log ((n : ℝ) + 1) : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log hpos.le]
      congr 1; push_cast; ring
    rw [coulombPhaseFactor_def, show (n : ℂ) + 1 + Complex.I * (γ : ℂ) =
        ((n + 1 : ℕ) : ℂ) + Complex.I * (γ : ℂ) by push_cast; ring,
      show (n : ℂ) + 1 - Complex.I * (γ : ℂ) =
        ((n + 1 : ℕ) : ℂ) + (-Complex.I * (γ : ℂ)) by push_cast; ring]
    rw [hcpow] at hb
    have hexp_ne := Complex.exp_ne_zero (Complex.I * ((2 * γ * Real.log ((n : ℝ) + 1) : ℝ) : ℂ))
    have hfac : Complex.Gamma (((n + 1 : ℕ) : ℂ) + Complex.I * (γ : ℂ)) /
          Complex.Gamma (((n + 1 : ℕ) : ℂ) + -Complex.I * (γ : ℂ)) -
        Complex.exp (Complex.I * ((2 * γ * Real.log ((n : ℝ) + 1) : ℝ) : ℂ)) =
        (Complex.Gamma (((n + 1 : ℕ) : ℂ) + Complex.I * (γ : ℂ)) /
          Complex.Gamma (((n + 1 : ℕ) : ℂ) + -Complex.I * (γ : ℂ)) /
          Complex.exp (Complex.I * ((2 * γ * Real.log ((n : ℝ) + 1) : ℝ) : ℂ)) - 1) *
        Complex.exp (Complex.I * ((2 * γ * Real.log ((n : ℝ) + 1) : ℝ) : ℂ)) := by
      field_simp [hexp_ne]
    rw [hfac, norm_mul, norm_exp_I_mul_real, mul_one]
    refine hb.trans ((div_le_div_iff₀ hpos two_pos).mpr ?_)
    have hn_le : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast; linarith
  let k : ℕ := ⌈ψ N₀ / (2 * π)⌉₊; let target : ℝ := 2 * (k : ℝ) * π + 2 * π / 3
  have hψ_le_target : ψ N₀ ≤ target := by
    have h1 := (div_le_iff₀ (show 0 < 2 * π by positivity)).mp (Nat.le_ceil (ψ N₀ / (2 * π)))
    dsimp [target, k]; linarith [pi_pos]
  have hex : ∃ n : ℕ, target < ψ n :=
    (((Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)).const_mul_atTop
      (by positivity : 0 < 2 * |γ|)).eventually_gt_atTop target).exists
  let N : ℕ := Nat.find hex
  have hN_gt : target < ψ N := Nat.find_spec hex
  have hN_gt_N₀ : N₀ < N := by by_contra hle; push Not at hle; linarith [hψ_mono hle]
  have hN_pred_le : ψ (N - 1) ≤ target := by
    by_contra hgt; push Not at hgt
    exact Nat.find_min hex (Nat.sub_lt (Nat.zero_lt_of_lt hN_gt_N₀) zero_lt_one) hgt
  have hstep_small (n : ℕ) (hn : N₀ ≤ n) : ψ (n + 1) - ψ n ≤ π / 4 := by
    refine (hψ_step n).trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    have hn_le : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have h1 := (div_le_iff₀ pi_pos).mp hN₀_γ; nlinarith [pi_pos]
  have hN_ub : ψ N ≤ target + π / 4 := by
    have h1 := hstep_small (N - 1) (Nat.le_sub_one_of_lt hN_gt_N₀)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at h1; linarith
  have hbound_at (n : ℕ) (hn : N₀ ≤ n) (hlo : target < ψ n) (hhi : ψ n ≤ target + π / 2) :
      1 ≤ ‖coulombPhaseFactor n γ - 1‖ := by
    let α : ℝ := 2 * γ * Real.log ((n : ℝ) + 1)
    have habs_α : |α| = ψ n := by
      dsimp only [α, ψ]
      rw [abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))]
    have hcos_le : Real.cos α ≤ -1 / 2 := by
      rw [← Real.cos_abs, habs_α]
      have hu_le : |ψ n - (2 * (k : ℝ) * π + π)| ≤ π / 3 := by
        rw [abs_le]; dsimp only [target] at hlo hhi; constructor <;> linarith [pi_pos]
      rw [show ψ n = (ψ n - (2 * (k : ℝ) * π + π)) + π + (k : ℤ) * (2 * π) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_add_pi, ← Real.cos_abs]
      have hcos_u := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hu_le
      rw [Real.cos_pi_div_three] at hcos_u; linarith
    have hexp_ge : 3 / 2 ≤ ‖Complex.exp (Complex.I * (α : ℂ)) - 1‖ := by
      have hre : (Complex.exp (Complex.I * (α : ℂ)) - 1).re = Real.cos α - 1 := by
        rw [mul_comm, Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      calc (3 / 2 : ℝ) ≤ 1 - Real.cos α := by linarith
        _ ≤ |Real.cos α - 1| := by rw [abs_sub_comm]; exact le_abs_self _
        _ = |(Complex.exp (Complex.I * (α : ℂ)) - 1).re| := by rw [hre]
        _ ≤ ‖Complex.exp (Complex.I * (α : ℂ)) - 1‖ := Complex.abs_re_le_norm _
    have htri : ‖Complex.exp (Complex.I * (α : ℂ)) - 1‖ ≤
        ‖coulombPhaseFactor n γ - 1‖ +
          ‖coulombPhaseFactor n γ - Complex.exp (Complex.I * (α : ℂ))‖ := by
      simpa [sub_sub_sub_cancel_left, norm_sub_rev] using
        norm_sub_le (coulombPhaseFactor n γ - 1)
          (coulombPhaseFactor n γ - Complex.exp (Complex.I * (α : ℂ)))
    linarith [hphase_err n hn]
  exact ⟨N, hN₀_M.trans hN_gt_N₀.le, hbound_at N hN_gt_N₀.le hN_gt (by linarith [pi_pos]),
    hbound_at (N + 1) (hN_gt_N₀.le.trans (Nat.le_succ N))
      (hN_gt.trans_le (hψ_mono (Nat.le_succ N))) (by linarith [hstep_small N hN_gt_N₀.le])⟩

/-- Non-convergence of the ordinary partial sums of the asymptotic Rutherford multipole series
$\sum_{\ell=0}^\infty \frac{2\ell+1}{2ik}(e^{2i\delta_\ell} - 1) P_\ell(\cos\theta)$ for all
$k \neq 0$, $\gamma \neq 0$, and **all** scattering angles $\theta \in \mathbb{R}$. -/
theorem not_exists_tendsto_sum_rutherfordMultipoleTerm {k γ : ℝ} (hk : k ≠ 0) (hγ : γ ≠ 0)
    (θ : ℝ) :
    ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N, rutherfordMultipoleTerm k γ θ ℓ)
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hterm : Tendsto (rutherfordMultipoleTerm k γ θ) atTop (𝓝 0) := by
    simpa [Finset.sum_range_succ, sub_self] using
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr hL).sub hL
  obtain ⟨δ, hδ, hpair⟩ := exists_ge_norm_legendre_pair θ
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp hterm).eventually
      (gt_mem_nhds (show (0 : ℝ) < δ / (4 * |k|) by positivity)))
  obtain ⟨N, hNM, hdN, hdN1⟩ := exists_coulombPhaseFactor_pair_ge_one hγ M
  have hnorm_term (m : ℕ) (hd : 1 ≤ ‖coulombPhaseFactor m γ - 1‖) :
      (2 * (m : ℝ) + 1) * |(Polynomial.legendre m).eval (Real.cos θ)| ≤
        2 * |k| * ‖rutherfordMultipoleTerm k γ θ m‖ := by
    rw [rutherfordMultipoleTerm_def, norm_mul, norm_mul, norm_div, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, norm_two_mul_nat_add_one]
    have h1 : (2 * (m : ℝ) + 1) / (2 * |k|) * |(Polynomial.legendre m).eval (Real.cos θ)| ≤
        (2 * (m : ℝ) + 1) / (2 * |k|) * ‖coulombPhaseFactor m γ - 1‖ *
          |(Polynomial.legendre m).eval (Real.cos θ)| := by
      nlinarith [show 0 ≤ (2 * (m : ℝ) + 1) / (2 * |k|) *
        |(Polynomial.legendre m).eval (Real.cos θ)| by positivity]
    calc (2 * (m : ℝ) + 1) * |(Polynomial.legendre m).eval (Real.cos θ)|
        = 2 * |k| * ((2 * (m : ℝ) + 1) / (2 * |k|) *
            |(Polynomial.legendre m).eval (Real.cos θ)|) := by
          field_simp [(by positivity : 2 * |k| ≠ 0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hlt1 : (2 * (N : ℝ) + 1) * |(Polynomial.legendre N).eval (Real.cos θ)| < δ / 2 := by
    have hb := (lt_div_iff₀ (show (0 : ℝ) < 4 * |k| by positivity)).mp (hM N hNM)
    linarith [hnorm_term N hdN]
  have hlt2 : (2 * (N : ℝ) + 3) * |(Polynomial.legendre (N + 1)).eval (Real.cos θ)| < δ / 2 := by
    have hb := (lt_div_iff₀ (show (0 : ℝ) < 4 * |k| by positivity)).mp
      (hM (N + 1) (hNM.trans (Nat.le_succ N)))
    have hn1 := hnorm_term (N + 1) hdN1
    rw [Nat.cast_add, Nat.cast_one, show 2 * ((N : ℝ) + 1) + 1 = 2 * (N : ℝ) + 3 by ring] at hn1
    linarith
  linarith [hpair N, max_lt hlt1 hlt2]

end Papers.arxiv_2211_14113
