module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. M. Alvarenga, E. Cavalcanti, C. A.
   Linhares, J. A. Lourenço, J. R. P. Mahon, F. Reis, "Instantons and transseries of the Mathieu
   potential deformed by a $\mathcal{PT}$-symmetry parameter", arXiv:2207.14407 (v2),
   https://arxiv.org/abs/2207.14407, DOI: https://doi.org/10.1007/s13538-024-01593-w. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.PoincareScale
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2207_14407.Defs
public import TauCeti.Analysis.SpecialFunctions.BesselI

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Function.Jacobian.OneDim
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Zero-Dimensional Resurgent Partition Functions and Saddle Expansions

Formalization of Sections 2.1 and 4 of `arXiv:2207.14407v2` (`Text-Instanton.tex`), covering the
perturbative and non-perturbative saddles of the Hermitian and $\delta$-deformed Mathieu
potentials, exact Bessel $I_0$ representations, factorial divergence of `transseriesCoeff`,
Watson's lemma all-orders Poincaré expansions along both Lefschetz thimbles, and Section 4
literal-formula counterexamples. Borel transform convergence and Borel non-summability live in the
sibling module `Papers.arxiv_2207_14407.BorelResurgence`.

## Main declarations

- Saddles & actions: `hasDerivAt_hermitianMathieuPotentialReal`,
  `deriv_hermitianMathieuPotentialReal*`, `hermitianMathieuPotentialReal_saddles_Icc`,
  `hermitianMathieuPotentialReal_{zero,pi_div_two}`, `hermitianMathieuPotential_npThimble*`,
  `integrableOn_npThimble`, `npThimbleIntegral_eq_integral_univ`,
  `hasDerivAt_deformedHermitianPotential`, `deriv_deformedHermitianPotential*`,
  `deformedHermitianPotential_{zero,pi_div_two}`.
- Symmetry & Bessel $I_0$: `usualPartitionIntegral_eq_{half,pertThimble,besselI}`,
  `deformedPartitionIntegral_eq_{pertThimble,besselI}`, `deformedPartitionIntegral_zero`,
  `two_mul_integral_exp_neg_mul_sin_sq`, `usualPerturbativeThimbleIntegral_eq_besselI`.
- Transseries growth (Sec. 2.1): `transseriesCoeff_{zero,pos,eq_factorial,ratio}`,
  `not_summable_transseriesCoeff_mul_pow`, `not_summable_alternating_transseriesCoeff_mul_pow`.
- Watson expansions & transseries: `two_mul_integral_exp_neg_mul_sin_sq_eq_laplace`,
  `usualPerturbativeThimbleIntegral_{eq_laplace,hasAllOrdersPoincareExpansion}`,
  `besselI_zero_hasAllOrdersPoincareExpansion`,
  `hasAllOrdersPoincareExpansion_{binomial_neg_half,one_add_rpow_neg_half}`,
  `gamma_mul_choose_div_gamma_eq_transseriesCoeff`, `gamma_laplace_term_eq`,
  `gamma_laplace_term_inv_sqrt_pi_eq`, `gamma_laplace_term_lit_ne`,
  `usualPartitionIntegral_hasAllOrdersPoincareExpansion`,
  `deformedPartitionIntegral_hasAllOrdersPoincareExpansion`,
  `npThimbleIntegral_{eq_laplace,hasAllOrdersPoincareExpansion}`,
  `npThimbleIntegral_deformed_{hasAllOrdersPoincareExpansion,zero}`,
  `transseries_two_saddle_poincare`, `{usual,deformed}Transseries_two_saddle_poincare`.
- Limits & Section 4 counterexamples: `usualPerturbativeThimbleIntegral_tendsto_atTop`,
  `usualPartitionIntegral_tendsto`, `deformedPartitionIntegral_tendsto`,
  `npThimbleIntegral_tendsto_atTop`, `deformedLaplaceTerm_lt_lit`, `deformedLaplaceTermLit_ne`,
  `deformedLaplaceTermLit_zero_one_ne`, `deformedLaplaceTermLit_zero_tendsto_atTop`,
  `hasSum_deformedLaplaceTerm`.

## Source correspondence

Corresponds to Sections 2.1 and 4 of `Text-Instanton.tex`
(`arXiv:2207.14407v2`).

## Literal and Repaired Source Formulas

Documents and disproves the literal Section 4 binomial Laplace term `deformedLaplaceTermLit`
(`Text-Instanton.tex:219`, carrying positive exponent $\exp(+s\sqrt{1-\delta^2}/g^2)$ and
diverging to $+\infty$ as $g \to 0^+$ at $k = 0$) against the repaired negative-exponent term
`deformedLaplaceTerm`, alongside `gamma_laplace_term_lit_ne`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Real

namespace Papers.arxiv_2207_14407

/-! ### Saddle Points, Actions, and Non-Perturbative Thimble Potential -/

/-- Derivative of $V_U(x) = \sin^2(x)$ is $\sin(2x)$. -/
theorem hasDerivAt_hermitianMathieuPotentialReal (x : ℝ) :
    HasDerivAt hermitianMathieuPotentialReal (Real.sin (2 * x)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin x * Real.cos x) x := by
    convert (Real.hasDerivAt_sin x).pow 2 using 1; ring
  rw [hermitianMathieuPotentialReal_def, Real.sin_two_mul]; exact h

/-- `deriv hermitianMathieuPotentialReal x = Real.sin (2 * x)`. -/
theorem deriv_hermitianMathieuPotentialReal (x : ℝ) :
    deriv hermitianMathieuPotentialReal x = Real.sin (2 * x) :=
  (hasDerivAt_hermitianMathieuPotentialReal x).deriv

/-- The perturbative saddle $x = 0$ is a critical point of $V_U$. -/
theorem deriv_hermitianMathieuPotentialReal_zero : deriv hermitianMathieuPotentialReal 0 = 0 := by
  rw [deriv_hermitianMathieuPotentialReal, mul_zero, Real.sin_zero]

/-- The non-perturbative saddle $x = \pi/2$ is a critical point of $V_U$. -/
theorem deriv_hermitianMathieuPotentialReal_pi_div_two :
    deriv hermitianMathieuPotentialReal (Real.pi / 2) = 0 := by
  rw [deriv_hermitianMathieuPotentialReal, mul_div_cancel₀ _ two_ne_zero, Real.sin_pi]

/-- Perturbative saddle action $V_U(0) = 0$. -/
theorem hermitianMathieuPotentialReal_zero : hermitianMathieuPotentialReal 0 = 0 := by simp

/-- Non-perturbative saddle action $V_U(\pi/2) = 1$. -/
theorem hermitianMathieuPotentialReal_pi_div_two :
    hermitianMathieuPotentialReal (Real.pi / 2) = 1 := by simp

/-- Along $z = \pi/2 + i y$, $V_U(\pi/2 + i y) = 1 + \sinh^2(y)$. -/
theorem hermitianMathieuPotential_npThimble (y : ℝ) :
    hermitianMathieuPotential (Real.pi / 2 + Complex.I * (y : ℂ)) =
      ((1 + Real.sinh y ^ 2 : ℝ) : ℂ) := by
  have hpi2 : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hcpi2 : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at hpi2 hcpi2
  rw [hermitianMathieuPotential_apply, Complex.sin_add, hpi2, hcpi2, one_mul, zero_mul, add_zero,
    mul_comm Complex.I (y : ℂ), Complex.cos_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_pow,
    Real.cosh_sq', Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]

/-- Derivative of $\mathcal{V}(x, \delta) = \sqrt{1 - \delta^2}\sin^2(x)$ is
$\sqrt{1 - \delta^2}\sin(2x)$. -/
theorem hasDerivAt_deformedHermitianPotential (δ x : ℝ) :
    HasDerivAt (deformedHermitianPotential δ) (Real.sqrt (1 - δ ^ 2) * Real.sin (2 * x)) x := by
  simpa [deformedHermitianPotential_def, hermitianMathieuPotentialReal_def] using
    (hasDerivAt_hermitianMathieuPotentialReal x).const_mul (Real.sqrt (1 - δ ^ 2))

/-- `deriv (deformedHermitianPotential δ) x = Real.sqrt (1 - δ ^ 2) * Real.sin (2 * x)`. -/
theorem deriv_deformedHermitianPotential (δ x : ℝ) :
    deriv (deformedHermitianPotential δ) x = Real.sqrt (1 - δ ^ 2) * Real.sin (2 * x) :=
  (hasDerivAt_deformedHermitianPotential δ x).deriv

/-- The perturbative saddle $x = 0$ is a critical point of $\mathcal{V}(\cdot, \delta)$. -/
theorem deriv_deformedHermitianPotential_zero (δ : ℝ) :
    deriv (deformedHermitianPotential δ) 0 = 0 := by
  rw [deriv_deformedHermitianPotential, mul_zero, Real.sin_zero, mul_zero]

/-- The non-perturbative saddle $x = \pi/2$ is a critical point of
$\mathcal{V}(\cdot, \delta)$. -/
theorem deriv_deformedHermitianPotential_pi_div_two (δ : ℝ) :
    deriv (deformedHermitianPotential δ) (Real.pi / 2) = 0 := by
  rw [deriv_deformedHermitianPotential, mul_div_cancel₀ _ two_ne_zero, Real.sin_pi, mul_zero]

/-- Deformed perturbative saddle action $\mathcal{V}(0, \delta) = 0$. -/
theorem deformedHermitianPotential_zero (δ : ℝ) : deformedHermitianPotential δ 0 = 0 := by simp

/-- Deformed non-perturbative saddle action $\mathcal{V}(\pi/2, \delta) = \sqrt{1 - \delta^2}$. -/
theorem deformedHermitianPotential_pi_div_two (δ : ℝ) :
    deformedHermitianPotential δ (Real.pi / 2) = Real.sqrt (1 - δ ^ 2) := by simp

/-! ### Symmetry, Rescaling, and Exact Bessel $I_0$ Representations -/

/-- By evenness, $Z_U(g)$ equals twice the integral over $[0, \pi/2]$ divided by $g\sqrt{\pi}$. -/
theorem usualPartitionIntegral_eq_half (g : ℝ) :
    usualPartitionIntegral g =
      (g * Real.sqrt Real.pi)⁻¹ *
        (2 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-(g ^ 2)⁻¹ * Real.sin x ^ 2)) := by
  rw [usualPartitionIntegral_def]; congr 1
  let f : ℝ → ℝ := fun x ↦ Real.exp (-(g ^ 2)⁻¹ * Real.sin x ^ 2)
  have hf : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦
    (by fun_prop : Continuous f).intervalIntegrable a b
  have hneg :
      ∫ x in (-Real.pi / 2)..(0 : ℝ), f x = ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
    have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi / 2) f
    have hfev : (fun x : ℝ ↦ f (-x)) = f := by ext x; simp [f, Real.sin_neg]
    rw [hfev, neg_zero, show -(Real.pi / 2) = -Real.pi / 2 by ring] at hcomp; exact hcomp.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf (-Real.pi / 2) 0)
    (hf 0 (Real.pi / 2)), hneg, two_mul]

/-- For $g > 0$, $Z_U(g)$ equals `usualPerturbativeThimbleIntegral ((g ^ 2)⁻¹)`. -/
theorem usualPartitionIntegral_eq_pertThimble {g : ℝ} (hg : 0 < g) :
    usualPartitionIntegral g = usualPerturbativeThimbleIntegral ((g ^ 2)⁻¹) := by
  rw [usualPartitionIntegral_eq_half, usualPerturbativeThimbleIntegral_def]; congr 1
  rw [div_eq_mul_inv, ← mul_inv, Real.sqrt_inv, Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]

/-- For $g > 0$ and $|\delta| < 1$,
$Z(\delta, g) = Z_{\mathrm{thimble}}(A(\delta, g^2))$. -/
theorem deformedPartitionIntegral_eq_pertThimble {δ g : ℝ} (hg : 0 < g) (hδ : |δ| < 1) :
    deformedPartitionIntegral δ g =
      usualPerturbativeThimbleIntegral (effectiveCouplingInv δ g) := by
  have hs_pos : 0 < 1 - δ ^ 2 := by nlinarith [abs_lt.mp hδ]
  have hsqrt_s : Real.sqrt (Real.sqrt (1 - δ ^ 2)) = (1 - δ ^ 2) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]; norm_num
  have hA : Real.sqrt (effectiveCouplingInv δ g / Real.pi) =
      (1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.sqrt Real.pi) := by
    rw [effectiveCouplingInv_apply, mul_div_right_comm, Real.sqrt_mul (by positivity), hsqrt_s,
      div_eq_mul_inv, ← mul_inv, Real.sqrt_inv, Real.sqrt_mul (sq_nonneg g),
      Real.sqrt_sq hg.le, mul_comm, ← div_eq_mul_inv]
  rw [deformedPartitionIntegral_def, usualPerturbativeThimbleIntegral_def, hA]

/-- Setting $\delta = 0$ in `deformedPartitionIntegral` recovers `usualPartitionIntegral`. -/
theorem deformedPartitionIntegral_zero (g : ℝ) :
    deformedPartitionIntegral 0 g = usualPartitionIntegral g := by
  rw [deformedPartitionIntegral_def, usualPartitionIntegral_eq_half]
  simp [effectiveCouplingInv_apply]

/-- Exact Bessel $I_0$ evaluation of the half-period sine-squared integral for all
$A \in \mathbb{R}$. -/
theorem two_mul_integral_exp_neg_mul_sin_sq (A : ℝ) :
    2 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-A * Real.sin x ^ 2) =
      Real.pi * Real.exp (-A / 2) * Real.besselI 0 (A / 2) := by
  let φ : ℝ → ℝ := fun θ ↦ Real.exp ((A / 2) * Real.cos θ)
  have htrig : ∀ x : ℝ, Real.exp (-A * Real.sin x ^ 2) = Real.exp (-A / 2) * φ (2 * x) :=
    fun x ↦ by simp only [φ]; rw [Real.sin_sq_eq_half_sub, ← Real.exp_add]; congr 1; ring
  have hsub := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi / 2)
    (c := (2 : ℝ)) (f := φ)
  rw [mul_zero, mul_div_cancel₀ _ two_ne_zero] at hsub
  have hφ : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦
    (by fun_prop : Continuous φ).intervalIntegrable a b
  have heven : ∫ θ in (-Real.pi)..(0 : ℝ), φ θ = ∫ θ in (0 : ℝ)..Real.pi, φ θ := by
    simpa [φ, Real.cos_neg] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) φ).symm
  have hfull : ∫ θ in (-Real.pi)..Real.pi, φ θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, φ θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hφ (-Real.pi) 0) (hφ 0 Real.pi),
      heven, two_mul]
  have hbessel := Real.integral_exp_mul_cos_mul_cos (A / 2) 0
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hbessel
  have hpi_int : ∫ θ in (0 : ℝ)..Real.pi, φ θ = Real.pi * Real.besselI 0 (A / 2) := by
    change ∫ θ in (0 : ℝ)..Real.pi, Real.exp ((A / 2) * Real.cos θ) = _; linarith
  have hsub' : 2 * ∫ x in (0 : ℝ)..(Real.pi / 2), φ (2 * x) = ∫ θ in (0 : ℝ)..Real.pi, φ θ := by
    simpa [smul_eq_mul] using hsub
  simp_rw [htrig, intervalIntegral.integral_const_mul]
  rw [mul_left_comm, hsub', hpi_int]; ring

/-- Exact modified Bessel $I_0$ formula for the perturbative thimble integral for $A \ge 0$. -/
theorem usualPerturbativeThimbleIntegral_eq_besselI {A : ℝ} (hA : 0 ≤ A) :
    usualPerturbativeThimbleIntegral A =
      Real.sqrt (A * Real.pi) * Real.exp (-A / 2) * Real.besselI 0 (A / 2) := by
  rw [usualPerturbativeThimbleIntegral_def, two_mul_integral_exp_neg_mul_sin_sq A]
  have hpi : Real.sqrt (A / Real.pi) * Real.pi = Real.sqrt (A * Real.pi) := by
    nth_rw 2 [← Real.sqrt_sq Real.pi_pos.le]
    rw [← Real.sqrt_mul (div_nonneg hA Real.pi_pos.le), div_mul_eq_mul_div, sq, ← mul_assoc,
      mul_div_cancel_right₀ _ Real.pi_pos.ne']
  rw [← mul_assoc, ← mul_assoc, hpi]

/-- Exact modified Bessel $I_0$ formula for $Z_U(g)$ ($g > 0$). -/
theorem usualPartitionIntegral_eq_besselI {g : ℝ} (hg : 0 < g) :
    usualPartitionIntegral g =
      (Real.sqrt Real.pi / g) * Real.exp (-((g ^ 2)⁻¹ / 2)) *
        Real.besselI 0 ((g ^ 2)⁻¹ / 2) := by
  rw [usualPartitionIntegral_eq_pertThimble hg,
    usualPerturbativeThimbleIntegral_eq_besselI (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hg.le, inv_mul_eq_div, neg_div]

/-- Exact modified Bessel $I_0$ formula for $Z(\delta, g)$ ($g > 0$, $|\delta| \le 1$). -/
theorem deformedPartitionIntegral_eq_besselI {δ g : ℝ} (hg : 0 < g) (hδ : |δ| ≤ 1) :
    deformedPartitionIntegral δ g =
      Real.sqrt (effectiveCouplingInv δ g * Real.pi) *
        Real.exp (-effectiveCouplingInv δ g / 2) *
        Real.besselI 0 (effectiveCouplingInv δ g / 2) := by
  rcases hδ.lt_or_eq with hlt | heq
  · rw [deformedPartitionIntegral_eq_pertThimble hg hlt]
    exact usualPerturbativeThimbleIntegral_eq_besselI
      (by rw [effectiveCouplingInv_apply]; positivity)
  · have hzero : 1 - δ ^ 2 = 0 := by
      have hsq : δ ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
      linarith
    rw [deformedPartitionIntegral_def, effectiveCouplingInv_apply, hzero,
      Real.zero_rpow (by norm_num), zero_div, zero_mul, Real.sqrt_zero, mul_zero, zero_mul,
      Real.sqrt_zero, zero_mul, zero_mul]

/-! ### Transseries Coefficients and Divergence of the Perturbative Series -/

/-- The zeroth transseries coefficient is $a_0(0) = 1$. -/
@[simp]
theorem transseriesCoeff_zero : transseriesCoeff 0 = 1 := by
  rw [transseriesCoeff_def]; simp only [Nat.cast_zero, zero_add, Real.Gamma_one, one_mul]
  exact div_self (pow_ne_zero 2 (Real.Gamma_pos_of_pos (by norm_num)).ne')

/-- Every transseries coefficient $a_0(k)$ is strictly positive. -/
theorem transseriesCoeff_pos (k : ℕ) : 0 < transseriesCoeff k := by
  rw [transseriesCoeff_def]
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) 2)
    (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) 2))

/-- Factorial closed form $a_0(k) = \left(\frac{(2k)!}{4^k k!}\right)^2 / k!$. -/
theorem transseriesCoeff_eq_factorial (k : ℕ) :
    transseriesCoeff k =
      ((Nat.factorial (2 * k) : ℝ) / (4 ^ k * (Nat.factorial k : ℝ))) ^ 2 /
        (Nat.factorial k : ℝ) := by
  rw [transseriesCoeff_def, Real.Gamma_nat_add_half_eq_factorial k, Real.Gamma_nat_eq_factorial k,
    Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- Ratio identity $a_0(k + 1) / a_0(k) = (k + 1/2)^2 / (k + 1)$. -/
theorem transseriesCoeff_ratio (k : ℕ) :
    transseriesCoeff (k + 1) / transseriesCoeff k = (k + 1 / 2 : ℝ) ^ 2 / (k + 1 : ℝ) := by
  rw [transseriesCoeff_def, transseriesCoeff_def]
  have hG1 : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG3 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by push_cast; ring,
    Real.Gamma_add_one (by positivity),
    show ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 by push_cast; ring,
    Real.Gamma_add_one (by positivity)]
  field_simp

/-- For every nonzero $z \in \mathbb{R}$, $\sum_{k=0}^\infty a_0(k) z^k$ diverges. -/
theorem not_summable_transseriesCoeff_mul_pow {z : ℝ} (hz : z ≠ 0) :
    ¬ Summable (fun k : ℕ ↦ transseriesCoeff k * z ^ k) := by
  intro hsum
  have hlim : Tendsto (fun k : ℕ ↦ |transseriesCoeff k * z ^ k|) atTop (𝓝 0) := by
    simpa [abs_zero] using hsum.tendsto_atTop_zero.abs
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / |z|)
  have hKz : 1 ≤ (K : ℝ) * |z| := ((div_lt_iff₀ (abs_pos.mpr hz)).mp hK).le
  have hmono : ∀ n : ℕ,
      |transseriesCoeff K * z ^ K| ≤ |transseriesCoeff (K + n) * z ^ (K + n)| := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_; set m := K + n
      have h1 : (m : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 / ((m : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hratio : 1 ≤ ((m : ℝ) + 1 / 2) ^ 2 / ((m : ℝ) + 1) * |z| := hKz.trans <|
        mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.le_add_right K n)).trans h1)
          (abs_nonneg z)
      have hmul_eq : transseriesCoeff (m + 1) =
          ((m : ℝ) + 1 / 2) ^ 2 / ((m : ℝ) + 1) * transseriesCoeff m :=
        (div_eq_iff (transseriesCoeff_pos m).ne').mp (transseriesCoeff_ratio m)
      have hnext : |transseriesCoeff (m + 1) * z ^ (m + 1)| =
          (((m : ℝ) + 1 / 2) ^ 2 / ((m : ℝ) + 1) * |z|) * |transseriesCoeff m * z ^ m| := by
        rw [hmul_eq, pow_succ z m]
        simp only [abs_mul, abs_of_nonneg (by positivity :
          0 ≤ ((m : ℝ) + 1 / 2) ^ 2 / ((m : ℝ) + 1))]; ring
      rw [show K + (n + 1) = m + 1 by omega, hnext]
      exact le_mul_of_one_le_left (abs_nonneg _) hratio
  have hK_pos : 0 < |transseriesCoeff K * z ^ K| :=
    abs_pos.mpr (mul_ne_zero (transseriesCoeff_pos K).ne' (pow_ne_zero K hz))
  have hge : ∀ᶠ k in atTop, |transseriesCoeff K * z ^ K| ≤ |transseriesCoeff k * z ^ k| := by
    filter_upwards [eventually_ge_atTop K] with k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk; exact hmono n
  linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim hge]

/-! ### Change of Variables and Watson's Lemma All-Orders Expansions -/

private lemma sq_rpow_neg_half {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ (-(1 : ℝ) / 2) = a⁻¹ := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha,
    show ((2 : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]

private lemma sin_sq_image_Ioo :
    (fun x : ℝ ↦ Real.sin x ^ 2) '' Set.Ioo 0 (Real.pi / 2) = Set.Ioo 0 1 := by
  ext s; constructor
  · rintro ⟨x, hx, rfl⟩
    have hsin : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])
    have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
    exact ⟨pow_pos hsin 2, by nlinarith [Real.sin_sq_add_cos_sq x, sq_pos_of_pos hcos]⟩
  · intro hs
    refine ⟨Real.arcsin (Real.sqrt s),
      ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hs.1), Real.arcsin_lt_pi_div_two.mpr
        ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using hs.2))⟩, ?_⟩
    dsimp only
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr hs.2.le),
      Real.sq_sqrt hs.1.le]

private lemma sin_sq_hasDerivWithinAt (x : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin x * Real.cos x)
      (Set.Ioo 0 (Real.pi / 2)) x :=
  ((Real.hasDerivAt_sin x).pow 2 |>.congr_deriv (by ring)).hasDerivWithinAt

private lemma sin_sq_deriv_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < 2 * Real.sin x * Real.cos x :=
  mul_pos (mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩)

private lemma sin_sq_injOn : Set.InjOn (fun x : ℝ ↦ Real.sin x ^ 2) (Set.Ioo 0 (Real.pi / 2)) :=
  (strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 (Real.pi / 2))
    (fun _ _ ↦ (Real.continuous_sin.pow 2).continuousWithinAt)
    (fun x _ ↦ (sin_sq_hasDerivWithinAt x).mono interior_subset)
    (fun _ hx ↦ sin_sq_deriv_pos (interior_subset hx))).injOn

private lemma laplace_sin_sq_integrand (A : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    |2 * Real.sin x * Real.cos x| * (Real.exp (-A * Real.sin x ^ 2) *
      ((Real.sin x ^ 2) ^ (-(1 : ℝ) / 2) * (1 - Real.sin x ^ 2) ^ (-(1 : ℝ) / 2))) =
      2 * Real.exp (-A * Real.sin x ^ 2) := by
  have hsin : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2])
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
  have hcs : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by
    linear_combination (Real.sin_sq_add_cos_sq x).symm
  rw [abs_of_pos (sin_sq_deriv_pos hx), sq_rpow_neg_half hsin.le, hcs, sq_rpow_neg_half hcos.le]
  field_simp [hsin.ne', hcos.ne']

/-- Change of variables $s = \sin^2 x$ transforming the perturbative thimble integral over
$[0, \pi/2]$ into a finite-interval Laplace integral over $[0, 1]$. -/
theorem two_mul_integral_exp_neg_mul_sin_sq_eq_laplace (A : ℝ) :
    2 * ∫ x in (0 : ℝ)..(Real.pi / 2), Real.exp (-A * Real.sin x ^ 2) =
      ∫ s in (0 : ℝ)..1,
        Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2)) := by
  let g : ℝ → ℝ :=
    fun s ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2))
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
    (convex_Ioo 0 (Real.pi / 2)) (fun x _ ↦ sin_sq_hasDerivWithinAt x)
    (fun _ hx ↦ (sin_sq_deriv_pos hx).ne') g
  rw [sin_sq_image_Ioo] at hcov
  have hrhs : ∫ x in Set.Ioo 0 (Real.pi / 2),
        |2 * Real.sin x * Real.cos x| • g (Real.sin x ^ 2) =
      ∫ x in Set.Ioo 0 (Real.pi / 2), 2 * Real.exp (-A * Real.sin x ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      simpa [g, smul_eq_mul] using laplace_sin_sq_integrand A hx
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    hcov, hrhs, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]

/-- Laplace-integral representation of `usualPerturbativeThimbleIntegral A` over $[0, 1]$. -/
theorem usualPerturbativeThimbleIntegral_eq_laplace (A : ℝ) :
    usualPerturbativeThimbleIntegral A =
      Real.sqrt (A / Real.pi) *
        ∫ s in (0 : ℝ)..1,
          Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2)) := by
  rw [usualPerturbativeThimbleIntegral_def, two_mul_integral_exp_neg_mul_sin_sq_eq_laplace]

private lemma integrableOn_pertThimble_laplace_kernel :
    IntegrableOn (fun s : ℝ ↦ s ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2))
      (Set.Ioc 0 1) volume := by
  let g : ℝ → ℝ := fun s ↦ s ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2)
  have hint_Ioo : IntegrableOn g (Set.Ioo 0 1) volume := by
    rw [← sin_sq_image_Ioo, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo (fun x _ ↦ sin_sq_hasDerivWithinAt x) sin_sq_injOn g]
    refine (integrableOn_const (C := (2 : ℝ)) (by simp)).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioo
    simpa [g, smul_eq_mul] using (laplace_sin_sq_integrand 0 hx).symm
  exact hint_Ioo.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm

/-- All-orders Poincaré expansion of $(1 - s)^{-1/2}$ as $s \to 0^+$ along $s^k$. -/
theorem hasAllOrdersPoincareExpansion_binomial_neg_half :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k s ↦ s ^ k)
      (fun s : ℝ ↦ (1 - s) ^ (-(1 : ℝ) / 2))
      (fun k : ℕ ↦ Ring.choose ((1 : ℝ) / 2 + k - 1) k) := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero
    ((1 : ℝ) / 2)).hasFPowerSeriesAt.isBigO_sub_partialSum_pow N
  refine (hps.mono nhdsWithin_le_nhds).congr' ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
    rw [zero_add, show 1 / (1 - s) ^ ((1 : ℝ) / 2) = (1 - s) ^ (-(1 : ℝ) / 2) by
      rw [one_div, ← Real.rpow_neg (by linarith [hs.2]), neg_div],
      FormalMultilinearSeries.partialSum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, smul_eq_mul, mul_comm]
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
    simp [Real.norm_of_nonneg hs.1.le]

/-- Identity $\Gamma(k + 1/2)\binom{1/2 + k - 1}{k} / \Gamma(1/2) = a_0(k)$. -/
theorem gamma_mul_choose_div_gamma_eq_transseriesCoeff (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 / 2) * Ring.choose ((1 : ℝ) / 2 + k - 1) k / Real.Gamma (1 / 2) =
      transseriesCoeff k := by
  have hneg : ∀ n : ℕ, Ring.choose (-(1 : ℝ) / 2) n = (-1 : ℝ) ^ n *
      (Real.Gamma ((n : ℝ) + 1 / 2) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (1 / 2))) := by
    intro n; induction n with
    | zero =>
      simp only [Ring.choose_zero_right, pow_zero, one_mul, Nat.cast_zero, zero_add,
        Real.Gamma_one, one_mul]
      exact (div_self (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne').symm
    | succ n ih =>
      have hd : ∀ m : ℕ, (descPochhammer ℤ m).smeval (-(1 : ℝ) / 2) =
          (m.factorial : ℝ) * Ring.choose (-(1 : ℝ) / 2) m := fun m ↦ by
        simpa [nsmul_eq_mul] using Ring.descPochhammer_eq_factorial_smul_choose (-(1 : ℝ) / 2) m
      have hch : (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) * Ring.choose (-(1 : ℝ) / 2) (n + 1) =
          (n.factorial : ℝ) * Ring.choose (-(1 : ℝ) / 2) n * (-((n : ℝ) + 1 / 2)) := by
        rw [← Nat.cast_mul, ← Nat.factorial_succ, ← hd (n + 1), descPochhammer_succ_right,
          Polynomial.smeval_mul, hd n, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_natCast]; ring
      have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hstep_ch : Ring.choose (-(1 : ℝ) / 2) (n + 1) =
          -((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) * Ring.choose (-(1 : ℝ) / 2) n := by
        rw [div_mul_eq_mul_div, eq_div_iff hn1_ne]
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        push_cast at hch; linear_combination hch
      have hG_half : Real.Gamma (((n : ℝ) + 1 / 2) + 1) =
          ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := Real.Gamma_add_one (by positivity)
      have hG_one : Real.Gamma (((n : ℝ) + 1) + 1) = ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + 1) :=
        Real.Gamma_add_one hn1_ne
      have hG1 : Real.Gamma ((n : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hG2 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      rw [hstep_ch, ih, show ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
        hG_half, show ((n + 1 : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + 1 by push_cast; ring,
        hG_one, pow_succ']
      field_simp
  have hcn := Ring.choose_neg ((1 : ℝ) / 2) k
  rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring, hneg k, Units.smul_def, zsmul_eq_mul,
    Int.cast_negOnePow, zpow_natCast] at hcn
  have hpos : Ring.choose ((1 : ℝ) / 2 + k - 1) k =
      Real.Gamma ((k : ℝ) + 1 / 2) / (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (1 / 2)) := by
    have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simpa [← mul_assoc, hsq] using (congrArg ((-1 : ℝ) ^ k * ·) hcn).symm
  rw [hpos, transseriesCoeff_def]; ring

private lemma kernel_rpow_neg_half_poincare {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k s ↦ s ^ k) f c) :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k s ↦ s ^ ((1 : ℝ) / 2 + 1 * (k : ℝ) - 1))
      (fun s : ℝ ↦ s ^ (-(1 : ℝ) / 2) * f s) c := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hfN := hf N; rw [Asymptotics.hasPoincareExpansion_iff] at hfN
  refine ((Asymptotics.isBigO_refl (fun s : ℝ ↦ s ^ (-(1 : ℝ) / 2))
    (𝓝[>] 0)).mul hfN).congr' ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    rw [mul_sub, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, ← Real.rpow_natCast s k, ← mul_assoc, ← Real.rpow_add hs]
    congr 2; ring
  · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    rw [← Real.rpow_natCast s N, ← Real.rpow_add hs]; congr 1; ring

private lemma sqrt_div_pi_mul_watson_poincare {I : ℝ → ℝ} {c d : ℕ → ℝ}
    (hw : Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (A : ℝ) ↦ A ^ (-((1 : ℝ) / 2 + 1 * (k : ℝ)))) I
      (fun k ↦ Real.Gamma ((1 : ℝ) / 2 + 1 * (k : ℝ)) • c k))
    (hc : ∀ k : ℕ,
      (Real.Gamma (1 / 2))⁻¹ * (Real.Gamma ((1 : ℝ) / 2 + 1 * (k : ℝ)) * c k) = d k) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop (fun k (A : ℝ) ↦ A ^ (-(k : ℝ)))
      (fun A ↦ Real.sqrt (A / Real.pi) * I A) d := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hwN := hw N; rw [Asymptotics.hasPoincareExpansion_iff] at hwN
  have hsqrt : ∀ {A : ℝ}, 0 ≤ A →
      Real.sqrt (A / Real.pi) = (Real.Gamma (1 / 2))⁻¹ * A ^ ((1 : ℝ) / 2) := fun hA ↦ by
    rw [Real.Gamma_one_half_eq, Real.sqrt_div hA, Real.sqrt_eq_rpow]; ring
  have hpref : (fun A : ℝ ↦ Real.sqrt (A / Real.pi)) =O[atTop]
      (fun A : ℝ ↦ A ^ ((1 : ℝ) / 2)) :=
    ((Asymptotics.isBigO_refl (fun A : ℝ ↦ A ^ ((1 : ℝ) / 2)) atTop).const_mul_left
      (Real.Gamma (1 / 2))⁻¹).congr'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hA ↦ (hsqrt hA).symm) EventuallyEq.rfl
  refine (hpref.mul hwN).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    rw [mul_sub, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hsqrt hA.le, smul_eq_mul, smul_eq_mul, ← hc k]
    have hexp : A ^ ((1 : ℝ) / 2) * A ^ (-((1 : ℝ) / 2 + 1 * (k : ℝ))) = A ^ (-(k : ℝ)) := by
      rw [← Real.rpow_add hA]; congr 1; ring
    rw [← hexp]; ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    rw [← Real.rpow_add hA]; congr 1; ring

private lemma watson_laplace_Ioi {α β σ₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ₀ * t) * f t) (Set.Ioi 0) volume)
    (hf : Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k t ↦ t ^ (α + β * (k : ℝ) - 1)) f c) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (lam : ℝ) ↦ lam ^ (-(α + β * (k : ℝ))))
      (fun lam ↦ ∫ t in Set.Ioi 0, Real.exp (-lam * t) * f t)
      (fun k ↦ Real.Gamma (α + β * (k : ℝ)) * c k) := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hfN := hf N; rw [Asymptotics.hasPoincareExpansion_iff] at hfN
  let a : ℕ → ℝ := fun k ↦ α + β * (k : ℝ)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by dsimp [a]; positivity
  let R : ℝ → ℝ := fun t ↦ f t - ∑ k ∈ Finset.range N, t ^ (a k - 1) * c k
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hfN
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC_ev
  let C' : ℝ := max C 0
  have hR_bound : ∀ t ∈ Set.Ioc 0 δ, ‖R t‖ ≤ C' * t ^ (a N - 1) := fun t ht ↦ by
    have h1 : ‖R t‖ ≤ C * ‖t ^ (a N - 1)‖ := by simpa [R, a, smul_eq_mul] using hδ_sub ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1.le _))
  let σ₁ : ℝ := max σ₀ 1
  have hσ₁_pos : 0 < σ₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_int : ∀ {lam : ℝ}, σ₁ ≤ lam →
      IntegrableOn (fun t ↦ Real.exp (-lam * t) * R t) (Set.Ioi 0) volume ∧
        (∫ t in Set.Ioi 0, Real.exp (-lam * t) * f t) -
            ∑ k ∈ Finset.range N, lam ^ (-a k) * (Real.Gamma (a k) * c k) =
          ∫ t in Set.Ioi 0, Real.exp (-lam * t) * R t := fun {lam} hlam ↦ by
    have hlam_pos : 0 < lam := hσ₁_pos.trans_le hlam
    have hident : ∀ t : ℝ, Real.exp (-lam * t) * f t =
        Real.exp (-(lam - σ₀) * t) * (Real.exp (-σ₀ * t) * f t) := fun t ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hf_lam : IntegrableOn (fun t ↦ Real.exp (-lam * t) * f t) (Set.Ioi 0) volume := by
      refine hint.norm.mono' (by simp_rw [hident]; exact
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [hident, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr <|
        mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_nonneg.mpr ((le_max_left _ _).trans hlam))) ht.le)
    have hterm : ∀ k : ℕ,
        IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * (t ^ (a k - 1) * c k)) (Set.Ioi 0) ∧
          (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * (t ^ (a k - 1) * c k)) =
            lam ^ (-a k) * (Real.Gamma (a k) * c k) := fun k ↦ by
      have hfun : (fun t : ℝ ↦ Real.exp (-lam * t) * (t ^ (a k - 1) * c k)) =
          fun t : ℝ ↦ (t ^ (a k - 1) * Real.exp (-(lam * t))) * c k := by
        ext t; rw [neg_mul]; ring
      rw [hfun]
      refine ⟨(TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (ha_pos k) hlam_pos).mul_const _, ?_⟩
      rw [integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi (ha_pos k) hlam_pos,
        one_div, Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]; ring
    have hsum_int : IntegrableOn
        (fun t ↦ ∑ k ∈ Finset.range N, Real.exp (-lam * t) * (t ^ (a k - 1) * c k))
        (Set.Ioi 0) volume := integrable_finsetSum _ fun k _ ↦ (hterm k).1
    have hsub_eq : (fun t ↦ Real.exp (-lam * t) * R t) = fun t ↦ Real.exp (-lam * t) * f t -
        ∑ k ∈ Finset.range N, Real.exp (-lam * t) * (t ^ (a k - 1) * c k) := by
      ext t; dsimp only [R]; rw [mul_sub, Finset.mul_sum]
    rw [hsub_eq]; refine ⟨hf_lam.sub hsum_int, ?_⟩
    rw [integral_sub hf_lam hsum_int, integral_finsetSum _ fun k _ ↦ (hterm k).1]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun k _ ↦ (hterm k).2.symm)
  have hhead : (fun lam : ℝ ↦ ∫ t in Set.Ioc 0 δ, Real.exp (-lam * t) * R t) =O[atTop]
      (fun lam ↦ lam ^ (-a N)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C' * Real.Gamma (a N), (eventually_ge_atTop σ₁).mono fun lam hlam ↦ ?_⟩
    have hlam_pos : 0 < lam := hσ₁_pos.trans_le hlam
    have hint_maj : IntegrableOn (fun t : ℝ ↦ C' * (t ^ (a N - 1) * Real.exp (-(lam * t))))
        (Set.Ioi 0) volume :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (ha_pos N) hlam_pos).const_mul C'
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hlam_pos _).le]
    calc ‖∫ t in Set.Ioc 0 δ, Real.exp (-lam * t) * R t‖
        ≤ ∫ t in Set.Ioc 0 δ, ‖Real.exp (-lam * t) * R t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc 0 δ, C' * (t ^ (a N - 1) * Real.exp (-(lam * t))) := by
          refine integral_mono_ae ((hR_int hlam).1.mono_set Set.Ioc_subset_Ioi_self).norm
            (hint_maj.mono_set Set.Ioc_subset_Ioi_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
          exact (mul_le_mul_of_nonneg_left (hR_bound t ht) (Real.exp_pos _).le).trans_eq (by ring)
      _ ≤ ∫ t in Set.Ioi 0, C' * (t ^ (a N - 1) * Real.exp (-(lam * t))) :=
          setIntegral_mono_set hint_maj
            (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦
              mul_nonneg (le_max_right _ _)
                (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le))
            (Eventually.of_forall Set.Ioc_subset_Ioi_self)
      _ = C' * Real.Gamma (a N) * lam ^ (-a N) := by
          rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (ha_pos N) hlam_pos,
            one_div, Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le]; ring
  have htail : (fun lam : ℝ ↦ ∫ t in Set.Ioi δ, Real.exp (-lam * t) * R t) =O[atTop]
      (fun lam ↦ lam ^ (-a N)) := by
    have hR_Ioiδ := (hR_int le_rfl).1.mono_set (Set.Ioi_subset_Ioi hδ_pos.le)
    let I₀ : ℝ := ∫ t in Set.Ioi δ, ‖Real.exp (-σ₁ * t) * R t‖
    have htail_exp : (fun lam : ℝ ↦ ∫ t in Set.Ioi δ, Real.exp (-lam * t) * R t) =O[atTop]
        (fun lam : ℝ ↦ Real.exp (-δ * lam)) := by
      rw [Asymptotics.isBigO_iff]; refine ⟨Real.exp (σ₁ * δ) * I₀, ?_⟩
      filter_upwards [eventually_ge_atTop σ₁] with lam hlam
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖∫ t in Set.Ioi δ, Real.exp (-lam * t) * R t‖
          ≤ ∫ t in Set.Ioi δ, ‖Real.exp (-lam * t) * R t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi δ, Real.exp (-(lam - σ₁) * δ) * ‖Real.exp (-σ₁ * t) * R t‖ := by
            refine integral_mono_ae ((hR_int hlam).1.mono_set (Set.Ioi_subset_Ioi hδ_pos.le)).norm
              (hR_Ioiδ.norm.const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : δ < t)
            have hid : Real.exp (-lam * t) * R t =
                Real.exp (-(lam - σ₁) * t) * (Real.exp (-σ₁ * t) * R t) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
            rw [hid, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht.le
              (neg_nonpos.mpr (sub_nonneg.mpr hlam)))) (norm_nonneg _)
        _ = Real.exp (σ₁ * δ) * I₀ * Real.exp (-δ * lam) := by
            rw [integral_const_mul, show -(lam - σ₁) * δ = σ₁ * δ + -δ * lam by ring, Real.exp_add]
            ring
    exact htail_exp.trans (isLittleO_exp_neg_mul_rpow_atTop hδ_pos (-a N)).isBigO
  refine (hhead.add htail).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop σ₁] with lam hlam
  have hsplit : ∫ t in Set.Ioi 0, Real.exp (-lam * t) * R t =
      (∫ t in Set.Ioc 0 δ, Real.exp (-lam * t) * R t) +
        ∫ t in Set.Ioi δ, Real.exp (-lam * t) * R t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hδ_pos.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi ((hR_int hlam).1.mono_set Set.Ioc_subset_Ioi_self)
      ((hR_int hlam).1.mono_set (Set.Ioi_subset_Ioi hδ_pos.le))]
  simpa [a, smul_eq_mul] using ((hR_int hlam).2.trans hsplit).symm

private lemma watson_laplace_interval {α β T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T)
    {f : ℝ → ℝ} {c : ℕ → ℝ} (hint : IntegrableOn f (Set.Ioc 0 T) volume)
    (hf : Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k t ↦ t ^ (α + β * (k : ℝ) - 1)) f c) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (lam : ℝ) ↦ lam ^ (-(α + β * (k : ℝ))))
      (fun lam ↦ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * f t)
      (fun k ↦ Real.Gamma (α + β * (k : ℝ)) * c k) := by
  let f_ext : ℝ → ℝ := (Set.Ioc 0 T).indicator f
  have hf_eq : f =ᶠ[𝓝[>] (0 : ℝ)] f_ext :=
    Filter.eventually_of_mem (Ioc_mem_nhdsGT hT) fun t ht ↦ (Set.indicator_of_mem ht f).symm
  have hint_ext : IntegrableOn (fun t ↦ Real.exp (-(0 : ℝ) * t) * f_ext t) (Set.Ioi 0) volume := by
    rw [show (fun t : ℝ ↦ Real.exp (-(0 : ℝ) * t) * f_ext t) = (Set.Ioc 0 T).indicator f from
      funext fun t ↦ by simp [f_ext]]
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr hint).integrableOn
  refine (watson_laplace_Ioi hα hβ hint_ext (hf.congr_left hf_eq)).congr_left
    (Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le hT.le,
    show (fun t : ℝ ↦ Real.exp (-lam * t) * f_ext t) =
      (Set.Ioc 0 T).indicator (fun t ↦ Real.exp (-lam * t) * f t) from funext fun t ↦ by
      by_cases ht : t ∈ Set.Ioc 0 T <;> simp [f_ext, ht],
    MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]

/-- All-orders Poincaré expansion of `usualPerturbativeThimbleIntegral` as $A \to +\infty$ along
$A^{-k}$ with coefficients `transseriesCoeff`. -/
theorem usualPerturbativeThimbleIntegral_hasAllOrdersPoincareExpansion :
    Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop (fun k (A : ℝ) ↦ A ^ (-(k : ℝ)))
      usualPerturbativeThimbleIntegral transseriesCoeff := by
  have hw := watson_laplace_interval
    (α := (1 : ℝ) / 2) (β := 1) (T := 1) (by norm_num) (by norm_num) (by norm_num)
    integrableOn_pertThimble_laplace_kernel
    (kernel_rpow_neg_half_poincare hasAllOrdersPoincareExpansion_binomial_neg_half)
  have hmain := sqrt_div_pi_mul_watson_poincare (d := transseriesCoeff) hw fun k ↦ by
    rw [show (1 : ℝ) / 2 + 1 * (k : ℝ) = (k : ℝ) + 1 / 2 by ring, inv_mul_eq_div,
      mul_comm (Real.Gamma ((k : ℝ) + 1 / 2)), mul_comm (Ring.choose _ k)]
    exact gamma_mul_choose_div_gamma_eq_transseriesCoeff k
  rwa [show (fun A : ℝ ↦ Real.sqrt (A / Real.pi) * ∫ s in (0 : ℝ)..1,
      Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2))) =
    usualPerturbativeThimbleIntegral from funext fun A ↦
      (usualPerturbativeThimbleIntegral_eq_laplace A).symm] at hmain

/-- All-orders Poincaré expansion of the modified Bessel $I_0$ representation
$\sqrt{A\pi}\mathrm{e}^{-A/2} I_0(A/2)$ as $A \to +\infty$ along $A^{-k}$ with coefficients
`transseriesCoeff`. -/
theorem besselI_zero_hasAllOrdersPoincareExpansion :
    Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop (fun k (A : ℝ) ↦ A ^ (-(k : ℝ)))
      (fun A : ℝ ↦ Real.sqrt (A * Real.pi) * Real.exp (-A / 2) * Real.besselI 0 (A / 2))
      transseriesCoeff := by
  refine usualPerturbativeThimbleIntegral_hasAllOrdersPoincareExpansion.congr_left ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
  exact usualPerturbativeThimbleIntegral_eq_besselI hA

private lemma tendsto_sq_inv_nhdsGT_zero :
    Tendsto (fun g : ℝ ↦ (g ^ 2)⁻¹) (𝓝[>] 0) atTop := by
  have h0 : ContinuousAt (fun g : ℝ ↦ g ^ 2) 0 := (continuous_pow 2).continuousAt
  exact tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using h0.tendsto.mono_left nhdsWithin_le_nhds,
     eventually_mem_nhdsWithin.mono fun _ (hg : 0 < _) ↦ pow_pos hg 2⟩

private lemma tendsto_effectiveCouplingInv {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (effectiveCouplingInv δ) (𝓝[>] (0 : ℝ)) atTop := by
  have hs_pos : 0 < 1 - δ ^ 2 := by nlinarith [abs_lt.mp hδ]
  have hmul : Tendsto (fun g : ℝ ↦ (g ^ 2)⁻¹ * Real.sqrt (1 - δ ^ 2)) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_sq_inv_nhdsGT_zero.atTop_mul_const (Real.sqrt_pos.mpr hs_pos)
  rwa [show effectiveCouplingInv δ = fun g ↦ (g ^ 2)⁻¹ * Real.sqrt (1 - δ ^ 2) from
    funext (effectiveCouplingInv_apply δ)]

/-- All-orders Poincaré expansion of $Z_U(g)$ as $g \to 0^+$ along $g^{2k}$ with coefficients
`transseriesCoeff`. -/
theorem usualPartitionIntegral_hasAllOrdersPoincareExpansion :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (g : ℝ) ↦ g ^ (2 * k))
      usualPartitionIntegral transseriesCoeff := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hth := usualPerturbativeThimbleIntegral_hasAllOrdersPoincareExpansion N
  rw [Asymptotics.hasPoincareExpansion_iff] at hth
  have hr : ∀ g : ℝ, ∀ k : ℕ, ((g ^ 2)⁻¹) ^ (-(k : ℝ)) = g ^ (2 * k) := fun g k ↦ by
    rw [Real.inv_rpow (sq_nonneg g), Real.rpow_neg (sq_nonneg g), inv_inv, Real.rpow_natCast,
      ← pow_mul]
  refine (hth.comp_tendsto tendsto_sq_inv_nhdsGT_zero).congr' ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with g (hg : 0 < g)
    dsimp only [Function.comp_apply]; rw [usualPartitionIntegral_eq_pertThimble hg]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hr g k]
  · filter_upwards [eventually_mem_nhdsWithin] with g _
    dsimp only [Function.comp_apply]; exact hr g N

/-- All-orders Poincaré expansion of the deformed partition integral $Z(\delta, g)$ for
$|\delta| < 1$ as $g \to 0^+$ along $A(\delta, g^2)^{-k}$ with coefficients `transseriesCoeff`. -/
theorem deformedPartitionIntegral_hasAllOrdersPoincareExpansion {δ : ℝ} (hδ : |δ| < 1) :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k (g : ℝ) ↦ (effectiveCouplingInv δ g) ^ (-(k : ℝ)))
      (deformedPartitionIntegral δ) transseriesCoeff := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  have hth := usualPerturbativeThimbleIntegral_hasAllOrdersPoincareExpansion N
  rw [Asymptotics.hasPoincareExpansion_iff] at hth
  refine (hth.comp_tendsto (tendsto_effectiveCouplingInv hδ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with g (hg : 0 < g)
  dsimp only [Function.comp_apply]
  rw [deformedPartitionIntegral_eq_pertThimble hg hδ]

private lemma sinh_sq_image_Ioi : (fun y : ℝ ↦ Real.sinh y ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext s; constructor
  · rintro ⟨y, hy : 0 < y, rfl⟩; exact pow_pos (Real.sinh_pos_iff.mpr hy) 2
  · intro (hs : 0 < s)
    refine ⟨Real.arsinh (Real.sqrt s), Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr hs), ?_⟩
    dsimp only; rw [Real.sinh_arsinh, Real.sq_sqrt hs.le]

private lemma sinh_sq_hasDerivWithinAt (y : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ Real.sinh t ^ 2) (2 * Real.sinh y * Real.cosh y)
      (Set.Ioi 0) y :=
  ((Real.hasDerivAt_sinh y).pow 2 |>.congr_deriv (by ring)).hasDerivWithinAt

private lemma sinh_sq_deriv_pos {y : ℝ} (hy : y ∈ Set.Ioi (0 : ℝ)) :
    0 < 2 * Real.sinh y * Real.cosh y :=
  mul_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr hy)) (Real.cosh_pos y)

private lemma sinh_sq_injOn : Set.InjOn (fun y : ℝ ↦ Real.sinh y ^ 2) (Set.Ioi 0) :=
  (strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun _ _ ↦ (Real.continuous_sinh.pow 2).continuousWithinAt)
    (fun y _ ↦ (sinh_sq_hasDerivWithinAt y).mono interior_subset)
    (fun _ hy ↦ sinh_sq_deriv_pos (interior_subset hy))).injOn

private lemma laplace_sinh_sq_integrand (A : ℝ) {y : ℝ} (hy : y ∈ Set.Ioi (0 : ℝ)) :
    |2 * Real.sinh y * Real.cosh y| * (Real.exp (-A * Real.sinh y ^ 2) *
      ((Real.sinh y ^ 2) ^ (-(1 : ℝ) / 2) * (1 + Real.sinh y ^ 2) ^ (-(1 : ℝ) / 2))) =
      2 * Real.exp (-A * Real.sinh y ^ 2) := by
  have hsinh : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hcosh : 0 < Real.cosh y := Real.cosh_pos y
  rw [abs_of_pos (sinh_sq_deriv_pos hy), sq_rpow_neg_half hsinh.le, ← Real.cosh_sq',
    sq_rpow_neg_half hcosh.le]
  field_simp [hsinh.ne', hcosh.ne']

/-- Change of variables $s = \sinh^2 y$ transforming $\mathrm{e}^A Z_{\mathrm{np}}(A)$ into a
half-line Laplace integral over $(0, \infty)$. -/
theorem npThimbleIntegral_eq_laplace (A : ℝ) :
    Real.exp A * npThimbleIntegral A =
      Real.sqrt (A / Real.pi) *
        ∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2)) := by
  let g : ℝ → ℝ :=
    fun s ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2))
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul_of_ne_zero
    (convex_Ioi 0) (fun y _ ↦ sinh_sq_hasDerivWithinAt y)
    (fun _ hy ↦ (sinh_sq_deriv_pos hy).ne') g
  rw [sinh_sq_image_Ioi] at hcov
  have hrhs : ∫ y in Set.Ioi (0 : ℝ),
        |2 * Real.sinh y * Real.cosh y| • g (Real.sinh y ^ 2) =
      ∫ y in Set.Ioi (0 : ℝ), 2 * Real.exp (-A * Real.sinh y ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      simpa [g, smul_eq_mul] using laplace_sinh_sq_integrand A hy
  have hexp_mul :
      Real.exp A * ∫ y in Set.Ioi (0 : ℝ), 2 * Real.exp (-A * (1 + Real.sinh y ^ 2)) =
      ∫ y in Set.Ioi (0 : ℝ), 2 * Real.exp (-A * Real.sinh y ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [npThimbleIntegral_def, mul_left_comm, hexp_mul, ← hrhs, ← hcov]

private lemma le_sinh_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  have hd : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh u - 1) u :=
    fun u ↦ (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
  have h0 := (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (by fun_prop : ContinuousOn (fun s : ℝ ↦ Real.sinh s - s) (Set.Ici 0))
    (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    (fun u _ ↦ by rw [(hd u).deriv]; exact sub_nonneg.mpr (Real.one_le_cosh u)))
    Set.self_mem_Ici ht ht
  dsimp only at h0; simp only [Real.sinh_zero, sub_zero] at h0; exact sub_nonneg.mp h0

private lemma sq_le_sinh_sq (y : ℝ) : y ^ 2 ≤ Real.sinh y ^ 2 := by
  have h1 : |y| ≤ Real.sinh |y| := le_sinh_of_nonneg (abs_nonneg y)
  have h2 : Real.sinh |y| ^ 2 = Real.sinh y ^ 2 := by
    rcases le_total 0 y with hy | hy <;> simp [abs_of_nonneg, abs_of_nonpos, Real.sinh_neg, hy]
  nlinarith [abs_nonneg y, sq_abs y]

private lemma integrableOn_npThimble_laplace_kernel :
    IntegrableOn
      (fun s : ℝ ↦ Real.exp (-1 * s) • (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2)))
      (Set.Ioi 0) volume := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-1 * s) * (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2))
  change IntegrableOn g (Set.Ioi 0) volume
  rw [← sinh_sq_image_Ioi,
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun y _ ↦ sinh_sq_hasDerivWithinAt y) sinh_sq_injOn g]
  refine (integrableOn_congr_fun (fun y hy ↦ by
    simpa [g, smul_eq_mul] using (laplace_sinh_sq_integrand 1 hy).symm) measurableSet_Ioi).mp ?_
  refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul 2).integrableOn.mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sq_le_sinh_sq y]))
      (by norm_num)

/-- All-orders Poincaré expansion of $(1 + s)^{-1/2}$ as $s \to 0^+$ along $s^k$. -/
theorem hasAllOrdersPoincareExpansion_one_add_rpow_neg_half :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k s ↦ s ^ k)
      (fun s : ℝ ↦ (1 + s) ^ (-(1 : ℝ) / 2))
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * Ring.choose ((1 : ℝ) / 2 + k - 1) k) := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hps := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := -(1 : ℝ) / 2)).hasFPowerSeriesAt.isBigO_sub_partialSum_pow N
  refine (hps.mono nhdsWithin_le_nhds).congr' ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with s (_ : 0 < s)
    rw [zero_add, FormalMultilinearSeries.partialSum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, smul_eq_mul]
    have hcn := Ring.choose_neg ((1 : ℝ) / 2) k
    rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring, Units.smul_def, zsmul_eq_mul,
      Int.cast_negOnePow, zpow_natCast] at hcn
    rw [hcn]; ring
  · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    simp [Real.norm_of_nonneg hs.le]

/-- All-orders Poincaré expansion along the non-perturbative Lefschetz thimble:
$\mathrm{e}^A Z_{\mathrm{np}}(A) \sim \sum_{k=0}^\infty (-1)^k a_0(k) A^{-k}$ ($A \to +\infty$). -/
theorem npThimbleIntegral_hasAllOrdersPoincareExpansion :
    Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop (fun k (A : ℝ) ↦ A ^ (-(k : ℝ)))
      (fun A ↦ Real.exp A * npThimbleIntegral A)
      (fun k ↦ (-1 : ℝ) ^ k * transseriesCoeff k) := by
  have hw := watson_laplace_Ioi
    (α := (1 : ℝ) / 2) (β := 1) (σ₀ := 1) (by norm_num) (by norm_num)
    (by simpa only [smul_eq_mul] using integrableOn_npThimble_laplace_kernel)
    (kernel_rpow_neg_half_poincare hasAllOrdersPoincareExpansion_one_add_rpow_neg_half)
  have hmain := sqrt_div_pi_mul_watson_poincare
      (d := fun k ↦ (-1 : ℝ) ^ k * transseriesCoeff k) hw fun k ↦ by
    rw [show (1 : ℝ) / 2 + 1 * (k : ℝ) = (k : ℝ) + 1 / 2 by ring,
      ← gamma_mul_choose_div_gamma_eq_transseriesCoeff k]; ring
  rwa [show (fun A : ℝ ↦ Real.sqrt (A / Real.pi) * ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 + s) ^ (-(1 : ℝ) / 2))) =
      fun A ↦ Real.exp A * npThimbleIntegral A from funext fun A ↦
        (npThimbleIntegral_eq_laplace A).symm] at hmain

/-! ### Small-Coupling Limits and Partition-Integral Counterexamples -/

private lemma tendsto_one_of_poincare {F : ℝ → ℝ} {c : ℕ → ℝ}
    (h : Asymptotics.HasAllOrdersPoincareExpansion atTop (fun k (A : ℝ) ↦ A ^ (-(k : ℝ))) F c)
    (hc0 : c 0 = 1) : Tendsto F atTop (𝓝 1) := by
  have h1 := h 1; rw [Asymptotics.hasPoincareExpansion_iff] at h1
  have hlim : Tendsto (fun A : ℝ ↦ A ^ (-((1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa [Nat.cast_one, Real.rpow_neg_one] using tendsto_inv_atTop_zero
  have hsub : Tendsto (fun A : ℝ ↦ F A - 1) atTop (𝓝 0) := by
    refine (h1.trans_tendsto hlim).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A _; simp [Finset.range_one, hc0]
  simpa using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- Leading-order limit $Z_{\mathrm{thimble}}(A) \to 1$ as $A \to +\infty$. -/
theorem usualPerturbativeThimbleIntegral_tendsto_atTop :
    Tendsto usualPerturbativeThimbleIntegral atTop (𝓝 1) :=
  tendsto_one_of_poincare usualPerturbativeThimbleIntegral_hasAllOrdersPoincareExpansion
    transseriesCoeff_zero

/-- Weak-coupling limit $Z_U(g) \to 1$ as $g \to 0^+$. -/
theorem usualPartitionIntegral_tendsto : Tendsto usualPartitionIntegral (𝓝[>] 0) (𝓝 1) := by
  refine (usualPerturbativeThimbleIntegral_tendsto_atTop.comp
    tendsto_sq_inv_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with g (hg : 0 < g)
  exact (usualPartitionIntegral_eq_pertThimble hg).symm

/-- For $|\delta| < 1$, $Z(\delta, g) \to 1$ as $g \to 0^+$. -/
theorem deformedPartitionIntegral_tendsto {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (deformedPartitionIntegral δ) (𝓝[>] 0) (𝓝 1) := by
  refine (usualPerturbativeThimbleIntegral_tendsto_atTop.comp
    (tendsto_effectiveCouplingInv hδ)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with g (hg : 0 < g)
  exact (deformedPartitionIntegral_eq_pertThimble hg hδ).symm

/-- Leading-order limit $\mathrm{e}^A Z_{\mathrm{np}}(A) \to 1$ as $A \to +\infty$. -/
theorem npThimbleIntegral_tendsto_atTop :
    Tendsto (fun A : ℝ ↦ Real.exp A * npThimbleIntegral A) atTop (𝓝 1) :=
  tendsto_one_of_poincare npThimbleIntegral_hasAllOrdersPoincareExpansion
    (by simp [transseriesCoeff_zero])

private lemma intervalIntegrable_rpow_mul_exp {c : ℝ} (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ ((k : ℝ) - 1 / 2) * Real.exp (c * s)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by linarith [Nat.cast_nonneg (α := ℝ) k])).mul_continuousOn
    (Continuous.continuousOn (by fun_prop))

/-- For $g > 0$, $|\delta| < 1$, and $k \in \mathbb{N}$, the repaired negative-exponent binomial
Laplace term is strictly smaller than the literal positive-exponent Section 4 term. -/
theorem deformedLaplaceTerm_lt_lit {δ g : ℝ} (hg : 0 < g) (hδ : |δ| < 1) (k : ℕ) :
    deformedLaplaceTerm δ g k < deformedLaplaceTermLit δ g k := by
  have hs_pos : 0 < 1 - δ ^ 2 := by nlinarith [abs_lt.mp hδ]
  have hA_pos : 0 < effectiveCouplingInv δ g := by rw [effectiveCouplingInv_apply]; positivity
  have hr := Real.rpow_pos_of_pos hs_pos ((1 : ℝ) / 4)
  have hG1 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hG2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + 1 / 2)
  have hG3 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < k + 1)
  have hpref_pos : 0 < ((1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.Gamma (1 / 2))) *
      (Real.Gamma (k + 1 / 2) / (Real.Gamma (k + 1) * Real.Gamma (1 / 2))) := by positivity
  let f₁ : ℝ → ℝ := fun s ↦ s ^ ((k : ℝ) - 1 / 2) * Real.exp (-s * effectiveCouplingInv δ g)
  let f₂ : ℝ → ℝ := fun s ↦ s ^ ((k : ℝ) - 1 / 2) * Real.exp (s * effectiveCouplingInv δ g)
  have hf₁_eq : f₁ =
      fun s : ℝ ↦ s ^ ((k : ℝ) - 1 / 2) * Real.exp ((-effectiveCouplingInv δ g) * s) :=
    funext fun s ↦ by dsimp only [f₁]; congr 2; ring
  have hf₁ : ∀ a b : ℝ, IntervalIntegrable f₁ volume a b := fun a b ↦
    hf₁_eq ▸ intervalIntegrable_rpow_mul_exp (c := -effectiveCouplingInv δ g) k a b
  have hf₂ : ∀ a b : ℝ, IntervalIntegrable f₂ volume a b := fun a b ↦ by
    simpa [f₂, mul_comm] using intervalIntegrable_rpow_mul_exp (c := effectiveCouplingInv δ g) k a b
  have hle_left : ∫ s in (0 : ℝ)..(1 / 2), f₁ s ≤ ∫ s in (0 : ℝ)..(1 / 2), f₂ s :=
    intervalIntegral.integral_mono_on (by norm_num) (hf₁ 0 (1 / 2)) (hf₂ 0 (1 / 2)) fun s hs ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hs.1, hA_pos]))
        (Real.rpow_nonneg hs.1 _)
  have hlt_right : ∫ s in (1 / 2 : ℝ)..1, f₁ s < ∫ s in (1 / 2 : ℝ)..1, f₂ s := by
    have hrp : ContinuousOn (fun s : ℝ ↦ s ^ ((k : ℝ) - 1 / 2)) (Set.Icc (1 / 2) 1) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) hs.1))
    have hd_cont : ContinuousOn (fun s : ℝ ↦ f₂ s - f₁ s) (Set.Icc (1 / 2) 1) :=
      (hrp.mul (Continuous.continuousOn (by fun_prop))).sub
        (hrp.mul (Continuous.continuousOn (by fun_prop)))
    have hdiff : 0 < ∫ s in (1 / 2 : ℝ)..1, (f₂ s - f₁ s) := by
      refine intervalIntegral.integral_pos (by norm_num) hd_cont (fun s hs ↦ ?_)
        ⟨1, Set.right_mem_Icc.mpr (by norm_num), ?_⟩
      · dsimp only [f₁, f₂]
        exact sub_nonneg.mpr <| mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hs.1,
            hA_pos])) (Real.rpow_nonneg (by linarith [hs.1]) _)
      · dsimp only [f₁, f₂]
        rw [Real.one_rpow, one_mul, one_mul, one_mul, neg_one_mul, sub_pos, Real.exp_lt_exp]
        linarith
    rw [intervalIntegral.integral_sub (hf₂ (1 / 2) 1) (hf₁ (1 / 2) 1)] at hdiff; linarith
  have hint_lt : ∫ s in (0 : ℝ)..1, f₁ s < ∫ s in (0 : ℝ)..1, f₂ s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf₁ 0 (1 / 2)) (hf₁ (1 / 2) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hf₂ 0 (1 / 2)) (hf₂ (1 / 2) 1)]
    linarith
  rw [deformedLaplaceTerm_def, deformedLaplaceTermLit_def]
  exact mul_lt_mul_of_pos_left hint_lt hpref_pos

/-- For $g > 0$, $|\delta| < 1$, and $k \in \mathbb{N}$, the literal Section 4 binomial term
differs from the repaired negative-exponent term. -/
theorem deformedLaplaceTermLit_ne {δ g : ℝ} (hg : 0 < g) (hδ : |δ| < 1) (k : ℕ) :
    deformedLaplaceTermLit δ g k ≠ deformedLaplaceTerm δ g k :=
  (deformedLaplaceTerm_lt_lit hg hδ k).ne'

/-- Concrete counterexample at $(\delta, g, k) = (0, 1, 0)$ showing that `deformedLaplaceTermLit`
disagrees with `deformedLaplaceTerm`. -/
theorem deformedLaplaceTermLit_zero_one_ne :
    deformedLaplaceTermLit 0 1 0 ≠ deformedLaplaceTerm 0 1 0 :=
  deformedLaplaceTermLit_ne one_pos (by norm_num) 0

/-- For $|\delta| < 1$, the $k = 0$ literal Section 4 Laplace term diverges to $+\infty$ as
$g \to 0^+$. -/
theorem deformedLaplaceTermLit_zero_tendsto_atTop {δ : ℝ} (hδ : |δ| < 1) :
    Tendsto (fun g ↦ deformedLaplaceTermLit δ g 0) (𝓝[>] 0) atTop := by
  have hs_pos : 0 < 1 - δ ^ 2 := by nlinarith [abs_lt.mp hδ]
  let c : ℝ := (1 - δ ^ 2) ^ ((1 : ℝ) / 4) / Real.Gamma (1 / 2)
  have hc_pos : 0 < c :=
    div_pos (Real.rpow_pos_of_pos hs_pos _) (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2))
  have hexp_top :
      Tendsto (fun g : ℝ ↦ (c / 2) * Real.exp (effectiveCouplingInv δ g / 2)) (𝓝[>] 0) atTop :=
    (Real.tendsto_exp_atTop.comp
      ((tendsto_effectiveCouplingInv hδ).atTop_div_const two_pos)).const_mul_atTop
      (half_pos hc_pos)
  refine tendsto_atTop_mono' _ ?_ hexp_top
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with g hg
  have hA_nn : 0 ≤ effectiveCouplingInv δ g := by rw [effectiveCouplingInv_apply]; positivity
  let f : ℝ → ℝ := fun s ↦ s ^ ((0 : ℝ) - 1 / 2) * Real.exp (s * effectiveCouplingInv δ g)
  have hf : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ by
    simpa [f, mul_comm] using intervalIntegrable_rpow_mul_exp (c := effectiveCouplingInv δ g) 0 a b
  have hleft : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2), f s := intervalIntegral.integral_nonneg (by norm_num)
    fun s hs ↦ mul_nonneg (Real.rpow_nonneg hs.1 _) (Real.exp_pos _).le
  have hright : (1 / 2 : ℝ) * Real.exp (effectiveCouplingInv δ g / 2) ≤
      ∫ s in (1 / 2 : ℝ)..1, f s := by
    rw [show (1 / 2 : ℝ) * Real.exp (effectiveCouplingInv δ g / 2) =
        ∫ _ in (1 / 2 : ℝ)..1, Real.exp (effectiveCouplingInv δ g / 2) from by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (intervalIntegrable_const : IntervalIntegrable _ volume _ _) (hf (1 / 2) 1) fun s hs ↦ ?_
    have hpow : 1 ≤ s ^ ((0 : ℝ) - 1 / 2) := by
      rw [zero_sub, Real.rpow_neg (by linarith [hs.1]), ← Real.sqrt_eq_rpow]
      exact (one_le_inv₀ (Real.sqrt_pos.mpr (by linarith [hs.1]))).mpr
        (Real.sqrt_le_one.mpr hs.2)
    have hexp : Real.exp (effectiveCouplingInv δ g / 2) ≤ Real.exp (s * effectiveCouplingInv δ g) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1, hA_nn])
    dsimp only [f]; nlinarith [Real.exp_pos (effectiveCouplingInv δ g / 2)]
  have hint_ge : (1 / 2 : ℝ) * Real.exp (effectiveCouplingInv δ g / 2) ≤
    ∫ s in (0 : ℝ)..1, f s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf 0 (1 / 2)) (hf (1 / 2) 1)]; linarith
  have hpref_ge : c ≤ c / g := (le_div_iff₀ hg.1).mpr (mul_le_of_le_one_right hc_pos.le hg.2.le)
  have hG_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpref_eq : ((1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.Gamma (1 / 2))) *
      (Real.Gamma ((0 : ℕ) + 1 / 2) / (Real.Gamma ((0 : ℕ) + 1) * Real.Gamma (1 / 2))) = c / g := by
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one, one_mul, div_self hG_ne, mul_one, c]; ring
  rw [deformedLaplaceTermLit_def, hpref_eq]
  simp only [Nat.cast_zero]
  calc (c / 2) * Real.exp (effectiveCouplingInv δ g / 2)
      = c * ((1 / 2 : ℝ) * Real.exp (effectiveCouplingInv δ g / 2)) := by ring
    _ ≤ (c / g) * ((1 / 2 : ℝ) * Real.exp (effectiveCouplingInv δ g / 2)) :=
        mul_le_mul_of_nonneg_right hpref_ge (by positivity)
    _ ≤ (c / g) * ∫ s in (0 : ℝ)..1, f s :=
        mul_le_mul_of_nonneg_left hint_ge (div_pos hc_pos hg.1).le

private lemma choose_half_eq_gamma_div (k : ℕ) :
    Ring.choose ((1 : ℝ) / 2 + k - 1) k =
      Real.Gamma ((k : ℝ) + 1 / 2) / (Real.Gamma ((k : ℝ) + 1) * Real.Gamma (1 / 2)) := by
  have h := gamma_mul_choose_div_gamma_eq_transseriesCoeff k
  have hG1 : Real.Gamma ((k : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG3 : Real.Gamma ((k : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h1 : Ring.choose ((1 : ℝ) / 2 + k - 1) k =
      transseriesCoeff k * Real.Gamma (1 / 2) / Real.Gamma ((k : ℝ) + 1 / 2) := by
    rw [← h]; field_simp
  rw [h1, transseriesCoeff_def]; field_simp

/-- Exact binomial-Laplace series representation of the $\delta$-deformed partition integral
$Z(\delta, g^2) = \sum_{k=0}^\infty \mathrm{deformedLaplaceTerm}(\delta, g, k)$ for $g > 0$
and $|\delta| < 1$. -/
theorem hasSum_deformedLaplaceTerm {δ g : ℝ} (hg : 0 < g) (hδ : |δ| < 1) :
    HasSum (deformedLaplaceTerm δ g) (deformedPartitionIntegral δ g) := by
  have hs_pos : 0 < 1 - δ ^ 2 := by nlinarith [abs_lt.mp hδ]
  let A : ℝ := effectiveCouplingInv δ g
  have hA_pos : 0 < A := by dsimp only [A]; rw [effectiveCouplingInv_apply]; positivity
  let c : ℕ → ℝ := fun k ↦ Ring.choose ((1 : ℝ) / 2 + k - 1) k
  let F : ℕ → ℝ → ℝ := fun k s ↦ c k * (s ^ ((k : ℝ) - 1 / 2) * Real.exp (-s * A))
  let f : ℝ → ℝ :=
    fun s ↦ Real.exp (-A * s) * (s ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2))
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Set.Ioo 0 1)) := fun k ↦
    (continuousOn_const.mul ((continuousOn_id.rpow_const fun _ (hs : _ ∈ Set.Ioo (0 : ℝ) 1) ↦
      Or.inl hs.1.ne').mul (Continuous.continuousOn (by fun_prop))) :
      ContinuousOn (F k) (Set.Ioo 0 1)).aestronglyMeasurable measurableSet_Ioo
  have hF_bound : ∀ k : ℕ, ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 1)), ‖F k s‖ ≤ F k s := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hc_nn : 0 ≤ c k := by
      dsimp only [c]; rw [choose_half_eq_gamma_div k]
      exact div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
        (mul_pos (Real.Gamma_pos_of_pos (by positivity))
          (Real.Gamma_pos_of_pos (by norm_num))).le
    have := hs.1
    rw [Real.norm_of_nonneg (by dsimp only [F]; positivity)]
  have hF_lim : ∀ᵐ s ∂(volume.restrict (Set.Ioo 0 1)), HasSum (fun k ↦ F k s) (f s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hball : s ∈ Metric.eball (0 : ℝ) 1 := by
      rw [← ENNReal.coe_one, Metric.eball_coe, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos hs.1]
      exact hs.2
    have hps :=
      (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((1 : ℝ) / 2)).hasSum hball
    have hps_fun :
        (fun k : ℕ ↦ (FormalMultilinearSeries.ofScalars ℝ
          (fun n : ℕ ↦ Ring.choose ((1 : ℝ) / 2 + n - 1) n)) k fun _ ↦ s) =
          fun k : ℕ ↦ c k * s ^ k := by
      ext k; rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hps_val : 1 / (1 - (0 + s)) ^ ((1 : ℝ) / 2) = (1 - s) ^ (-(1 : ℝ) / 2) := by
      rw [zero_add, one_div, ← Real.rpow_neg (by linarith [hs.2]), neg_div]
    rw [hps_fun, hps_val] at hps
    have hmul := hps.mul_left (Real.exp (-A * s) * s ^ (-(1 : ℝ) / 2))
    have hmul_fun : (fun k : ℕ ↦ (Real.exp (-A * s) * s ^ (-(1 : ℝ) / 2)) * (c k * s ^ k)) =
        fun k ↦ F k s := by
      ext k; dsimp only [F, c]
      rw [← Real.rpow_natCast s k, show (k : ℝ) - 1 / 2 = -(1 : ℝ) / 2 + (k : ℝ) by ring,
        Real.rpow_add hs.1, show -s * A = -A * s by ring]; ring
    have hmul_val : (Real.exp (-A * s) * s ^ (-(1 : ℝ) / 2)) * (1 - s) ^ (-(1 : ℝ) / 2) = f s := by
      dsimp only [f]; ring
    rwa [hmul_fun, hmul_val] at hmul
  have hf_int : Integrable f (volume.restrict (Set.Ioo 0 1)) := by
    have hk0 : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2))
        (Set.Ioo 0 1) volume :=
      integrableOn_pertThimble_laplace_kernel.mono_set Set.Ioo_subset_Ioc_self
    refine hk0.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hk0.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hker_nn : 0 ≤ s ^ (-(1 : ℝ) / 2) * (1 - s) ^ (-(1 : ℝ) / 2) :=
      mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.rpow_nonneg (by linarith [hs.2]) _)
    dsimp only [f]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hker_nn]
    exact mul_le_of_le_one_left hker_nn (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA_pos.le) hs.1.le))
  let P : ℝ := (1 - δ ^ 2) ^ ((1 : ℝ) / 4) / (g * Real.Gamma (1 / 2))
  have hI := (hasSum_integral_of_dominated_convergence F hF_meas hF_bound
    (hF_lim.mono fun _ h ↦ h.summable) (hf_int.congr (hF_lim.mono fun _ h ↦ h.tsum_eq.symm))
    hF_lim).mul_left P
  have h_lhs : (fun k : ℕ ↦ P * ∫ s in Set.Ioo (0 : ℝ) 1, F k s) = deformedLaplaceTerm δ g := by
    ext k; dsimp only [F, c, P, A]
    rw [choose_half_eq_gamma_div k, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, deformedLaplaceTerm_def]; ring
  have h_rhs : P * ∫ s in Set.Ioo (0 : ℝ) 1, f s = deformedPartitionIntegral δ g := by
    have hsqrt_s : Real.sqrt (Real.sqrt (1 - δ ^ 2)) = (1 - δ ^ 2) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]; norm_num
    have hP : P = Real.sqrt (A / Real.pi) := by
      dsimp only [P, A]
      rw [Real.Gamma_one_half_eq, effectiveCouplingInv_apply, mul_div_right_comm,
        Real.sqrt_mul (by positivity), hsqrt_s, Real.sqrt_div (by positivity), Real.sqrt_inv,
        Real.sqrt_sq hg.le, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    dsimp only [f]
    rw [hP, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← usualPerturbativeThimbleIntegral_eq_laplace A,
      ← deformedPartitionIntegral_eq_pertThimble hg hδ]
  rwa [h_lhs, h_rhs] at hI

/-! ### Saddle-Point Classification, Non-Perturbative Thimble, and Two-Saddle Transseries -/

/-- Complete real saddle-point classification for $V_U(x) = \sin^2(x)$:
$V_U'(x) = 0 \iff x = k\pi/2$ for some $k \in \mathbb{Z}$. -/
theorem deriv_hermitianMathieuPotentialReal_eq_zero_iff (x : ℝ) :
    deriv hermitianMathieuPotentialReal x = 0 ↔ ∃ k : ℤ, x = k * (Real.pi / 2) := by
  rw [deriv_hermitianMathieuPotentialReal, Real.sin_eq_zero_iff]
  refine exists_congr fun k ↦ ?_
  constructor <;> intro h <;> linarith

/-- On $[-\pi/2, \pi/2]$, the critical points of $V_U$ are precisely $0$, $\pi/2$, and $-\pi/2$.
-/
theorem hermitianMathieuPotentialReal_saddles_Icc
    {x : ℝ} (hx : x ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    deriv hermitianMathieuPotentialReal x = 0 ↔
      x = 0 ∨ x = Real.pi / 2 ∨ x = -(Real.pi / 2) := by
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := (deriv_hermitianMathieuPotentialReal_eq_zero_iff x).mp h
    have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
    have h1 : (((-1 : ℤ) : ℝ) * (Real.pi / 2)) ≤ (k : ℝ) * (Real.pi / 2) := by
      push_cast; linarith [hx.1]
    have h2 : (k : ℝ) * (Real.pi / 2) ≤ (((1 : ℤ) : ℝ) * (Real.pi / 2)) := by
      push_cast; linarith [hx.2]
    have hk_ge : (-1 : ℤ) ≤ k := Int.cast_le.mp (le_of_mul_le_mul_right h1 hpi2)
    have hk_le : k ≤ 1 := Int.cast_le.mp (le_of_mul_le_mul_right h2 hpi2)
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · right; right; simp
    · left; simp
    · right; left; simp
  · rintro (rfl | rfl | rfl)
    · exact deriv_hermitianMathieuPotentialReal_zero
    · exact deriv_hermitianMathieuPotentialReal_pi_div_two
    · rw [deriv_hermitianMathieuPotentialReal,
        show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]

/-- For $|\delta| < 1$, the critical points of $\mathcal{V}(\cdot, \delta)$ are precisely
$x = k\pi/2$ ($k \in \mathbb{Z}$). -/
theorem deriv_deformedHermitianPotential_eq_zero_iff {δ : ℝ} (hδ : |δ| < 1) (x : ℝ) :
    deriv (deformedHermitianPotential δ) x = 0 ↔ ∃ k : ℤ, x = k * (Real.pi / 2) := by
  have hs_pos : 0 < Real.sqrt (1 - δ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [abs_lt.mp hδ])
  rw [deriv_deformedHermitianPotential, mul_eq_zero_iff_left hs_pos.ne',
    ← deriv_hermitianMathieuPotentialReal, deriv_hermitianMathieuPotentialReal_eq_zero_iff]

/-- Along the non-perturbative Lefschetz thimble $z = \pi/2 + i y$, $\mathrm{Im}\,V_U(z) = 0$. -/
theorem hermitianMathieuPotential_npThimble_im (y : ℝ) :
    (hermitianMathieuPotential (Real.pi / 2 + Complex.I * (y : ℂ))).im = 0 := by
  rw [hermitianMathieuPotential_npThimble, Complex.ofReal_im]

/-- Along the upper non-perturbative Lefschetz thimble $z = \pi/2 + i y$ ($y \ge 0$),
$\mathrm{Re}\,V_U(z) = 1 + \sinh^2(y)$ is strictly increasing. -/
theorem hermitianMathieuPotential_npThimble_strictMonoOn :
    StrictMonoOn
      (fun y : ℝ ↦ (hermitianMathieuPotential (Real.pi / 2 + Complex.I * (y : ℂ))).re)
      (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  dsimp only
  rw [hermitianMathieuPotential_npThimble y₁, hermitianMathieuPotential_npThimble y₂,
    Complex.ofReal_re, Complex.ofReal_re]
  have hs1 : 0 ≤ Real.sinh y₁ := by simpa using Real.sinh_strictMono.monotone hy₁
  have hslt : Real.sinh y₁ < Real.sinh y₂ := Real.sinh_strictMono hlt
  nlinarith

private lemma integrable_exp_neg_mul_one_add_sinh_sq {A : ℝ} (hA : 0 < A) :
    Integrable (fun y : ℝ ↦ Real.exp (-A * (1 + Real.sinh y ^ 2))) volume := by
  refine (integrable_exp_neg_mul_sq hA).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_le_sinh_sq y])

/-- For $A > 0$, the non-perturbative thimble integrand $2\exp(-A(1 + \sinh^2 y))$ is integrable
on $(0, \infty)$. -/
theorem integrableOn_npThimble {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun y : ℝ ↦ 2 * Real.exp (-A * (1 + Real.sinh y ^ 2))) (Set.Ioi 0) volume :=
  ((integrable_exp_neg_mul_one_add_sinh_sq hA).const_mul 2).integrableOn

/-- By evenness of $1 + \sinh^2(y)$, `npThimbleIntegral A` equals the full-line integral over
$\mathbb{R}$ for $A > 0$. -/
theorem npThimbleIntegral_eq_integral_univ {A : ℝ} (hA : 0 < A) :
    npThimbleIntegral A =
      Real.sqrt (A / Real.pi) * ∫ y : ℝ, Real.exp (-A * (1 + Real.sinh y ^ 2)) := by
  rw [npThimbleIntegral_def]
  congr 1
  let f : ℝ → ℝ := fun y ↦ Real.exp (-A * (1 + Real.sinh y ^ 2))
  have hfi : Integrable f volume := integrable_exp_neg_mul_one_add_sinh_sq hA
  have hcomp : ∫ y in Set.Iic (0 : ℝ), f y = ∫ y in Set.Ioi (0 : ℝ), f y := by
    simpa [f, Real.sinh_neg] using integral_comp_neg_Iic (0 : ℝ) f
  have hadd := MeasureTheory.integral_add_compl
    (measurableSet_Iic : MeasurableSet (Set.Iic (0 : ℝ))) hfi
  rw [Set.compl_Iic, hcomp, ← two_mul, ← integral_const_mul] at hadd
  exact hadd

/-- Unscaled Gamma-Laplace term evaluation: with prefactor $(\sqrt{\pi})^{-1}$, the $k$-th
half-line Laplace integral equals $a_0(k) A^{-(k + 1/2)}$. -/
theorem gamma_laplace_term_inv_sqrt_pi_eq {A : ℝ} (hA : 0 < A) (k : ℕ) :
    (Real.sqrt Real.pi)⁻¹ *
        (Ring.choose ((1 : ℝ) / 2 + k - 1) k *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-A * s) * s ^ ((k : ℝ) - 1 / 2)) =
      transseriesCoeff k * A ^ (-((k : ℝ) + 1 / 2)) := by
  have ha : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hint : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-A * s) * s ^ ((k : ℝ) - 1 / 2) =
      A ^ (-((k : ℝ) + 1 / 2)) * Real.Gamma ((k : ℝ) + 1 / 2) := by
    have hint_eq : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-A * s) * s ^ ((k : ℝ) - 1 / 2)) =
        ∫ s in Set.Ioi (0 : ℝ), s ^ ((k : ℝ) + 1 / 2 - 1) * Real.exp (-(A * s)) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        rw [mul_comm, neg_mul]; congr 2; ring
    have h := hint_eq.trans (Real.integral_rpow_mul_exp_neg_mul_Ioi ha hA)
    rw [one_div A, Real.inv_rpow hA.le, ← Real.rpow_neg hA.le] at h
    simpa only [one_div] using h
  rw [hint, ← Real.Gamma_one_half_eq, ← gamma_mul_choose_div_gamma_eq_transseriesCoeff k]; ring

/-- Repaired Gamma-function term integral for the perturbative series: including the $\sqrt{A}$
factor in $\sqrt{A/\pi}$ cancels $A^{-1/2}$ to yield $a_0(k) A^{-k}$. -/
theorem gamma_laplace_term_eq {A : ℝ} (hA : 0 < A) (k : ℕ) :
    Real.sqrt (A / Real.pi) *
        (Ring.choose ((1 : ℝ) / 2 + k - 1) k *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-A * s) * s ^ ((k : ℝ) - 1 / 2)) =
      transseriesCoeff k * A ^ (-(k : ℝ)) := by
  rw [Real.sqrt_div hA.le, div_eq_mul_inv, mul_assoc, gamma_laplace_term_inv_sqrt_pi_eq hA k,
    Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hA]
  congr 2; ring

/-- Counterexample at $A = 4, k = 0$ showing that without the $\sqrt{A}$ factor in
$\sqrt{A/\pi}$, $(\sqrt{\pi})^{-1} \binom{-1/2}{0} \int_0^\infty e^{-4s} s^{-1/2}\,ds = 1/2 \neq 1$.
-/
theorem gamma_laplace_term_lit_ne :
    (Real.sqrt Real.pi)⁻¹ *
        (Ring.choose ((1 : ℝ) / 2 + (0 : ℕ) - 1) 0 *
          ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(4 : ℝ) * s) * s ^ ((0 : ℝ) - 1 / 2)) ≠
      transseriesCoeff 0 * (4 : ℝ) ^ (-(0 : ℝ)) := by
  rw [show (0 : ℝ) - 1 / 2 = ((0 : ℕ) : ℝ) - 1 / 2 by simp,
    gamma_laplace_term_inv_sqrt_pi_eq (by norm_num) 0, transseriesCoeff_zero, one_mul, one_mul]
  have h4 : (4 : ℝ) ^ (-(((0 : ℕ) : ℝ) + 1 / 2)) = 1 / 2 := by
    rw [Nat.cast_zero, zero_add, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
  rw [h4]; norm_num

/-- For every nonzero $z \in \mathbb{R}$, the alternating non-perturbative series
$\sum_{k=0}^\infty (-1)^k a_0(k) z^k$ diverges. -/
theorem not_summable_alternating_transseriesCoeff_mul_pow {z : ℝ} (hz : z ≠ 0) :
    ¬ Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k * transseriesCoeff k * z ^ k) := by
  have hfun : (fun k : ℕ ↦ (-1 : ℝ) ^ k * transseriesCoeff k * z ^ k) =
      fun k : ℕ ↦ transseriesCoeff k * (-z) ^ k := funext fun k ↦ by
    rw [show (-z : ℝ) = (-1 : ℝ) * z by ring, mul_pow]; ring
  rw [hfun]; exact not_summable_transseriesCoeff_mul_pow (neg_ne_zero.mpr hz)

/-- Two-saddle transseries combination
$\sigma_0 Z_{\mathrm{thimble}}(A) + \sigma_1 Z_{\mathrm{np}}(A)$ admits the all-orders Poincaré
expansion $\sum_{k=0}^\infty \sigma_0 a_0(k) A^{-k}$ as $A \to +\infty$ (the non-perturbative
saddle being exponentially suppressed beyond all powers). -/
theorem transseries_two_saddle_poincare (σ₀ σ₁ : ℝ) :
    Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop (fun k (A : ℝ) ↦ A ^ (-(k : ℝ)))
      (fun A ↦ σ₀ * usualPerturbativeThimbleIntegral A + σ₁ * npThimbleIntegral A)
      (fun k ↦ σ₀ * transseriesCoeff k) := by
  have h0 := usualPerturbativeThimbleIntegral_hasAllOrdersPoincareExpansion.const_smul σ₀
  have hnp0 := npThimbleIntegral_hasAllOrdersPoincareExpansion 0
  rw [Asymptotics.hasPoincareExpansion_zero] at hnp0
  have h1 : Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop
      (fun k (A : ℝ) ↦ A ^ (-(k : ℝ))) (fun A ↦ σ₁ * npThimbleIntegral A) 0 := by
    intro N; rw [Asymptotics.hasPoincareExpansion_iff]
    have hexp : (fun A : ℝ ↦ Real.exp (-A)) =O[atTop] (fun A : ℝ ↦ A ^ (-(N : ℝ))) := by
      simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop one_pos (-(N : ℝ))).isBigO
    have hprod : (fun A : ℝ ↦ σ₁ * npThimbleIntegral A) =O[atTop]
        (fun A : ℝ ↦ A ^ (-(N : ℝ))) := by
      refine ((hexp.mul hnp0).const_smul_left σ₁).congr' ?_
        (Eventually.of_forall fun A ↦ by simp [neg_zero, Real.rpow_zero])
      filter_upwards with A; simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc (Real.exp (-A)), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    simpa using hprod
  simpa using h0.add h1

/-- All-orders Poincaré expansion of the deformed non-perturbative saddle factor
$\mathrm{e}^{A(\delta, g^2)} Z_{\mathrm{np}}(A(\delta, g^2))$ as $g \to 0^+$ for $|\delta| < 1$. -/
theorem npThimbleIntegral_deformed_hasAllOrdersPoincareExpansion {δ : ℝ} (hδ : |δ| < 1) :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k (g : ℝ) ↦ (effectiveCouplingInv δ g) ^ (-(k : ℝ)))
      (fun g ↦ Real.exp (effectiveCouplingInv δ g) * npThimbleIntegral (effectiveCouplingInv δ g))
      (fun k ↦ (-1 : ℝ) ^ k * transseriesCoeff k) := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hth := npThimbleIntegral_hasAllOrdersPoincareExpansion N
  rw [Asymptotics.hasPoincareExpansion_iff] at hth
  exact hth.comp_tendsto (tendsto_effectiveCouplingInv hδ)

/-- At $\delta = 0$, the deformed non-perturbative thimble integral reduces to
`npThimbleIntegral ((g ^ 2)⁻¹)`. -/
theorem npThimbleIntegral_deformed_zero (g : ℝ) :
    npThimbleIntegral (effectiveCouplingInv 0 g) = npThimbleIntegral ((g ^ 2)⁻¹) := by
  simp [effectiveCouplingInv_apply]

/-- Two-saddle undeformed transseries combination
$\sigma_0 Z_U(g) + \sigma_1 Z_{\mathrm{np}}(g^{-2})$ admits the all-orders Poincaré expansion
$\sum_{k=0}^\infty \sigma_0 a_0(k) g^{2k}$ as $g \to 0^+$. -/
theorem usualTransseries_two_saddle_poincare (σ₀ σ₁ : ℝ) :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (g : ℝ) ↦ g ^ (2 * k))
      (fun g ↦ σ₀ * usualPartitionIntegral g + σ₁ * npThimbleIntegral ((g ^ 2)⁻¹))
      (fun k ↦ σ₀ * transseriesCoeff k) := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hts := transseries_two_saddle_poincare σ₀ σ₁ N
  rw [Asymptotics.hasPoincareExpansion_iff] at hts
  have hr : ∀ g : ℝ, ∀ k : ℕ, ((g ^ 2)⁻¹) ^ (-(k : ℝ)) = g ^ (2 * k) := fun g k ↦ by
    rw [Real.inv_rpow (sq_nonneg g), Real.rpow_neg (sq_nonneg g), inv_inv, Real.rpow_natCast,
      ← pow_mul]
  refine (hts.comp_tendsto tendsto_sq_inv_nhdsGT_zero).congr' ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with g (hg : 0 < g)
    dsimp only [Function.comp_apply]; rw [usualPartitionIntegral_eq_pertThimble hg]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hr g k]
  · filter_upwards [eventually_mem_nhdsWithin] with g _
    dsimp only [Function.comp_apply]; exact hr g N

/-- Two-saddle deformed transseries combination
$\sigma_0 Z(\delta, g) + \sigma_1 Z_{\mathrm{np}}(A(\delta, g^2))$ for $|\delta| < 1$ admits the
all-orders Poincaré expansion $\sum_{k=0}^\infty \sigma_0 a_0(k) A(\delta, g^2)^{-k}$ as
$g \to 0^+$. -/
theorem deformedTransseries_two_saddle_poincare {δ : ℝ} (hδ : |δ| < 1) (σ₀ σ₁ : ℝ) :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k (g : ℝ) ↦ (effectiveCouplingInv δ g) ^ (-(k : ℝ)))
      (fun g ↦
        σ₀ * deformedPartitionIntegral δ g +
          σ₁ * npThimbleIntegral (effectiveCouplingInv δ g))
      (fun k ↦ σ₀ * transseriesCoeff k) := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hts := transseries_two_saddle_poincare σ₀ σ₁ N
  rw [Asymptotics.hasPoincareExpansion_iff] at hts
  refine (hts.comp_tendsto (tendsto_effectiveCouplingInv hδ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with g (hg : 0 < g)
  dsimp only [Function.comp_apply]; rw [deformedPartitionIntegral_eq_pertThimble hg hδ]

/-- Complex-coefficient two-saddle transseries combination
$\sigma_0 Z_{\mathrm{thimble}}(A) + \sigma_1 Z_{\mathrm{np}}(A)$
($\sigma_0, \sigma_1 \in \mathbb{C}$) admits the all-orders Poincaré expansion
$\sum_{k=0}^\infty \sigma_0 a_0(k) A^{-k}$ as $A \to +\infty$. -/
theorem transseries_two_saddle_poincareℂ (σ₀ σ₁ : ℂ) :
    Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop (fun k (A : ℝ) ↦ A ^ (-(k : ℝ)))
      (fun A ↦ σ₀ * (usualPerturbativeThimbleIntegral A : ℂ) + σ₁ * (npThimbleIntegral A : ℂ))
      (fun k ↦ σ₀ * (transseriesCoeff k : ℂ)) := by
  have h0 : Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop
      (fun k (A : ℝ) ↦ A ^ (-(k : ℝ)))
      (fun A ↦ σ₀ * (usualPerturbativeThimbleIntegral A : ℂ))
      (fun k ↦ σ₀ * (transseriesCoeff k : ℂ)) := by
    intro N; rw [Asymptotics.hasPoincareExpansion_iff]
    have h := usualPerturbativeThimbleIntegral_hasAllOrdersPoincareExpansion N
    rw [Asymptotics.hasPoincareExpansion_iff] at h
    obtain ⟨C, hC⟩ := h.bound
    refine Asymptotics.IsBigO.of_bound (‖σ₀‖ * C) ?_
    filter_upwards [hC] with A hA
    have hsum : (∑ k ∈ Finset.range N, (A ^ (-(k : ℝ))) • (σ₀ * (transseriesCoeff k : ℂ))) =
        σ₀ * ((∑ k ∈ Finset.range N, (A ^ (-(k : ℝ))) • transseriesCoeff k : ℝ) : ℂ) := by
      simp only [Complex.real_smul, smul_eq_mul]; push_cast
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, ← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
    calc ‖σ₀‖ * ‖usualPerturbativeThimbleIntegral A -
            ∑ k ∈ Finset.range N, (A ^ (-(k : ℝ))) • transseriesCoeff k‖
        ≤ ‖σ₀‖ * (C * ‖A ^ (-(N : ℝ))‖) :=
          mul_le_mul_of_nonneg_left hA (norm_nonneg σ₀)
      _ = (‖σ₀‖ * C) * ‖A ^ (-(N : ℝ))‖ := by ring
  have hnp0 := npThimbleIntegral_hasAllOrdersPoincareExpansion 0
  rw [Asymptotics.hasPoincareExpansion_zero] at hnp0
  have h1 : Asymptotics.HasAllOrdersPoincareExpansion Filter.atTop
      (fun k (A : ℝ) ↦ A ^ (-(k : ℝ))) (fun A ↦ σ₁ * (npThimbleIntegral A : ℂ)) 0 := by
    intro N; rw [Asymptotics.hasPoincareExpansion_iff]
    have hexp : (fun A : ℝ ↦ Real.exp (-A)) =O[atTop] (fun A : ℝ ↦ A ^ (-(N : ℝ))) := by
      simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop one_pos (-(N : ℝ))).isBigO
    have hprod : (fun A : ℝ ↦ Real.exp (-A) * (Real.exp A * npThimbleIntegral A)) =O[atTop]
        (fun A : ℝ ↦ A ^ (-(N : ℝ))) := by
      simpa [Pi.smul_apply, smul_eq_mul] using
        (hexp.mul hnp0).congr' EventuallyEq.rfl (Eventually.of_forall fun A ↦ by
          simp [neg_zero, Real.rpow_zero])
    obtain ⟨C, hC⟩ := hprod.bound
    refine Asymptotics.IsBigO.of_bound (‖σ₁‖ * C) ?_
    filter_upwards [hC] with A hA
    have hrew : Real.exp (-A) * (Real.exp A * npThimbleIntegral A) = npThimbleIntegral A := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hrew] at hA
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero, norm_mul,
      Complex.norm_real]
    calc ‖σ₁‖ * ‖npThimbleIntegral A‖ ≤ ‖σ₁‖ * (C * ‖A ^ (-(N : ℝ))‖) :=
          mul_le_mul_of_nonneg_left hA (norm_nonneg σ₁)
      _ = (‖σ₁‖ * C) * ‖A ^ (-(N : ℝ))‖ := by ring
  simpa using h0.add h1

/-- Complex-Stokes-constant undeformed transseries combination
$\sigma_0 Z_U(g) + \sigma_1 Z_{\mathrm{np}}(g^{-2})$ ($\sigma_0, \sigma_1 \in \mathbb{C}$, e.g.
$\sigma_0 = 1$, $\sigma_1 = \mp i$ in Eq. (8)) admits the all-orders Poincaré expansion
$\sum_{k=0}^\infty \sigma_0 a_0(k) g^{2k}$ as $g \to 0^+$. -/
theorem usualTransseries_two_saddle_poincareℂ (σ₀ σ₁ : ℂ) :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (g : ℝ) ↦ g ^ (2 * k))
      (fun g ↦
        σ₀ * (usualPartitionIntegral g : ℂ) + σ₁ * (npThimbleIntegral ((g ^ 2)⁻¹) : ℂ))
      (fun k ↦ σ₀ * (transseriesCoeff k : ℂ)) := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hts := transseries_two_saddle_poincareℂ σ₀ σ₁ N
  rw [Asymptotics.hasPoincareExpansion_iff] at hts
  have hr : ∀ g : ℝ, ∀ k : ℕ, ((g ^ 2)⁻¹) ^ (-(k : ℝ)) = g ^ (2 * k) := fun g k ↦ by
    rw [Real.inv_rpow (sq_nonneg g), Real.rpow_neg (sq_nonneg g), inv_inv, Real.rpow_natCast,
      ← pow_mul]
  refine (hts.comp_tendsto tendsto_sq_inv_nhdsGT_zero).congr' ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with g (hg : 0 < g)
    dsimp only [Function.comp_apply]; rw [usualPartitionIntegral_eq_pertThimble hg]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hr g k]
  · filter_upwards [eventually_mem_nhdsWithin] with g _
    dsimp only [Function.comp_apply]; exact hr g N

/-- Complex-Stokes-constant deformed transseries combination
$\sigma_0 Z(\delta, g) + \sigma_1 Z_{\mathrm{np}}(A(\delta, g^2))$
($\sigma_0, \sigma_1 \in \mathbb{C}$, e.g. $\sigma_0 = 1$, $\sigma_1 = \mp i$ in Eq. (26)) for
$|\delta| < 1$ admits the all-orders Poincaré expansion
$\sum_{k=0}^\infty \sigma_0 a_0(k) A(\delta, g^2)^{-k}$ as $g \to 0^+$. -/
theorem deformedTransseries_two_saddle_poincareℂ {δ : ℝ} (hδ : |δ| < 1) (σ₀ σ₁ : ℂ) :
    Asymptotics.HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k (g : ℝ) ↦ (effectiveCouplingInv δ g) ^ (-(k : ℝ)))
      (fun g ↦
        σ₀ * (deformedPartitionIntegral δ g : ℂ) +
          σ₁ * (npThimbleIntegral (effectiveCouplingInv δ g) : ℂ))
      (fun k ↦ σ₀ * (transseriesCoeff k : ℂ)) := by
  intro N; rw [Asymptotics.hasPoincareExpansion_iff]
  have hts := transseries_two_saddle_poincareℂ σ₀ σ₁ N
  rw [Asymptotics.hasPoincareExpansion_iff] at hts
  refine (hts.comp_tendsto (tendsto_effectiveCouplingInv hδ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with g (hg : 0 < g)
  dsimp only [Function.comp_apply]; rw [deformedPartitionIntegral_eq_pertThimble hg hδ]

end Papers.arxiv_2207_14407
