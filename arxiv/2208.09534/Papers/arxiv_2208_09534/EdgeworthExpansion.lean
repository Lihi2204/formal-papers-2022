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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2208_09534.SaddlePoint
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# Chebyshev–Hermite Fourier Inversion and Central Edgeworth Expansion

Chebyshev–Hermite Gaussian Fourier-inversion identities and central-frequency Edgeworth integral
bounds for Section 1 and Section 8 of S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's
local limit theorem, its refinement, and related results* (`arXiv:2208.09534v2`), under standard
Lean axioms.

## Main declarations

- `firstCumulantEdgeworth`, `firstCumulantEdgeworth_def`,
  `firstCumulantEdgeworth_sub_div_gaussianPDFReal`, `firstCumulantEdgeworth_id_map`:
  first-nonzero-cumulant Chebyshev–Edgeworth correction $\varphi_{m,n}(x)$.
- `iteratedDeriv_gaussianPDFReal_std`, `fourierIntegral_hermite_gaussian_complex`,
  `fourierIntegral_hermite_gaussian`, `abs_eval_hermiteℝ_mul_gaussianPDFReal_le`: Rodrigues formula
  and Gaussian Fourier inversion for `TauCeti.hermiteℝ m`.
- `charFun_map_eq_cexp_complexCGF`, `exists_central_edgeworth_intervalIntegral_bound`,
  `exists_central_edgeworth_rel_error_le_of_abs_le`: uniform $O(n^{-(m-1)/2})$ central Fourier
  Edgeworth bound and $O(n^{-(m-2)/2})$ compact-interval relative error.
- `exists_rademacher_central_edgeworth_witness`: Rademacher witness ($m = 4$, $\gamma_4 = -2$).

## Source correspondence

- `main.tex`, Section 1 (`Equation (1.1)`, lines 149–158) and
  Section 8 (`Proof of Corollary 1.3`, lines 1766–1783): `firstCumulantEdgeworth`,
  `fourierIntegral_hermite_gaussian`, `exists_central_edgeworth_intervalIntegral_bound`
  (lines 1769–1776), and `exists_central_edgeworth_rel_error_le_of_abs_le` (lines 1777–1783).

## Formalization Notes

None.
-/

public section

open Asymptotics Complex Filter Function MeasureTheory Metric Polynomial Real Set
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

namespace Papers.arxiv_2208_09534

open ProbabilityTheory

/-! ### First-nonzero-cumulant Chebyshev–Edgeworth correction -/

section FirstCumulantEdgeworth

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- First-nonzero-cumulant Chebyshev–Edgeworth density approximation
$\varphi_{m,n}(x) = \varphi(x) + \frac{\gamma_m}{m!} H_m(x)\varphi(x) n^{-(m-2)/2}$, where
$\varphi$ is `ProbabilityTheory.gaussianPDFReal 0 1`, $\gamma_m$ is `ProbabilityTheory.cumulant`,
and $H_m$ is `TauCeti.hermiteℝ m`. -/
noncomputable def firstCumulantEdgeworth (X : Ω → ℝ) (μ : Measure Ω) (m n : ℕ) (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x + cumulant X m μ / (m.factorial : ℝ) * (TauCeti.hermiteℝ m).eval x *
    gaussianPDFReal 0 1 x * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2))

/-- Definitional unfolding of `firstCumulantEdgeworth`. -/
theorem firstCumulantEdgeworth_def (X : Ω → ℝ) (μ : Measure Ω) (m n : ℕ) (x : ℝ) :
    firstCumulantEdgeworth X μ m n x = gaussianPDFReal 0 1 x + cumulant X m μ / (m.factorial : ℝ) *
      (TauCeti.hermiteℝ m).eval x * gaussianPDFReal 0 1 x *
      (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) := by rfl

/-- Relative deviation from `gaussianPDFReal 0 1` as a polynomial multiple of $n^{-(m-2)/2}$. -/
theorem firstCumulantEdgeworth_sub_div_gaussianPDFReal (X : Ω → ℝ) (μ : Measure Ω) (m n : ℕ)
    (x : ℝ) : (firstCumulantEdgeworth X μ m n x - gaussianPDFReal 0 1 x) / gaussianPDFReal 0 1 x =
      cumulant X m μ / (m.factorial : ℝ) * (TauCeti.hermiteℝ m).eval x *
        (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) := by
  have hpos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [firstCumulantEdgeworth_def]; field_simp [hpos.ne']; ring

/-- Pushforward invariance of `firstCumulantEdgeworth` under `μ.map X`. -/
theorem firstCumulantEdgeworth_id_map {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ)
    (m n : ℕ) : firstCumulantEdgeworth id (μ.map X) m n = firstCumulantEdgeworth X μ m n := by
  ext x; simp only [firstCumulantEdgeworth_def, cumulant_id_map hX m]

end FirstCumulantEdgeworth

/-! ### Rodrigues formula and Fourier inversion for Chebyshev–Hermite polynomials -/

private lemma gaussianPDFReal_std_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [gaussianPDFReal_def]; simp [neg_div]

private lemma contDiff_gaussianPDFReal_std :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (gaussianPDFReal 0 1) := by
  rw [funext gaussianPDFReal_std_eq]; fun_prop

private lemma norm_cexp_neg_I_mul_mul (t x : ℝ) :
    ‖Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp, show (-(Complex.I * (t : ℂ) * (x : ℂ))).re = 0 by simp [mul_assoc],
    Real.exp_zero]

private lemma norm_cexp_neg_sq_div_two (t : ℝ) :
    ‖Complex.exp (-(t : ℂ) ^ 2 / 2)‖ = Real.exp (-t ^ 2 / 2) := by
  rw [Complex.norm_exp, show -(t : ℂ) ^ 2 / 2 = ((-t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

private lemma integrable_abs_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-b * t ^ 2)) := by
  refine ((integrable_rpow_mul_exp_neg_mul_sq hb
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))).norm).congr
    (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [Real.rpow_natCast, norm_mul, Real.norm_eq_abs, abs_pow,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma integrable_abs_pow_mul_exp_neg_sq_div_two (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-t ^ 2 / 2)) := by
  simpa [neg_div, div_eq_inv_mul] using
    integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) k

private lemma eval_hermiteℝ_zero (x : ℝ) : (TauCeti.hermiteℝ 0).eval x = 1 := by
  rw [TauCeti.eval_hermiteℝ, Polynomial.hermite_zero, C_1, map_one]

private noncomputable abbrev hermiteFourierIntegrand (m : ℕ) (x t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * (Complex.I * (t : ℂ)) ^ m *
    Complex.exp (-(t : ℂ) ^ 2 / 2)

private lemma norm_hermiteFourierIntegrand (m : ℕ) (x t : ℝ) :
    ‖hermiteFourierIntegrand m x t‖ = |t| ^ m * Real.exp (-t ^ 2 / 2) := by
  dsimp only [hermiteFourierIntegrand]
  rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_mul, one_mul, norm_pow, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_sq_div_two]

private lemma integrable_hermiteFourierIntegrand (m : ℕ) (x : ℝ) :
    Integrable (hermiteFourierIntegrand m x) :=
  (integrable_abs_pow_mul_exp_neg_sq_div_two m).mono'
    (by fun_prop : Continuous (hermiteFourierIntegrand m x)).aestronglyMeasurable
    (ae_of_all _ fun t ↦ (norm_hermiteFourierIntegrand m x t).le)

private lemma hasDerivAt_hermiteFourierIntegrand (m : ℕ) (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ hermiteFourierIntegrand m y t)
      (-hermiteFourierIntegrand (m + 1) x t) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -(Complex.I * (t : ℂ) * (y : ℂ)))
      (-(Complex.I * (t : ℂ))) x := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul
        (Complex.I * (t : ℂ))).fun_neg).congr_deriv (by simp)
  refine ((hlin.cexp.mul_const ((Complex.I * (t : ℂ)) ^ m)).mul_const
    (Complex.exp (-(t : ℂ) ^ 2 / 2))).congr_deriv ?_
  dsimp only [hermiteFourierIntegrand]; rw [pow_succ]; ring

/-- Rodrigues' derivative formula for the standard Gaussian density: for all $m \in \mathbb{N}$
and $x \in \mathbb{R}$, the $m$-th derivative of `ProbabilityTheory.gaussianPDFReal 0 1` at $x$
equals $(-1)^m H_m(x) \varphi(x)$, where $H_m$ is `TauCeti.hermiteℝ m`. -/
theorem iteratedDeriv_gaussianPDFReal_std (m : ℕ) (x : ℝ) :
    iteratedDeriv m (gaussianPDFReal 0 1) x =
      (-1 : ℝ) ^ m * (TauCeti.hermiteℝ m).eval x * gaussianPDFReal 0 1 x := by
  rw [funext gaussianPDFReal_std_eq, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
    Polynomial.deriv_gaussian_eq_hermite_mul_gaussian, TauCeti.eval_hermiteℝ]; ring

private lemma integral_hermiteFourierIntegrand_eq_iteratedDeriv (m : ℕ) :
    ∀ x : ℝ, ∫ t : ℝ, hermiteFourierIntegrand m x t =
      ((2 * Real.pi * (-1 : ℝ) ^ m * iteratedDeriv m (gaussianPDFReal 0 1) x : ℝ) : ℂ) := by
  induction m with
  | zero =>
    intro x
    have hfg := fourierIntegral_gaussian (b := (1 / 2 : ℂ)) (by norm_num) (-(x : ℂ))
    have hlhs : (∫ t : ℝ, hermiteFourierIntegrand 0 x t) = ∫ t : ℝ,
        Complex.exp (Complex.I * -(x : ℂ) * (t : ℂ)) * Complex.exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2) :=
      integral_congr_ae (ae_of_all _ fun t ↦ by dsimp only [hermiteFourierIntegrand]; ring_nf)
    have hsqrt : (((2 * Real.pi : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi)]
    rw [hlhs, hfg, iteratedDeriv_zero, gaussianPDFReal_std_eq,
      show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show -(-(x : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ)) = ((-(x ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      hsqrt, ← Complex.ofReal_exp, ← Complex.ofReal_mul]; congr 1
    have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    calc Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by field_simp [hpos.ne']
      _ = 2 * Real.pi * (-1 : ℝ) ^ 0 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by
          rw [Real.mul_self_sqrt (by positivity)]; ring
  | succ m ih =>
    intro x
    have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (x₀ := x) (μ := volume) (F := fun y t ↦ hermiteFourierIntegrand m y t)
      (F' := fun y t ↦ -hermiteFourierIntegrand (m + 1) y t)
      (bound := fun t ↦ |t| ^ (m + 1) * Real.exp (-t ^ 2 / 2)) Filter.univ_mem
      (Eventually.of_forall fun y ↦ (integrable_hermiteFourierIntegrand m y).aestronglyMeasurable)
      (integrable_hermiteFourierIntegrand m x)
      (integrable_hermiteFourierIntegrand (m + 1) x).neg.aestronglyMeasurable
      (ae_of_all _ fun t _ _ ↦ by rw [norm_neg, norm_hermiteFourierIntegrand])
      (integrable_abs_pow_mul_exp_neg_sq_div_two (m + 1))
      (ae_of_all _ fun t y _ ↦ hasDerivAt_hermiteFourierIntegrand m t y)
    have hd_lhs : HasDerivAt (fun y : ℝ ↦ ∫ t : ℝ, hermiteFourierIntegrand m y t)
        (-(∫ t : ℝ, hermiteFourierIntegrand (m + 1) x t)) x := by
      simpa [integral_neg] using hparam.2
    have hd_real : HasDerivAt (iteratedDeriv m (gaussianPDFReal 0 1))
        (iteratedDeriv (m + 1) (gaussianPDFReal 0 1) x) x := by
      rw [iteratedDeriv_succ]; exact (contDiff_gaussianPDFReal_std.differentiable_iteratedDeriv m
        (WithTop.coe_lt_top (m : ℕ∞))).differentiableAt.hasDerivAt
    have heq := (hd_lhs.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (ih y).symm)).unique
      ((hd_real.const_mul (2 * Real.pi * (-1 : ℝ) ^ m)).ofReal_comp)
    rw [← neg_neg (∫ t : ℝ, _), heq]; push_cast; ring

/-- Complex Gaussian Fourier-inversion identity for Chebyshev–Hermite polynomials: for all
$m \in \mathbb{N}$ and $x \in \mathbb{R}$,
$(2\pi)^{-1} \int_{\mathbb{R}} e^{-i t x} (i t)^m e^{-t^2 / 2}\,dt = H_m(x)\varphi(x)$ in
$\mathbb{C}$. -/
theorem fourierIntegral_hermite_gaussian_complex (m : ℕ) (x : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
        (Complex.I * (t : ℂ)) ^ m * Complex.exp (-(t : ℂ) ^ 2 / 2)) =
      (((TauCeti.hermiteℝ m).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) := by
  rw [integral_hermiteFourierIntegrand_eq_iteratedDeriv m x, iteratedDeriv_gaussianPDFReal_std m x]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [show 2 * Real.pi * (-1 : ℝ) ^ m *
      ((-1 : ℝ) ^ m * (TauCeti.hermiteℝ m).eval x * gaussianPDFReal 0 1 x) =
      2 * Real.pi * ((TauCeti.hermiteℝ m).eval x * gaussianPDFReal 0 1 x) by
    linear_combination 2 * Real.pi * (TauCeti.hermiteℝ m).eval x * gaussianPDFReal 0 1 x * hsign]
  push_cast; field_simp [hpi]

/-- Real-part Gaussian Fourier-inversion identity for Chebyshev–Hermite polynomials: for all
$m \in \mathbb{N}$ and $x \in \mathbb{R}$,
$(2\pi)^{-1} \mathrm{Re} \int_{\mathbb{R}} e^{-i t x} (i t)^m e^{-t^2 / 2}\,dt = H_m(x)\varphi(x)$.
-/
theorem fourierIntegral_hermite_gaussian (m : ℕ) (x : ℝ) :
    (2 * Real.pi)⁻¹ * (∫ t : ℝ, Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
        (Complex.I * (t : ℂ)) ^ m * Complex.exp (-(t : ℂ) ^ 2 / 2)).re =
      (TauCeti.hermiteℝ m).eval x * gaussianPDFReal 0 1 x := by
  have hc := congrArg Complex.re (fourierIntegral_hermite_gaussian_complex m x)
  rwa [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.ofReal_re] at hc

/-- Uniform global upper bound on $|H_m(x)\varphi(x)|$ across all $x \in \mathbb{R}$. -/
theorem abs_eval_hermiteℝ_mul_gaussianPDFReal_le (m : ℕ) (x : ℝ) :
    |(TauCeti.hermiteℝ m).eval x * gaussianPDFReal 0 1 x| ≤
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, |t| ^ m * Real.exp (-t ^ 2 / 2) := by
  rw [← fourierIntegral_hermite_gaussian m x, abs_mul,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))]; gcongr
  exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (ae_of_all _ fun t ↦ norm_hermiteFourierIntegrand m x t)))

/-! ### Central-frequency Edgeworth integral approximation -/

private lemma norm_cexp_add_sub_one_add_le {a e : ℂ} (ha : ‖a‖ ≤ 1 / 2) (he : ‖e‖ ≤ 1 / 2) :
    ‖Complex.exp (a + e) - (1 + a)‖ ≤ 2 * ‖a‖ ^ 2 + 3 * ‖e‖ := by
  set w := a + e
  have hexp := Complex.norm_exp_sub_one_sub_id_le ((norm_add_le a e).trans (by linarith) : ‖w‖ ≤ 1)
  have htri : ‖Complex.exp w - (1 + a)‖ ≤ ‖w‖ ^ 2 + ‖e‖ := by
    rw [show Complex.exp w - (1 + a) = (Complex.exp w - 1 - w) + e by dsimp only [w]; ring]
    linarith [norm_add_le (Complex.exp w - 1 - w) e]
  nlinarith [pow_le_pow_left₀ (norm_nonneg w) (norm_add_le a e) 2, sq_nonneg (‖a‖ - ‖e‖),
    norm_nonneg e]

private lemma rpow_scale_cumulant {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ ^ m) = (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) m,
    ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
  nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1; ring

private lemma rpow_scale_remainder {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n : ℝ) * ((Real.sqrt (n : ℝ))⁻¹ ^ (m + 1)) = (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
  convert rpow_scale_cumulant hn (m + 1) using 2; push_cast; ring

private noncomputable def edgeworthCutoff (m n : ℕ) : ℝ :=
  Real.sqrt (5 * (m : ℝ) * Real.log (n : ℝ))

private lemma edgeworthCutoff_nonneg (m n : ℕ) : 0 ≤ edgeworthCutoff m n := Real.sqrt_nonneg _

private lemma exp_neg_tenth_edgeworthCutoff_sq_le {m n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(1 / 10 : ℝ) * edgeworthCutoff m n ^ 2) ≤ (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [edgeworthCutoff, Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg hn1)),
    show -(1 / 10 : ℝ) * (5 * (m : ℝ) * Real.log (n : ℝ)) =
      Real.log (n : ℝ) * (-((m : ℝ) / 2)) by ring, ← Real.rpow_def_of_pos (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)

private lemma exists_threshold_edgeworthCutoff {m : ℕ} (hm : 3 ≤ m) {δ γc C₀ : ℝ}
    (hδ : 0 < δ) (hγc : 0 ≤ γc) (hC₀ : 0 < C₀) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → edgeworthCutoff m n ≤ δ * Real.sqrt n ∧
      γc * edgeworthCutoff m n ^ m * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) ≤ 1 / 2 ∧
      C₀ * edgeworthCutoff m n ^ (m + 1) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) ≤ 1 / 2 := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlo := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop (by positivity : 0 < 1 / (2 * (m : ℝ)))).def
      (by positivity : 0 < (5 * (m : ℝ))⁻¹))
  have ht0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ edgeworthCutoff m n ≤ δ * Real.sqrt n ∧
      γc * edgeworthCutoff m n ^ m * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) ≤ 1 / 2 ∧
      C₀ * edgeworthCutoff m n ^ (m + 1) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop 1, hlo, ht0.eventually (ge_mem_nhds hδ),
      (ht0.const_mul γc).eventually (ge_mem_nhds (by simp : γc * 0 < 1 / 2)),
      (ht0.const_mul C₀).eventually (ge_mem_nhds (by simp : C₀ * 0 < 1 / 2))]
      with n hn hlog hd ha he
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hcut : edgeworthCutoff m n ≤ (n : ℝ) ^ (1 / (4 * (m : ℝ))) := by
      rw [Real.norm_of_nonneg (Real.log_nonneg hn1),
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hlog
      have hm5 : (0 : ℝ) < 5 * (m : ℝ) := by positivity
      exact (Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hlog hm5.le).trans_eq
        (mul_inv_cancel_left₀ hm5.ne' _))).trans_eq
        (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring)
    have hrpow (k : ℕ) (e : ℝ) (hex : 1 / (4 * (m : ℝ)) * (k : ℝ) + e ≤ -(1 / 4 : ℝ)) :
        edgeworthCutoff m n ^ k * (n : ℝ) ^ e ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (edgeworthCutoff_nonneg m n) hcut k) (by positivity)).trans ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) k, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hex
    have h12 : 1 / (4 * (m : ℝ)) ≤ -(1 / 4 : ℝ) + 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    refine ⟨hn, (hcut.trans (Real.rpow_le_rpow_of_exponent_le hn1 h12)).trans
      (by rw [Real.rpow_add hn_pos, ← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)), ?_, ?_⟩
    · rw [mul_assoc]; refine (mul_le_mul_of_nonneg_left (hrpow m _ ?_) hγc).trans ha
      have hc : 1 / (4 * (m : ℝ)) * (m : ℝ) = 1 / 4 := by field_simp [hm_pos.ne']
      linarith
    · rw [mul_assoc]; refine (mul_le_mul_of_nonneg_left (hrpow (m + 1) _ ?_) hC₀.le).trans he
      have h13 : 1 / (4 * (m : ℝ)) * ((m + 1 : ℕ) : ℝ) ≤ 1 / 3 := by
        push_cast; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
      linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  exact ⟨max N₀ 1, le_max_right _ _, fun n hn ↦ (hN₀ n ((le_max_left _ _).trans hn)).2⟩

private lemma setIntegral_tail_abs_pow_exp_le {b : ℝ} (hb : 1 / 5 ≤ b) (k m n : ℕ) (hn : 1 ≤ n)
    {s : Set ℝ} (hs_meas : MeasurableSet s) (hs : ∀ t ∈ s, edgeworthCutoff m n ≤ |t|) :
    ∫ t in s, |t| ^ k * Real.exp (-b * t ^ 2) ≤
      (∫ t : ℝ, |t| ^ k * Real.exp (-(1 / 10 : ℝ) * t ^ 2)) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
  set c := Real.exp (-(1 / 10 : ℝ) * edgeworthCutoff m n ^ 2)
  have hint10 := integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 10) k
  have hpt : ∀ t ∈ s, |t| ^ k * Real.exp (-b * t ^ 2) ≤
      c * (|t| ^ k * Real.exp (-(1 / 10 : ℝ) * t ^ 2)) := fun t ht ↦ by
    have hsq := (pow_le_pow_left₀ (edgeworthCutoff_nonneg m n) (hs t ht) 2).trans_eq (sq_abs t)
    have hexp : Real.exp (-b * t ^ 2) ≤ c * Real.exp (-(1 / 10 : ℝ) * t ^ 2) := by
      dsimp only [c]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
  calc ∫ t in s, |t| ^ k * Real.exp (-b * t ^ 2)
      ≤ c * ∫ t : ℝ, |t| ^ k * Real.exp (-(1 / 10 : ℝ) * t ^ 2) :=
        ((setIntegral_mono_on (integrable_abs_pow_mul_exp_neg_mul_sq (by linarith) k).integrableOn
          (hint10.const_mul c).integrableOn hs_meas hpt).trans_eq (integral_const_mul c _)).trans
          (mul_le_mul_of_nonneg_left (setIntegral_le_integral hint10
            (ae_of_all _ fun t ↦ by positivity)) (Real.exp_pos _).le)
    _ ≤ (∫ t : ℝ, |t| ^ k * Real.exp (-(1 / 10 : ℝ) * t ^ 2)) *
          (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (exp_neg_tenth_edgeworthCutoff_sq_le hn)
          (integral_nonneg fun t ↦ by positivity)

private noncomputable abbrev centralEdgeworthLargeConst (γc C₀ : ℝ) (m : ℕ) : ℝ :=
  (2 * Real.pi)⁻¹ * (2 * γc ^ 2 * (∫ t : ℝ, |t| ^ (2 * m) * Real.exp (-t ^ 2 / 2)) +
    3 * C₀ * (∫ t : ℝ, |t| ^ (m + 1) * Real.exp (-t ^ 2 / 2)) +
    2 * (∫ t : ℝ, |t| ^ 0 * Real.exp (-(1 / 10 : ℝ) * t ^ 2)) +
    γc * (∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 10 : ℝ) * t ^ 2)))

section MeasureHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {α : ℝ}

private noncomputable abbrev charFunFourierIntegrand (X : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x t : ℝ) :
    ℂ := Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun (μ.map X) (t / Real.sqrt n) ^ n

private noncomputable abbrev edgeworthCoeff (X : Ω → ℝ) (μ : Measure Ω) (m n : ℕ) : ℝ :=
  cumulant X m μ / (m.factorial : ℝ) * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2))

private noncomputable abbrev edgeworthFourierIntegrand (X : Ω → ℝ) (μ : Measure Ω) (m n : ℕ)
    (x t : ℝ) : ℂ :=
  hermiteFourierIntegrand 0 x t + (edgeworthCoeff X μ m n : ℂ) * hermiteFourierIntegrand m x t

private lemma integrable_edgeworthFourierIntegrand (m n : ℕ) (x : ℝ) :
    Integrable (edgeworthFourierIntegrand X μ m n x) :=
  (integrable_hermiteFourierIntegrand 0 x).add
    ((integrable_hermiteFourierIntegrand m x).const_mul _)

private lemma abs_edgeworthCoeff_le {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    |edgeworthCoeff X μ m n| ≤ |cumulant X m μ| / (m.factorial : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  rw [abs_mul, abs_div, Nat.abs_cast, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
  exact mul_le_of_le_one_right (by positivity)
    ((Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -(((m : ℝ) - 2) / 2) ≤ 0)).trans_eq
      (Real.rpow_zero _))

private lemma fourierIntegral_edgeworthFourierIntegrand_re (m n : ℕ) (x : ℝ) :
    (2 * Real.pi)⁻¹ * (∫ t : ℝ, edgeworthFourierIntegrand X μ m n x t).re =
      firstCumulantEdgeworth X μ m n x := by
  have hc : (2 * (Real.pi : ℂ))⁻¹ * (∫ t : ℝ, edgeworthFourierIntegrand X μ m n x t) =
      ((firstCumulantEdgeworth X μ m n x : ℝ) : ℂ) := by
    dsimp only [edgeworthFourierIntegrand]
    rw [integral_add (integrable_hermiteFourierIntegrand 0 x)
      ((integrable_hermiteFourierIntegrand m x).const_mul _), integral_const_mul, mul_add,
      show (2 * (Real.pi : ℂ))⁻¹ *
          ((edgeworthCoeff X μ m n : ℂ) * ∫ t : ℝ, hermiteFourierIntegrand m x t) =
        (edgeworthCoeff X μ m n : ℂ) *
          ((2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, hermiteFourierIntegrand m x t) by ring,
      fourierIntegral_hermite_gaussian_complex 0 x, fourierIntegral_hermite_gaussian_complex m x,
      eval_hermiteℝ_zero, one_mul, firstCumulantEdgeworth_def]
    dsimp only [edgeworthCoeff]; push_cast; ring
  have hre := congrArg Complex.re hc
  rwa [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.ofReal_re] at hre

variable [IsProbabilityMeasure μ]

private lemma continuous_charFunFourierIntegrand (n : ℕ) (x : ℝ) :
    Continuous (charFunFourierIntegrand X μ n x) :=
  (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ)))).mul
    (((MeasureTheory.continuous_charFun (μ := μ.map X)).comp (continuous_id.div_const _)).pow n)

/-- On $|u| \le \alpha / 2$, the characteristic function `charFun (μ.map X) u` equals
$\exp(K(i u))$ where $K$ is `complexCGF X μ`. -/
theorem charFun_map_eq_cexp_complexCGF (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) {u : ℝ} (hu : |u| ≤ α / 2) :
    charFun (μ.map X) u = Complex.exp (complexCGF X μ (Complex.I * (u : ℂ))) := by
  have hsub := norm_complexCharFun_sub_one_le hX hα hint hbound (z := (u : ℂ)) (by simpa using hu)
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; exact h
  have hlt1 : ‖complexCharFun X μ (u : ℂ) - 1‖ < 1 :=
    hsub.trans_lt ((div_lt_one (Real.exp_pos 1)).mpr (by linarith))
  have hne : complexMGF X μ (Complex.I * (u : ℂ)) ≠ 0 := by
    rw [← complexCharFun_def]; intro h0; rw [h0] at hlt1; norm_num at hlt1
  rw [← complexCharFun_ofReal hX u, complexCharFun_def, complexCGF_def, Complex.exp_log hne]

private lemma norm_charFunFourierIntegrand_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {δ : ℝ} (hδ_le : δ ≤ α ^ 3 / 16) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∀ t ∈ Set.Icc (-δ * Real.sqrt n) (δ * Real.sqrt n),
      ‖charFunFourierIntegrand X μ n x t‖ ≤ |t| ^ 0 * Real.exp (-(1 / 5 : ℝ) * t ^ 2) := by
  intro t ht; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hα3 : 0 < α ^ 3 := by positivity
  have hu : |t / Real.sqrt (n : ℝ)| ≤ α ^ 3 / 8 := by
    rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
    exact (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have h1 := norm_complexCharFun_le_exp_neg_sq_div_five hX hα hint hbound hmean hsq hu
    (y := 0) (by rw [abs_zero]; positivity)
  simp only [Complex.ofReal_zero, mul_zero, add_zero, complexCharFun_ofReal hX] at h1
  dsimp only [charFunFourierIntegrand]
  rw [norm_mul, norm_cexp_neg_I_mul_mul, one_mul, norm_pow, pow_zero, one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 n).trans_eq ?_
  rw [← Real.exp_nat_mul, div_pow, Real.sq_sqrt hn_pos.le]; congr 1; field_simp [hn_pos.ne']

private lemma pointwise_central_edgeworth_diff_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hα3_le : α ^ 3 ≤ α) {m : ℕ} (hm : 3 ≤ m)
    {δ C₀ : ℝ} (hδ_le : δ ≤ α ^ 3 / 16) (hC₀_pos : 0 < C₀)
    (hCGF_rem : ∀ z : ℂ, ‖z‖ ≤ δ →
      ‖complexCGF X μ z - (z ^ 2 / 2 + (cumulant X m μ : ℂ) / (m.factorial : ℂ) * z ^ m)‖ ≤
        C₀ * ‖z‖ ^ (m + 1))
    {n : ℕ} (hn : 1 ≤ n) (hcut_SR : edgeworthCutoff m n ≤ δ * Real.sqrt n)
    (hcut_a : |cumulant X m μ| / (m.factorial : ℝ) * edgeworthCutoff m n ^ m *
      (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) ≤ 1 / 2)
    (hcut_e : C₀ * edgeworthCutoff m n ^ (m + 1) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) ≤ 1 / 2)
    (x : ℝ) {t : ℝ} (ht_rn : |t| ≤ edgeworthCutoff m n) :
    ‖charFunFourierIntegrand X μ n x t - edgeworthFourierIntegrand X μ m n x t‖ ≤
      (2 * (|cumulant X m μ| / (m.factorial : ℝ)) ^ 2 * (|t| ^ (2 * m) * Real.exp (-t ^ 2 / 2)) +
        3 * C₀ * (|t| ^ (m + 1) * Real.exp (-t ^ 2 / 2))) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; have hn_pos : (0 : ℝ) < n := by linarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  set γc : ℝ := |cumulant X m μ| / (m.factorial : ℝ)
  set u : ℝ := t / Real.sqrt n; set z : ℂ := Complex.I * (u : ℂ)
  have hu_δ : |u| ≤ δ := by
    dsimp only [u]; rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
    exact ht_rn.trans hcut_SR
  set aTerm : ℂ := (edgeworthCoeff X μ m n : ℂ) * (Complex.I * (t : ℂ)) ^ m
  set eTerm : ℂ :=
    (n : ℂ) * (complexCGF X μ z - (z ^ 2 / 2 + (cumulant X m μ : ℂ) / (m.factorial : ℂ) * z ^ m))
  have hz2 : (n : ℂ) * (z ^ 2 / 2) = -(t : ℂ) ^ 2 / 2 := by
    have hsq_n : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hn_pos.le, Complex.ofReal_natCast]
    dsimp only [z, u]; push_cast; rw [mul_pow, Complex.I_sq, div_pow, hsq_n]
    field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
  have hzm : (n : ℂ) * ((cumulant X m μ : ℂ) / (m.factorial : ℂ) * z ^ m) = aTerm := by
    rw [show z = (Complex.I * (t : ℂ)) * (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) by
      dsimp only [z, u]; push_cast; ring, mul_pow, ← Complex.ofReal_pow]
    dsimp only [aTerm, edgeworthCoeff]; rw [← rpow_scale_cumulant hn m]; push_cast; ring
  have hg_diff : charFunFourierIntegrand X μ n x t - edgeworthFourierIntegrand X μ m n x t =
      Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
        (Complex.exp (aTerm + eTerm) - (1 + aTerm)) * Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    dsimp only [charFunFourierIntegrand, edgeworthFourierIntegrand, hermiteFourierIntegrand]
    change Complex.exp _ * charFun (μ.map X) u ^ n - _ = _
    rw [charFun_map_eq_cexp_complexCGF hX hα hint hbound (hu_δ.trans (hδ_le.trans (by linarith))),
      ← Complex.exp_nat_mul, show (n : ℂ) * complexCGF X μ z = (aTerm + eTerm) + (-(t : ℂ) ^ 2 / 2)
        by dsimp only [eTerm]; linear_combination hz2 + hzm, Complex.exp_add, pow_zero]
    dsimp only [aTerm]; ring
  have ha_norm : ‖aTerm‖ = γc * |t| ^ m * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) := by
    dsimp only [aTerm, edgeworthCoeff, γc]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast,
      abs_of_pos (Real.rpow_pos_of_pos hn_pos _), norm_pow, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]; ring
  have ha_half : ‖aTerm‖ ≤ 1 / 2 := ha_norm.le.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_rn m) (by positivity))
    (by positivity)).trans hcut_a)
  have he_norm : ‖eTerm‖ ≤ C₀ * |t| ^ (m + 1) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
    dsimp only [eTerm]; rw [norm_mul, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (hCGF_rem z (by dsimp [z]; simpa using hu_δ))
      (by positivity)).trans_eq ?_
    rw [show ‖z‖ = |t| * (Real.sqrt n)⁻¹ by
      dsimp only [z, u]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos hsqrt_pos, div_eq_mul_inv],
      mul_pow, ← rpow_scale_remainder hn m]; ring
  have he_half : ‖eTerm‖ ≤ 1 / 2 := he_norm.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht_rn (m + 1)) hC₀_pos.le)
    (by positivity)).trans hcut_e)
  have ha_sq_le : ‖aTerm‖ ^ 2 ≤ γc ^ 2 * |t| ^ (2 * m) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
    rw [ha_norm, mul_pow, mul_pow, ← pow_mul, mul_comm m 2, ← Real.rpow_natCast ((n : ℝ) ^ _) 2,
      ← Real.rpow_mul hn_pos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)) (by positivity)
  rw [hg_diff, norm_mul, norm_mul, norm_cexp_neg_I_mul_mul, one_mul, norm_cexp_neg_sq_div_two]
  have hlin : 2 * ‖aTerm‖ ^ 2 + 3 * ‖eTerm‖ ≤ (2 * γc ^ 2 * |t| ^ (2 * m) +
      3 * C₀ * |t| ^ (m + 1)) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by linarith
  exact (mul_le_mul_of_nonneg_right ((norm_cexp_add_sub_one_add_le ha_half he_half).trans hlin)
    (Real.exp_pos _).le).trans_eq (by ring)

private lemma central_edgeworth_large_n_bound {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) {δ C₀ : ℝ}
    (hC₀_pos : 0 < C₀) (hcut_SR : edgeworthCutoff m n ≤ δ * Real.sqrt n) (x : ℝ)
    (hpt_SR : ∀ t ∈ Set.Icc (-δ * Real.sqrt n) (δ * Real.sqrt n),
      ‖charFunFourierIntegrand X μ n x t‖ ≤ |t| ^ 0 * Real.exp (-(1 / 5 : ℝ) * t ^ 2))
    (hpt_in : ∀ t, |t| ≤ edgeworthCutoff m n →
      ‖charFunFourierIntegrand X μ n x t - edgeworthFourierIntegrand X μ m n x t‖ ≤
        (2 * (|cumulant X m μ| / (m.factorial : ℝ)) ^ 2 * (|t| ^ (2 * m) * Real.exp (-t ^ 2 / 2)) +
          3 * C₀ * (|t| ^ (m + 1) * Real.exp (-t ^ 2 / 2))) *
          (n : ℝ) ^ (-(((m : ℝ) - 1) / 2))) :
    |(2 * Real.pi)⁻¹ * (∫ t in Set.Icc (-δ * Real.sqrt n) (δ * Real.sqrt n),
        charFunFourierIntegrand X μ n x t).re - firstCumulantEdgeworth X μ m n x| ≤
      centralEdgeworthLargeConst (|cumulant X m μ| / (m.factorial : ℝ)) C₀ m *
        (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
  set γc := |cumulant X m μ| / (m.factorial : ℝ); have hγc_nn : 0 ≤ γc := by positivity
  set f := charFunFourierIntegrand X μ n x; set g := edgeworthFourierIntegrand X μ m n x
  set S_R : Set ℝ := Set.Icc (-δ * Real.sqrt n) (δ * Real.sqrt n)
  set S_in : Set ℝ := Set.Icc (-edgeworthCutoff m n) (edgeworthCutoff m n)
  have hS_sub : S_in ⊆ S_R := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hInt_SR : IntegrableOn f S_R := (continuous_charFunFourierIntegrand n x).integrableOn_Icc
  have hg_int : Integrable g := integrable_edgeworthFourierIntegrand m n x
  have hcut_compl : ∀ t ∈ S_inᶜ, edgeworthCutoff m n ≤ |t| := fun t ht ↦ by
    by_contra hlt; push Not at hlt; exact ht (abs_le.mp hlt.le)
  have hdiff_re : |(2 * Real.pi)⁻¹ * (∫ t in S_R, f t).re - firstCumulantEdgeworth X μ m n x| ≤
      (2 * Real.pi)⁻¹ * (‖∫ t in S_in, (f t - g t)‖ + ‖∫ t in S_R \ S_in, f t‖ +
        ‖∫ t in S_inᶜ, g t‖) := by
    rw [← fourierIntegral_edgeworthFourierIntegrand_re (X := X) (μ := μ) m n x, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))]; gcongr
    rw [← Complex.sub_re]; refine (Complex.abs_re_le_norm _).trans ?_
    have hSR_split : ∫ t in S_R, f t = (∫ t in S_in, f t) + ∫ t in S_R \ S_in, f t := by
      rw [← setIntegral_union disjoint_sdiff_self_right (measurableSet_Icc.diff measurableSet_Icc)
        (hInt_SR.mono_set hS_sub) (hInt_SR.mono_set Set.sdiff_subset),
        Set.union_sdiff_cancel hS_sub]
    rw [show (∫ t in S_R, f t) - ∫ t : ℝ, g t =
        ((∫ t in S_in, (f t - g t)) + ∫ t in S_R \ S_in, f t) - ∫ t in S_inᶜ, g t by
      rw [hSR_split, (integral_add_compl measurableSet_Icc hg_int (s := S_in)).symm,
        integral_sub (hInt_SR.mono_set hS_sub) hg_int.integrableOn]; ring]
    linarith [norm_sub_le ((∫ t in S_in, (f t - g t)) + ∫ t in S_R \ S_in, f t)
      (∫ t in S_inᶜ, g t), norm_add_le (∫ t in S_in, (f t - g t)) (∫ t in S_R \ S_in, f t)]
  have hBound_in : ‖∫ t in S_in, (f t - g t)‖ ≤
      (2 * γc ^ 2 * (∫ t : ℝ, |t| ^ (2 * m) * Real.exp (-t ^ 2 / 2)) +
        3 * C₀ * (∫ t : ℝ, |t| ^ (m + 1) * Real.exp (-t ^ 2 / 2))) *
        (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
    let domIn : ℝ → ℝ := fun t ↦ (2 * γc ^ 2 * (|t| ^ (2 * m) * Real.exp (-t ^ 2 / 2)) +
      3 * C₀ * (|t| ^ (m + 1) * Real.exp (-t ^ 2 / 2))) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2))
    have hdom_int : Integrable domIn :=
      (((integrable_abs_pow_mul_exp_neg_sq_div_two (2 * m)).const_mul (2 * γc ^ 2)).add
        ((integrable_abs_pow_mul_exp_neg_sq_div_two (m + 1)).const_mul (3 * C₀))).mul_const _
    refine ((norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      ((hInt_SR.mono_set hS_sub).sub hg_int.integrableOn).norm hdom_int.integrableOn
      measurableSet_Icc fun t ht ↦ hpt_in t (abs_le.mpr ht)).trans
      (setIntegral_le_integral hdom_int (ae_of_all _ fun t ↦ by dsimp [domIn]; positivity)))
      ).trans_eq ?_
    dsimp only [domIn]; rw [integral_mul_const, integral_add
      ((integrable_abs_pow_mul_exp_neg_sq_div_two (2 * m)).const_mul (2 * γc ^ 2))
      ((integrable_abs_pow_mul_exp_neg_sq_div_two (m + 1)).const_mul (3 * C₀)),
      integral_const_mul, integral_const_mul]
  have hBound_mid : ‖∫ t in S_R \ S_in, f t‖ ≤
      (∫ t : ℝ, |t| ^ 0 * Real.exp (-(1 / 10 : ℝ) * t ^ 2)) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
    have hs_meas : MeasurableSet (S_R \ S_in) := measurableSet_Icc.diff measurableSet_Icc
    exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (hInt_SR.mono_set Set.sdiff_subset).norm
      (integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num) 0).integrableOn hs_meas
      fun t ht ↦ hpt_SR t ht.1).trans
      (setIntegral_tail_abs_pow_exp_le le_rfl 0 m n hn hs_meas fun t ht ↦ hcut_compl t ht.2))
  have hBound_out : ‖∫ t in S_inᶜ, g t‖ ≤ ((∫ t : ℝ, |t| ^ 0 * Real.exp (-(1 / 10 : ℝ) * t ^ 2)) +
      γc * (∫ t : ℝ, |t| ^ m * Real.exp (-(1 / 10 : ℝ) * t ^ 2))) *
      (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
    have hs_meas : MeasurableSet (S_inᶜ) := measurableSet_Icc.compl
    have ha_le : |edgeworthCoeff X μ m n| ≤ γc := abs_edgeworthCoeff_le hm hn
    let domOut : ℝ → ℝ := fun t ↦ |t| ^ 0 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) +
      γc * (|t| ^ m * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
    have hdomOut_int : Integrable domOut :=
      (integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num) 0).add
        ((integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num) m).const_mul γc)
    have hle_int := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      hg_int.integrableOn.norm hdomOut_int.integrableOn hs_meas fun t _ ↦ by
        dsimp only [g, edgeworthFourierIntegrand, domOut]; refine (norm_add_le _ _).trans ?_
        rw [norm_hermiteFourierIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_hermiteFourierIntegrand, show -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring]; gcongr)
    dsimp only [domOut] at hle_int
    rw [integral_add (integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num) 0).integrableOn
      ((integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num) m).const_mul γc).integrableOn,
      integral_const_mul] at hle_int
    have ht0 := setIntegral_tail_abs_pow_exp_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)
      0 m n hn hs_meas hcut_compl
    have htm := setIntegral_tail_abs_pow_exp_le (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)
      m m n hn hs_meas hcut_compl
    linarith [mul_le_mul_of_nonneg_left htm hγc_nn]
  exact (hdiff_re.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))).trans_eq
    (mul_assoc _ _ _).symm

/-- Central-frequency Edgeworth interval-integral bound: under $\int X\,d\mu = 0$,
$\int X^2\,d\mu = 1$, $\int \exp(\alpha |X|)\,d\mu \le 2$ ($\alpha > 0$), and $\gamma_k = 0$ for
$3 \le k < m$ ($m \ge 3$), there exist $\delta \in (0, \alpha^3 / 16]$ and $C > 0$ such that for
every $n \ge 1$ and $x \in \mathbb{R}$,
$\left|(2\pi)^{-1} \mathrm{Re} \int_{-\delta\sqrt{n}}^{\delta\sqrt{n}} e^{-i t x}
\hat{\mu}(t / \sqrt{n})^n\,dt - \varphi_{m,n}(x)\right| \le C n^{-(m-1)/2}$. -/
theorem exists_central_edgeworth_intervalIntegral_bound (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) :
    ∃ δ > 0, δ ≤ α ^ 3 / 16 ∧ ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |(2 * Real.pi)⁻¹ * (∫ t in (-δ * Real.sqrt n)..(δ * Real.sqrt n),
          Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
            charFun (μ.map X) (t / Real.sqrt n) ^ n).re -
        firstCumulantEdgeworth X μ m n x| ≤ C * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
  have hα1 : α < 1 := lt_one_of_exp_abs_le_two hX hα hint hbound hsq
  have hα3_le : α ^ 3 ≤ α := by nlinarith [sq_nonneg α, show α ^ 2 ≤ 1 by nlinarith]
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    (isBigO_complexCGF_sub_cumulant hX hα hint hmean hsq hm hzero).exists_pos
  obtain ⟨r, hr_pos, hr_bound⟩ :=
    Metric.eventually_nhds_iff.mp (Asymptotics.isBigOWith_iff.mp hC₀)
  set δ : ℝ := min (α ^ 3 / 16) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hr_pos)
  have hδ_le : δ ≤ α ^ 3 / 16 := min_le_left _ _
  have hCGF_rem : ∀ z : ℂ, ‖z‖ ≤ δ →
      ‖complexCGF X μ z - (z ^ 2 / 2 + (cumulant X m μ : ℂ) / (m.factorial : ℂ) * z ^ m)‖ ≤
        C₀ * ‖z‖ ^ (m + 1) := fun z hz ↦ by
    have hlt : dist z 0 < r := by
      rw [dist_zero_right]; exact hz.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos))
    simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) _)] using hr_bound hlt
  set γc : ℝ := |cumulant X m μ| / (m.factorial : ℝ); have hγc_nn : 0 ≤ γc := by positivity
  obtain ⟨N₀, _, hN₀_thresh⟩ := exists_threshold_edgeworthCutoff hm hδ_pos hγc_nn hC₀_pos
  set M_unif : ℝ := (2 * Real.pi)⁻¹ * (∫ t : ℝ, |t| ^ 0 * Real.exp (-(1 / 5 : ℝ) * t ^ 2)) +
    (2 * Real.pi)⁻¹ * (∫ t : ℝ, |t| ^ 0 * Real.exp (-t ^ 2 / 2)) +
    γc * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, |t| ^ m * Real.exp (-t ^ 2 / 2))
  set C_total : ℝ :=
    max 1 (max (centralEdgeworthLargeConst γc C₀ m) (M_unif * (N₀ : ℝ) ^ (((m : ℝ) - 1) / 2)))
  refine ⟨δ, hδ_pos, hδ_le, C_total, lt_of_lt_of_le one_pos (le_max_left _ _), fun n hn x ↦ ?_⟩
  have hle_ivl : -δ * Real.sqrt n ≤ δ * Real.sqrt n := by
    linarith [mul_nonneg hδ_pos.le (Real.sqrt_nonneg (n : ℝ))]
  rw [intervalIntegral.integral_of_le hle_ivl, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hpt_SR := norm_charFunFourierIntegrand_le hX hα hint hbound hmean hsq hδ_le hn x
  by_cases hn_large : N₀ ≤ n
  · obtain ⟨hcut_SR, hcut_a, hcut_e⟩ := hN₀_thresh n hn_large
    exact (central_edgeworth_large_n_bound hm hn hC₀_pos hcut_SR x hpt_SR fun t ht ↦
      pointwise_central_edgeworth_diff_le hX hα hint hbound hα3_le hm hδ_le hC₀_pos hCGF_rem
        hn hcut_SR hcut_a hcut_e x ht).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · push Not at hn_large
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hInt5 := integrable_abs_pow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 5) 0
    have h1_int : |(2 * Real.pi)⁻¹ * (∫ t in Set.Icc (-δ * Real.sqrt n) (δ * Real.sqrt n),
        charFunFourierIntegrand X μ n x t).re| ≤
        (2 * Real.pi)⁻¹ * ∫ t : ℝ, |t| ^ 0 * Real.exp (-(1 / 5 : ℝ) * t ^ 2) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))]; gcongr
      exact (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on (continuous_charFunFourierIntegrand n x).integrableOn_Icc.norm
          hInt5.integrableOn measurableSet_Icc hpt_SR).trans
          (setIntegral_le_integral hInt5 (ae_of_all _ fun t ↦ by positivity))))
    have h2_edg : |firstCumulantEdgeworth X μ m n x| ≤
        (2 * Real.pi)⁻¹ * (∫ t : ℝ, |t| ^ 0 * Real.exp (-t ^ 2 / 2)) +
          γc * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, |t| ^ m * Real.exp (-t ^ 2 / 2)) := by
      rw [firstCumulantEdgeworth_def]
      refine (abs_add_le _ _).trans (add_le_add (by
        simpa [eval_hermiteℝ_zero] using abs_eval_hermiteℝ_mul_gaussianPDFReal_le 0 x) ?_)
      rw [show cumulant X m μ / (m.factorial : ℝ) * (TauCeti.hermiteℝ m).eval x *
          gaussianPDFReal 0 1 x * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) =
          edgeworthCoeff X μ m n * ((TauCeti.hermiteℝ m).eval x * gaussianPDFReal 0 1 x) by
          dsimp only [edgeworthCoeff]; ring, abs_mul]
      exact mul_le_mul (abs_edgeworthCoeff_le hm hn)
        (abs_eval_hermiteℝ_mul_gaussianPDFReal_le m x) (abs_nonneg _) hγc_nn
    have hlhs : |(2 * Real.pi)⁻¹ * (∫ t in Set.Icc (-δ * Real.sqrt n) (δ * Real.sqrt n),
        charFunFourierIntegrand X μ n x t).re - firstCumulantEdgeworth X μ m n x| ≤ M_unif :=
      (abs_sub _ _).trans (by dsimp only [M_unif]; linarith)
    have h1_le : 1 ≤ (N₀ : ℝ) ^ (((m : ℝ) - 1) / 2) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) :=
      calc (1 : ℝ) = (n : ℝ) ^ (((m : ℝ) - 1) / 2) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) := by
            rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (N₀ : ℝ) ^ (((m : ℝ) - 1) / 2) * (n : ℝ) ^ (-(((m : ℝ) - 1) / 2)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn_pos.le (Nat.cast_le.mpr hn_large.le)
              (by linarith)) (by positivity)
    refine ((hlhs.trans_eq (mul_one M_unif).symm).trans
      (mul_le_mul_of_nonneg_left h1_le ((abs_nonneg _).trans hlhs))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-- Compact-interval relative normal deviation bound for the central Fourier integral: for any
$x_0 \in \mathbb{R}$, under the standing exponential-moment and vanishing-lower-cumulant assumptions
with $m \ge 3$, there exist $\delta \in (0, \alpha^3 / 16]$ and $C > 0$ such that for all $n \ge 1$
and all $|x| \le x_0$, the relative deviation from $\varphi(x)$ is at most $C n^{-(m-2)/2}$. -/
theorem exists_central_edgeworth_rel_error_le_of_abs_le (hX : AEMeasurable X μ) (hα : 0 < α)
    (hint : Integrable (fun ω ↦ Real.exp (α * |X ω|)) μ)
    (hbound : ∫ ω, Real.exp (α * |X ω|) ∂μ ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    (hsq : ∫ ω, X ω ^ 2 ∂μ = 1) {m : ℕ} (hm : 3 ≤ m)
    (hzero : ∀ k, 3 ≤ k → k < m → cumulant X k μ = 0) (x₀ : ℝ) :
    ∃ δ > 0, δ ≤ α ^ 3 / 16 ∧ ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |x| ≤ x₀ →
      |(2 * Real.pi)⁻¹ * (∫ t in (-δ * Real.sqrt n)..(δ * Real.sqrt n),
          Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) *
            charFun (μ.map X) (t / Real.sqrt n) ^ n).re -
        gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x ≤ C * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) := by
  obtain ⟨δ, hδ_pos, hδ_le, C₁, hC₁_pos, hC₁⟩ :=
    exists_central_edgeworth_intervalIntegral_bound hX hα hint hbound hmean hsq hm hzero
  obtain ⟨M_H, hM_H⟩ := isCompact_Icc.bddAbove_image
    ((TauCeti.hermiteℝ m).continuous.abs.continuousOn (s := Set.Icc (-x₀) x₀))
  set K_H : ℝ := max M_H 0
  have hφ_x₀_pos : 0 < gaussianPDFReal 0 1 x₀ := gaussianPDFReal_pos 0 1 x₀ one_ne_zero
  set C_rel : ℝ := C₁ / gaussianPDFReal 0 1 x₀ + |cumulant X m μ| / (m.factorial : ℝ) * K_H + 1
  have hC_rel_pos : 0 < C_rel := by have : 0 ≤ K_H := le_max_right _ _; positivity
  refine ⟨δ, hδ_pos, hδ_le, C_rel, hC_rel_pos, fun n hn x hx ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; have hn_pos : (0 : ℝ) < n := by linarith
  have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hφ_ge : gaussianPDFReal 0 1 x₀ ≤ gaussianPDFReal 0 1 x := by
    rw [gaussianPDFReal_std_eq, gaussianPDFReal_std_eq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith [(sq_abs x).symm.trans_le (pow_le_pow_left₀ (abs_nonneg x) hx 2)])) (by positivity)
  set I_nx : ℝ := (2 * Real.pi)⁻¹ * (∫ t in (-δ * Real.sqrt n)..(δ * Real.sqrt n),
    Complex.exp (-(Complex.I * (t : ℂ) * (x : ℂ))) * charFun (μ.map X) (t / Real.sqrt n) ^ n).re
  have htri : |I_nx - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x ≤
      |I_nx - firstCumulantEdgeworth X μ m n x| / gaussianPDFReal 0 1 x +
        |firstCumulantEdgeworth X μ m n x - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x := by
    rw [← add_div]; gcongr; exact abs_sub_le _ _ _
  have hpart1 : |I_nx - firstCumulantEdgeworth X μ m n x| / gaussianPDFReal 0 1 x ≤
      (C₁ / gaussianPDFReal 0 1 x₀) * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) := by
    have hrpow_le := Real.rpow_le_rpow_of_exponent_le hn1
      (by linarith : -(((m : ℝ) - 1) / 2) ≤ -(((m : ℝ) - 2) / 2))
    exact (div_le_div₀ (by positivity) (hC₁ n hn x) hφ_x₀_pos hφ_ge).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hC₁_pos.le)
        hφ_x₀_pos.le).trans_eq (div_mul_eq_mul_div _ _ _).symm)
  have hpart2 : |firstCumulantEdgeworth X μ m n x - gaussianPDFReal 0 1 x| / gaussianPDFReal 0 1 x ≤
      (|cumulant X m μ| / (m.factorial : ℝ) * K_H) * (n : ℝ) ^ (-(((m : ℝ) - 2) / 2)) := by
    nth_rw 2 [← abs_of_pos hφ_pos]
    rw [← abs_div, firstCumulantEdgeworth_sub_div_gaussianPDFReal,
      abs_mul, abs_mul, abs_div, Nat.abs_cast, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hM_H ⟨x, abs_le.mp hx, rfl⟩).trans (le_max_left _ _))
        (by positivity)) (by positivity)
  have hsum : C₁ / gaussianPDFReal 0 1 x₀ + |cumulant X m μ| / (m.factorial : ℝ) * K_H ≤ C_rel := by
    dsimp only [C_rel]; linarith
  linarith [htri, hpart1, hpart2,
    mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hn_pos.le (-(((m : ℝ) - 2) / 2)))]

end MeasureHelpers

/-! ### Non-Gaussian Rademacher inhabitation witness -/

/-- Concrete non-Gaussian inhabitation witness on `TauCeti.Probability.rademacherMeasure` with
$m = 4$: all standing exponential-moment, centering, unit-variance, and vanishing-lower-cumulant
hypotheses hold jointly with $\gamma_3 = 0$ and $\gamma_4 = -2 < 0$. -/
theorem exists_rademacher_central_edgeworth_witness :
    ∃ α > 0, AEMeasurable (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
      Integrable (fun x : ℝ ↦ Real.exp (α * |x|)) TauCeti.Probability.rademacherMeasure ∧
      ∫ x : ℝ, Real.exp (α * |x|) ∂TauCeti.Probability.rademacherMeasure ≤ 2 ∧
      ∫ x : ℝ, x ∂TauCeti.Probability.rademacherMeasure = 0 ∧
      ∫ x : ℝ, x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 ∧
      (∀ k, 3 ≤ k → k < 4 → cumulant id k TauCeti.Probability.rademacherMeasure = 0) ∧
      cumulant id 4 TauCeti.Probability.rademacherMeasure = -2 := by
  refine ⟨1 / 2, by norm_num, aemeasurable_id,
    TauCeti.Probability.integrable_rademacherMeasure _, ?_,
    TauCeti.Probability.integral_id_rademacherMeasure, ?_, ?_, cumulant_id_rademacherMeasure_four⟩
  · rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, abs_neg, abs_one, mul_one]
    have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at h; linarith
  · simp [TauCeti.Probability.integral_pow_rademacherMeasure]
  · intro k hk3 hk4; obtain rfl : k = 3 := by omega
    exact cumulant_id_rademacherMeasure_three

end Papers.arxiv_2208_09534
