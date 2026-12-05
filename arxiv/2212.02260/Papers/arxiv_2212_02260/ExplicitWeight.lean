module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2212_02260.Defs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Complementary Romanovski–Routh Polynomials: Explicit `k = 0` Weight Function

This module formalizes the explicit $k = 0$ orthogonality weight function of Ribeiro, Sri Ranga,
and Lun (`arXiv:2212.02260`, Section 3) for $b = \lambda + i\eta$ with $\lambda > 1/2$ and
$\eta \in \mathbb{R}$:
$$d\varphi^{(b;0)}(x) = w^{(b)}(x)\, dx =
  \frac{2^{2\lambda - 1} |\Gamma(\lambda + i\eta)|^2}{\Gamma(2\lambda - 1)}
  \frac{e^{\eta\pi}}{2\pi} \frac{(e^{-\cot^{-1} x})^{2\eta}}{(1 + x^2)^\lambda}\, dx.$$

1. **Weight function**: definition `crrArccot` ($\cot^{-1} x = \frac{\pi}{2} - \arctan x$) and
   `crrWeight`, arctangent reformulation `crrWeight_eq_arctan`, positivity, continuity, and
   integrability on $\mathbb{R}$ for $\lambda > 1/2$.
2. **Plancherel normalization**: analytic continuation of the Laplace–Gamma integral
   $\int_0^\infty t^{b-1} e^{-z t}\, dt = z^{-b}\Gamma(b)$ to $\{\mathrm{Re}\, z > 0\}$ and
   Plancherel's theorem on $L^1 \cap L^2$ applied to $t \mapsto \mathbf{1}_{(0,\infty)}(t)\,
   t^{b-1} e^{-t}$, proving `integral_crrWeight_eq_one` ($\int_{\mathbb{R}} w^{(b)}(x)\, dx = 1$).
3. **Appell derivative and Rodrigues formula**: proof of
   $\widehat{\mathcal{P}}_{n+1}'(b; x) = (n + 1)\widehat{\mathcal{P}}_n(b; x)$ and
   $$\frac{d^n}{dx^n}\!\left((1 + x^2)^{-\lambda} e^{2\eta\arctan x}\right) =
     (-1)^n 2^n (\lambda)_n \mathcal{P}_n(b; x) (1 + x^2)^{-(\lambda + n)}
     e^{2\eta\arctan x}.$$
4. **Explicit $k = 0$ orthogonality**: $n$-fold integration by parts yielding the Theorem 3.4
   orthogonality relation at $k = 0$,
   $$\int_{-\infty}^\infty x^j \frac{\mathcal{P}_n(b; x)}{(x^2 + 1)^n}\, d\varphi^{(b;0)}(x) =
     \gamma_n^{(b;0)} \delta_{n,j}, \qquad 0 \le j \le n,$$
   with probability measure `crrMeasureZero`.

## Main declarations

* `crrArccot`, `crrArccot_def`, `crrArccot_mem_Ioo`, `crrWeight`, `crrWeight_def`,
  `crrWeight_eq_arctan`, `crrWeight_pos`, `continuous_crrWeight`, `integrable_crrWeight`,
  `crrWeight_neg_eta`.
* `integral_Ioi_cpow_mul_cexp_eq`, `integral_crrWeight_eq_one`.
* `derivative_monicCrrPoly`, `derivative_crrPoly`, `crrPoly_rodrigues_step_poly`,
  `crrUnnormWeight`, `crrUnnormWeight_def`, `iteratedDeriv_crrUnnormWeight`.
* `crrMaxParamZero`, `crrOrthoConstZero`, `crrOrthoConstZero_eq`,
  `integral_poly_mul_crrPoly_div_mul_crrWeight`,
  `integral_pow_mul_crrPoly_div_mul_crrWeight`, `crrMeasureZero`, `crrMeasureZero_def`,
  `isProbabilityMeasure_crrMeasureZero`, `integral_pow_mul_crrPoly_div_crrMeasureZero`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v1`):
  - Section 3, Eq. (3.6) and Theorem 3.4 ($k = 0$):
    `crrMaxParamZero`, `crrOrthoConstZero`, `integral_pow_mul_crrPoly_div_mul_crrWeight`,
    `integral_pow_mul_crrPoly_div_crrMeasureZero`.
  - Section 3, unnumbered display following Theorem 3.4 (explicit $k = 0$ weight):
    `crrArccot`, `crrWeight`, `integral_crrWeight_eq_one`, `crrMeasureZero`,
    `isProbabilityMeasure_crrMeasureZero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Filter MeasureTheory Polynomial Set
open scoped FourierTransform Nat Topology

/-! ### 1. Explicit `k = 0` Weight Function and Basic Properties -/

section ExplicitWeightDef

/-- Principal branch of the inverse cotangent
$\cot^{-1} x = \frac{\pi}{2} - \arctan x \in (0, \pi)$. -/
def crrArccot (x : ℝ) : ℝ := Real.pi / 2 - Real.arctan x

/-- Definitional unfolding of `crrArccot`. -/
theorem crrArccot_def (x : ℝ) : crrArccot x = Real.pi / 2 - Real.arctan x := (rfl)

/-- Values of `crrArccot` lie strictly in $(0, \pi)$. -/
theorem crrArccot_mem_Ioo (x : ℝ) : crrArccot x ∈ Ioo 0 Real.pi := by
  rw [crrArccot_def]
  have h1 : -(Real.pi / 2) < Real.arctan x := Real.neg_pi_div_two_lt_arctan x
  have h2 : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  exact ⟨by linarith, by linarith⟩

/-- Continuity of `crrArccot`. -/
theorem continuous_crrArccot : Continuous crrArccot :=
  continuous_const.sub Real.continuous_arctan

/-- Explicit $k = 0$ orthogonality weight $w^{(b)}(x)$ for $b = \lambda + i\eta$
($\lambda > 1/2$):
$$w^{(b)}(x) = \frac{2^{2\lambda - 1} |\Gamma(b)|^2}{\Gamma(2\lambda - 1)}
  \frac{e^{\eta\pi}}{2\pi} \frac{(e^{-\cot^{-1} x})^{2\eta}}{(1 + x^2)^\lambda}.$$ -/
def crrWeight (lam eta x : ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma ((lam : ℂ) + Complex.I * eta)‖ ^ 2 /
      Real.Gamma (2 * lam - 1)) *
    (Real.exp (eta * Real.pi) / (2 * Real.pi)) *
    ((Real.exp (-crrArccot x)) ^ (2 * eta) / (1 + x ^ 2) ^ lam)

/-- Definitional unfolding of `crrWeight`. -/
theorem crrWeight_def (lam eta x : ℝ) :
    crrWeight lam eta x =
      ((2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma ((lam : ℂ) + Complex.I * eta)‖ ^ 2 /
          Real.Gamma (2 * lam - 1)) *
        (Real.exp (eta * Real.pi) / (2 * Real.pi)) *
        ((Real.exp (-crrArccot x)) ^ (2 * eta) / (1 + x ^ 2) ^ lam) := (rfl)

/-- Unnormalized weight $W_{\lambda,\eta}(x) = (1 + x^2)^{-\lambda} e^{2\eta \arctan x}$. -/
def crrUnnormWeight (lam eta x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-lam) * Real.exp (2 * eta * Real.arctan x)

/-- Definitional unfolding of `crrUnnormWeight`. -/
theorem crrUnnormWeight_def (lam eta x : ℝ) :
    crrUnnormWeight lam eta x = (1 + x ^ 2) ^ (-lam) * Real.exp (2 * eta * Real.arctan x) := (rfl)

private lemma exp_eta_pi_mul_exp_neg_arccot_rpow (eta x : ℝ) :
    Real.exp (eta * Real.pi) * (Real.exp (-crrArccot x)) ^ (2 * eta) =
      Real.exp (2 * eta * Real.arctan x) := by
  have hexp_pos : 0 < Real.exp (-crrArccot x) := Real.exp_pos _
  rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp, ← Real.exp_add, crrArccot_def]
  congr 1; ring

/-- Equivalent form of `crrWeight` using `crrUnnormWeight`:
$w^{(b)}(x) = \frac{2^{2\lambda - 1} |\Gamma(b)|^2}{2\pi \Gamma(2\lambda - 1)}
  (1 + x^2)^{-\lambda} e^{2\eta \arctan x}$. -/
theorem crrWeight_eq_arctan (lam eta x : ℝ) :
    crrWeight lam eta x =
      ((2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma ((lam : ℂ) + Complex.I * eta)‖ ^ 2 /
          (2 * Real.pi * Real.Gamma (2 * lam - 1))) * crrUnnormWeight lam eta x := by
  have h1 : 0 < 1 + x ^ 2 := by positivity
  rw [crrWeight_def, crrUnnormWeight_def, ← exp_eta_pi_mul_exp_neg_arccot_rpow eta x,
    Real.rpow_neg h1.le]
  ring

private lemma crrWeight_const_pos {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ) :
    0 < (2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma ((lam : ℂ) + Complex.I * eta)‖ ^ 2 /
        (2 * Real.pi * Real.Gamma (2 * lam - 1)) := by
  have hne : ∀ m : ℕ, (lam : ℂ) + Complex.I * eta ≠ -(m : ℂ) := by
    intro m hm
    have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.neg_re,
      Complex.natCast_re] at hre
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hΓc : 0 < ‖Complex.Gamma ((lam : ℂ) + Complex.I * eta)‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero hne)
  have hΓr : 0 < Real.Gamma (2 * lam - 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * lam - 1) := Real.rpow_pos_of_pos zero_lt_two _
  have hπ : 0 < Real.pi := Real.pi_pos
  positivity

/-- Strict positivity of `crrWeight lam eta x` for `1 / 2 < lam`. -/
theorem crrWeight_pos {lam : ℝ} (hlam : 1 / 2 < lam) (eta x : ℝ) :
    0 < crrWeight lam eta x := by
  rw [crrWeight_eq_arctan, crrUnnormWeight_def]
  have h1 : 0 < (1 + x ^ 2) ^ (-lam) := Real.rpow_pos_of_pos (by positivity) _
  exact mul_pos (crrWeight_const_pos hlam eta) (mul_pos h1 (Real.exp_pos _))

/-- Nonnegativity of `crrWeight lam eta x` for `1 / 2 < lam`. -/
theorem crrWeight_nonneg {lam : ℝ} (hlam : 1 / 2 < lam) (eta x : ℝ) :
    0 ≤ crrWeight lam eta x :=
  (crrWeight_pos hlam eta x).le

/-- Continuity of `crrWeight lam eta`. -/
theorem continuous_crrWeight (lam eta : ℝ) : Continuous (crrWeight lam eta) := by
  have heq : crrWeight lam eta = fun x ↦
      ((2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma ((lam : ℂ) + Complex.I * eta)‖ ^ 2 /
          (2 * Real.pi * Real.Gamma (2 * lam - 1))) *
        ((1 + x ^ 2) ^ (-lam) * Real.exp (2 * eta * Real.arctan x)) := by
    ext x; rw [crrWeight_eq_arctan, crrUnnormWeight_def]
  rw [heq]
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · exact (continuous_const.add (continuous_pow 2)).rpow continuous_const
      fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
  · exact Real.continuous_exp.comp (continuous_const.mul Real.continuous_arctan)

private lemma exp_two_eta_arctan_le (eta x : ℝ) :
    Real.exp (2 * eta * Real.arctan x) ≤ Real.exp (|eta| * Real.pi) := by
  have hlt : |Real.arctan x| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  refine Real.exp_le_exp.mpr ?_
  calc
    2 * eta * Real.arctan x ≤ |2 * eta * Real.arctan x| := le_abs_self _
    _ = 2 * |eta| * |Real.arctan x| := by rw [abs_mul, abs_mul, abs_two]
    _ ≤ 2 * |eta| * (Real.pi / 2) := by gcongr
    _ = |eta| * Real.pi := by ring

/-- Integrability of `crrWeight lam eta` on `ℝ` for `1 / 2 < lam`. -/
theorem integrable_crrWeight {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ) :
    Integrable (crrWeight lam eta) := by
  set C₀ := (2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma ((lam : ℂ) + Complex.I * eta)‖ ^ 2 /
      (2 * Real.pi * Real.Gamma (2 * lam - 1))
  have hbase : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-lam)) :=
    TauCeti.integrable_one_add_sq_rpow hlam
  refine (hbase.const_mul (C₀ * Real.exp (|eta| * Real.pi))).mono'
    (continuous_crrWeight lam eta).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (crrWeight_nonneg hlam eta x), crrWeight_eq_arctan, crrUnnormWeight_def]
  have hexp := exp_two_eta_arctan_le eta x
  have hC : 0 ≤ C₀ := (crrWeight_const_pos hlam eta).le
  have hpow : 0 ≤ (1 + x ^ 2) ^ (-lam) := Real.rpow_nonneg (by positivity) _
  calc
    C₀ * ((1 + x ^ 2) ^ (-lam) * Real.exp (2 * eta * Real.arctan x))
      ≤ C₀ * ((1 + x ^ 2) ^ (-lam) * Real.exp (|eta| * Real.pi)) := by gcongr
    _ = C₀ * Real.exp (|eta| * Real.pi) * (1 + x ^ 2) ^ (-lam) := by ring

/-- Parity symmetry of `crrWeight` under $(\eta, x) \mapsto (-\eta, -x)$. -/
theorem crrWeight_neg_eta (lam eta x : ℝ) :
    crrWeight lam (-eta) (-x) = crrWeight lam eta x := by
  have hconj : Complex.Gamma ((lam : ℂ) + Complex.I * (-eta : ℝ)) =
      starRingEnd ℂ (Complex.Gamma ((lam : ℂ) + Complex.I * eta)) := by
    rw [← Complex.Gamma_conj]; congr 1; simp
  rw [crrWeight_eq_arctan, crrWeight_eq_arctan, crrUnnormWeight_def, crrUnnormWeight_def,
    hconj, Complex.norm_conj]
  simp [Real.arctan_neg]

end ExplicitWeightDef

/-! ### 2. Laplace–Gamma Analytic Continuation and Plancherel Normalization -/

section PlancherelNormalization

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have hbase : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (α - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hα
  have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * (r * t) ^ (α - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (α - 1)) 0 hr).mpr (by simpa using hbase)
  have heq : EqOn (fun t : ℝ ↦ r ^ (-(α - 1)) * (Real.exp (-(r * t)) * (r * t) ^ (α - 1)))
      (fun t : ℝ ↦ t ^ (α - 1) * Real.exp (-(r * t))) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hrt : (r * t) ^ (α - 1) = r ^ (α - 1) * t ^ (α - 1) := Real.mul_rpow hr.le ht0.le
    have hr0 : r ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    dsimp only; rw [hrt, Real.rpow_neg hr.le]; field_simp
  exact IntegrableOn.congr_fun (hcomp.const_mul (r ^ (-(α - 1)))) heq measurableSet_Ioi

private lemma aestronglyMeasurable_cpow_mul_cexp_Ioi (c z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ c * Complex.exp (-z * (t : ℂ)))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_of_forall_continuousAt fun t ht ↦ ?_
    exact (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 ht)).comp
      Complex.continuous_ofReal.continuousAt
  · exact (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn

private lemma differentiableOn_laplaceGamma {b : ℂ} (hb : 0 < b.re) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * Complex.exp (-z * (t : ℂ)))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  set r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hz₀_re
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (b - 1) * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t ↦ -((t : ℂ) ^ b) * Complex.exp (-z * (t : ℂ))
  let bound : ℝ → ℝ := fun t ↦ t ^ ((b.re + 1) - 1) * Real.exp (-(r * t))
  have hre_bound : ∀ z ∈ Metric.ball z₀ r, r ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hdiff : z₀.re - z.re ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_re, norm_sub_rev]
      exact Complex.re_le_norm (z₀ - z)
    have hr_eq : r = z₀.re / 2 := rfl
    linarith
  have h1 : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) :=
    Filter.Eventually.of_forall fun z ↦ aestronglyMeasurable_cpow_mul_cexp_Ioi (b - 1) z
  have h2 : IntegrableOn (F z₀) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_Ioi hb hz₀_re).mono'
      (aestronglyMeasurable_cpow_mul_cexp_Ioi (b - 1) z₀) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
      Complex.one_re, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
    exact le_rfl
  have h3 : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) :=
    (aestronglyMeasurable_cpow_mul_cexp_Ioi b z₀).neg.congr
      (Filter.Eventually.of_forall fun t ↦ by simp [F', neg_mul])
  have h4 : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ∀ z ∈ Metric.ball z₀ r, ‖F' z t‖ ≤ bound t := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z hz ↦ ?_
    have ht0 : 0 < t := ht
    have hzr : r ≤ z.re := hre_bound z hz
    simp only [F', bound, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, add_sub_cancel_right]
    gcongr
    linarith [mul_le_mul_of_nonneg_right hzr ht0.le]
  have h5 : IntegrableOn bound (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hr
  have h6 : ∀ᵐ t ∂volume.restrict (Ioi 0),
      ∀ z ∈ Metric.ball z₀ r, HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht z _ ↦ ?_
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-(t : ℂ))) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp
    have hpow : (t : ℂ) ^ (b - 1) * (t : ℂ) = (t : ℂ) ^ b := by
      conv_lhs => rhs; rw [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht0, sub_add_cancel]
    convert hd.const_mul ((t : ℂ) ^ (b - 1)) using 1
    dsimp only [F']
    rw [← hpow]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hr) h1 h2 h3 h4 h5 h6).2.differentiableAt.differentiableWithinAt

/-- Laplace–Gamma integral identity on the open right half-plane: for $\mathrm{Re}\, b > 0$
and $\mathrm{Re}\, z > 0$,
$$\int_0^\infty t^{b-1} e^{-z t}\, dt = z^{-b} \Gamma(b).$$ -/
theorem integral_Ioi_cpow_mul_cexp_eq {b z : ℂ} (hb : 0 < b.re) (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * Complex.exp (-z * (t : ℂ)) =
      z ^ (-b) * Complex.Gamma b := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℂ := fun w ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * Complex.exp (-w * (t : ℂ))
  let G : ℂ → ℂ := fun w ↦ w ^ (-b) * Complex.Gamma b
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b' ha hb' hab
    simp only [U, mem_ofPred_eq, Complex.add_re, Complex.real_smul,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy
    · nlinarith
  have hF_an : AnalyticOnNhd ℂ F U := (differentiableOn_laplaceGamma hb).analyticOnNhd hU_open
  have hG_diff : DifferentiableOn ℂ G U := fun w hw ↦
    (((hasDerivAt_id w).cpow_const (Or.inl hw)).differentiableAt.mul_const
      (Complex.Gamma b)).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G U := hG_diff.analyticOnNhd hU_open
  have hreal : ∀ r : ℝ, 0 < r → F (r : ℂ) = G (r : ℂ) := by
    intro r hr
    have hint := Complex.integral_cpow_mul_exp_neg_mul_Ioi hb hr
    have heq : (fun t : ℝ ↦ (t : ℂ) ^ (b - 1) * Complex.exp (-(r : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ (t : ℂ) ^ (b - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))) := by
      ext t; ring_nf
    have hpow : (1 / (r : ℂ)) ^ b = (r : ℂ) ^ (-b) := by
      rw [one_div, Complex.inv_cpow_ofReal_nonneg hr.le, Complex.cpow_neg]
    dsimp only [F, G]
    rw [heq, hint, hpow]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨t, ht_open, h1t, hts⟩ := mem_nhdsWithin.mp hs
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp ht_open 1 h1t
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) one_half_pos
    have hε_lt : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    refine ⟨((1 + ε : ℝ) : ℂ), hts ⟨hδ_ball ?_, ?_⟩, hreal (1 + ε) (by linarith)⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have : ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) := by push_cast; ring
      rw [this, Complex.norm_of_nonneg hε_pos.le]
      exact hε_lt
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_conv.isPreconnected
    (by simp [U]) hfreq hz

private lemma norm_one_add_mul_I_cpow_sq {lam eta y : ℝ} :
    ‖((1 : ℂ) + (y : ℂ) * Complex.I) ^ (-((lam : ℂ) + Complex.I * eta))‖ ^ 2 =
      Real.exp (2 * eta * Real.arctan y) / (1 + y ^ 2) ^ lam := by
  set z : ℂ := (1 : ℂ) + (y : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [z] at this
  have hnorm_sq : ‖z‖ ^ 2 = 1 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring
  have hnorm_val : ‖z‖ = √(1 + y ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z), hnorm_sq]
  have harg : z.arg = Real.arctan y := by
    have hre : 0 ≤ z.re := by simp [z]
    rw [Complex.arg_of_re_nonneg hre, Real.arctan_eq_arcsin, hnorm_val]
    simp [z]
  have hre_exp :
      (Complex.log z * (-((lam : ℂ) + Complex.I * eta))).re =
        -lam * Real.log ‖z‖ + eta * z.arg := by
    rw [Complex.mul_re, Complex.log_re, Complex.log_im]
    simp; ring
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.norm_exp, ← Real.exp_nat_mul, hre_exp, harg]
  have h1 : (2 : ℝ) * (-lam * Real.log ‖z‖ + eta * Real.arctan y) =
      Real.log (1 + y ^ 2) * (-lam) + 2 * eta * Real.arctan y := by
    rw [← hnorm_sq, Real.log_pow]; push_cast; ring
  rw [Nat.cast_ofNat, h1, Real.exp_add, ← Real.rpow_def_of_pos (by positivity),
    Real.rpow_neg (by positivity), div_eq_mul_inv, mul_comm]

private lemma integrable_crrPlancherel_seed {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ) :
    Integrable (Set.indicator (Ioi (0 : ℝ))
      (fun t : ℝ ↦ (t : ℂ) ^ ((lam : ℂ) + Complex.I * eta - 1) * (Real.exp (-t) : ℂ))) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  have hb : 0 < ((lam : ℂ) + Complex.I * eta).re := by simp; linarith
  refine (Complex.GammaIntegral_convergent hb).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [mul_comm]

private lemma memLp_two_crrPlancherel_seed {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ) :
    MemLp (Set.indicator (Ioi (0 : ℝ))
      (fun t : ℝ ↦ (t : ℂ) ^ ((lam : ℂ) + Complex.I * eta - 1) * (Real.exp (-t) : ℂ))) 2 := by
  let g : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ))
    (fun t : ℝ ↦ (t : ℂ) ^ ((lam : ℂ) + Complex.I * eta - 1) * (Real.exp (-t) : ℂ))
  have hg_int := integrable_crrPlancherel_seed hlam eta
  refine (memLp_two_iff_integrable_sq_norm hg_int.aestronglyMeasurable).2 ?_
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ ‖g t‖ ^ 2) (Ioi 0) := by
    refine (@integrableOn_rpow_mul_exp_neg_mul_Ioi (2 * lam - 1) 2 (by linarith)
      zero_lt_two).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    simp only [g, Set.indicator_of_mem ht, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.one_re]
    rw [mul_pow, ← Real.rpow_natCast (t ^ (lam - 1)), ← Real.rpow_mul ht0.le, ← Real.exp_nat_mul]
    push_cast
    rw [show (lam - 1) * (2 : ℝ) = (2 * lam - 1) - 1 by ring,
      show (2 : ℝ) * -t = -(2 * t) by ring]
  exact hint_Ioi.integrable_of_forall_notMem_eq_zero fun t ht ↦ by
    dsimp only [g]; rw [Set.indicator_of_notMem (s := Ioi 0) ht]; simp

/-- Exact normalization of the explicit $k = 0$ weight for $\lambda > 1/2$:
$$\int_{-\infty}^\infty w^{(b)}(x)\, dx = 1.$$ -/
theorem integral_crrWeight_eq_one {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ) :
    ∫ x : ℝ, crrWeight lam eta x = 1 := by
  set b : ℂ := (lam : ℂ) + Complex.I * eta
  let g : ℝ → ℂ := Set.indicator (Ioi (0 : ℝ))
    (fun t : ℝ ↦ (t : ℂ) ^ (b - 1) * (Real.exp (-t) : ℂ))
  have hg_int : Integrable g := integrable_crrPlancherel_seed hlam eta
  have hg_Lp2 : MemLp g 2 := memLp_two_crrPlancherel_seed hlam eta
  have hFg_Lp2 : MemLp (𝓕 g) 2 := hg_int.memLp_fourier_two hg_Lp2
  have hplanch : eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume :=
    hg_int.eLpNorm_fourier_two_eq hg_Lp2
  rw [hFg_Lp2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hg_Lp2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hplanch
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hplanch
  have hnorm_sq : ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 = ∫ t : ℝ, ‖g t‖ ^ 2 := by
    have hnonneg1 : 0 ≤ (∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2) ^ (2 : ℝ)⁻¹ := by positivity
    have hnonneg2 : 0 ≤ (∫ t : ℝ, ‖g t‖ ^ 2) ^ (2 : ℝ)⁻¹ := by positivity
    have h1 := (ENNReal.ofReal_eq_ofReal_iff hnonneg1 hnonneg2).mp hplanch
    have h2 := congrArg (· ^ (2 : ℝ)) h1
    rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, Real.rpow_one] at h2
  have hL2_g : ∫ t : ℝ, ‖g t‖ ^ 2 = Real.Gamma (2 * lam - 1) / (2 : ℝ) ^ (2 * lam - 1) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      dsimp only [g]
      rw [Set.indicator_of_notMem (s := Ioi 0) ((Set.mem_compl_iff (Ioi 0) t).mp ht)]
      simp]
    have heq : EqOn (fun t : ℝ ↦ ‖g t‖ ^ 2)
        (fun t : ℝ ↦ t ^ ((2 * lam - 1) - 1) * Real.exp (-(2 * t))) (Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := ht
      simp only [g, Set.indicator_of_mem ht, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, zero_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.one_re,
        b]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.exp_nat_mul]
      push_cast; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have hc : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (((2 * lam - 1 : ℝ) : ℂ) - 1) *
          Complex.exp (-((2 : ℝ) : ℂ) * (t : ℂ)) =
        ((2 : ℝ) : ℂ) ^ (-((2 * lam - 1 : ℝ) : ℂ)) * Complex.Gamma ((2 * lam - 1 : ℝ) : ℂ) :=
      integral_Ioi_cpow_mul_cexp_eq (by rw [Complex.ofReal_re]; linarith) (by norm_num)
    have hcast :
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (((2 * lam - 1 : ℝ) : ℂ) - 1) *
          Complex.exp (-((2 : ℝ) : ℂ) * (t : ℂ)) =
        ((∫ t in Ioi (0 : ℝ), t ^ ((2 * lam - 1) - 1) * Real.exp (-(2 * t)) : ℝ) : ℂ) := by
      have hof : ∀ r : ℝ, Complex.ofReal r = @RCLike.ofReal ℂ _ r := fun _ ↦ rfl
      conv_rhs => rw [hof, ← _root_.integral_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      conv_rhs => rw [← hof]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0, Complex.ofReal_exp]
      push_cast; ring_nf
    rw [hcast] at hc
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re, Complex.Gamma_ofReal, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow zero_le_two, ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.rpow_neg zero_le_two, inv_mul_eq_div] at hre
    exact hre
  have hFg_val : ∀ ξ : ℝ, 𝓕 g ξ =
      ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-b) * Complex.Gamma b := by
    intro ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have heq0 : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) • g t) =
        Set.indicator (Ioi 0) (fun t : ℝ ↦
          (t : ℂ) ^ (b - 1) *
            Complex.exp (-((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (t : ℂ))) := by
      ext t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp only [g, Set.indicator_of_mem ht, smul_eq_mul]
        rw [Complex.ofReal_exp, mul_left_comm (Complex.exp _), ← Complex.exp_add]
        have harg : (↑(-2 * Real.pi * t * ξ) * Complex.I + ((-t : ℝ) : ℂ)) =
            -((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (t : ℂ) := by
          push_cast; ring
        rw [harg]
      · simp only [g]
        rw [Set.indicator_of_notMem (s := Ioi 0) ht, Set.indicator_of_notMem (s := Ioi 0) ht,
          smul_zero]
    rw [heq0, integral_indicator measurableSet_Ioi]
    exact integral_Ioi_cpow_mul_cexp_eq (by simp [b]; linarith) (by simp)
  have hL2_Fg : ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 =
      (‖Complex.Gamma b‖ ^ 2 / (2 * Real.pi)) *
        ∫ x : ℝ, Real.exp (2 * eta * Real.arctan x) / (1 + x ^ 2) ^ lam := by
    have heq : (fun ξ : ℝ ↦ ‖𝓕 g ξ‖ ^ 2) =
        fun ξ : ℝ ↦ ‖Complex.Gamma b‖ ^ 2 *
          (Real.exp (2 * eta * Real.arctan (2 * Real.pi * ξ)) /
            (1 + (2 * Real.pi * ξ) ^ 2) ^ lam) := by
      ext ξ
      rw [hFg_val ξ, norm_mul, mul_pow, norm_one_add_mul_I_cpow_sq, mul_comm]
    rw [heq, integral_const_mul]
    have hcomp := Measure.integral_comp_mul_left
      (fun x : ℝ ↦ Real.exp (2 * eta * Real.arctan x) / (1 + x ^ 2) ^ lam) (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)), smul_eq_mul] at hcomp
    rw [hcomp]
    ring
  rw [hL2_Fg, hL2_g] at hnorm_sq
  have hnorm_crr : (fun x : ℝ ↦ crrWeight lam eta x) =
      fun x : ℝ ↦
        ((2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma b‖ ^ 2 /
            (2 * Real.pi * Real.Gamma (2 * lam - 1))) *
          (Real.exp (2 * eta * Real.arctan x) / (1 + x ^ 2) ^ lam) := by
    ext x
    rw [crrWeight_eq_arctan, crrUnnormWeight_def,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + x ^ 2)]
    ring
  rw [hnorm_crr, integral_const_mul]
  have hΓr : Real.Gamma (2 * lam - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2_ne : (2 : ℝ) ^ (2 * lam - 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  calc
    ((2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma b‖ ^ 2 /
          (2 * Real.pi * Real.Gamma (2 * lam - 1))) *
        ∫ x : ℝ, Real.exp (2 * eta * Real.arctan x) / (1 + x ^ 2) ^ lam
      = ((2 : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam - 1)) *
          ((‖Complex.Gamma b‖ ^ 2 / (2 * Real.pi)) *
            ∫ x : ℝ, Real.exp (2 * eta * Real.arctan x) / (1 + x ^ 2) ^ lam) := by ring
    _ = ((2 : ℝ) ^ (2 * lam - 1) / Real.Gamma (2 * lam - 1)) *
          (Real.Gamma (2 * lam - 1) / (2 : ℝ) ^ (2 * lam - 1)) := by rw [hnorm_sq]
    _ = 1 := by field_simp [hΓr, h2_ne]

end PlancherelNormalization

/-! ### 3. Appell Derivative Identity and Rodrigues Formula -/

section RodriguesFormula

private lemma monicCrrPoly_one_eq {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) :
    monicCrrPoly lam eta 1 = X - C (eta / lam) := by
  have hlam0 : lam ≠ 0 := hlam.ne'
  rw [monicCrrPoly_def]
  simp [div_self (by positivity : 2 * lam ≠ 0)]

private lemma monicCrrPoly_three_term {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (p : ℕ) :
    C (2 * lam + p) * monicCrrPoly lam eta (p + 1) =
      (C (2 * (lam + p)) * X - C (2 * eta)) * monicCrrPoly lam eta p -
        C (p : ℝ) * (X ^ 2 + 1) * monicCrrPoly lam eta (p - 1) := by
  cases p with
  | zero =>
    rw [monicCrrPoly_one_eq hlam eta]
    apply Polynomial.funext; intro x
    have hlam0 : lam ≠ 0 := hlam.ne'
    simp [monicCrrPoly_def]; field_simp
  | succ m =>
    apply Polynomial.funext; intro x
    simp only [Nat.add_sub_cancel, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C,
      eval_one, monicCrrPoly_def, crrPoly_succ_succ, crrCoeffC_succ, crrCoeffD_succ]
    have hp1 : (ascPochhammer ℝ m).eval lam ≠ 0 := (ascPochhammer_pos m lam hlam).ne'
    have hp2 : (ascPochhammer ℝ m).eval (2 * lam) ≠ 0 :=
      (ascPochhammer_pos m (2 * lam) (by positivity)).ne'
    have hlam_m : lam + m ≠ 0 := by positivity
    have hlam_m1 : lam + m + 1 ≠ 0 := by positivity
    have h2lam_m : 2 * lam + m ≠ 0 := by positivity
    have h2lam_m1 : 2 * lam + m + 1 ≠ 0 := by positivity
    rw [ascPochhammer_succ_eval (m + 1) lam, ascPochhammer_succ_eval m lam,
      ascPochhammer_succ_eval (m + 1) (2 * lam), ascPochhammer_succ_eval m (2 * lam)]
    push_cast; rw [pow_succ _ (m + 1), pow_succ _ m]; field_simp; ring

/-- Appell derivative identity for monic CRR polynomials:
$\widehat{\mathcal{P}}_{n+1}'(b; x) = (n + 1)\,\widehat{\mathcal{P}}_n(b; x)$
for $\lambda > 0$. -/
theorem derivative_monicCrrPoly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    derivative (monicCrrPoly lam eta (n + 1)) =
      C ((n : ℝ) + 1) * monicCrrPoly lam eta n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, monicCrrPoly_one_eq hlam eta, derivative_sub, derivative_X, derivative_C,
      sub_zero]
    simp [monicCrrPoly_def]
  | one =>
    have hrec := congrArg derivative (monicCrrPoly_three_term hlam eta 1)
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_X, mul_one, derivative_add, derivative_pow, derivative_one, add_zero,
      Nat.reduceSub, Nat.cast_one] at hrec
    have hd0 : derivative (monicCrrPoly lam eta 0) = 0 := by simp [monicCrrPoly_def]
    have h1 := monicCrrPoly_one_eq hlam eta
    have hd1 : derivative (monicCrrPoly lam eta 1) = 1 := by
      rw [h1, derivative_sub, derivative_X, derivative_C, sub_zero]
    have h0 : monicCrrPoly lam eta 0 = 1 := by simp [monicCrrPoly_def]
    rw [hd1, hd0, h0, mul_one, mul_zero, sub_zero] at hrec
    have hstep : C (2 * lam + 1) * derivative (monicCrrPoly lam eta 2) =
        C (2 * lam + 1) * (C 2 * monicCrrPoly lam eta 1) := by
      apply Polynomial.funext; intro x
      have hx := congrArg (Polynomial.eval x) hrec
      have h1x := congrArg (Polynomial.eval x) h1
      have hlam0 : lam ≠ 0 := hlam.ne'
      simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_pow, eval_one,
        eval_zero] at hx h1x ⊢
      rw [h1x] at hx ⊢
      push_cast at hx ⊢
      rw [show monicCrrPoly lam eta 2 = monicCrrPoly lam eta (1 + 1) from rfl, hx]
      field_simp; ring
    have hne : C (2 * lam + 1 : ℝ) ≠ 0 := by rw [Ne, C_eq_zero]; linarith
    simpa [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num] using mul_left_cancel₀ hne hstep
  | more p ih0 ih1 =>
    have hrec := congrArg derivative (monicCrrPoly_three_term hlam eta (p + 2))
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_X, mul_one, derivative_add, derivative_pow, derivative_one, add_zero] at hrec
    rw [ih1] at hrec
    rw [show p + 2 - 1 = p + 1 by omega] at hrec
    rw [ih0] at hrec
    have hsub := monicCrrPoly_three_term hlam eta (p + 1)
    have hmul : C (2 * lam + ((p + 2 : ℕ) : ℝ)) * derivative (monicCrrPoly lam eta (p + 3)) =
        C (2 * lam + ((p + 2 : ℕ) : ℝ)) *
          (C (((p + 2 : ℕ) : ℝ) + 1) * monicCrrPoly lam eta (p + 2)) := by
      apply Polynomial.funext; intro x
      have hx := congrArg (Polynomial.eval x) hrec
      have hs := congrArg (Polynomial.eval x) hsub
      simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_pow, eval_one,
        eval_zero, Nat.add_sub_cancel] at hx hs ⊢
      rw [show p + 1 + 1 = p + 2 by omega] at hs
      rw [show p + 2 + 1 = p + 3 by omega] at hx
      push_cast at hx hs ⊢
      linear_combination hx - ((p : ℝ) + 2) * hs
    have hne : C (2 * lam + ((p + 2 : ℕ) : ℝ)) ≠ 0 := by rw [Ne, C_eq_zero]; positivity
    simpa using mul_left_cancel₀ hne hmul

/-- Appell-type derivative identity for `crrPoly`:
$\mathcal{P}_{n+1}'(b; x) = \frac{(n + 1)(n + 2\lambda)}{2(n + \lambda)}\,\mathcal{P}_n(b; x)$. -/
theorem derivative_crrPoly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    derivative (crrPoly lam eta (n + 1)) =
      C (((n : ℝ) + 1) * ((n : ℝ) + 2 * lam) / (2 * ((n : ℝ) + lam))) *
        crrPoly lam eta n := by
  have hp1 : (ascPochhammer ℝ (n + 1)).eval lam ≠ 0 := (ascPochhammer_pos (n + 1) lam hlam).ne'
  have hp2 : (ascPochhammer ℝ (n + 1)).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos (n + 1) (2 * lam) (by positivity)).ne'
  have h1 : crrPoly lam eta (n + 1) =
      C ((ascPochhammer ℝ (n + 1)).eval (2 * lam) /
          ((2 : ℝ) ^ (n + 1) * (ascPochhammer ℝ (n + 1)).eval lam)) *
        monicCrrPoly lam eta (n + 1) := by
    apply Polynomial.funext; intro x
    simp only [monicCrrPoly_def, eval_mul, eval_C]
    field_simp
  have hd := congrArg derivative h1
  rw [derivative_C_mul, derivative_monicCrrPoly hlam eta n] at hd
  rw [hd, monicCrrPoly_def]
  apply Polynomial.funext; intro x
  simp only [eval_mul, eval_C]
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
  have hp1n : (ascPochhammer ℝ n).eval lam ≠ 0 := (ascPochhammer_pos n lam hlam).ne'
  have hp2n : (ascPochhammer ℝ n).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos n (2 * lam) (by positivity)).ne'
  have hlam_n : lam + n ≠ 0 := by positivity
  have h2lam_n : 2 * lam + n ≠ 0 := by positivity
  field_simp; ring

/-- Polynomial Rodrigues step identity for $\mathcal{P}_n(b; x)$:
$$(x^2 + 1)\mathcal{P}_n'(b; x) + (2\eta - 2(\lambda + n)x)\mathcal{P}_n(b; x) =
  -2(\lambda + n)\mathcal{P}_{n+1}(b; x).$$ -/
theorem crrPoly_rodrigues_step_poly {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) :
    (X ^ 2 + 1) * derivative (crrPoly lam eta n) +
        (C (2 * eta) - C (2 * (lam + n)) * X) * crrPoly lam eta n =
      -C (2 * (lam + n)) * crrPoly lam eta (n + 1) := by
  cases n with
  | zero =>
    apply Polynomial.funext; intro x
    have hlam0 : lam ≠ 0 := hlam.ne'
    simp; field_simp; ring
  | succ m =>
    rw [derivative_crrPoly hlam eta m, crrPoly_succ_succ]
    apply Polynomial.funext; intro x
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_neg,
      crrCoeffC_succ, crrCoeffD_succ]
    have hm1 : lam + m ≠ 0 := by positivity
    have hm2 : lam + (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring

/-- First derivative of `x ↦ (crrPoly lam eta n).eval x * crrUnnormWeight (lam + n) eta x`. -/
theorem hasDerivAt_crrPoly_mul_crrUnnormWeight {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ (crrPoly lam eta n).eval y * crrUnnormWeight (lam + n) eta y)
      (-2 * (lam + n) * (crrPoly lam eta (n + 1)).eval x *
        crrUnnormWeight (lam + (n : ℝ) + 1) eta x) x := by
  have hx1 : 0 < 1 + x ^ 2 := by positivity
  have hw_deriv : HasDerivAt (fun y ↦ crrUnnormWeight (lam + n) eta y)
      ((2 * eta - 2 * (lam + n) * x) * crrUnnormWeight (lam + (n : ℝ) + 1) eta x) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2) ^ (-(lam + n)))
        (-(lam + n) * (1 + x ^ 2) ^ (-(lam + n) - 1) * (2 * x)) x := by
      have hpoly : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (0 + 2 * x) x :=
        (hasDerivAt_const x (1 : ℝ)).add (by simpa using hasDerivAt_pow 2 x)
      convert hpoly.rpow_const (p := -(lam + n)) (Or.inl hx1.ne') using 1
      ring
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * eta * Real.arctan y))
        (Real.exp (2 * eta * Real.arctan x) * (2 * eta * (1 / (1 + x ^ 2)))) x :=
      ((Real.hasDerivAt_arctan x).const_mul (2 * eta)).exp
    have hmul : HasDerivAt (fun y ↦ crrUnnormWeight (lam + n) eta y)
        (-(lam + n) * (1 + x ^ 2) ^ (-(lam + n) - 1) * (2 * x) *
            Real.exp (2 * eta * Real.arctan x) +
          (1 + x ^ 2) ^ (-(lam + n)) *
            (Real.exp (2 * eta * Real.arctan x) * (2 * eta * (1 / (1 + x ^ 2))))) x :=
      hpow.mul hexp
    have hpow_eq : (1 + x ^ 2) ^ (-(lam + n)) * (1 / (1 + x ^ 2)) =
        (1 + x ^ 2) ^ (-(lam + (n : ℝ) + 1)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hx1]
      congr 1; ring
    have hpow_eq' : (1 + x ^ 2) ^ (-(lam + n) - 1) =
        (1 + x ^ 2) ^ (-(lam + (n : ℝ) + 1)) := by
      congr 1; ring
    convert hmul using 1
    simp only [crrUnnormWeight_def]
    rw [hpow_eq']
    have hrew : (1 + x ^ 2) ^ (-(lam + n)) *
        (Real.exp (2 * eta * Real.arctan x) * (2 * eta * (1 / (1 + x ^ 2)))) =
        2 * eta * ((1 + x ^ 2) ^ (-(lam + (n : ℝ) + 1)) *
          Real.exp (2 * eta * Real.arctan x)) := by
      rw [← hpow_eq]; ring
    rw [hrew]; ring
  have hp_deriv : HasDerivAt (fun y ↦ (crrPoly lam eta n).eval y)
      ((derivative (crrPoly lam eta n)).eval x) x :=
    (crrPoly lam eta n).hasDerivAt x
  have hprod := hp_deriv.mul hw_deriv
  have hstep := congrArg (Polynomial.eval x) (crrPoly_rodrigues_step_poly hlam eta n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_neg] at hstep
  have hpow_up : crrUnnormWeight (lam + n) eta x =
      (x ^ 2 + 1) * crrUnnormWeight (lam + (n : ℝ) + 1) eta x := by
    simp only [crrUnnormWeight_def]
    have hsplit : -(lam + (n : ℝ)) = 1 + (-(lam + (n : ℝ) + 1)) := by ring
    rw [hsplit, Real.rpow_add hx1, Real.rpow_one]
    ring
  convert hprod using 1
  rw [hpow_up]
  linear_combination -(crrUnnormWeight (lam + (n : ℝ) + 1) eta x) * hstep

/-- Rodrigues formula for the complementary Romanovski–Routh polynomials ($\lambda > 0$):
$$\frac{d^n}{dx^n}\!\left((1 + x^2)^{-\lambda} e^{2\eta \arctan x}\right) =
  (-1)^n 2^n (\lambda)_n\,\mathcal{P}_n(b; x)\, (1 + x^2)^{-(\lambda + n)}
  e^{2\eta \arctan x}.$$ -/
theorem iteratedDeriv_crrUnnormWeight {lam : ℝ} (hlam : 0 < lam) (eta : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (crrUnnormWeight lam eta) x =
      (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam *
        (crrPoly lam eta n).eval x * crrUnnormWeight (lam + n) eta x := by
  induction n generalizing x with
  | zero => simp [crrUnnormWeight_def]
  | succ m ih =>
    have hfun : iteratedDeriv m (crrUnnormWeight lam eta) =
        fun y ↦ (-1 : ℝ) ^ m * (2 : ℝ) ^ m * (ascPochhammer ℝ m).eval lam *
          ((crrPoly lam eta m).eval y * crrUnnormWeight (lam + m) eta y) := by
      ext y; rw [ih y]; ring
    rw [iteratedDeriv_succ, hfun, deriv_const_mul _
      (hasDerivAt_crrPoly_mul_crrUnnormWeight hlam eta m x).differentiableAt,
      (hasDerivAt_crrPoly_mul_crrUnnormWeight hlam eta m x).deriv,
      ascPochhammer_succ_eval, pow_succ, pow_succ]
    push_cast; rw [← add_assoc lam (m : ℝ) 1]; ring

end RodriguesFormula

/-! ### 4. Explicit `k = 0` Measure and Theorem 3.4 Orthogonality -/

section ExplicitOrthogonality

/-- Maximal parameter sequence
$M_n^{(\lambda; 0)} = \frac{1}{2}\frac{2\lambda + n - 2}{\lambda + n - 1}$
($n \ge 1$, $\lambda > 1/2$) from Eq. (3.6). -/
def crrMaxParamZero (lam : ℝ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((2 * lam + n - 2) / (lam + n - 1))

/-- Definitional unfolding of `crrMaxParamZero`. -/
theorem crrMaxParamZero_def (lam : ℝ) (n : ℕ) :
    crrMaxParamZero lam n = (1 / 2 : ℝ) * ((2 * lam + n - 2) / (lam + n - 1)) := (rfl)

/-- Complement $1 - M_{m+1}^{(\lambda; 0)} = \frac{m + 1}{2(\lambda + m)}$ for $\lambda > 1/2$. -/
theorem one_sub_crrMaxParamZero {lam : ℝ} (hlam : 1 / 2 < lam) (m : ℕ) :
    1 - crrMaxParamZero lam (m + 1) = ((m : ℝ) + 1) / (2 * (lam + m)) := by
  rw [crrMaxParamZero_def]
  have hden : lam + m ≠ 0 := by positivity
  push_cast; ring_nf; field_simp; ring

/-- Orthogonality normalization constants $\gamma_n^{(b;0)}$ from Theorem 3.4:
$\gamma_0^{(b;0)} = 1$ and
$\gamma_{n+1}^{(b;0)} = (1 - M_{n+1}^{(\lambda;0)})\gamma_n^{(b;0)}$. -/
def crrOrthoConstZero (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - crrMaxParamZero lam (n + 1)) * crrOrthoConstZero lam n

@[simp]
theorem crrOrthoConstZero_zero (lam : ℝ) : crrOrthoConstZero lam 0 = 1 := (rfl)

@[simp]
theorem crrOrthoConstZero_succ (lam : ℝ) (n : ℕ) :
    crrOrthoConstZero lam (n + 1) =
      (1 - crrMaxParamZero lam (n + 1)) * crrOrthoConstZero lam n := (rfl)

/-- Closed-form expression $\gamma_n^{(b;0)} = \frac{n!}{2^n (\lambda)_n}$ for $\lambda > 1/2$. -/
theorem crrOrthoConstZero_eq {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ) :
    crrOrthoConstZero lam n = (n ! : ℝ) / ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [crrOrthoConstZero_succ, ih, one_sub_crrMaxParamZero hlam m,
      ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
    have hm1 : lam + m ≠ 0 := by positivity
    have hm2 : (ascPochhammer ℝ m).eval lam ≠ 0 :=
      (ascPochhammer_pos m lam (by linarith)).ne'
    push_cast; field_simp

private lemma abs_eval_poly_le_one_add_sq_rpow (P : ℝ[X]) {d : ℕ} (hd : P.natDegree ≤ d)
    (x : ℝ) :
    |P.eval x| ≤ (∑ i ∈ Finset.range (d + 1), |P.coeff i|) * (1 + x ^ 2) ^ ((d : ℝ) / 2) := by
  rw [eval_eq_sum_range' (lt_of_le_of_lt hd (Nat.lt_succ_self d)), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1x : 1 ≤ 1 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
  have hxi : |x| ^ i ≤ (1 + x ^ 2) ^ ((d : ℝ) / 2) := by
    have hsq : |x| ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (abs_nonneg x), sq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    calc
      |x| ^ i ≤ ((1 + x ^ 2) ^ (1 / 2 : ℝ)) ^ i := pow_le_pow_left₀ (abs_nonneg x) hsq i
      _ = (1 + x ^ 2) ^ ((i : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        ring_nf
      _ ≤ (1 + x ^ 2) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le h1x
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi_le) (by norm_num))
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left hxi (abs_nonneg _)

private lemma integrable_poly_mul_crrUnnormWeight {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ)
    (r : ℕ) (P : ℝ[X]) (hdeg : P.natDegree ≤ 2 * r) :
    Integrable (fun x : ℝ ↦ P.eval x * crrUnnormWeight (lam + r) eta x) := by
  set M := (∑ i ∈ Finset.range (2 * r + 1), |P.coeff i|) * Real.exp (|eta| * Real.pi)
  have hbase : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-lam)) :=
    TauCeti.integrable_one_add_sq_rpow hlam
  have hcont : Continuous (fun x : ℝ ↦ P.eval x * crrUnnormWeight (lam + r) eta x) := by
    have heq : crrUnnormWeight (lam + r) eta = fun x ↦
        (1 + x ^ 2) ^ (-(lam + r)) * Real.exp (2 * eta * Real.arctan x) := by
      ext x; rw [crrUnnormWeight_def]
    refine P.continuous.mul ?_
    rw [heq]
    refine ((continuous_const.add (continuous_pow 2)).rpow continuous_const
      fun x ↦ Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne').mul ?_
    exact Real.continuous_exp.comp (continuous_const.mul Real.continuous_arctan)
  refine (hbase.const_mul M).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hpoly := abs_eval_poly_le_one_add_sq_rpow P hdeg x
  have hexp := exp_two_eta_arctan_le eta x
  have hdiv : ((2 * r : ℕ) : ℝ) / 2 = r := by push_cast; ring
  rw [hdiv] at hpoly
  rw [Real.norm_eq_abs, abs_mul, crrUnnormWeight_def, abs_of_pos (mul_pos
    (Real.rpow_pos_of_pos h1x _) (Real.exp_pos _))]
  calc
    |P.eval x| * ((1 + x ^ 2) ^ (-(lam + r)) * Real.exp (2 * eta * Real.arctan x))
      ≤ ((∑ i ∈ Finset.range (2 * r + 1), |P.coeff i|) * (1 + x ^ 2) ^ (r : ℝ)) *
          ((1 + x ^ 2) ^ (-(lam + r)) * Real.exp (|eta| * Real.pi)) := by gcongr
    _ = M * ((1 + x ^ 2) ^ (r : ℝ) * (1 + x ^ 2) ^ (-(lam + r))) := by ring
    _ = M * (1 + x ^ 2) ^ (-lam) := by
      rw [← Real.rpow_add h1x]; ring_nf

private lemma tendsto_poly_mul_crrUnnormWeight_zero {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ)
    (r : ℕ) (P : ℝ[X]) (hdeg : P.natDegree ≤ 2 * r + 1) :
    Tendsto (fun x : ℝ ↦ P.eval x * crrUnnormWeight (lam + r) eta x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ P.eval x * crrUnnormWeight (lam + r) eta x) atBot (𝓝 0) := by
  set M := (∑ i ∈ Finset.range (2 * r + 2), |P.coeff i|) * Real.exp (|eta| * Real.pi)
  have hbound : ∀ x : ℝ, ‖P.eval x * crrUnnormWeight (lam + r) eta x‖ ≤
      M * (1 + x ^ 2) ^ (-(lam - 1 / 2)) := by
    intro x
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have hpoly := abs_eval_poly_le_one_add_sq_rpow P hdeg x
    have hexp := exp_two_eta_arctan_le eta x
    rw [Real.norm_eq_abs, abs_mul, crrUnnormWeight_def, abs_of_pos (mul_pos
      (Real.rpow_pos_of_pos h1x _) (Real.exp_pos _))]
    calc
      |P.eval x| * ((1 + x ^ 2) ^ (-(lam + r)) * Real.exp (2 * eta * Real.arctan x))
        ≤ ((∑ i ∈ Finset.range (2 * r + 2), |P.coeff i|) *
            (1 + x ^ 2) ^ (((2 * r + 1 : ℕ) : ℝ) / 2)) *
            ((1 + x ^ 2) ^ (-(lam + r)) * Real.exp (|eta| * Real.pi)) := by gcongr
      _ = M * ((1 + x ^ 2) ^ (((2 * r + 1 : ℕ) : ℝ) / 2) * (1 + x ^ 2) ^ (-(lam + r))) := by
        ring
      _ = M * (1 + x ^ 2) ^ (-(lam - 1 / 2)) := by
        rw [← Real.rpow_add h1x]; congr 2; push_cast; ring
  have hdec : Tendsto (fun u : ℝ ↦ M * u ^ (-(lam - 1 / 2))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by linarith : 0 < lam - 1 / 2))
  have hsq_top : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
  have hsq_bot : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atBot atTop := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop :=
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
        (tendsto_abs_atBot_atTop (G := ℝ))).congr fun x ↦ sq_abs x
    exact tendsto_const_nhds.add_atTop hpow
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hbound (hdec.comp hsq_top)),
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hbound (hdec.comp hsq_bot))⟩

private lemma integral_poly_mul_iteratedDeriv_step {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ)
    (m : ℕ) (u : ℝ[X]) (hu_deg : u.natDegree ≤ m + 1) :
    ∫ x : ℝ, u.eval x * iteratedDeriv (m + 1) (crrUnnormWeight lam eta) x =
      -∫ x : ℝ, (derivative u).eval x * iteratedDeriv m (crrUnnormWeight lam eta) x := by
  have hlam0 : 0 < lam := by linarith
  let c : ℝ := (-1 : ℝ) ^ m * (2 : ℝ) ^ m * (ascPochhammer ℝ m).eval lam
  have hv_eq : (fun x : ℝ ↦ iteratedDeriv m (crrUnnormWeight lam eta) x) =
      fun x : ℝ ↦ c * ((crrPoly lam eta m).eval x * crrUnnormWeight (lam + m) eta x) := by
    ext x; rw [iteratedDeriv_crrUnnormWeight hlam0 eta m x]; ring
  have hv_deriv : ∀ x : ℝ, HasDerivAt (fun y ↦ iteratedDeriv m (crrUnnormWeight lam eta) y)
      (iteratedDeriv (m + 1) (crrUnnormWeight lam eta) x) x := by
    intro x
    rw [iteratedDeriv_succ]
    have hd := (hasDerivAt_crrPoly_mul_crrUnnormWeight hlam0 eta m x).const_mul c
    have hd_eq :
        (fun y : ℝ ↦ c * ((crrPoly lam eta m).eval y * crrUnnormWeight (lam + m) eta y)) =
          iteratedDeriv m (crrUnnormWeight lam eta) := hv_eq.symm
    rw [hd_eq] at hd
    rw [hd.deriv]
    exact hd
  have hPm_deg : (crrPoly lam eta m).natDegree = m := natDegree_crrPoly hlam0 eta m
  have hPm1_deg : (crrPoly lam eta (m + 1)).natDegree = m + 1 :=
    natDegree_crrPoly hlam0 eta (m + 1)
  have huv'_int : Integrable (fun x : ℝ ↦
      u.eval x * iteratedDeriv (m + 1) (crrUnnormWeight lam eta) x) := by
    have heq : (fun x : ℝ ↦ u.eval x * iteratedDeriv (m + 1) (crrUnnormWeight lam eta) x) =
        fun x : ℝ ↦ ((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) *
          (ascPochhammer ℝ (m + 1)).eval lam) *
          ((u * crrPoly lam eta (m + 1)).eval x *
            crrUnnormWeight (lam + ((m + 1 : ℕ) : ℝ)) eta x) := by
      ext x; rw [iteratedDeriv_crrUnnormWeight hlam0 eta (m + 1) x, eval_mul]; ring
    rw [heq]
    refine (integrable_poly_mul_crrUnnormWeight hlam eta (m + 1)
      (u * crrPoly lam eta (m + 1)) ?_).const_mul _
    exact (natDegree_mul_le).trans (by omega)
  have hu'v_int : Integrable (fun x : ℝ ↦
      (derivative u).eval x * iteratedDeriv m (crrUnnormWeight lam eta) x) := by
    have heq : (fun x : ℝ ↦ (derivative u).eval x * iteratedDeriv m (crrUnnormWeight lam eta) x) =
        fun x : ℝ ↦ c * ((derivative u * crrPoly lam eta m).eval x *
          crrUnnormWeight (lam + m) eta x) := by
      ext x; rw [iteratedDeriv_crrUnnormWeight hlam0 eta m x, eval_mul]; ring
    rw [heq]
    refine (integrable_poly_mul_crrUnnormWeight hlam eta m (derivative u * crrPoly lam eta m)
      ?_).const_mul _
    exact (natDegree_mul_le).trans (by have := natDegree_derivative_le u; omega)
  have huv_lim := tendsto_poly_mul_crrUnnormWeight_zero hlam eta m (u * crrPoly lam eta m)
    ((natDegree_mul_le).trans (by omega))
  have huv_lim_top : Tendsto (fun x : ℝ ↦
      u.eval x * iteratedDeriv m (crrUnnormWeight lam eta) x) atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ u.eval x * iteratedDeriv m (crrUnnormWeight lam eta) x) =
        fun x : ℝ ↦ c * ((u * crrPoly lam eta m).eval x * crrUnnormWeight (lam + m) eta x) := by
      ext x; rw [iteratedDeriv_crrUnnormWeight hlam0 eta m x, eval_mul]; ring
    rw [heq]; simpa using huv_lim.1.const_mul c
  have huv_lim_bot : Tendsto (fun x : ℝ ↦
      u.eval x * iteratedDeriv m (crrUnnormWeight lam eta) x) atBot (𝓝 0) := by
    have heq : (fun x : ℝ ↦ u.eval x * iteratedDeriv m (crrUnnormWeight lam eta) x) =
        fun x : ℝ ↦ c * ((u * crrPoly lam eta m).eval x * crrUnnormWeight (lam + m) eta x) := by
      ext x; rw [iteratedDeriv_crrUnnormWeight hlam0 eta m x, eval_mul]; ring
    rw [heq]; simpa using huv_lim.2.const_mul c
  have hibp := integral_mul_deriv_eq_deriv_mul (fun x _ ↦ u.hasDerivAt x) (fun x _ ↦ hv_deriv x)
    huv'_int hu'v_int huv_lim_bot huv_lim_top
  simpa using hibp

private lemma integral_poly_mul_iteratedDeriv_crrUnnormWeight {lam : ℝ} (hlam : 1 / 2 < lam)
    (eta : ℝ) :
    ∀ (n : ℕ) (q : ℝ[X]), q.natDegree ≤ n →
      ∫ x : ℝ, q.eval x * iteratedDeriv n (crrUnnormWeight lam eta) x =
        (-1 : ℝ) ^ n * ∫ x : ℝ, (derivative^[n] q).eval x * crrUnnormWeight lam eta x
  | 0, _, _ => by simp
  | m + 1, q, hq => by
    rw [integral_poly_mul_iteratedDeriv_step hlam eta m q hq,
      integral_poly_mul_iteratedDeriv_crrUnnormWeight hlam eta m (derivative q)
        (by have := natDegree_derivative_le q; omega)]
    rw [Function.iterate_succ_apply, pow_succ]; ring

/-- Integrability of `x ↦ q.eval x * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) *
crrWeight lam eta x` for every polynomial `q` of degree `≤ n` when `1 / 2 < lam`. -/
theorem integrable_poly_mul_crrPoly_div_mul_crrWeight {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ)
    (n : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ n) :
    Integrable (fun x : ℝ ↦
      q.eval x * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) * crrWeight lam eta x) := by
  have hlam0 : 0 < lam := by linarith
  set C₀ := (2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma ((lam : ℂ) + Complex.I * eta)‖ ^ 2 /
      (2 * Real.pi * Real.Gamma (2 * lam - 1))
  have heq : (fun x : ℝ ↦
      q.eval x * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) * crrWeight lam eta x) =
      fun x : ℝ ↦ C₀ * ((q * crrPoly lam eta n).eval x * crrUnnormWeight (lam + n) eta x) := by
    ext x
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have hsplit : crrUnnormWeight lam eta x / (x ^ 2 + 1) ^ n =
        crrUnnormWeight (lam + n) eta x := by
      simp only [crrUnnormWeight_def]
      rw [neg_add, Real.rpow_add h1x, Real.rpow_neg h1x.le, Real.rpow_neg h1x.le,
        add_comm (x ^ 2) 1, ← Real.rpow_natCast (1 + x ^ 2) n]
      ring
    rw [crrWeight_eq_arctan, eval_mul, ← hsplit]; ring
  rw [heq]
  have hPn : (crrPoly lam eta n).natDegree = n := natDegree_crrPoly hlam0 eta n
  exact (integrable_poly_mul_crrUnnormWeight hlam eta n (q * crrPoly lam eta n)
    ((natDegree_mul_le).trans (by omega))).const_mul C₀

/-- Polynomial orthogonality against the explicit $k = 0$ weight for $\lambda > 1/2$:
for every polynomial $q$ of degree at most $n$,
$$\int_{-\infty}^\infty q(x)\,\frac{\mathcal{P}_n(b; x)}{(x^2 + 1)^n}\, w^{(b)}(x)\, dx =
  [x^n] q \cdot \gamma_n^{(b;0)}.$$ -/
theorem integral_poly_mul_crrPoly_div_mul_crrWeight {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ)
    (n : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ n) :
    ∫ x : ℝ, q.eval x * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) * crrWeight lam eta x =
      q.coeff n * crrOrthoConstZero lam n := by
  have hlam0 : 0 < lam := by linarith
  set C₀ := (2 : ℝ) ^ (2 * lam - 1) * ‖Complex.Gamma ((lam : ℂ) + Complex.I * eta)‖ ^ 2 /
      (2 * Real.pi * Real.Gamma (2 * lam - 1))
  set K : ℝ := (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam
  have hK_ne : K ≠ 0 := by
    have hp : 0 < (ascPochhammer ℝ n).eval lam := ascPochhammer_pos n lam hlam0
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
      hp.ne'
  have heq : (fun x : ℝ ↦
      q.eval x * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) * crrWeight lam eta x) =
      fun x : ℝ ↦ (C₀ / K) * (q.eval x * iteratedDeriv n (crrUnnormWeight lam eta) x) := by
    ext x
    have h1x : 0 < 1 + x ^ 2 := by positivity
    have hsplit : crrUnnormWeight lam eta x / (x ^ 2 + 1) ^ n =
        crrUnnormWeight (lam + n) eta x := by
      simp only [crrUnnormWeight_def]
      rw [neg_add, Real.rpow_add h1x, Real.rpow_neg h1x.le, Real.rpow_neg h1x.le,
        add_comm (x ^ 2) 1, ← Real.rpow_natCast (1 + x ^ 2) n]
      ring
    rw [crrWeight_eq_arctan, iteratedDeriv_crrUnnormWeight hlam0 eta n x]
    change q.eval x * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) *
        (C₀ * crrUnnormWeight lam eta x) =
      (C₀ / K) * (q.eval x * (K * (crrPoly lam eta n).eval x * crrUnnormWeight (lam + n) eta x))
    calc
      q.eval x * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) *
          (C₀ * crrUnnormWeight lam eta x)
        = C₀ * (q.eval x * (crrPoly lam eta n).eval x *
            (crrUnnormWeight lam eta x / (x ^ 2 + 1) ^ n)) := by ring
      _ = C₀ * (q.eval x * (crrPoly lam eta n).eval x * crrUnnormWeight (lam + n) eta x) := by
        rw [hsplit]
      _ = (C₀ / K) * (q.eval x * (K * (crrPoly lam eta n).eval x *
            crrUnnormWeight (lam + n) eta x)) := by field_simp [hK_ne]
  have hdeg_deriv : (derivative^[n] q).natDegree = 0 := by
    have := natDegree_iterate_derivative q n
    omega
  have hderiv_const : derivative^[n] q = C ((n ! : ℝ) * q.coeff n) := by
    ext k
    rw [coeff_C]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_iterate_derivative, zero_add,
        Nat.descFactorial_self]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, coeff_eq_zero_of_natDegree_lt (by omega)]
  have hweight_int : ∫ x : ℝ, C₀ * crrUnnormWeight lam eta x = 1 := by
    have heq' : (fun x : ℝ ↦ C₀ * crrUnnormWeight lam eta x) = crrWeight lam eta := by
      ext x; exact (crrWeight_eq_arctan lam eta x).symm
    rw [heq', integral_crrWeight_eq_one hlam eta]
  rw [heq, integral_const_mul, integral_poly_mul_iteratedDeriv_crrUnnormWeight hlam eta n q hq,
    hderiv_const]
  simp only [eval_C, integral_const_mul]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  calc
    (C₀ / K) * ((-1 : ℝ) ^ n * ((n ! : ℝ) * q.coeff n * ∫ x : ℝ, crrUnnormWeight lam eta x))
      = ((-1 : ℝ) ^ n / K) * ((n ! : ℝ) * q.coeff n) *
          ∫ x : ℝ, C₀ * crrUnnormWeight lam eta x := by
        rw [integral_const_mul]; ring
    _ = ((-1 : ℝ) ^ n / K) * ((n ! : ℝ) * q.coeff n) * 1 := by rw [hweight_int]
    _ = q.coeff n * crrOrthoConstZero lam n := by
      rw [mul_one, crrOrthoConstZero_eq hlam n]
      have hK_eq : K = (-1 : ℝ) ^ n * ((2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam) := by
        dsimp only [K]; ring
      rw [hK_eq]
      have hp : (2 : ℝ) ^ n * (ascPochhammer ℝ n).eval lam ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (ascPochhammer_pos n lam hlam0).ne'
      have hneg1 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hp, hneg1]

/-- Orthogonality relation of Theorem 3.4 at $k = 0$ against the explicit weight $w^{(b)}(x)$
($\lambda > 1/2$):
$$\int_{-\infty}^\infty x^j \frac{\mathcal{P}_n(b; x)}{(x^2 + 1)^n} w^{(b)}(x)\, dx =
  \gamma_n^{(b;0)}\, \delta_{n,j}, \qquad 0 \le j \le n.$$ -/
theorem integral_pow_mul_crrPoly_div_mul_crrWeight {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ)
    {n j : ℕ} (hj : j ≤ n) :
    ∫ x : ℝ, x ^ j * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) * crrWeight lam eta x =
      if j = n then crrOrthoConstZero lam n else 0 := by
  have h := integral_poly_mul_crrPoly_div_mul_crrWeight hlam eta n (X ^ j : ℝ[X])
    (by simpa using hj)
  simpa [coeff_X_pow, eq_comm] using h

/-- The explicit $k = 0$ orthogonality probability measure $d\varphi^{(b;0)}(x) = w^{(b)}(x)\, dx$
on $\mathbb{R}$ for $b = \lambda + i\eta$ ($\lambda > 1/2$). -/
def crrMeasureZero (lam eta : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (crrWeight lam eta x))

/-- Definitional unfolding of `crrMeasureZero`. -/
theorem crrMeasureZero_def (lam eta : ℝ) :
    crrMeasureZero lam eta =
      volume.withDensity (fun x ↦ ENNReal.ofReal (crrWeight lam eta x)) := (rfl)

/-- `crrMeasureZero lam eta` is a probability measure on $\mathbb{R}$ whenever $\lambda > 1/2$. -/
theorem isProbabilityMeasure_crrMeasureZero {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ) :
    IsProbabilityMeasure (crrMeasureZero lam eta) := by
  rw [isProbabilityMeasure_iff, crrMeasureZero_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_crrWeight hlam eta)
      (Filter.Eventually.of_forall (crrWeight_nonneg hlam eta)),
    integral_crrWeight_eq_one hlam eta, ENNReal.ofReal_one]

/-- Integration against `crrMeasureZero lam eta` reduces to Lebesgue integration weighted by
`crrWeight lam eta`. -/
theorem integral_crrMeasureZero_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ) (f : ℝ → E) :
    ∫ x : ℝ, f x ∂(crrMeasureZero lam eta) = ∫ x : ℝ, crrWeight lam eta x • f x := by
  rw [crrMeasureZero_def,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_crrWeight lam eta).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (crrWeight_nonneg hlam eta x)]

/-- Theorem 3.4 at $k = 0$ expressed as an integral with respect to the probability measure
`crrMeasureZero lam eta` ($\lambda > 1/2$):
$$\int_{-\infty}^\infty x^j \frac{\mathcal{P}_n(b; x)}{(x^2 + 1)^n}\, d\varphi^{(b;0)}(x) =
  \gamma_n^{(b;0)}\, \delta_{n,j}, \qquad 0 \le j \le n.$$ -/
theorem integral_pow_mul_crrPoly_div_crrMeasureZero {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ)
    {n j : ℕ} (hj : j ≤ n) :
    ∫ x : ℝ, x ^ j * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n)
        ∂(crrMeasureZero lam eta) =
      if j = n then crrOrthoConstZero lam n else 0 := by
  rw [integral_crrMeasureZero_eq hlam eta,
    ← integral_pow_mul_crrPoly_div_mul_crrWeight hlam eta hj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, mul_comm (crrWeight lam eta x)]

end ExplicitOrthogonality

end Papers.arxiv_2212_02260

end
