module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, V. T. Montshiwa, "Fitting
   Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach",
   arXiv:2205.00586 (v1), https://arxiv.org/abs/2205.00586. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00586.LevyMeasure
public import PaperLib.Probability.LevyProcess.ParametricStable
public import PaperLib.Probability.LevyProcess.TemperedStable
public import PaperLib.Probability.LevyProcess.SubordinatorFourier
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Generalized Tempered Stable Characteristic Function, Process Realization, and Limits

Formalization under standard Lean axioms of the Generalized Tempered Stable (GTS) characteristic
exponent, closed-form Gamma representation, canonical Poisson random measure (PRM) Lévy process
realization, positive/negative convolution decomposition, finite-activity compound Poisson
equivalence, smooth Fourier-inversion probability density, and Bilateral Gamma / Variance-Gamma
small-index limits from Section 2 of A. H. Nzokem and V. T. Montshiwa, *Fitting Generalized
Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach* (`arXiv:2205.00586v1`).

## Main declarations

- `Papers.arxiv_2205_00586.gtsCharExp`, `Papers.arxiv_2205_00586.GTSParams.charExp`,
  `Papers.arxiv_2205_00586.gtsCharExpRaw`, `Papers.arxiv_2205_00586.GTSParams.charExpRaw`,
  `Papers.arxiv_2205_00586.integral_cexp_sub_one_oneSidedGTSMeasure`,
  `Papers.arxiv_2205_00586.integral_cexp_sub_one_oneSidedGTSMeasure_zero`,
  `Papers.arxiv_2205_00586.gtsCharExp_eq_gtsCharExpRaw`,
  `Papers.arxiv_2205_00586.gtsCharExp_zero_left`,
  `Papers.arxiv_2205_00586.gtsCharExp_zero_right`: GTS pure-jump characteristic exponent,
  one-sided Fourier integrals, closed-form Gamma representation, and $\beta_\pm = 0$ boundaries.
- `Papers.arxiv_2205_00586.gtsSampleMeasure`, `Papers.arxiv_2205_00586.oneSidedGTSLaw`,
  `Papers.arxiv_2205_00586.gtsProcess`, `Papers.arxiv_2205_00586.gtsTimeMeasure`,
  `Papers.arxiv_2205_00586.gtsMeasure`, `Papers.arxiv_2205_00586.GTSParams.measure`,
  `Papers.arxiv_2205_00586.isLevyProcess_gtsProcess`,
  `Papers.arxiv_2205_00586.charFun_gtsTimeMeasure`,
  `Papers.arxiv_2205_00586.charFun_gtsMeasure`, `Papers.arxiv_2205_00586.gtsMeasure_eq_conv`:
  canonical PRM Lévy process realization, marginal laws, characteristic functions, and $Y = \mu +
  X_+ - X_-$ convolution decomposition.
- `Papers.arxiv_2205_00586.oneSidedGTSLaw_eq_compoundPoissonMeasure`,
  `Papers.arxiv_2205_00586.gtsMeasure_eq_dirac_conv_compoundPoissonMeasure`,
  `Papers.arxiv_2205_00586.gtsDensity`, `Papers.arxiv_2205_00586.hasPDF_gtsMeasure`: compound
  Poisson equivalence ($\beta_\pm < 0$) and continuous Fourier density ($\beta_+ > 0 \lor
  \beta_- > 0$).
- `Papers.arxiv_2205_00586.tendsto_gamma_neg_mul_cpow_sub`,
  `Papers.arxiv_2205_00586.bilateralGammaCharExp`,
  `Papers.arxiv_2205_00586.tendsto_gtsCharExpRaw_bilateralGamma`,
  `Papers.arxiv_2205_00586.tendsto_gtsCharExp_bilateralGamma`,
  `Papers.arxiv_2205_00586.varianceGammaCharExp`,
  `Papers.arxiv_2205_00586.bilateralGammaCharExp_eq_varianceGammaCharExp`,
  `Papers.arxiv_2205_00586.gtsMeasure_zero_eq_gamma_conv`: Bilateral Gamma and Variance-Gamma
  limits as $(\beta_-, \beta_+) \to (0, 0)$ and Gamma-difference convolution identity.
- `Papers.arxiv_2205_00586.bilateralGammaCharExpPaperMisprint`,
  `Papers.arxiv_2205_00586.erratum_bilateralGamma_misprint`,
  `Papers.arxiv_2205_00586.not_integrable_cexp_sub_one_oneSidedGTSMeasure_of_one_le`,
  `Papers.arxiv_2205_00586.erratum_gtsCharExpRaw_at_zero`,
  `Papers.arxiv_2205_00586.witness_gtsParams_charExp_and_density`: formal discrepancy witnesses and
  concrete evaluation on canonical `GTSParams` benchmarks.

## Source correspondence

- `arXiv:2205.00586v1`, Section 2, Eq. 2.6: `gtsSampleMeasure`,
  `oneSidedGTSLaw`, `gtsProcess`, `gtsTimeMeasure`, `gtsMeasure`, `GTSParams.process`,
  `GTSParams.timeMeasure`, `GTSParams.measure`, `isLevyProcess_gtsProcess`, `gtsTimeMeasure_add`,
  `gtsTimeMeasure_eq_conv`, `gtsMeasure_eq_conv`, `GTSParams.measure_eq_conv`.
- `arXiv:2205.00586v1`, Section 2.1, Theorem 2.1, Eq. 2.7--2.13: `gtsCharExp`,
  `GTSParams.charExp`, `gtsCharExpRaw`, `GTSParams.charExpRaw`,
  `integral_cexp_sub_one_oneSidedGTSMeasure`,
  `integral_cexp_sub_one_oneSidedGTSMeasure_of_pos`,
  `integral_cexp_sub_one_oneSidedGTSMeasure_of_neg`,
  `integral_cexp_sub_one_oneSidedGTSMeasure_zero`, `gtsCharExp_eq_gtsCharExpRaw`,
  `GTSParams.charExp_eq_charExpRaw`, `gtsCharExp_zero_left`, `gtsCharExp_zero_right`.
- `arXiv:2205.00586v1`, Section 2 & Section 2.1, Compound Poisson & Fourier density:
  `oneSidedGTSLaw_eq_compoundPoissonMeasure`, `oneSidedGTSLaw_one_eq_compoundPoissonMeasure`,
  `gtsMeasure_eq_dirac_conv_compoundPoissonMeasure`, `gtsMeasure_zero_eq_compoundPoissonMeasure`,
  `gtsDensity`, `GTSParams.density`, `exists_decay_norm_charFun_gtsMeasure`, `hasPDF_gtsMeasure`,
  `GTSParams.hasPDF`.
- `arXiv:2205.00586v1`, Section 2.1, Theorem 2.2, Eq. 2.14--2.16:
  `tendsto_gamma_neg_mul_cpow_sub`, `tendsto_gamma_neg_mul_cpow_add`, `bilateralGammaCharExp`,
  `gtsCharExp_zero_zero`, `tendsto_gtsCharExpRaw_bilateralGamma`,
  `tendsto_gtsCharExp_bilateralGamma`, `varianceGammaCharExp`,
  `bilateralGammaCharExp_eq_varianceGammaCharExp`, `gtsMeasure_zero_eq_gamma_conv`.

## Formalization notes

- **Denominator misprint $\lambda_+$ vs. $\lambda_-$ in Eq. 2.14**: In `arXiv:2205.00586v1`,
  Theorem 2.2, Eq. 2.14, the second logarithmic term of the Bilateral Gamma characteristic
  exponent is printed as $-\alpha_- \log\bigl(1 + \frac{1}{\lambda_+} i\xi\bigr)$ with $\lambda_+$
  in the denominator instead of $\lambda_-$. Taking $\beta_\pm \to 0$ in Eq. 2.7 via Eq. 2.16
  yields $-\alpha_- \log\bigl(1 + \frac{1}{\lambda_-} i\xi\bigr)$, which is also required for
  Eq. 2.14 to reduce to the Variance-Gamma exponent Eq. 2.15 when $\alpha_+ = \alpha_- = \alpha$
  and $\lambda_+ \neq \lambda_-$. Both expressions are formalized (`bilateralGammaCharExp` and
  `bilateralGammaCharExpPaperMisprint`) and separated at
  $(\mu, \alpha_+, \alpha_-, \lambda_+, \lambda_-, \xi) = (0, 1, 1, 1, 2, 1)$ in
  `erratum_bilateralGamma_misprint`.
- **Boundary singularities at $\beta_\pm \in \{0, 1\}$ in Eq. 2.7**: `arXiv:2205.00586v1` states
  $0 \le \beta_\pm \le 1$ in Eq. 1.1 and writes Eq. 2.7 with
  $\Gamma(-\beta_\pm)\bigl((\lambda_\pm \mp i\xi)^{\beta_\pm} -
  \lambda_\pm^{\beta_\pm}\bigr)$ without excluding $\beta_\pm = 0$ or $\beta_\pm = 1$. At
  $\beta_+ = 1$ (or $\beta_- = 1$) with $\alpha_+ > 0$ (respectively $\alpha_- > 0$), the
  uncompensated kernel $e^{iy\xi} - 1$ is not integrable against $V_+(dy)$ for any $\xi \neq 0$
  (`not_integrable_cexp_sub_one_oneSidedGTSMeasure_of_one_le`). At $\beta_+ = 0$ (or $\beta_- = 0$),
  $\Gamma(-\beta_\pm)$ has a pole at $0$ while $(\lambda_\pm \mp i\xi)^0 - \lambda_\pm^0 = 0$
  vanishes for every finite complex substitute (`erratum_gtsCharExpRaw_at_zero`), whereas the true
  Lévy integral is $-\alpha_\pm \log(1 \mp i\xi/\lambda_\pm)$
  (`integral_cexp_sub_one_oneSidedGTSMeasure_zero`). The closed-form Gamma formula holds for all
  $\beta_\pm < 1$ with $\beta_\pm \neq 0$ (`gtsCharExp_eq_gtsCharExpRaw`), with the $\beta_\pm = 0$
  boundary governed by the logarithmic formula.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2205_00586

/-! ### Private Analytic and Measure-Theoretic Helpers -/

section Helpers

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h ↦ by simp [h] at hz

private lemma slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)

private lemma re_pos_log_add_log {z₁ z₂ : ℂ} (h1 : 0 < z₁.re) (h2 : 0 < z₂.re) :
    Complex.log z₁ + Complex.log z₂ = Complex.log (z₁ * z₂) := by
  have ha1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1))
  have ha2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2))
  exact (Complex.log_mul (ne_zero_of_re_pos h1) (ne_zero_of_re_pos h2)
    (by constructor <;> linarith)).symm

private lemma restrict_Ioi_oneSidedGTSMeasure (β α lam : ℝ) :
    (oneSidedGTSMeasure β α lam).restrict (Ioi (0 : ℝ)) = oneSidedGTSMeasure β α lam := by
  rw [oneSidedGTSMeasure_def, restrict_withDensity measurableSet_Ioi]
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs,
    Measure.restrict_restrict hs, ← lintegral_indicator (hs.inter measurableSet_Ioi),
    ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : 0 < x
  · by_cases hxs : x ∈ s <;> simp [hx, hxs]
  · by_cases hxs : x ∈ s <;> simp [oneSidedGTSDensity_of_nonpos (not_lt.mp hx), hx, hxs]

private lemma charFun_map_neg (ν : Measure ℝ) (ξ : ℝ) :
    charFun (ν.map Neg.neg) ξ = charFun ν (-ξ) := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map measurable_neg.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by push_cast; ring))

private lemma intervalIntegral_cexp_mul (u x : ℝ) :
    ∫ v in (0 : ℝ)..u, Complex.I * (x : ℂ) * Complex.exp (Complex.I * v * x) =
      Complex.exp (Complex.I * u * x) - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun w : ℝ ↦ Complex.exp (Complex.I * w * x))
    (fun v _ ↦ by simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).mul_const (x : ℂ)).cexp)
    ((by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable _ _)]
  simp

private lemma integral_Ioi_rpow_mul_exp_neg_mul_cexp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (v : ℝ) :
    ∫ x in Ioi (0 : ℝ),
      ((x ^ (a - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x) =
      (Real.Gamma a : ℂ) * ((r : ℂ) - Complex.I * v) ^ (-(a : ℂ)) := by
  have hcf := TauCeti.Probability.charFun_gammaMeasure ha hr v
  rw [charFun_apply_real, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha hr,
    show ∫ x in Ioi (0 : ℝ), (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x))) •
        Complex.exp ((v : ℂ) * x * Complex.I) = ((r ^ a / Real.Gamma a : ℝ) : ℂ) *
        ∫ x in Ioi (0 : ℝ), ((x ^ (a - 1) * Real.exp (-(r * x)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * v * x) by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.real_smul, show (v : ℂ) * x * Complex.I = Complex.I * v * x by ring]
      push_cast; ring] at hcf
  have hΓ : (Real.Gamma a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'
  have hra : ((r ^ a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr a).ne'
  have h1 := congrArg (((Real.Gamma a : ℂ) * ((r ^ a : ℝ) : ℂ)⁻¹) * ·) hcf
  rw [← mul_assoc, show (Real.Gamma a : ℂ) * ((r ^ a : ℝ) : ℂ)⁻¹ *
      ((r ^ a / Real.Gamma a : ℝ) : ℂ) = 1 by push_cast; field_simp [hΓ, hra], one_mul] at h1
  rw [h1, mul_assoc]; congr 1
  have hz_ne : (1 - Complex.I * (v : ℂ) / r) ≠ 0 :=
    ne_zero_of_re_pos (by simp [Complex.div_ofReal_re])
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hprod : (r : ℂ) * (1 - Complex.I * v / r) = (r : ℂ) - Complex.I * v := by
    field_simp [hr_ne]
  rw [show ((r ^ a : ℝ) : ℂ)⁻¹ = Complex.exp (Complex.log (r : ℂ) * (-(a : ℂ))) by
        rw [← Complex.cpow_def_of_ne_zero hr_ne, Complex.cpow_neg, Complex.ofReal_cpow hr.le],
    Complex.cpow_def_of_ne_zero hz_ne, ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero (hprod ▸ mul_ne_zero hr_ne hz_ne), ← hprod,
    Complex.log_ofReal_mul hr hz_ne, Complex.ofReal_log hr.le]
  congr 1; ring

private lemma integrable_oneSidedGTS_prod {β α lam : ℝ} (hβ : β < 1) (hα : 0 < α)
    (hlam : 0 < lam) (a b : ℝ) :
    Integrable (uncurry fun x v : ℝ ↦ (Complex.I * (α : ℂ)) *
        (((x ^ (-β) * Real.exp (-(lam * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc a b))) := by
  have hx_int : IntegrableOn (fun x : ℝ ↦ α * (x ^ (-β) * Real.exp (-(lam * x)))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := -β) (b := lam)
      (by linarith) one_pos hlam).congr_fun
      (fun _ _ ↦ by simp only [Real.rpow_one, neg_mul]) measurableSet_Ioi).const_mul α
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ (Complex.I * (α : ℂ)) *
      (((p.1 ^ (-β) * Real.exp (-(lam * p.1)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * p.2 * p.1))) := by
    fun_prop
  refine (hx_int.mul_prod (integrableOn_const (hs := measure_Ioc_lt_top.ne) :
    IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc a b))).mono' hmeas.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with ⟨x, v⟩ ⟨hx, _⟩
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hα, abs_of_nonneg (Real.rpow_nonneg hx.le _), abs_of_pos (Real.exp_pos _)]
  rw [show Complex.I * (v : ℂ) * (x : ℂ) = ((v * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]

private lemma integral_cexp_sub_one_oneSidedGTS_eq_intervalIntegral {β α lam : ℝ} (hβ : β < 1)
    (hα : 0 < α) (hlam : 0 < lam) (ξ : ℝ) :
    ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure β α lam) =
      ∫ v in (0 : ℝ)..ξ, (Complex.I * (α : ℂ) * (Real.Gamma (1 - β) : ℂ)) *
        ((lam : ℂ) - Complex.I * v) ^ (((β - 1 : ℝ) : ℂ)) := by
  have hiter : ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure β α lam) =
      ∫ x in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..ξ, (Complex.I * (α : ℂ)) *
        (((x ^ (-β) * Real.exp (-(lam * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) := by
    rw [oneSidedGTSMeasure_def, integral_withDensity_eq_integral_toReal_smul
        (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
        rw [oneSidedGTSDensity_of_nonpos (not_lt.mp hx), ENNReal.ofReal_zero,
          ENNReal.toReal_zero, zero_smul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (oneSidedGTSDensity_nonneg β α lam x),
      oneSidedGTSDensity_of_pos hα.le hx, Complex.real_smul,
      ← intervalIntegral_cexp_mul ξ x, ← intervalIntegral.integral_const_mul]
    have hpowC : (x : ℂ) / ((x ^ (1 + β) : ℝ) : ℂ) = ((x ^ (-β) : ℝ) : ℂ) := by
      exact_mod_cast (show x / x ^ (1 + β) = x ^ (-β) by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm, ← Real.rpow_add_one hx.ne']
        congr 1; ring)
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    push_cast; rw [← hpowC]; ring
  rw [hiter, show ∫ x in Ioi (0 : ℝ), ∫ v in (0 : ℝ)..ξ, (Complex.I * (α : ℂ)) *
        (((x ^ (-β) * Real.exp (-(lam * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) =
      ∫ v in (0 : ℝ)..ξ, ∫ x in Ioi (0 : ℝ), (Complex.I * (α : ℂ)) *
        (((x ^ (-β) * Real.exp (-(lam * x)) : ℝ) : ℂ) * Complex.exp (Complex.I * v * x)) by
      rcases le_total 0 ξ with hξ | hξ
      · rw [intervalIntegral.integral_of_le hξ,
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_le hξ]
        exact integral_integral_swap (integrable_oneSidedGTS_prod hβ hα hlam 0 ξ)
      · rw [intervalIntegral.integral_of_ge hξ,
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ intervalIntegral.integral_of_ge hξ,
          integral_neg]
        exact congrArg Neg.neg
          (integral_integral_swap (integrable_oneSidedGTS_prod hβ hα hlam ξ 0))]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hinner := integral_Ioi_rpow_mul_exp_neg_mul_cexp (a := 1 - β) (r := lam)
    (by linarith) hlam v
  rw [show (1 - β : ℝ) - 1 = -β by ring] at hinner
  rw [integral_const_mul, hinner,
    show -((1 - β : ℝ) : ℂ) = ((β - 1 : ℝ) : ℂ) by push_cast; ring]
  ring

end Helpers

/-! ### GTS Characteristic Exponent and Closed-Form Gamma Representation -/

section CharacteristicExponent

/-- Pure-jump finite-variation characteristic exponent of the 7-parameter Generalized Tempered
Stable distribution: `Ψ(ξ) = i μ ξ + ∫ (exp(i ξ x) - 1) V(dx)`. -/
def gtsCharExp (μ βPos βNeg αPos αNeg lamPos lamNeg ξ : ℝ) : ℂ :=
  pureJumpCharExp (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) μ ξ

theorem gtsCharExp_def (μ βPos βNeg αPos αNeg lamPos lamNeg ξ : ℝ) :
    gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ =
      pureJumpCharExp (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) μ ξ := by rfl

@[simp, grind =] theorem gtsCharExp_zero (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg 0 = 0 := pureJumpCharExp_zero _ μ

/-- Characteristic exponent `p.charExp ξ` associated with a parameter vector `p : GTSParams`. -/
def GTSParams.charExp (p : GTSParams) (ξ : ℝ) : ℂ :=
  gtsCharExp p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg ξ

theorem GTSParams.charExp_def (p : GTSParams) (ξ : ℝ) :
    p.charExp ξ = gtsCharExp p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg ξ := by rfl

@[simp, grind =] theorem GTSParams.charExp_zero (p : GTSParams) : p.charExp 0 = 0 :=
  gtsCharExp_zero _ _ _ _ _ _ _

/-- Closed-form Gamma representation of the GTS characteristic exponent:
`i μ ξ + α₊ Γ(-β₊) ((λ₊ - i ξ)^β₊ - λ₊^β₊) + α₋ Γ(-β₋) ((λ₋ + i ξ)^β₋ - λ₋^β₋)`. -/
def gtsCharExpRaw (μ βPos βNeg αPos αNeg lamPos lamNeg ξ : ℝ) : ℂ :=
  Complex.I * μ * ξ +
    (αPos : ℂ) * Complex.Gamma (-βPos) *
      (((lamPos : ℂ) - Complex.I * ξ) ^ (βPos : ℂ) - (lamPos : ℂ) ^ (βPos : ℂ)) +
    (αNeg : ℂ) * Complex.Gamma (-βNeg) *
      (((lamNeg : ℂ) + Complex.I * ξ) ^ (βNeg : ℂ) - (lamNeg : ℂ) ^ (βNeg : ℂ))

theorem gtsCharExpRaw_def (μ βPos βNeg αPos αNeg lamPos lamNeg ξ : ℝ) :
    gtsCharExpRaw μ βPos βNeg αPos αNeg lamPos lamNeg ξ =
      Complex.I * μ * ξ +
        (αPos : ℂ) * Complex.Gamma (-βPos) *
          (((lamPos : ℂ) - Complex.I * ξ) ^ (βPos : ℂ) - (lamPos : ℂ) ^ (βPos : ℂ)) +
        (αNeg : ℂ) * Complex.Gamma (-βNeg) *
          (((lamNeg : ℂ) + Complex.I * ξ) ^ (βNeg : ℂ) - (lamNeg : ℂ) ^ (βNeg : ℂ)) := by rfl

@[simp, grind =] theorem gtsCharExpRaw_zero (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsCharExpRaw μ βPos βNeg αPos αNeg lamPos lamNeg 0 = 0 := by simp [gtsCharExpRaw_def]

/-- Closed-form Gamma characteristic exponent associated with `p : GTSParams`. -/
def GTSParams.charExpRaw (p : GTSParams) (ξ : ℝ) : ℂ :=
  gtsCharExpRaw p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg ξ

theorem GTSParams.charExpRaw_def (p : GTSParams) (ξ : ℝ) :
    p.charExpRaw ξ = gtsCharExpRaw p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg ξ := by rfl

@[simp, grind =] theorem GTSParams.charExpRaw_zero (p : GTSParams) : p.charExpRaw 0 = 0 :=
  gtsCharExpRaw_zero _ _ _ _ _ _ _

/-- Decomposition of `gtsCharExp` into linear drift plus positive and negative one-sided Lévy
integrals in the finite-variation regime `β₊ < 1, β₋ < 1`. -/
theorem gtsCharExp_eq_add {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ =
      Complex.I * μ * ξ +
        (∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure βPos αPos lamPos)) +
        (∫ x, (Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * x) - 1)
          ∂(oneSidedGTSMeasure βNeg αNeg lamNeg)) := by
  rw [gtsCharExp_def, gtsLevyMeasure_eq_add_neg, show μ = μ + 0 by ring,
    pureJumpCharExp_add (isFiniteVariationLevyMeasure_oneSidedGTSMeasure hβPos hαPos hlamPos)
      (isFiniteVariationLevyMeasure_map_neg
        (isFiniteVariationLevyMeasure_oneSidedGTSMeasure hβNeg hαNeg hlamNeg)),
    show (0 : ℝ) = -0 by ring, pureJumpCharExp_map_neg, pureJumpCharExp_def, pureJumpCharExp_def]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, add_zero, neg_zero, add_assoc]

/-- One-sided exponential-tilt Fourier integral for all `β < 1` with `β ≠ 0`, `0 ≤ α`, `0 < lam`. -/
theorem integral_cexp_sub_one_oneSidedGTSMeasure {β α lam : ℝ} (hβ : β < 1) (hβ0 : β ≠ 0)
    (hα : 0 ≤ α) (hlam : 0 < lam) (ξ : ℝ) :
    ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure β α lam) =
      (α : ℂ) * Complex.Gamma (-β) *
        (((lam : ℂ) - Complex.I * ξ) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ)) := by
  rcases hα.eq_or_lt with rfl | hαp
  · simp
  · rw [integral_cexp_sub_one_oneSidedGTS_eq_intervalIntegral hβ hαp hlam ξ]
    have hΓ_rel : Complex.Gamma (-(β : ℂ)) * (β : ℂ) = -(Real.Gamma (1 - β) : ℂ) := by
      have h1 := Complex.Gamma_add_one (-(β : ℂ)) (by exact_mod_cast neg_ne_zero.mpr hβ0)
      rw [show -(β : ℂ) + 1 = ((1 - β : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal] at h1
      linear_combination h1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ ↦ (α : ℂ) * Complex.Gamma (-β) * ((lam : ℂ) - Complex.I * w) ^ (β : ℂ))
      (f' := fun v : ℝ ↦
        (Complex.I * (α : ℂ) * (Real.Gamma (1 - β) : ℂ)) *
          ((lam : ℂ) - Complex.I * v) ^ ((β - 1 : ℝ) : ℂ))
      (a := (0 : ℝ)) (b := ξ)
      (fun v _ ↦ by
        have hlin : HasDerivAt (fun w : ℝ ↦ (lam : ℂ) - Complex.I * (w : ℂ)) (-Complex.I) v := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul Complex.I).const_sub (lam : ℂ)
        have hcomp := (((hasDerivAt_id ((lam : ℂ) - Complex.I * v)).cpow_const
          (slitPlane_of_re_pos (by simp [hlam])) (c := (β : ℂ))).scomp v hlin).const_mul
            ((α : ℂ) * Complex.Gamma (-β))
        simp only [Function.comp_def, smul_eq_mul, id_eq, mul_one] at hcomp
        convert hcomp using 1
        rw [show ((β - 1 : ℝ) : ℂ) = (β : ℂ) - 1 by push_cast; ring]
        linear_combination Complex.I * (α : ℂ) * ((lam : ℂ) - Complex.I * v) ^ ((β : ℂ) - 1) *
          hΓ_rel)
      ((continuous_const.mul (Continuous.cpow (by fun_prop) continuous_const fun _ ↦
        slitPlane_of_re_pos (by simp [hlam]))).intervalIntegrable _ _)
    rw [hftc]
    simp only [Complex.ofReal_zero, mul_zero, sub_zero, mul_sub]

/-- One-sided exponential-tilt Fourier integral in the infinite-activity regime `0 < β < 1`. -/
theorem integral_cexp_sub_one_oneSidedGTSMeasure_of_pos {β α lam : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hα : 0 ≤ α) (hlam : 0 < lam) (ξ : ℝ) :
    ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure β α lam) =
      (α : ℂ) * Complex.Gamma (-β) *
        (((lam : ℂ) - Complex.I * ξ) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ)) :=
  integral_cexp_sub_one_oneSidedGTSMeasure hβ1 hβ0.ne' hα hlam ξ

/-- One-sided exponential-tilt Fourier integral in the finite-activity compound Poisson regime
`β < 0`. -/
theorem integral_cexp_sub_one_oneSidedGTSMeasure_of_neg {β α lam : ℝ} (hβ : β < 0) (hα : 0 ≤ α)
    (hlam : 0 < lam) (ξ : ℝ) :
    ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure β α lam) =
      (α : ℂ) * Complex.Gamma (-β) *
        (((lam : ℂ) - Complex.I * ξ) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ)) :=
  integral_cexp_sub_one_oneSidedGTSMeasure (hβ.trans zero_lt_one) hβ.ne hα hlam ξ

/-- One-sided exponential-tilt Fourier integral at the Gamma boundary `β = 0`:
`∫ (exp(i ξ x) - 1) V_+(dx) = -α log(1 - i ξ / λ)`. -/
theorem integral_cexp_sub_one_oneSidedGTSMeasure_zero {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (ξ : ℝ) :
    ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure 0 α lam) =
      -(α : ℂ) * Complex.log (1 - Complex.I * ξ / lam) := by
  rcases hα.eq_or_lt with rfl | hαp
  · simp
  · rw [integral_cexp_sub_one_oneSidedGTS_eq_intervalIntegral zero_lt_one hαp hlam ξ]
    simp only [sub_zero, Real.Gamma_one, Complex.ofReal_one, mul_one, zero_sub,
      Complex.ofReal_neg, Complex.cpow_neg_one]
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hne : ∀ v : ℝ, (lam : ℂ) - Complex.I * v ≠ 0 :=
      fun v ↦ ne_zero_of_re_pos (by simp [hlam])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun w : ℝ ↦ -(α : ℂ) * Complex.log (1 - Complex.I * w / lam))
      (f' := fun v : ℝ ↦ Complex.I * (α : ℂ) * ((lam : ℂ) - Complex.I * v)⁻¹)
      (a := (0 : ℝ)) (b := ξ)
      (fun v _ ↦ by
        have hlin : HasDerivAt (fun w : ℝ ↦ (1 : ℂ) - Complex.I * (w : ℂ) / lam)
            (-Complex.I / lam) v := by
          simpa [neg_div] using (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
            Complex.I).div_const (lam : ℂ)).const_sub (1 : ℂ)
        have hcomp := ((Complex.hasDerivAt_log
          (slitPlane_of_re_pos (by simp [Complex.div_ofReal_re]))).scomp v
            hlin).const_mul (-(α : ℂ))
        simp only [Function.comp_def, smul_eq_mul] at hcomp
        convert hcomp using 1
        rw [show (1 : ℂ) - Complex.I * v / lam = ((lam : ℂ) - Complex.I * v) / lam by
          field_simp [hlam_ne]]
        field_simp [hlam_ne, hne v])
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)).intervalIntegrable _ _)
    rw [hftc]; simp

/-- **Closed-form GTS characteristic exponent**: for all `β₊ < 1`, `β₋ < 1` with `β₊ ≠ 0`,
`β₋ ≠ 0`, `α₊, α₋ ≥ 0`, and `λ₊, λ₋ > 0`, `gtsCharExp` equals `gtsCharExpRaw`. -/
theorem gtsCharExp_eq_gtsCharExpRaw {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hβPos0 : βPos ≠ 0) (hβNeg0 : βNeg ≠ 0)
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (ξ : ℝ) :
    gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ =
      gtsCharExpRaw μ βPos βNeg αPos αNeg lamPos lamNeg ξ := by
  rw [gtsCharExp_eq_add hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ,
    integral_cexp_sub_one_oneSidedGTSMeasure hβPos hβPos0 hαPos hlamPos ξ,
    integral_cexp_sub_one_oneSidedGTSMeasure hβNeg hβNeg0 hαNeg hlamNeg (-ξ),
    gtsCharExpRaw_def]
  simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add]

/-- Closed-form Gamma representation for any `p : GTSParams` with nonzero stability indices. -/
theorem GTSParams.charExp_eq_charExpRaw (p : GTSParams) (hβPos0 : p.βPos ≠ 0)
    (hβNeg0 : p.βNeg ≠ 0) (ξ : ℝ) : p.charExp ξ = p.charExpRaw ξ :=
  gtsCharExp_eq_gtsCharExpRaw p.βPos_lt_one p.βNeg_lt_one hβPos0 hβNeg0
    p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos ξ

/-- Boundary GTS characteristic exponent when `β₊ = 0` and `β₋ < 1`, `β₋ ≠ 0`. -/
theorem gtsCharExp_zero_left {μ βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβNeg : βNeg < 1) (hβNeg0 : βNeg ≠ 0) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    gtsCharExp μ 0 βNeg αPos αNeg lamPos lamNeg ξ =
      Complex.I * μ * ξ - (αPos : ℂ) * Complex.log (1 - Complex.I * ξ / lamPos) +
        (αNeg : ℂ) * Complex.Gamma (-βNeg) *
          (((lamNeg : ℂ) + Complex.I * ξ) ^ (βNeg : ℂ) - (lamNeg : ℂ) ^ (βNeg : ℂ)) := by
  rw [gtsCharExp_eq_add zero_lt_one hβNeg hαPos hαNeg hlamPos hlamNeg ξ,
    integral_cexp_sub_one_oneSidedGTSMeasure_zero hαPos hlamPos ξ,
    integral_cexp_sub_one_oneSidedGTSMeasure hβNeg hβNeg0 hαNeg hlamNeg (-ξ)]
  simp only [Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
  ring

/-- Boundary GTS characteristic exponent when `β₋ = 0` and `β₊ < 1`, `β₊ ≠ 0`. -/
theorem gtsCharExp_zero_right {μ βPos αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβPos0 : βPos ≠ 0) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    gtsCharExp μ βPos 0 αPos αNeg lamPos lamNeg ξ =
      Complex.I * μ * ξ +
        (αPos : ℂ) * Complex.Gamma (-βPos) *
          (((lamPos : ℂ) - Complex.I * ξ) ^ (βPos : ℂ) - (lamPos : ℂ) ^ (βPos : ℂ)) -
        (αNeg : ℂ) * Complex.log (1 + Complex.I * ξ / lamNeg) := by
  rw [gtsCharExp_eq_add hβPos zero_lt_one hαPos hαNeg hlamPos hlamNeg ξ,
    integral_cexp_sub_one_oneSidedGTSMeasure hβPos hβPos0 hαPos hlamPos ξ,
    integral_cexp_sub_one_oneSidedGTSMeasure_zero hαNeg hlamNeg (-ξ)]
  have harg : (1 : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) / lamNeg = 1 + Complex.I * ξ / lamNeg := by
    push_cast; ring
  rw [harg]
  ring

/-- Boundary divergence at `β ≥ 1`: for `1 ≤ β`, `α > 0`, `λ > 0`, and `ξ ≠ 0`, the uncompensated
Fourier kernel `x ↦ exp(i ξ x) - 1` is not integrable against `oneSidedGTSMeasure β α lam`. -/
theorem not_integrable_cexp_sub_one_oneSidedGTSMeasure_of_one_le {β α lam : ℝ} (hβ : 1 ≤ β)
    (hα : 0 < α) (hlam : 0 < lam) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ¬ Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ξ * x) - 1)
      (oneSidedGTSMeasure β α lam) := by
  intro hint
  have him : Integrable (fun x : ℝ ↦ Real.sin (ξ * x)) (oneSidedGTSMeasure β α lam) := by
    refine hint.im.congr (ae_of_all _ fun x ↦ ?_)
    change (Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) - 1).im = Real.sin (ξ * x)
    rw [Complex.sub_im, Complex.one_im, sub_zero,
      show Complex.I * (ξ : ℂ) * (x : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  have hint_pos : IntegrableOn (fun x : ℝ ↦ (α * Real.exp (-(lam * x)) / x ^ (1 + β)) *
      Real.sin (ξ * x)) (Ioi 0) := by
    rw [oneSidedGTSMeasure_def, integrable_withDensity_iff_integrable_smul'
        (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union] at him
    refine him.2.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    simp only [oneSidedGTSDensity_of_pos hα.le hx0, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
  let δ : ℝ := min (1 / 2) (1 / |ξ|); have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hδ_pos : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr hξ_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _; have hδ_le_inv : δ ≤ 1 / |ξ| := min_le_right _ _
  have hdom : IntegrableOn (fun x : ℝ ↦ (|ξ| * α * Real.exp (-lam) / 2) * x ^ (-(1 : ℝ)))
      (Ioo 0 δ) := by
    refine (hint_pos.mono_set Ioo_subset_Ioi_self).norm.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1; have hx1 : x < 1 := hx.2.trans_le (by linarith)
    have hξx_le : |ξ| * x ≤ 1 :=
      (mul_le_mul_of_nonneg_left hx.2.le hξ_pos.le).trans
        ((mul_le_mul_of_nonneg_left hδ_le_inv hξ_pos.le).trans_eq (mul_one_div_cancel hξ_pos.ne'))
    have hsin : |ξ| * x / 2 ≤ |Real.sin (ξ * x)| := by
      have habs : |Real.sin (ξ * x)| = Real.sin (|ξ| * x) := by
        rcases le_or_gt 0 ξ with hξ0 | hξ0
        · rw [abs_of_nonneg hξ0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg hξ0 hx0.le) ((abs_of_nonneg hξ0 ▸ hξx_le).trans
              (by linarith [Real.two_le_pi])))]
        · rw [abs_of_neg hξ0, show ξ * x = -((-ξ) * x) by ring, Real.sin_neg, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hx0.le)
              ((abs_of_neg hξ0 ▸ hξx_le).trans (by linarith [Real.two_le_pi])))]
      have hξx_pos : 0 < |ξ| * x := mul_pos hξ_pos hx0
      have hcube := Real.sin_gt_sub_cube hξx_pos; rw [habs]; nlinarith [sq_nonneg (|ξ| * x)]
    have hexp : Real.exp (-lam) ≤ Real.exp (-(lam * x)) := Real.exp_le_exp.mpr (by nlinarith)
    have hpow_le : x ^ (-(1 : ℝ)) ≤ x ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le (by linarith)
    have hpow_eq : x / x ^ (1 + β) = x ^ (-β) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le, mul_comm, ← Real.rpow_add_one hx0.ne']
      congr 1; ring
    rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg hα.le (Real.exp_nonneg _)) (Real.rpow_nonneg hx0.le _))]
    calc (|ξ| * α * Real.exp (-lam) / 2) * x ^ (-(1 : ℝ))
        ≤ (|ξ| * α * Real.exp (-lam) / 2) * x ^ (-β) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (α * Real.exp (-lam) / x ^ (1 + β)) * (|ξ| * x / 2) := by rw [← hpow_eq]; ring
      _ ≤ (α * Real.exp (-(lam * x)) / x ^ (1 + β)) * |Real.sin (ξ * x)| :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hα.le)
            (Real.rpow_nonneg hx0.le _)) hsin (by positivity) (by positivity)
  have hc_ne : |ξ| * α * Real.exp (-lam) / 2 ≠ 0 := by positivity
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 : ℝ))) (Ioo 0 δ) := by
    simpa [IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc_ne)] using hdom
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ_pos] at hrpow; linarith

/-- Boundary singularity at `β₊ = β₋ = 0`: `Complex.Gamma` has no finite punctured limit at `0`,
and for every choice of finite complex numbers `gPos gNeg : ℂ` substituted for `Γ(-β₊)` and
`Γ(-β₋)`, the algebraic factor `(λ± ∓ iξ)^0 - λ±^0` vanishes at `(0, 1, 1, 1, 1, 1)`, whereas
`gtsCharExp 0 0 0 1 1 1 1 1 = -Complex.log 2 ≠ 0`. -/
theorem erratum_gtsCharExpRaw_at_zero :
    (¬ ∃ L : ℂ, Tendsto Complex.Gamma (𝓝[≠] 0) (𝓝 L)) ∧
      gtsCharExp 0 0 0 1 1 1 1 1 = -Complex.log 2 ∧
      ∀ gPos gNeg : ℂ,
        Complex.I * (0 : ℂ) * 1 +
            (1 : ℂ) * gPos * (((1 : ℂ) - Complex.I * 1) ^ (0 : ℂ) - (1 : ℂ) ^ (0 : ℂ)) +
            (1 : ℂ) * gNeg * (((1 : ℂ) + Complex.I * 1) ^ (0 : ℂ) - (1 : ℂ) ^ (0 : ℂ)) ≠
          gtsCharExp 0 0 0 1 1 1 1 1 := by
  have hpole : ¬ ∃ L : ℂ, Tendsto Complex.Gamma (𝓝[≠] 0) (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hmul : Tendsto (fun s : ℂ ↦ s * Complex.Gamma s) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hL
    have h1_diff : DifferentiableAt ℂ Complex.Gamma 1 :=
      Complex.differentiableAt_Gamma 1 fun m hm ↦ by
        have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hadd : Tendsto (fun s : ℂ ↦ s + 1) (𝓝[≠] 0) (𝓝 1) :=
      ((continuous_id.add continuous_const).tendsto' 0 1 (zero_add 1)).mono_left nhdsWithin_le_nhds
    have hshift : Tendsto (fun s : ℂ ↦ Complex.Gamma (s + 1)) (𝓝[≠] 0) (𝓝 1) := by
      have h0 := h1_diff.continuousAt.tendsto.comp hadd; rwa [Complex.Gamma_one] at h0
    have hev : (fun s : ℂ ↦ s * Complex.Gamma s) =ᶠ[𝓝[≠] (0 : ℂ)] fun s ↦ Complex.Gamma (s + 1) :=
      eventually_mem_nhdsWithin.mono fun s hs ↦ (Complex.Gamma_add_one s hs).symm
    exact zero_ne_one (tendsto_nhds_unique (hmul.congr' hev) hshift)
  have htrue : gtsCharExp 0 0 0 1 1 1 1 1 = -Complex.log 2 := by
    rw [gtsCharExp_eq_add zero_lt_one zero_lt_one zero_le_one zero_le_one zero_lt_one zero_lt_one 1,
      integral_cexp_sub_one_oneSidedGTSMeasure_zero zero_le_one zero_lt_one 1,
      integral_cexp_sub_one_oneSidedGTSMeasure_zero zero_le_one zero_lt_one (-1)]
    have harg : (1 : ℂ) - Complex.I * ((-1 : ℝ) : ℂ) / (1 : ℝ) = 1 + Complex.I := by push_cast; ring
    rw [harg]; simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_one, div_one,
      mul_one]
    have hlog := re_pos_log_add_log (z₁ := (1 : ℂ) - Complex.I) (z₂ := (1 : ℂ) + Complex.I)
      (by simp) (by simp)
    have hprod : ((1 : ℂ) - Complex.I) * ((1 : ℂ) + Complex.I) = 2 := by
      ring_nf; rw [Complex.I_sq]; norm_num
    rw [hprod] at hlog; rw [← mul_add, hlog]; ring
  refine ⟨hpole, htrue, fun gPos gNeg heq ↦ ?_⟩
  simp only [Complex.cpow_zero, sub_self, mul_zero, zero_mul, add_zero, htrue] at heq
  have hexp := congrArg (fun z : ℂ ↦ Complex.exp (-z)) heq
  simp only [neg_zero, Complex.exp_zero, neg_neg, Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0)]
    at hexp
  exact absurd (congrArg Complex.re hexp) (by norm_num)

end CharacteristicExponent

/-! ### PRM Lévy Process Realization, Convolution Decomposition, and Density -/

section ProcessAndMeasure

/-- Product Poisson random measure probability space carrying two independent one-sided GTS
subordinators with Lévy measures `oneSidedGTSMeasure βPos αPos lamPos` and
`oneSidedGTSMeasure βNeg αNeg lamNeg`. -/
def gtsSampleMeasure (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    Measure (Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure βPos αPos lamPos)).poissonLaw.prod
    (((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure βNeg αNeg lamNeg)).poissonLaw)

theorem gtsSampleMeasure_def (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsSampleMeasure βPos βNeg αPos αNeg lamPos lamNeg =
      ((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure βPos αPos lamPos)).poissonLaw.prod
        (((volume.restrict (Ioi (0 : ℝ))).prod
          (oneSidedGTSMeasure βNeg αNeg lamNeg)).poissonLaw) := by rfl

/-- `gtsSampleMeasure` is a probability measure for all parameter values. -/
instance instIsProbabilityMeasureGtsSampleMeasure (βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    IsProbabilityMeasure (gtsSampleMeasure βPos βNeg αPos αNeg lamPos lamNeg) := by
  rw [gtsSampleMeasure_def]
  infer_instance

/-- Marginal law at time `t` of the canonical one-sided GTS subordinator `TS(β, α, λ)`. -/
def oneSidedGTSLaw (t β α lam : ℝ) : Measure ℝ :=
  (((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure β α lam)).poissonLaw).map
    (prmSubordinator (oneSidedGTSMeasure β α lam) t)

theorem oneSidedGTSLaw_def (t β α lam : ℝ) :
    oneSidedGTSLaw t β α lam =
      (((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure β α lam)).poissonLaw).map
        (prmSubordinator (oneSidedGTSMeasure β α lam) t) := by rfl

/-- Nonnegativity of `prmSubordinator Q t ω` everywhere on `Measure (ℝ × ℝ)`. -/
theorem prmSubordinator_nonneg (Q : Measure ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    0 ≤ prmSubordinator Q t ω := by
  classical
  rw [prmSubordinator_def]
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- `oneSidedGTSLaw t β α lam` is a probability measure for `t ≥ 0`, `β < 1`, `α ≥ 0`, `λ > 0`. -/
theorem isProbabilityMeasure_oneSidedGTSLaw {t β α lam : ℝ} (ht : 0 ≤ t) (hβ : β < 1)
    (hα : 0 ≤ α) (hlam : 0 < lam) : IsProbabilityMeasure (oneSidedGTSLaw t β α lam) := by
  rw [oneSidedGTSLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((isSubordinator_prmSubordinator
      (isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα hlam)).1.measurable_eval
        ht).aemeasurable).mpr inferInstance

/-- `oneSidedGTSLaw t β α lam` is supported on `[0, ∞)` (assigns zero mass to `(-∞, 0)`). -/
theorem oneSidedGTSLaw_Iio_zero {t β α lam : ℝ} (ht : 0 ≤ t) (hβ : β < 1)
    (hα : 0 ≤ α) (hlam : 0 < lam) : oneSidedGTSLaw t β α lam (Iio 0) = 0 := by
  have hm := (isSubordinator_prmSubordinator
    (isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα hlam)).1.measurable_eval ht
  rw [oneSidedGTSLaw_def, Measure.map_apply hm measurableSet_Iio,
    show prmSubordinator (oneSidedGTSMeasure β α lam) t ⁻¹' Iio 0 = ∅ from
      eq_empty_iff_forall_notMem.mpr fun ω hω ↦
        not_lt_of_ge (prmSubordinator_nonneg _ t ω) hω,
    measure_empty]

private lemma neg_subordinatorCharExponent_oneSidedGTSMeasure (β α lam z : ℝ) :
    -subordinatorCharExponent (oneSidedGTSMeasure β α lam) z =
      ∫ x, (Complex.exp (Complex.I * z * x) - 1) ∂(oneSidedGTSMeasure β α lam) := by
  rw [subordinatorCharExponent_def, restrict_Ioi_oneSidedGTSMeasure, ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- Exact characteristic function of `oneSidedGTSLaw t β α lam`. -/
theorem charFun_oneSidedGTSLaw {t β α lam : ℝ} (ht : 0 ≤ t) (hβ : β < 1)
    (hα : 0 ≤ α) (hlam : 0 < lam) (ξ : ℝ) :
    charFun (oneSidedGTSLaw t β α lam) ξ =
      Complex.exp ((t : ℂ) *
        ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure β α lam)) := by
  have hQ := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα hlam
  have hm := (isSubordinator_prmSubordinator hQ).1.measurable_eval ht
  rw [oneSidedGTSLaw_def, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    show ∫ ω, Complex.exp ((ξ : ℂ) * (prmSubordinator (oneSidedGTSMeasure β α lam) t ω : ℂ) *
        Complex.I) ∂((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure β α lam)).poissonLaw =
      ∫ ω, Complex.exp (Complex.I * (ξ : ℂ) *
        (prmSubordinator (oneSidedGTSMeasure β α lam) t ω : ℂ))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure β α lam)).poissonLaw by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ congrArg Complex.exp (by ring)),
    charFun_prmSubordinator hQ ht ξ,
    show -(t : ℂ) * subordinatorCharExponent (oneSidedGTSMeasure β α lam) ξ =
      (t : ℂ) * (-subordinatorCharExponent (oneSidedGTSMeasure β α lam) ξ) by ring,
    neg_subordinatorCharExponent_oneSidedGTSMeasure]

/-- Canonical càdlàg GTS Lévy process `Y_t = t μ + X_{+,t} - X_{-,t}` on the product PRM
probability space `gtsSampleMeasure`. -/
def gtsProcess (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (t : ℝ)
    (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) : ℝ :=
  t * μ + prmSubordinator (oneSidedGTSMeasure βPos αPos lamPos) t p.1 -
    prmSubordinator (oneSidedGTSMeasure βNeg αNeg lamNeg) t p.2

theorem gtsProcess_def (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) (t : ℝ)
    (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) :
    gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg t p =
      t * μ + prmSubordinator (oneSidedGTSMeasure βPos αPos lamPos) t p.1 -
        prmSubordinator (oneSidedGTSMeasure βNeg αNeg lamNeg) t p.2 := by rfl

/-- Marginal distribution of the GTS Lévy process at time `t`. -/
def gtsTimeMeasure (t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) : Measure ℝ :=
  (gtsSampleMeasure βPos βNeg αPos αNeg lamPos lamNeg).map
    (gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg t)

theorem gtsTimeMeasure_def (t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg =
      (gtsSampleMeasure βPos βNeg αPos αNeg lamPos lamNeg).map
        (gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg t) := by rfl

/-- Unit-time Generalized Tempered Stable distribution `GTS(μ, β₊, β₋, α₊, α₋, λ₊, λ₋)`. -/
def gtsMeasure (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) : Measure ℝ :=
  gtsTimeMeasure 1 μ βPos βNeg αPos αNeg lamPos lamNeg

theorem gtsMeasure_def (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg =
      gtsTimeMeasure 1 μ βPos βNeg αPos αNeg lamPos lamNeg := by rfl

/-- Canonical GTS Lévy process associated with a parameter vector `p : GTSParams`. -/
def GTSParams.process (p : GTSParams) : ℝ → Measure (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ :=
  gtsProcess p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg

theorem GTSParams.process_def (p : GTSParams) :
    p.process = gtsProcess p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg := by rfl

/-- Marginal law at time `t` associated with `p : GTSParams`. -/
def GTSParams.timeMeasure (p : GTSParams) (t : ℝ) : Measure ℝ :=
  gtsTimeMeasure t p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg

theorem GTSParams.timeMeasure_def (p : GTSParams) (t : ℝ) :
    p.timeMeasure t = gtsTimeMeasure t p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg := by rfl

/-- Unit-time GTS probability law associated with `p : GTSParams`. -/
def GTSParams.measure (p : GTSParams) : Measure ℝ :=
  gtsMeasure p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg

theorem GTSParams.measure_def (p : GTSParams) :
    p.measure = gtsMeasure p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg := by rfl

/-- `gtsProcess` is a genuine càdlàg Lévy process under `gtsSampleMeasure` in the finite-variation
regime `β₊ < 1, β₋ < 1`. -/
theorem isLevyProcess_gtsProcess (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    IsLevyProcess (gtsSampleMeasure βPos βNeg αPos αNeg lamPos lamNeg)
      (gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg) := by
  have h1 := (isSubordinator_prmSubordinator
    (isSubordinatorLevyMeasure_oneSidedGTSMeasure hβPos hαPos hlamPos)).isLevyProcess
  have h2 := isLevyProcess_neg (isSubordinator_prmSubordinator
    (isSubordinatorLevyMeasure_oneSidedGTSMeasure hβNeg hαNeg hlamNeg)).isLevyProcess
  have hsum := isLevyProcess_add_mul_const (isLevyProcess_prod_add h1 h2) μ
  have heq : (fun (t : ℝ) (p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ)) ↦
      (prmSubordinator (oneSidedGTSMeasure βPos αPos lamPos) t p.1 +
        -prmSubordinator (oneSidedGTSMeasure βNeg αNeg lamNeg) t p.2) + t • μ) =
      gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg := by
    ext t p; simp only [gtsProcess_def, smul_eq_mul]; ring
  rwa [heq, ← gtsSampleMeasure_def] at hsum

/-- Every `GTSParams` parameter vector generates a càdlàg Lévy process. -/
theorem GTSParams.isLevyProcess (p : GTSParams) :
    IsLevyProcess (gtsSampleMeasure p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg) p.process :=
  isLevyProcess_gtsProcess p.μ p.βPos_lt_one p.βNeg_lt_one
    p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos

/-- `gtsTimeMeasure t ...` is a probability measure for `t ≥ 0` in the finite-variation regime. -/
theorem isProbabilityMeasure_gtsTimeMeasure {t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    IsProbabilityMeasure (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) := by
  rw [gtsTimeMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((isLevyProcess_gtsProcess μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).measurable_eval
      ht).aemeasurable).mpr inferInstance

/-- `gtsMeasure` is a probability measure in the finite-variation regime. -/
theorem isProbabilityMeasure_gtsMeasure (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
  isProbabilityMeasure_gtsTimeMeasure zero_le_one hβPos hβNeg hαPos hαNeg hlamPos hlamNeg

/-- `p.measure` is a probability measure for every `p : GTSParams`. -/
instance instIsProbabilityMeasureGTSParamsMeasure (p : GTSParams) :
    IsProbabilityMeasure p.measure :=
  isProbabilityMeasure_gtsMeasure p.μ p.βPos_lt_one p.βNeg_lt_one
    p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos

/-- Exact characteristic function of `gtsTimeMeasure t ...` for `t ≥ 0`:
`charFun (gtsTimeMeasure t ...) ξ = exp (t * gtsCharExp ... ξ)`. -/
theorem charFun_gtsTimeMeasure {t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    charFun (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) ξ =
      Complex.exp ((t : ℂ) * gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ) := by
  have hQPos := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβPos hαPos hlamPos
  have hQNeg := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβNeg hαNeg hlamNeg
  have hm := (isLevyProcess_gtsProcess μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).measurable_eval ht
  rw [gtsTimeMeasure_def, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop),
    gtsSampleMeasure_def]
  have hsplit : (fun p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      Complex.exp ((ξ : ℂ) * (gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg t p : ℂ) *
        Complex.I)) =
      fun p ↦ Complex.exp (Complex.I * (t : ℂ) * μ * ξ) *
        (Complex.exp (Complex.I * (ξ : ℂ) *
            (prmSubordinator (oneSidedGTSMeasure βPos αPos lamPos) t p.1 : ℂ)) *
          Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) *
            (prmSubordinator (oneSidedGTSMeasure βNeg αNeg lamNeg) t p.2 : ℂ))) := by
    ext p
    rw [← Complex.exp_add, ← Complex.exp_add, gtsProcess_def]
    congr 1; push_cast; ring
  rw [hsplit, integral_const_mul,
    MeasureTheory.integral_prod_mul
      (f := fun ω₁ : Measure (ℝ × ℝ) ↦ Complex.exp (Complex.I * (ξ : ℂ) *
        (prmSubordinator (oneSidedGTSMeasure βPos αPos lamPos) t ω₁ : ℂ)))
      (g := fun ω₂ : Measure (ℝ × ℝ) ↦ Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) *
        (prmSubordinator (oneSidedGTSMeasure βNeg αNeg lamNeg) t ω₂ : ℂ))),
    charFun_prmSubordinator hQPos ht ξ, charFun_prmSubordinator hQNeg ht (-ξ),
    ← Complex.exp_add, ← Complex.exp_add,
    gtsCharExp_eq_add hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ]
  congr 1
  rw [show -(t : ℂ) * subordinatorCharExponent (oneSidedGTSMeasure βPos αPos lamPos) ξ =
        (t : ℂ) * (-subordinatorCharExponent (oneSidedGTSMeasure βPos αPos lamPos) ξ) by ring,
    show -(t : ℂ) * subordinatorCharExponent (oneSidedGTSMeasure βNeg αNeg lamNeg) (-ξ) =
        (t : ℂ) * (-subordinatorCharExponent (oneSidedGTSMeasure βNeg αNeg lamNeg) (-ξ)) by ring,
    neg_subordinatorCharExponent_oneSidedGTSMeasure,
    neg_subordinatorCharExponent_oneSidedGTSMeasure]
  ring

/-- Exact characteristic function of `gtsMeasure`:
`charFun (gtsMeasure μ ...) ξ = exp (gtsCharExp μ ... ξ)`. -/
theorem charFun_gtsMeasure (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) ξ =
      Complex.exp (gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ) := by
  rw [gtsMeasure_def,
    charFun_gtsTimeMeasure zero_le_one hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ,
    Complex.ofReal_one, one_mul]

/-- Exact characteristic function of `p.measure` for any `p : GTSParams`. -/
theorem GTSParams.charFun_measure (p : GTSParams) (ξ : ℝ) :
    charFun p.measure ξ = Complex.exp (p.charExp ξ) :=
  charFun_gtsMeasure p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos ξ

/-- Convolution semigroup property of `gtsTimeMeasure` in the time parameter `t ≥ 0`. -/
theorem gtsTimeMeasure_add {s t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1)
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsTimeMeasure (s + t) μ βPos βNeg αPos αNeg lamPos lamNeg =
      gtsTimeMeasure s μ βPos βNeg αPos αNeg lamPos lamNeg ∗
        gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg := by
  have : IsProbabilityMeasure (gtsTimeMeasure (s + t) μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsTimeMeasure (add_nonneg hs ht) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have : IsProbabilityMeasure (gtsTimeMeasure s μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsTimeMeasure hs hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have : IsProbabilityMeasure (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsTimeMeasure ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_conv,
    charFun_gtsTimeMeasure (add_nonneg hs ht) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ,
    charFun_gtsTimeMeasure hs hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ,
    charFun_gtsTimeMeasure ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Convolution decomposition of `gtsTimeMeasure t ...` into deterministic drift plus positive
and reflected negative one-sided GTS laws. -/
theorem gtsTimeMeasure_eq_conv {t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg =
      (Measure.dirac (t * μ)) ∗ (oneSidedGTSLaw t βPos αPos lamPos) ∗
        ((oneSidedGTSLaw t βNeg αNeg lamNeg).map Neg.neg) := by
  have : IsProbabilityMeasure (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsTimeMeasure ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have : IsProbabilityMeasure (oneSidedGTSLaw t βPos αPos lamPos) :=
    isProbabilityMeasure_oneSidedGTSLaw ht hβPos hαPos hlamPos
  have : IsProbabilityMeasure (oneSidedGTSLaw t βNeg αNeg lamNeg) :=
    isProbabilityMeasure_oneSidedGTSLaw ht hβNeg hαNeg hlamNeg
  have : IsProbabilityMeasure ((oneSidedGTSLaw t βNeg αNeg lamNeg).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_conv, charFun_conv, charFun_dirac, charFun_map_neg,
    charFun_oneSidedGTSLaw ht hβPos hαPos hlamPos ξ,
    charFun_oneSidedGTSLaw ht hβNeg hαNeg hlamNeg (-ξ),
    charFun_gtsTimeMeasure ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ,
    ← Complex.exp_add, ← Complex.exp_add,
    gtsCharExp_eq_add hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

/-- **Decomposition `Y = μ + X₊ - X₋` of the GTS distribution**: `gtsMeasure` is the convolution
of `Measure.dirac μ`, `oneSidedGTSLaw 1 βPos αPos lamPos`, and the reflection of
`oneSidedGTSLaw 1 βNeg αNeg lamNeg`. -/
theorem gtsMeasure_eq_conv (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg =
      (Measure.dirac μ) ∗ (oneSidedGTSLaw 1 βPos αPos lamPos) ∗
        ((oneSidedGTSLaw 1 βNeg αNeg lamNeg).map Neg.neg) := by
  simpa [gtsMeasure_def] using
    gtsTimeMeasure_eq_conv zero_le_one hβPos hβNeg hαPos hαNeg hlamPos hlamNeg

/-- Convolution decomposition `Y = μ + X₊ - X₋` for any `p : GTSParams`. -/
theorem GTSParams.measure_eq_conv (p : GTSParams) :
    p.measure = (Measure.dirac p.μ) ∗ (oneSidedGTSLaw 1 p.βPos p.αPos p.lamPos) ∗
      ((oneSidedGTSLaw 1 p.βNeg p.αNeg p.lamNeg).map Neg.neg) :=
  gtsMeasure_eq_conv p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos

/-- **One-sided compound Poisson equivalence**: for `t ≥ 0` and `β < 0`, `oneSidedGTSLaw t β α lam`
equals the compound Poisson distribution with jump measure `cond (oneSidedGTSMeasure β α lam) univ`
and Poisson rate `(ENNReal.ofReal t * oneSidedGTSMeasure β α lam Set.univ).toNNReal`. -/
theorem oneSidedGTSLaw_eq_compoundPoissonMeasure {t β α lam : ℝ} (ht : 0 ≤ t) (hβ : β < 0)
    (hα : 0 ≤ α) (hlam : 0 < lam) :
    oneSidedGTSLaw t β α lam =
      TauCeti.Probability.compoundPoissonMeasure
        ((ENNReal.ofReal t * oneSidedGTSMeasure β α lam Set.univ).toNNReal)
        (ProbabilityTheory.cond (oneSidedGTSMeasure β α lam) Set.univ) := by
  let ν := oneSidedGTSMeasure β α lam
  have : IsFiniteMeasure ν := isFiniteMeasure_oneSidedGTSMeasure hβ hα hlam
  have : IsProbabilityMeasure (oneSidedGTSLaw t β α lam) :=
    isProbabilityMeasure_oneSidedGTSLaw ht (hβ.trans zero_lt_one) hα hlam
  rcases eq_or_ne (ν Set.univ) 0 with hν0 | hν0
  · have hzero : ν = 0 := Measure.measure_univ_eq_zero.mp hν0
    have hlaw_zero : oneSidedGTSLaw t β α lam = Measure.dirac 0 := by
      refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
      rw [charFun_oneSidedGTSLaw ht (hβ.trans zero_lt_one) hα hlam ξ, charFun_dirac]
      simp [ν, hzero]
    rw [hlaw_zero, hν0, mul_zero, ENNReal.toNNReal_zero,
      TauCeti.Probability.compoundPoissonMeasure_zero]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond ν Set.univ) :=
      cond_isProbabilityMeasure hν0
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [charFun_oneSidedGTSLaw ht (hβ.trans zero_lt_one) hα hlam ξ,
      TauCeti.Probability.charFun_compoundPoissonMeasure]
    have hmass : (ν Set.univ).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hν0, measure_ne_top _ _⟩
    have hexp : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ξ * x)) ν := by
      simpa [RCLike.inner_apply, conj_trivial, mul_comm, mul_left_comm, mul_assoc] using
        (TauCeti.integrable_exp_inner_mul_I (μ := ν) ξ)
    congr 1
    change (t : ℂ) * ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂ν =
      (((ENNReal.ofReal t * ν Set.univ).toNNReal : ℝ) : ℂ) *
        (charFun (ProbabilityTheory.cond ν Set.univ) ξ - 1)
    simp only [ENNReal.toNNReal_mul, NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal,
      ENNReal.toReal_ofReal ht, ProbabilityTheory.cond, Measure.restrict_univ, charFun_apply_real,
      integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv,
      integral_sub hexp (integrable_const _), integral_const, measureReal_def, mul_one]
    have hcf : (∫ x : ℝ, Complex.exp ((ξ : ℂ) * x * Complex.I) ∂ν) =
        ∫ x : ℝ, Complex.exp (Complex.I * ξ * x) ∂ν :=
      integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by ring))
    rw [hcf]
    generalize (∫ x : ℝ, Complex.exp (Complex.I * ξ * x) ∂ν) = z
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hmass]

/-- Unit-time one-sided compound Poisson equivalence with closed-form Poisson rate
`α λ^β Γ(-β)` for `β < 0`. -/
theorem oneSidedGTSLaw_one_eq_compoundPoissonMeasure {β α lam : ℝ} (hβ : β < 0)
    (hα : 0 ≤ α) (hlam : 0 < lam) :
    oneSidedGTSLaw 1 β α lam =
      TauCeti.Probability.compoundPoissonMeasure
        (Real.toNNReal (α * lam ^ β * Real.Gamma (-β)))
        (ProbabilityTheory.cond (oneSidedGTSMeasure β α lam) Set.univ) := by
  rw [oneSidedGTSLaw_eq_compoundPoissonMeasure zero_le_one hβ hα hlam,
    ENNReal.ofReal_one, one_mul, oneSidedGTSMeasure_univ hβ hα hlam]
  rfl

/-- **Two-sided compound Poisson equivalence**: in the finite-activity regime `β₊ < 0, β₋ < 0`,
`gtsMeasure μ ...` is `Measure.dirac μ` convolved with the compound Poisson law of jump measure
`cond (gtsLevyMeasure ...) univ`. -/
theorem gtsMeasure_eq_dirac_conv_compoundPoissonMeasure (μ : ℝ)
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ} (hβPos : βPos < 0) (hβNeg : βNeg < 0)
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg =
      (Measure.dirac μ) ∗
        TauCeti.Probability.compoundPoissonMeasure
          ((gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg Set.univ).toNNReal)
          (ProbabilityTheory.cond (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) Set.univ) := by
  let ν := gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg
  have : IsFiniteMeasure ν := isFiniteMeasure_gtsLevyMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ (hβPos.trans zero_lt_one) (hβNeg.trans zero_lt_one)
      hαPos hαNeg hlamPos hlamNeg
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_conv, charFun_dirac, TauCeti.Probability.charFun_compoundPoissonMeasure_cond ν ξ,
    charFun_gtsMeasure μ (hβPos.trans zero_lt_one) (hβNeg.trans zero_lt_one)
      hαPos hαNeg hlamPos hlamNeg ξ,
    gtsCharExp_def, pureJumpCharExp_def, ← Complex.exp_add]
  congr 1
  simp only [RCLike.inner_apply, conj_trivial]
  change Complex.I * (μ : ℂ) * (ξ : ℂ) + ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂ν =
    ((ξ * μ : ℝ) : ℂ) * Complex.I + ∫ x, (Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1) ∂ν
  have hint : (∫ x : ℝ, (Complex.exp (Complex.I * ξ * x) - 1) ∂ν) =
      ∫ x : ℝ, (Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1) ∂ν :=
    integral_congr_ae (ae_of_all _ fun _ ↦
      congrArg (· - 1) (congrArg Complex.exp (by push_cast; ring)))
  rw [hint]
  push_cast; ring

/-- Zero-location two-sided compound Poisson equivalence with closed-form total Poisson rate
`α₊ λ₊^β₊ Γ(-β₊) + α₋ λ₋^β₋ Γ(-β₋)` when `β₊ < 0, β₋ < 0`. -/
theorem gtsMeasure_zero_eq_compoundPoissonMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 0) (hβNeg : βNeg < 0) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsMeasure 0 βPos βNeg αPos αNeg lamPos lamNeg =
      TauCeti.Probability.compoundPoissonMeasure
        (Real.toNNReal (αPos * lamPos ^ βPos * Real.Gamma (-βPos) +
          αNeg * lamNeg ^ βNeg * Real.Gamma (-βNeg)))
        (ProbabilityTheory.cond (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) Set.univ) := by
  rw [gtsMeasure_eq_dirac_conv_compoundPoissonMeasure 0 hβPos hβNeg hαPos hαNeg hlamPos hlamNeg,
    Measure.dirac_conv, gtsLevyMeasure_univ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg,
    show (fun y : ℝ ↦ 0 + y) = id from funext (zero_add ·), Measure.map_id]
  rfl

/-- Fourier-inversion probability density function `gtsDensity` of `gtsMeasure`. -/
def gtsDensity (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) : ℝ → ℝ :=
  (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg).charFunDensity

theorem gtsDensity_def (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg =
      (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg).charFunDensity := by rfl

/-- Fourier-inversion probability density associated with `p : GTSParams`. -/
def GTSParams.density (p : GTSParams) : ℝ → ℝ :=
  gtsDensity p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg

theorem GTSParams.density_def (p : GTSParams) :
    p.density = gtsDensity p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg := by rfl

private lemma re_subordinatorCharExponent_oneSidedGTSMeasure_ge {β α lam z : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα : 0 < α) (hlam : 0 < lam) (hz : lam ≤ |z|) :
    (α * Real.exp (-Real.pi) / (2 * Real.pi ^ β)) * |z| ^ β ≤
      (subordinatorCharExponent (oneSidedGTSMeasure β α lam) z).re := by
  have hQ := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ1 hα.le hlam
  rw [re_subordinatorCharExponent hQ z, restrict_Ioi_oneSidedGTSMeasure]
  have hre := re_temperedStableCharExp_eq hβ0 (by linarith) hα hlam z
  have hle := re_temperedStableCharExp_le hβ0 (by linarith) hα hlam hz
  have heq : ∫ x, (1 - Real.cos (z * x)) ∂(oneSidedGTSMeasure β α lam) =
      -(temperedStableCharExp β α lam z).re := by
    rw [hre, neg_neg, oneSidedGTSMeasure_def,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_oneSidedGTSDensity β α lam).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun x hx ↦ by
        rw [oneSidedGTSDensity_of_nonpos (not_lt.mp hx), ENNReal.ofReal_zero,
          ENNReal.toReal_zero, zero_smul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [ENNReal.toReal_ofReal (oneSidedGTSDensity_nonneg β α lam x),
      oneSidedGTSDensity_of_pos hα.le hx, smul_eq_mul, add_comm 1 β]
    ring
  rw [heq]
  linarith

private lemma gtsCharExp_eq_sub_subordinatorCharExponent {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ =
      Complex.I * μ * ξ -
        subordinatorCharExponent (oneSidedGTSMeasure βPos αPos lamPos) ξ -
        subordinatorCharExponent (oneSidedGTSMeasure βNeg αNeg lamNeg) (-ξ) := by
  rw [gtsCharExp_eq_add hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ,
    ← neg_subordinatorCharExponent_oneSidedGTSMeasure,
    ← neg_subordinatorCharExponent_oneSidedGTSMeasure]
  ring

/-- **Stretched-exponential high-frequency characteristic-function decay** whenever at least one
side lies in the infinite-activity regime `(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)`. -/
theorem exists_decay_norm_charFun_gtsMeasure (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) :
    ∃ β c R : ℝ, 0 < β ∧ 0 < c ∧ 0 ≤ R ∧
      ∀ ξ : ℝ, R ≤ |ξ| →
        ‖charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) ξ‖ ≤
          Real.exp (-c * |ξ| ^ β) := by
  have hQPos := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβPos hαPos hlamPos
  have hQNeg := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβNeg hαNeg hlamNeg
  have hre_eq (ξ : ℝ) :
      (gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ).re =
        -(subordinatorCharExponent (oneSidedGTSMeasure βPos αPos lamPos) ξ).re -
          (subordinatorCharExponent (oneSidedGTSMeasure βNeg αNeg lamNeg) (-ξ)).re := by
    rw [gtsCharExp_eq_sub_subordinatorCharExponent hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ]
    simp [Complex.mul_re]
  rcases hact with ⟨hβ0, hα0⟩ | ⟨hβ0, hα0⟩
  · refine ⟨βPos, αPos * Real.exp (-Real.pi) / (2 * Real.pi ^ βPos), lamPos,
      hβ0, by positivity, hlamPos.le, fun ξ hξ ↦ ?_⟩
    rw [charFun_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hlow := re_subordinatorCharExponent_oneSidedGTSMeasure_ge hβ0 hβPos hα0 hlamPos hξ
    have hnn := re_subordinatorCharExponent_nonneg hQNeg (-ξ)
    linarith [hre_eq ξ]
  · refine ⟨βNeg, αNeg * Real.exp (-Real.pi) / (2 * Real.pi ^ βNeg), lamNeg,
      hβ0, by positivity, hlamNeg.le, fun ξ hξ ↦ ?_⟩
    rw [charFun_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hξ' : lamNeg ≤ |-ξ| := by simpa [abs_neg] using hξ
    have hlow := re_subordinatorCharExponent_oneSidedGTSMeasure_ge hβ0 hβNeg hα0 hlamNeg hξ'
    rw [abs_neg] at hlow
    have hnn := re_subordinatorCharExponent_nonneg hQPos ξ
    linarith [hre_eq ξ]

/-- **Existence of a continuous bounded GTS probability density**: when at least one side has
`β > 0` and `α > 0` (with `β₊, β₋ < 1`, `α₊, α₋ ≥ 0`, `λ₊, λ₋ > 0`), `charFun (gtsMeasure ...)`
is integrable and `gtsMeasure` admits the continuous bounded Fourier-inversion density
`gtsDensity`. -/
theorem hasPDF_gtsMeasure (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) :
    Integrable (charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) ∧
      gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg x)) ∧
      Continuous (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg) ∧
      ∃ M : ℝ, ∀ x : ℝ,
        0 ≤ gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg x ∧
          gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg x ≤ M := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  obtain ⟨β, c, R, hβ, hc, hR, hdecay⟩ :=
    exists_decay_norm_charFun_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  have hdecay' : ∀ ξ : ℝ, R ≤ |ξ| →
      ‖charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) ξ‖ ≤ 1 * Real.exp (-c * |ξ| ^ β) :=
    fun ξ hξ ↦ (hdecay ξ hξ).trans_eq (one_mul _).symm
  exact ⟨integrable_charFun_of_exp_rpow_decay hβ hc hR hdecay',
    hasPDF_of_charFun_exp_rpow_decay hβ hc hR hdecay'⟩

/-- Every `GTSParams` parameter vector with `(0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)`
admits a continuous bounded probability density `p.density`. -/
theorem GTSParams.hasPDF (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) :
    Integrable (charFun p.measure) ∧
      p.measure = volume.withDensity (fun x ↦ ENNReal.ofReal (p.density x)) ∧
      Continuous p.density ∧
      ∃ M : ℝ, ∀ x : ℝ, 0 ≤ p.density x ∧ p.density x ≤ M :=
  hasPDF_gtsMeasure p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact

end ProcessAndMeasure

/-! ### Bilateral Gamma and Variance-Gamma Small-Index Limits -/

section BilateralGammaAndVarianceGamma

/-- **One-sided Gamma-factor small-index limit**: for `λ > 0` and `ξ ∈ ℝ`,
`lim_{β → 0} Γ(-β) ((λ - i ξ)^β - λ^β) = -log(1 - i ξ / λ)`. -/
theorem tendsto_gamma_neg_mul_cpow_sub {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ) :
    Tendsto (fun β : ℝ ↦
        Complex.Gamma (-β) * (((lam : ℂ) - Complex.I * ξ) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ)))
      (𝓝[≠] 0) (𝓝 (-Complex.log (1 - Complex.I * ξ / lam))) := by
  let w : ℂ := (lam : ℂ) - Complex.I * ξ
  have hw_re : 0 < w.re := by simp [w, hlam]
  have hw_ne : w ≠ 0 := ne_zero_of_re_pos hw_re
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hd_w : HasDerivAt (fun z : ℂ ↦ w ^ z) (Complex.log w) 0 := by
    simpa using (Complex.hasStrictDerivAt_const_cpow (Or.inl hw_ne) (y := 0)).hasDerivAt
  have hd_lam : HasDerivAt (fun z : ℂ ↦ (lam : ℂ) ^ z) (Complex.log (lam : ℂ)) 0 := by
    simpa using (Complex.hasStrictDerivAt_const_cpow (Or.inl hlam_ne) (y := 0)).hasDerivAt
  have hofReal : HasDerivAt (fun β : ℝ ↦ (β : ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (1 : ℂ)
  have hd_real : HasDerivAt (fun β : ℝ ↦ w ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))
      (Complex.log w - Complex.log (lam : ℂ)) 0 := by
    simpa [Function.comp_def] using
      (hd_w.sub hd_lam).scomp (h := fun β : ℝ ↦ (β : ℂ)) (0 : ℝ) hofReal
  have hsl : Tendsto (fun β : ℝ ↦ ((β : ℂ)⁻¹) * (w ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ)))
      (𝓝[≠] 0) (𝓝 (Complex.log w - Complex.log (lam : ℂ))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hd_real).congr fun β ↦ ?_
    rw [slope_def_module]
    simp [Complex.real_smul]
  have hΓ_lim : Tendsto (fun β : ℝ ↦ -Complex.Gamma (1 - (β : ℂ))) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hcont : ContinuousAt (fun β : ℝ ↦ -Complex.Gamma (1 - (β : ℂ))) 0 := by
      have h2 : ContinuousAt (fun β : ℝ ↦ (β : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
      have h1 : ContinuousAt (fun z : ℂ ↦ 1 - z) ((fun β : ℝ ↦ (β : ℂ)) 0) :=
        (continuous_const.sub continuous_id).continuousAt
      have hΓ1 : ContinuousAt Complex.Gamma ((fun z : ℂ ↦ 1 - z) ((fun β : ℝ ↦ (β : ℂ)) 0)) := by
        simpa using Complex.continuousAt_Gamma_one
      exact ((hΓ1.comp h1).comp h2).neg
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod_lim : Tendsto (fun β : ℝ ↦
      (-Complex.Gamma (1 - (β : ℂ))) * ((β : ℂ)⁻¹ * (w ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))))
      (𝓝[≠] 0) (𝓝 ((-1 : ℂ) * (Complex.log w - Complex.log (lam : ℂ)))) :=
    hΓ_lim.mul hsl
  have hev : (fun β : ℝ ↦
      (-Complex.Gamma (1 - (β : ℂ))) * ((β : ℂ)⁻¹ * (w ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))))
      =ᶠ[𝓝[≠] 0]
      (fun β : ℝ ↦ Complex.Gamma (-β) * (w ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with β (hβ : β ≠ 0)
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
    have h1 : -(β : ℂ) ≠ 0 := neg_ne_zero.mpr hβC
    have hrec := Complex.Gamma_add_one (-(β : ℂ)) h1
    rw [show -(β : ℂ) + 1 = 1 - (β : ℂ) by ring] at hrec
    have hΓ_eq : Complex.Gamma (-(β : ℂ)) = -Complex.Gamma (1 - (β : ℂ)) * (β : ℂ)⁻¹ := by
      rw [hrec]
      simp only [neg_mul, neg_neg]
      rw [mul_right_comm, mul_inv_cancel₀ hβC, one_mul]
    rw [hΓ_eq, mul_assoc]
  have hlog_eq : (-1 : ℂ) * (Complex.log w - Complex.log (lam : ℂ)) =
      -Complex.log (1 - Complex.I * ξ / lam) := by
    have hu_ne : (1 - Complex.I * (ξ : ℂ) / lam) ≠ 0 :=
      ne_zero_of_re_pos (by simp [Complex.div_ofReal_re])
    have hw_prod : (lam : ℂ) * (1 - Complex.I * ξ / lam) = w := by
      dsimp [w]; field_simp [hlam_ne]
    rw [← hw_prod, Complex.log_ofReal_mul hlam hu_ne, ← Complex.ofReal_log hlam.le]
    ring
  exact hlog_eq ▸ hprod_lim.congr' hev

/-- Negative-side Gamma-factor small-index limit: for `λ > 0` and `ξ ∈ ℝ`,
`lim_{β → 0} Γ(-β) ((λ + i ξ)^β - λ^β) = -log(1 + i ξ / λ)`. -/
theorem tendsto_gamma_neg_mul_cpow_add {lam : ℝ} (hlam : 0 < lam) (ξ : ℝ) :
    Tendsto (fun β : ℝ ↦
        Complex.Gamma (-β) * (((lam : ℂ) + Complex.I * ξ) ^ (β : ℂ) - (lam : ℂ) ^ (β : ℂ)))
      (𝓝[≠] 0) (𝓝 (-Complex.log (1 + Complex.I * ξ / lam))) := by
  have h := tendsto_gamma_neg_mul_cpow_sub hlam (-ξ)
  have harg1 : ∀ β : ℝ, ((lam : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ)) ^ (β : ℂ) =
      ((lam : ℂ) + Complex.I * ξ) ^ (β : ℂ) := fun β ↦ by congr 1; push_cast; ring
  have harg2 : (1 : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) / lam = 1 + Complex.I * ξ / lam := by
    push_cast; ring
  simpa only [harg1, harg2] using h

/-- Characteristic exponent of the Bilateral Gamma distribution:
`Ψ_BG(ξ) = i μ ξ - α₊ log(1 - i ξ / λ₊) - α₋ log(1 + i ξ / λ₋)`. -/
def bilateralGammaCharExp (μ αPos αNeg lamPos lamNeg ξ : ℝ) : ℂ :=
  Complex.I * μ * ξ -
    (αPos : ℂ) * Complex.log (1 - Complex.I * ξ / lamPos) -
    (αNeg : ℂ) * Complex.log (1 + Complex.I * ξ / lamNeg)

theorem bilateralGammaCharExp_def (μ αPos αNeg lamPos lamNeg ξ : ℝ) :
    bilateralGammaCharExp μ αPos αNeg lamPos lamNeg ξ =
      Complex.I * μ * ξ -
        (αPos : ℂ) * Complex.log (1 - Complex.I * ξ / lamPos) -
        (αNeg : ℂ) * Complex.log (1 + Complex.I * ξ / lamNeg) := by rfl

@[simp, grind =] theorem bilateralGammaCharExp_zero (μ αPos αNeg lamPos lamNeg : ℝ) :
    bilateralGammaCharExp μ αPos αNeg lamPos lamNeg 0 = 0 := by simp [bilateralGammaCharExp_def]

/-- At `β₊ = β₋ = 0`, `gtsCharExp` equals `bilateralGammaCharExp`. -/
theorem gtsCharExp_zero_zero {μ αPos αNeg lamPos lamNeg : ℝ}
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (ξ : ℝ) :
    gtsCharExp μ 0 0 αPos αNeg lamPos lamNeg ξ =
      bilateralGammaCharExp μ αPos αNeg lamPos lamNeg ξ := by
  rw [gtsCharExp_eq_add zero_lt_one zero_lt_one hαPos hαNeg hlamPos hlamNeg ξ,
    integral_cexp_sub_one_oneSidedGTSMeasure_zero hαPos hlamPos ξ,
    integral_cexp_sub_one_oneSidedGTSMeasure_zero hαNeg hlamNeg (-ξ),
    bilateralGammaCharExp_def]
  have harg : (1 : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) / lamNeg = 1 + Complex.I * ξ / lamNeg := by
    push_cast; ring
  rw [harg]; ring

/-- **Bilateral Gamma limit of `gtsCharExpRaw`**: as `(β₋, β₊) → (0, 0)` along punctured
neighborhoods `(𝓝[≠] 0) ×ˢ (𝓝[≠] 0)`, `gtsCharExpRaw μ β₊ β₋ α₊ α₋ λ₊ λ₋ ξ` converges to
`bilateralGammaCharExp μ α₊ α₋ λ₊ λ₋ ξ`. -/
theorem tendsto_gtsCharExpRaw_bilateralGamma {μ αPos αNeg lamPos lamNeg : ℝ}
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ gtsCharExpRaw μ p.2 p.1 αPos αNeg lamPos lamNeg ξ)
      ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ)))
      (𝓝 (bilateralGammaCharExp μ αPos αNeg lamPos lamNeg ξ)) := by
  have hpos : Tendsto (fun p : ℝ × ℝ ↦ (αPos : ℂ) *
      (Complex.Gamma (-p.2) *
        (((lamPos : ℂ) - Complex.I * ξ) ^ (p.2 : ℂ) - (lamPos : ℂ) ^ (p.2 : ℂ))))
      ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ)))
      (𝓝 ((αPos : ℂ) * (-Complex.log (1 - Complex.I * ξ / lamPos)))) :=
    ((tendsto_gamma_neg_mul_cpow_sub hlamPos ξ).comp tendsto_snd).const_mul (αPos : ℂ)
  have hneg : Tendsto (fun p : ℝ × ℝ ↦ (αNeg : ℂ) *
      (Complex.Gamma (-p.1) *
        (((lamNeg : ℂ) + Complex.I * ξ) ^ (p.1 : ℂ) - (lamNeg : ℂ) ^ (p.1 : ℂ))))
      ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ)))
      (𝓝 ((αNeg : ℂ) * (-Complex.log (1 + Complex.I * ξ / lamNeg)))) :=
    ((tendsto_gamma_neg_mul_cpow_add hlamNeg ξ).comp tendsto_fst).const_mul (αNeg : ℂ)
  have hsum := (tendsto_const_nhds (x := Complex.I * (μ : ℂ) * (ξ : ℂ))).add hpos |>.add hneg
  have heq : Complex.I * (μ : ℂ) * (ξ : ℂ) +
      (αPos : ℂ) * (-Complex.log (1 - Complex.I * ξ / lamPos)) +
      (αNeg : ℂ) * (-Complex.log (1 + Complex.I * ξ / lamNeg)) =
      bilateralGammaCharExp μ αPos αNeg lamPos lamNeg ξ := by
    rw [bilateralGammaCharExp_def]; ring
  rw [heq] at hsum
  refine hsum.congr fun p ↦ ?_
  simp only [gtsCharExpRaw_def]
  ring

private lemma tendsto_oneSidedGTS_integral_nhds_zero {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (ξ : ℝ) :
    Tendsto (fun β : ℝ ↦
        ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure β α lam))
      (𝓝 0) (𝓝 (-(α : ℂ) * Complex.log (1 - Complex.I * ξ / lam))) := by
  have hne : Tendsto (fun β : ℝ ↦
      ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure β α lam))
      (𝓝[≠] 0) (𝓝 (-(α : ℂ) * Complex.log (1 - Complex.I * ξ / lam))) := by
    have hlim : Tendsto (fun β : ℝ ↦
        ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure β α lam))
        (𝓝[≠] 0) (𝓝 ((α : ℂ) * (-Complex.log (1 - Complex.I * ξ / lam)))) := by
      refine ((tendsto_gamma_neg_mul_cpow_sub hlam ξ).const_mul (α : ℂ)).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with β (hβ1 : β < 1) (hβ0 : β ≠ 0)
      rw [integral_cexp_sub_one_oneSidedGTSMeasure hβ1 hβ0 hα hlam ξ, mul_assoc]
    simpa [mul_neg] using hlim
  rw [← nhdsNE_sup_pure 0]
  refine hne.sup ?_
  rw [← integral_cexp_sub_one_oneSidedGTSMeasure_zero hα hlam ξ]
  exact tendsto_pure_nhds _ 0

/-- **Bilateral Gamma limit of `gtsCharExp`**: as `(β₋, β₊) → (0, 0)` along the full 2D
neighborhood filter `𝓝 (0, 0)`, `gtsCharExp μ β₊ β₋ α₊ α₋ λ₊ λ₋ ξ` converges to
`bilateralGammaCharExp μ α₊ α₋ λ₊ λ₋ ξ`. -/
theorem tendsto_gtsCharExp_bilateralGamma {μ αPos αNeg lamPos lamNeg : ℝ}
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (ξ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ gtsCharExp μ p.2 p.1 αPos αNeg lamPos lamNeg ξ)
      (𝓝 ((0 : ℝ), (0 : ℝ)))
      (𝓝 (bilateralGammaCharExp μ αPos αNeg lamPos lamNeg ξ)) := by
  have hpos : Tendsto (fun p : ℝ × ℝ ↦
      ∫ x, (Complex.exp (Complex.I * ξ * x) - 1) ∂(oneSidedGTSMeasure p.2 αPos lamPos))
      (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (-(αPos : ℂ) * Complex.log (1 - Complex.I * ξ / lamPos))) :=
    (tendsto_oneSidedGTS_integral_nhds_zero hαPos hlamPos ξ).comp
      (continuous_snd.tendsto ((0 : ℝ), (0 : ℝ)))
  have hneg : Tendsto (fun p : ℝ × ℝ ↦
      ∫ x, (Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * x) - 1)
        ∂(oneSidedGTSMeasure p.1 αNeg lamNeg))
      (𝓝 ((0 : ℝ), (0 : ℝ)))
      (𝓝 (-(αNeg : ℂ) * Complex.log (1 - Complex.I * ((-ξ : ℝ) : ℂ) / lamNeg))) :=
    (tendsto_oneSidedGTS_integral_nhds_zero hαNeg hlamNeg (-ξ)).comp
      (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ)))
  have hsum := (tendsto_const_nhds (x := Complex.I * (μ : ℂ) * (ξ : ℂ))).add hpos |>.add hneg
  have heq : Complex.I * (μ : ℂ) * (ξ : ℂ) +
      (-(αPos : ℂ) * Complex.log (1 - Complex.I * ξ / lamPos)) +
      (-(αNeg : ℂ) * Complex.log (1 - Complex.I * ((-ξ : ℝ) : ℂ) / lamNeg)) =
      bilateralGammaCharExp μ αPos αNeg lamPos lamNeg ξ := by
    rw [bilateralGammaCharExp_def]
    have harg : (1 : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) / lamNeg = 1 + Complex.I * ξ / lamNeg := by
      push_cast; ring
    rw [harg]
    ring
  rw [heq] at hsum
  have hopen : IsOpen {p : ℝ × ℝ | p.2 < 1 ∧ p.1 < 1} :=
    (continuous_snd.isOpen_preimage _ isOpen_Iio).inter
      (continuous_fst.isOpen_preimage _ isOpen_Iio)
  refine hsum.congr' ?_
  filter_upwards [hopen.mem_nhds ⟨zero_lt_one, zero_lt_one⟩] with p ⟨hp2, hp1⟩
  exact (gtsCharExp_eq_add hp2 hp1 hαPos hαNeg hlamPos hlamNeg ξ).symm

/-- Characteristic exponent of the Variance-Gamma distribution `VG(μ, λ₋ - λ₊, 1, α, 1/(λ₊λ₋))`:
`Ψ_VG(ξ) = i μ ξ - α log(1 - ((λ₋ - λ₊)/(λ₊λ₋)) i ξ + (1/(λ₊λ₋)) ξ²)`. -/
def varianceGammaCharExp (μ α lamPos lamNeg ξ : ℝ) : ℂ :=
  Complex.I * μ * ξ -
    (α : ℂ) * Complex.log
      (1 - (((lamNeg - lamPos) / (lamPos * lamNeg) : ℝ) : ℂ) * Complex.I * ξ +
        ((1 / (lamPos * lamNeg) : ℝ) : ℂ) * (ξ : ℂ) ^ 2)

theorem varianceGammaCharExp_def (μ α lamPos lamNeg ξ : ℝ) :
    varianceGammaCharExp μ α lamPos lamNeg ξ =
      Complex.I * μ * ξ -
        (α : ℂ) * Complex.log
          (1 - (((lamNeg - lamPos) / (lamPos * lamNeg) : ℝ) : ℂ) * Complex.I * ξ +
            ((1 / (lamPos * lamNeg) : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by rfl

@[simp, grind =] theorem varianceGammaCharExp_zero (μ α lamPos lamNeg : ℝ) :
    varianceGammaCharExp μ α lamPos lamNeg 0 = 0 := by simp [varianceGammaCharExp_def]

/-- **Variance-Gamma specialization**: when `α₊ = α₋ = α` and `λ₊, λ₋ > 0`,
`bilateralGammaCharExp μ α α lamPos lamNeg ξ = varianceGammaCharExp μ α lamPos lamNeg ξ`. -/
theorem bilateralGammaCharExp_eq_varianceGammaCharExp {μ α lamPos lamNeg : ℝ}
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    bilateralGammaCharExp μ α α lamPos lamNeg ξ =
      varianceGammaCharExp μ α lamPos lamNeg ξ := by
  rw [bilateralGammaCharExp_def, varianceGammaCharExp_def]
  have h1 : 0 < (1 - Complex.I * (ξ : ℂ) / lamPos).re := by simp [Complex.div_ofReal_re]
  have h2 : 0 < (1 + Complex.I * (ξ : ℂ) / lamNeg).re := by simp [Complex.div_ofReal_re]
  have hprod : (1 - Complex.I * (ξ : ℂ) / lamPos) * (1 + Complex.I * (ξ : ℂ) / lamNeg) =
      1 - (((lamNeg - lamPos) / (lamPos * lamNeg) : ℝ) : ℂ) * Complex.I * ξ +
        ((1 / (lamPos * lamNeg) : ℝ) : ℂ) * (ξ : ℂ) ^ 2 := by
    have hlamPos_ne : (lamPos : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlamPos.ne'
    have hlamNeg_ne : (lamNeg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlamNeg.ne'
    push_cast; field_simp [hlamPos_ne, hlamNeg_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hlog := re_pos_log_add_log h1 h2
  rw [hprod] at hlog
  linear_combination -(α : ℂ) * hlog

/-- Variance-Gamma limit of `gtsCharExpRaw` when `α₊ = α₋ = α` as `(β₋, β₊) → (0, 0)`. -/
theorem tendsto_gtsCharExpRaw_varianceGamma {μ α lamPos lamNeg : ℝ}
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ gtsCharExpRaw μ p.2 p.1 α α lamPos lamNeg ξ)
      ((𝓝[≠] (0 : ℝ)) ×ˢ (𝓝[≠] (0 : ℝ)))
      (𝓝 (varianceGammaCharExp μ α lamPos lamNeg ξ)) := by
  rw [← bilateralGammaCharExp_eq_varianceGammaCharExp hlamPos hlamNeg ξ]
  exact tendsto_gtsCharExpRaw_bilateralGamma hlamPos hlamNeg ξ

/-- Variance-Gamma limit of `gtsCharExp` when `α₊ = α₋ = α` as `(β₋, β₊) → (0, 0)`. -/
theorem tendsto_gtsCharExp_varianceGamma {μ α lamPos lamNeg : ℝ}
    (hα : 0 ≤ α) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ gtsCharExp μ p.2 p.1 α α lamPos lamNeg ξ)
      (𝓝 ((0 : ℝ), (0 : ℝ)))
      (𝓝 (varianceGammaCharExp μ α lamPos lamNeg ξ)) := by
  rw [← bilateralGammaCharExp_eq_varianceGammaCharExp hlamPos hlamNeg ξ]
  exact tendsto_gtsCharExp_bilateralGamma hα hα hlamPos hlamNeg ξ

/-- **Gamma-difference law identification**: for `α > 0`, `λ₊ > 0`, `λ₋ > 0`, the zero-location
`β₊ = β₋ = 0` symmetric-intensity GTS distribution equals the convolution of `gammaMeasure α λ₊`
and the reflection of `gammaMeasure α λ₋`. -/
theorem gtsMeasure_zero_eq_gamma_conv {α lamPos lamNeg : ℝ} (hα : 0 < α)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsMeasure 0 0 0 α α lamPos lamNeg =
      gammaMeasure α lamPos ∗ (gammaMeasure α lamNeg).map Neg.neg := by
  have : IsProbabilityMeasure (gtsMeasure 0 0 0 α α lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure 0 zero_lt_one zero_lt_one hα.le hα.le hlamPos hlamNeg
  have : IsProbabilityMeasure (gammaMeasure α lamPos) :=
    isProbabilityMeasure_gammaMeasure hα hlamPos
  have : IsProbabilityMeasure (gammaMeasure α lamNeg) :=
    isProbabilityMeasure_gammaMeasure hα hlamNeg
  have : IsProbabilityMeasure ((gammaMeasure α lamNeg).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hvg := pureJumpCharFun_vgLevyMeasure_eq_charFun_gamma_conv hα hlamNeg hlamPos zero_lt_one ξ
  rw [mul_one, pureJumpCharFun_def, Complex.ofReal_one, one_mul,
    ← gtsLevyMeasure_zero_eq_vgLevyMeasure hα hlamNeg hlamPos] at hvg
  rw [charFun_gtsMeasure 0 zero_lt_one zero_lt_one hα.le hα.le hlamPos hlamNeg ξ,
    gtsCharExp_def, hvg]

/-- As-printed Bilateral Gamma expression from the source preprint, which prints `λ₊` in both
denominators (`1 + i ξ / λ₊` in the second logarithm). -/
def bilateralGammaCharExpPaperMisprint (μ αPos αNeg lamPos _lamNeg ξ : ℝ) : ℂ :=
  Complex.I * μ * ξ -
    (αPos : ℂ) * Complex.log (1 - Complex.I * ξ / lamPos) -
    (αNeg : ℂ) * Complex.log (1 + Complex.I * ξ / lamPos)

theorem bilateralGammaCharExpPaperMisprint_def (μ αPos αNeg lamPos lamNeg ξ : ℝ) :
    bilateralGammaCharExpPaperMisprint μ αPos αNeg lamPos lamNeg ξ =
      Complex.I * μ * ξ -
        (αPos : ℂ) * Complex.log (1 - Complex.I * ξ / lamPos) -
        (αNeg : ℂ) * Complex.log (1 + Complex.I * ξ / lamPos) := by rfl

/-- **Erratum counterexample for the Bilateral Gamma formula**: at
`(μ, α₊, α₋, λ₊, λ₋, ξ) = (0, 1, 1, 1, 2, 1)` (where `α₊, α₋, λ₊, λ₋ > 0`), the printed formula
`bilateralGammaCharExpPaperMisprint` disagrees with both the true Bilateral Gamma limit
`bilateralGammaCharExp` and the Variance-Gamma exponent `varianceGammaCharExp`. -/
theorem erratum_bilateralGamma_misprint :
    bilateralGammaCharExpPaperMisprint 0 1 1 1 2 1 ≠ bilateralGammaCharExp 0 1 1 1 2 1 ∧
      bilateralGammaCharExpPaperMisprint 0 1 1 1 2 1 ≠ varianceGammaCharExp 0 1 1 2 1 := by
  have hsub (a b : ℂ) : -a - b = -(a + b) := by ring
  have hmis : bilateralGammaCharExpPaperMisprint 0 1 1 1 2 1 = -Complex.log 2 := by
    rw [bilateralGammaCharExpPaperMisprint_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.ofReal_one, div_one,
      one_mul, mul_one]
    have hlog := re_pos_log_add_log (z₁ := (1 : ℂ) - Complex.I) (z₂ := (1 : ℂ) + Complex.I)
      (by simp) (by simp)
    have hprod : ((1 : ℂ) - Complex.I) * ((1 : ℂ) + Complex.I) = 2 := by
      ring_nf; rw [Complex.I_sq]; norm_num
    rw [hprod] at hlog; rw [hsub, hlog]
  have htrue : bilateralGammaCharExp 0 1 1 1 2 1 = -Complex.log ((3 / 2 : ℂ) - Complex.I / 2) := by
    rw [bilateralGammaCharExp_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_sub, Complex.ofReal_one, div_one,
      one_mul, mul_one, Complex.ofReal_ofNat]
    have hlog := re_pos_log_add_log (z₁ := (1 : ℂ) - Complex.I) (z₂ := (1 : ℂ) + Complex.I / 2)
      (by simp) (by simp)
    have hprod : ((1 : ℂ) - Complex.I) * ((1 : ℂ) + Complex.I / 2) =
        (3 / 2 : ℂ) - Complex.I / 2 := by ring_nf; rw [Complex.I_sq]; ring
    rw [hprod] at hlog; rw [hsub, hlog]
  have hvg : varianceGammaCharExp 0 1 1 2 1 = bilateralGammaCharExp 0 1 1 1 2 1 :=
    (bilateralGammaCharExp_eq_varianceGammaCharExp zero_lt_one zero_lt_two 1).symm
  have hne :
      bilateralGammaCharExpPaperMisprint 0 1 1 1 2 1 ≠ bilateralGammaCharExp 0 1 1 1 2 1 := by
    intro heq; rw [hmis, htrue] at heq
    have hexp := congrArg (fun z : ℂ ↦ Complex.exp (-z)) heq
    have hne_rhs : (3 / 2 : ℂ) - Complex.I / 2 ≠ 0 := ne_zero_of_re_pos (by simp)
    simp only [neg_neg, Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0),
      Complex.exp_log hne_rhs] at hexp
    have hre := congrArg Complex.re hexp
    simp at hre; norm_num at hre
  exact ⟨hne, fun h ↦ hne (h.trans hvg)⟩

/-- Concrete verification of closed-form Gamma characteristic exponents, continuous Fourier
densities, and finite-activity compound Poisson laws on canonical `GTSParams` benchmarks. -/
theorem witness_gtsParams_charExp_and_density :
    (∀ ξ : ℝ, GTSParams.symmetricHalf.charExp ξ = GTSParams.symmetricHalf.charExpRaw ξ) ∧
      Integrable (charFun GTSParams.symmetricHalf.measure) ∧
      Continuous GTSParams.symmetricHalf.density ∧
      gtsMeasure 0 (-1 / 2) (-1 / 2) 1 1 1 1 =
        TauCeti.Probability.compoundPoissonMeasure (Real.toNNReal (2 * Real.sqrt Real.pi))
          (ProbabilityTheory.cond (gtsLevyMeasure (-1 / 2) (-1 / 2) 1 1 1 1) Set.univ) := by
  have hsym := GTSParams.symmetricHalf.hasPDF (Or.inl ⟨by norm_num, by norm_num⟩)
  have hcp := gtsMeasure_zero_eq_compoundPoissonMeasure (βPos := -1 / 2) (βNeg := -1 / 2)
    (αPos := 1) (αNeg := 1) (lamPos := 1) (lamNeg := 1)
    (by norm_num) (by norm_num) zero_le_one zero_le_one zero_lt_one zero_lt_one
  have hrate : (1 : ℝ) * (1 : ℝ) ^ (-1 / 2 : ℝ) * Real.Gamma (-(-1 / 2 : ℝ)) +
      (1 : ℝ) * (1 : ℝ) ^ (-1 / 2 : ℝ) * Real.Gamma (-(-1 / 2 : ℝ)) = 2 * Real.sqrt Real.pi := by
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq]; norm_num; ring
  rw [hrate] at hcp
  exact ⟨GTSParams.symmetricHalf.charExp_eq_charExpRaw (by norm_num) (by norm_num),
    hsym.1, hsym.2.2.1, hcp⟩

end BilateralGammaAndVarianceGamma

end Papers.arxiv_2205_00586
