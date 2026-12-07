module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson de Souza Junior, Taufik Abrao,
   "RIS-aided Cooperative FD-SWIPT-NOMA Outage Performance in Nakagami-m Channels",
   arXiv:2204.01900 (v2), https://arxiv.org/abs/2204.01900. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2204_01900.SystemModel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

/-!
# Statistical Harvested Power Characterization and Appendix A Derivation

This module formalizes the small-$\zeta$ exponential-surrogate moment-matching characterization of
the non-linear harvested RF power $P_H$ at the full-duplex relay device $D_1$, together with the
Appendix A integral identities and exact source-errata counterexamples.

## Main declarations

* `Papers.arxiv_2204_01900.zetaParam`, `Papers.arxiv_2204_01900.ehLogisticSurrogate`,
  `Papers.arxiv_2204_01900.surrogateHarvestedPower`: dimensionless small-signal parameter
  $\zeta = a P_t \rho \beta_{ss} \beta_{s1} \theta_1$, first-order tangent exponential surrogate
  for the non-linear EH logistic curve, exact value/derivative agreement at $x = 0$, and closed-form
  first and second Gamma moments `integral_ehLogisticSurrogate` and
  `integral_sq_ehLogisticSurrogate`.
* `Papers.arxiv_2204_01900.harvestedPowerShape`,
  `Papers.arxiv_2204_01900.harvestedPowerScaleUnscaled`,
  `Papers.arxiv_2204_01900.harvestedPowerScale`,
  `Papers.arxiv_2204_01900.meanHarvestedPower`: repaired Gamma shape and scale parameters and
  mean harvested power, with strict positivity under $0 < 1 + e^{ab}(1 - 2\zeta)$, exact moment
  matching `lemma_harvestedPower_moment_match`, and mean identity
  `meanHarvestedPower_eq_mul` / `integral_id_gammaMeasure_harvestedPower`.
* `Papers.arxiv_2204_01900.harvestedPowerShapeSource`,
  `Papers.arxiv_2204_01900.harvestedPowerScaleSource`,
  `Papers.arxiv_2204_01900.harvestedPowerShapeSource_neg`,
  `Papers.arxiv_2204_01900.harvestedPowerScaleSource_neg`,
  `Papers.arxiv_2204_01900.erratum_lemma_PH_source_neg_tableI`,
  `Papers.arxiv_2204_01900.erratum_remark_meanPH_unscaled_ne`: verbatim source expressions and
  refutations demonstrating that omitting the factor $2$ in $1 - 2\zeta$ forces negative shape and
  scale parameters and invalidates the probability measure on the benchmark simulation parameters.

## Source correspondence

* `arXiv:2204.01900v2`, Section III-B (Lemma 1, Remark 1, Eqs. (24), (25), and (26)).
* `arXiv:2204.01900v2`, Appendix A (Eqs. (39)–(43)).
-/

public section

namespace Papers.arxiv_2204_01900

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Appendix A: Exact Logistic Expectation and Small-$\zeta$ Exponential Surrogate -/

/-- Dimensionless small-signal EH parameter
$\zeta = a P_t \rho \beta_{ss} \beta_{s1} \theta_1$. -/
noncomputable def zetaParam (a Pt ρ βss βs1 θ1 : ℝ) : ℝ :=
  a * Pt * ρ * βss * βs1 * θ1

theorem zetaParam_def (a Pt ρ βss βs1 θ1 : ℝ) :
    zetaParam a Pt ρ βss βs1 θ1 = a * Pt * ρ * βss * βs1 * θ1 := by
  rfl

@[simp, grind =]
theorem zetaParam_rho_zero (a Pt βss βs1 θ1 : ℝ) :
    zetaParam a Pt 0 βss βs1 θ1 = 0 := by
  simp [zetaParam_def]

/-- Strict positivity of `zetaParam` when all six physical factors are strictly positive. -/
theorem zetaParam_pos {a Pt ρ βss βs1 θ1 : ℝ} (ha : 0 < a) (hPt : 0 < Pt) (hρ : 0 < ρ)
    (hβss : 0 < βss) (hβs1 : 0 < βs1) (hθ1 : 0 < θ1) :
    0 < zetaParam a Pt ρ βss βs1 θ1 := by
  rw [zetaParam_def]
  positivity

/-- Exact integral representation of the first moment $\mathbb{E}[Y]$ of the EH logistic response
when $X_1^2 \sim \mathrm{Gamma}(k_1, \theta_1)$ (`\label{eq:appB1}`). -/
theorem expectation_ehLogistic_eq_integral_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k1 θ1 : ℝ} (hk1 : 0 < k1) (hθ1 : 0 < θ1) {X1Sq : Ω → ℝ}
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P) (a b ρ Pt βss βs1 : ℝ) :
    ∫ ω, ehLogistic a b ρ (Pt * (βss * βs1 * X1Sq ω)) ∂P =
      ∫ x in Ioi (0 : ℝ),
        ProbabilityTheory.gammaPDFReal k1 θ1⁻¹ x /
          (1 + Real.exp (-a * (ρ * Pt * βss * βs1 * x - b))) := by
  have hf_meas :
      AEStronglyMeasurable (fun x : ℝ ↦ ehLogistic a b ρ (Pt * (βss * βs1 * x)))
        (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [ehLogistic_def]
    fun_prop
  have hcomp :=
    hX1.integral_comp (f := fun x : ℝ ↦ ehLogistic a b ρ (Pt * (βss * βs1 * x))) hf_meas
  change ∫ ω, ehLogistic a b ρ (Pt * (βss * βs1 * X1Sq ω)) ∂P = _ at hcomp
  rw [hcomp, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hk1 (inv_pos.mpr hθ1)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [smul_eq_mul, ← TauCeti.Probability.gammaPDFReal_of_nonneg (le_of_lt hx), ehLogistic_def]
  have hexp_arg : -a * (ρ * (Pt * (βss * βs1 * x)) - b) = -a * (ρ * Pt * βss * βs1 * x - b) := by
    ring
  rw [hexp_arg, mul_one_div]

/-- Small-$\zeta$ exponential surrogate
$\widetilde{Y}(x) = \frac{1}{1 + e^{ab}} \exp\!\left(\frac{e^{ab} a c x}{1 + e^{ab}}\right)$
matching the value and first derivative of $x \mapsto (1 + e^{-a(cx - b)})^{-1}$ at $x = 0$. -/
noncomputable def ehLogisticSurrogate (a b c x : ℝ) : ℝ :=
  Real.exp (Real.exp (a * b) * a * c * x / (1 + Real.exp (a * b))) / (1 + Real.exp (a * b))

theorem ehLogisticSurrogate_def (a b c x : ℝ) :
    ehLogisticSurrogate a b c x =
      Real.exp (Real.exp (a * b) * a * c * x / (1 + Real.exp (a * b))) /
        (1 + Real.exp (a * b)) := by
  rfl

@[simp, grind =]
theorem ehLogisticSurrogate_zero (a b c : ℝ) :
    ehLogisticSurrogate a b c 0 = ehLogistic a b 1 0 := by
  simp [ehLogisticSurrogate_def, ehLogistic_def]

/-- Exact derivative of the exponential surrogate `ehLogisticSurrogate` at $x = 0$. -/
theorem hasDerivAt_ehLogisticSurrogate_zero (a b c : ℝ) :
    HasDerivAt (ehLogisticSurrogate a b c)
      (Real.exp (a * b) * a * c / (1 + Real.exp (a * b)) ^ 2) 0 := by
  set E := Real.exp (a * b)
  let κ := E * a * c / (1 + E)
  have hlin : HasDerivAt (fun x : ℝ ↦ κ * x) κ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul κ
  have hexp :
      HasDerivAt (fun x : ℝ ↦ Real.exp (κ * x) / (1 + E))
        (Real.exp (κ * 0) * κ / (1 + E)) 0 :=
    (hlin.exp).div_const (1 + E)
  have hfun : ehLogisticSurrogate a b c = fun x : ℝ ↦ Real.exp (κ * x) / (1 + E) := by
    ext x
    simp only [ehLogisticSurrogate_def, κ, E]
    ring_nf
  rw [hfun]
  convert hexp using 1
  have hE : 1 + E ≠ 0 := by positivity
  simp only [mul_zero, Real.exp_zero, one_mul, κ]
  field_simp

/-- Exact derivative of the non-linear EH logistic response $x \mapsto (1 + e^{-a(cx - b)})^{-1}$
at $x = 0$. -/
theorem hasDerivAt_ehLogistic_zero (a b c : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ehLogistic a b 1 (c * x))
      (Real.exp (a * b) * a * c / (1 + Real.exp (a * b)) ^ 2) 0 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -a * (1 * (c * x) - b)) (-a * c) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (-a * c) * x + a * b) (-a * c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-a * c)).add_const (a * b)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    ring
  have hden :
      HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-a * (1 * (c * x) - b)))
        (Real.exp (-a * (1 * (c * 0) - b)) * (-a * c)) 0 := by
    simpa using (hlin.exp).const_add (1 : ℝ)
  have hne : 1 + Real.exp (-a * (1 * (c * (0 : ℝ)) - b)) ≠ 0 := by positivity
  have hinv := hden.inv hne
  have hfun :
      (fun x : ℝ ↦ ehLogistic a b 1 (c * x)) =
        fun x : ℝ ↦ (1 + Real.exp (-a * (1 * (c * x) - b)))⁻¹ := by
    ext x
    simp [ehLogistic_def, one_div]
  rw [hfun]
  convert hinv using 1
  have hexp0 : -a * (1 * (c * (0 : ℝ)) - b) = a * b := by ring
  rw [hexp0]
  ring

/-- First-order tangency: `ehLogisticSurrogate` and the exact EH logistic curve share the same
first derivative at $x = 0$. -/
theorem deriv_ehLogisticSurrogate_zero_eq (a b c : ℝ) :
    deriv (ehLogisticSurrogate a b c) 0 = deriv (fun x : ℝ ↦ ehLogistic a b 1 (c * x)) 0 := by
  rw [(hasDerivAt_ehLogisticSurrogate_zero a b c).deriv, (hasDerivAt_ehLogistic_zero a b c).deriv]

/-- Closed-form first moment of the small-$\zeta$ exponential surrogate under
$\mathrm{Gamma}(k_1, \theta_1)$ (`\label{eq:appB2}`):
$\mathbb{E}[\widetilde{Y}] = \frac{(1 + e^{ab})^{k_1 - 1}}{(1 + e^{ab}(1 - \zeta))^{k_1}}$. -/
theorem integral_ehLogisticSurrogate {k1 θ1 a b Pt ρ βss βs1 : ℝ} (hk1 : 0 < k1) (hθ1 : 0 < θ1)
    (hζ : 0 < 1 + Real.exp (a * b) * (1 - zetaParam a Pt ρ βss βs1 θ1)) :
    ∫ x, ehLogisticSurrogate a b (Pt * ρ * βss * βs1) x
        ∂ProbabilityTheory.gammaMeasure k1 θ1⁻¹ =
      (1 + Real.exp (a * b)) ^ (k1 - 1) /
        (1 + Real.exp (a * b) * (1 - zetaParam a Pt ρ βss βs1 θ1)) ^ k1 := by
  set E := Real.exp (a * b) with hE_def
  set ζ := zetaParam a Pt ρ βss βs1 θ1 with hζ_def
  let c := Pt * ρ * βss * βs1
  have h1E : 0 < 1 + E := by positivity
  let r' := (1 + E * (1 - ζ)) / (θ1 * (1 + E))
  have hr' : 0 < r' := div_pos hζ (mul_pos hθ1 h1E)
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hk1 (inv_pos.mpr hθ1)]
  have hcongr :
      EqOn
        (fun x : ℝ ↦
          ((θ1⁻¹) ^ k1 / Real.Gamma k1 * x ^ (k1 - 1) * Real.exp (-(θ1⁻¹ * x))) •
            ehLogisticSurrogate a b c x)
        (fun x : ℝ ↦
          ((θ1⁻¹) ^ k1 / (Real.Gamma k1 * (1 + E))) * (x ^ (k1 - 1) * Real.exp (-(r' * x))))
        (Ioi (0 : ℝ)) := by
    intro x _
    simp only [smul_eq_mul, ehLogisticSurrogate_def, ← hE_def]
    have hexp_eq :
        Real.exp (-(θ1⁻¹ * x)) * Real.exp (E * a * c * x / (1 + E)) = Real.exp (-(r' * x)) := by
      rw [← Real.exp_add]
      congr 1
      have hθ1_ne : θ1 ≠ 0 := hθ1.ne'
      have h1E_ne : 1 + E ≠ 0 := h1E.ne'
      simp only [r', hζ_def, c, zetaParam_def]
      field_simp
      ring
    have hGm : Real.Gamma k1 ≠ 0 := (Real.Gamma_pos_of_pos hk1).ne'
    have h1E_ne : 1 + E ≠ 0 := h1E.ne'
    calc
      (θ1⁻¹) ^ k1 / Real.Gamma k1 * x ^ (k1 - 1) * Real.exp (-(θ1⁻¹ * x)) *
          (Real.exp (E * a * c * x / (1 + E)) / (1 + E))
        = ((θ1⁻¹) ^ k1 / (Real.Gamma k1 * (1 + E))) *
            (x ^ (k1 - 1) * (Real.exp (-(θ1⁻¹ * x)) * Real.exp (E * a * c * x / (1 + E)))) := by
            field_simp
      _ = ((θ1⁻¹) ^ k1 / (Real.Gamma k1 * (1 + E))) * (x ^ (k1 - 1) * Real.exp (-(r' * x))) := by
            rw [hexp_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hk1 hr']
  have hr'_rpow :
      r' ^ (-k1) =
        θ1 ^ k1 * (1 + E) ^ k1 / (1 + E * (1 - ζ)) ^ k1 := by
    rw [Real.rpow_neg hr'.le, ← Real.inv_rpow hr'.le]
    have hinv : r'⁻¹ = θ1 * (1 + E) / (1 + E * (1 - ζ)) := by simp [r']
    rw [hinv, Real.div_rpow (mul_nonneg hθ1.le h1E.le) hζ.le, Real.mul_rpow hθ1.le h1E.le]
  rw [hr'_rpow, Real.inv_rpow hθ1.le, Real.rpow_sub h1E, Real.rpow_one]
  have hGm : Real.Gamma k1 ≠ 0 := (Real.Gamma_pos_of_pos hk1).ne'
  have hθk : θ1 ^ k1 ≠ 0 := (Real.rpow_pos_of_pos hθ1 k1).ne'
  have h1E_ne : 1 + E ≠ 0 := h1E.ne'
  have hζk : (1 + E * (1 - ζ)) ^ k1 ≠ 0 := (Real.rpow_pos_of_pos hζ k1).ne'
  field_simp

/-- Closed-form second moment of the small-$\zeta$ exponential surrogate under
$\mathrm{Gamma}(k_1, \theta_1)$ (`\label{eq:appB3}`):
$\mathbb{E}[\widetilde{Y}^2] = \frac{(1 + e^{ab})^{k_1 - 2}}{(1 + e^{ab}(1 - 2\zeta))^{k_1}}$. -/
theorem integral_sq_ehLogisticSurrogate {k1 θ1 a b Pt ρ βss βs1 : ℝ} (hk1 : 0 < k1)
    (hθ1 : 0 < θ1) (hζ2 : 0 < 1 + Real.exp (a * b) * (1 - 2 * zetaParam a Pt ρ βss βs1 θ1)) :
    ∫ x, (ehLogisticSurrogate a b (Pt * ρ * βss * βs1) x) ^ 2
        ∂ProbabilityTheory.gammaMeasure k1 θ1⁻¹ =
      (1 + Real.exp (a * b)) ^ (k1 - 2) /
        (1 + Real.exp (a * b) * (1 - 2 * zetaParam a Pt ρ βss βs1 θ1)) ^ k1 := by
  have h1E : 0 < 1 + Real.exp (a * b) := by positivity
  have hsq :
      (fun x : ℝ ↦ (ehLogisticSurrogate a b (Pt * ρ * βss * βs1) x) ^ 2) =
        fun x : ℝ ↦
          (1 + Real.exp (a * b))⁻¹ * ehLogisticSurrogate a b ((2 * Pt) * ρ * βss * βs1) x := by
    ext x
    simp only [ehLogisticSurrogate_def]
    rw [div_pow, ← Real.exp_nat_mul]
    push_cast
    have hexp2 :
        2 * (Real.exp (a * b) * a * (Pt * ρ * βss * βs1) * x / (1 + Real.exp (a * b))) =
          Real.exp (a * b) * a * (2 * Pt * ρ * βss * βs1) * x / (1 + Real.exp (a * b)) := by
      ring
    rw [hexp2]
    have hne : 1 + Real.exp (a * b) ≠ 0 := h1E.ne'
    field_simp
  have hζ_eq : zetaParam a (2 * Pt) ρ βss βs1 θ1 = 2 * zetaParam a Pt ρ βss βs1 θ1 := by
    simp only [zetaParam_def]; ring
  have hζ2' : 0 < 1 + Real.exp (a * b) * (1 - zetaParam a (2 * Pt) ρ βss βs1 θ1) := by
    rwa [hζ_eq]
  rw [hsq, integral_const_mul, integral_ehLogisticSurrogate hk1 hθ1 hζ2', hζ_eq]
  have hk_sub : k1 - 2 = (k1 - 1) - 1 := by ring
  rw [hk_sub, Real.rpow_sub h1E (k1 - 1) 1, Real.rpow_one]
  have hne : 1 + Real.exp (a * b) ≠ 0 := h1E.ne'
  field_simp

/-! ### Section III-B: Repaired Harvested-Power Gamma Parameters and Moment Matching -/

/-- Repaired moment-matched Gamma shape parameter $k_{P_H}$ for the harvested RF power $P_H$,
retaining the factor $2$ in $1 - 2\zeta$ from `\label{eq:appB3}`. -/
noncomputable def harvestedPowerShape (k1 a b ζ : ℝ) : ℝ :=
  (((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      1 / (1 + Real.exp (a * b))) ^ 2) /
    ((1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - 2 * ζ)) ^ k1 -
      (1 + Real.exp (a * b)) ^ (2 * k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1))

theorem harvestedPowerShape_def (k1 a b ζ : ℝ) :
    harvestedPowerShape k1 a b ζ =
      (((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
          1 / (1 + Real.exp (a * b))) ^ 2) /
        ((1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - 2 * ζ)) ^ k1 -
          (1 + Real.exp (a * b)) ^ (2 * k1 - 2) /
            (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1)) := by
  rfl

/-- Unscaled moment-matched Gamma scale factor $\theta_{P_H}^{\mathrm{unscaled}}$ for the shifted
logistic variable $Y - (1 + e^{ab})^{-1}$, retaining $1 - 2\zeta$ from `\label{eq:appB3}`. -/
noncomputable def harvestedPowerScaleUnscaled (k1 a b ζ : ℝ) : ℝ :=
  ((1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - 2 * ζ)) ^ k1 -
      (1 + Real.exp (a * b)) ^ (2 * k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1)) /
    ((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      1 / (1 + Real.exp (a * b)))

theorem harvestedPowerScaleUnscaled_def (k1 a b ζ : ℝ) :
    harvestedPowerScaleUnscaled k1 a b ζ =
      ((1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - 2 * ζ)) ^ k1 -
          (1 + Real.exp (a * b)) ^ (2 * k1 - 2) /
            (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1)) /
        ((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
          1 / (1 + Real.exp (a * b))) := by
  rfl

/-- Repaired Gamma scale parameter
$\theta_{P_H} = \frac{P_{th}}{1 - (1 + e^{ab})^{-1}} \theta_{P_H}^{\mathrm{unscaled}}$ of the
harvested RF power $P_H$. -/
noncomputable def harvestedPowerScale (Pth k1 a b ζ : ℝ) : ℝ :=
  (Pth / (1 - 1 / (1 + Real.exp (a * b)))) * harvestedPowerScaleUnscaled k1 a b ζ

theorem harvestedPowerScale_def (Pth k1 a b ζ : ℝ) :
    harvestedPowerScale Pth k1 a b ζ =
      (Pth / (1 - 1 / (1 + Real.exp (a * b)))) * harvestedPowerScaleUnscaled k1 a b ζ := by
  rfl

/-- Mean harvested power
$\bar{P}_H = \frac{P_{th}}{1 - (1 + e^{ab})^{-1}} \left(\frac{(1 + e^{ab})^{k_1 - 1}}
{(1 + e^{ab}(1 - \zeta))^{k_1}} - \frac{1}{1 + e^{ab}}\right)$ (`\label{eq:meanPH}`). -/
noncomputable def meanHarvestedPower (Pth k1 a b ζ : ℝ) : ℝ :=
  (Pth / (1 - 1 / (1 + Real.exp (a * b)))) *
    ((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      1 / (1 + Real.exp (a * b)))

theorem meanHarvestedPower_def (Pth k1 a b ζ : ℝ) :
    meanHarvestedPower Pth k1 a b ζ =
      (Pth / (1 - 1 / (1 + Real.exp (a * b)))) *
        ((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
          1 / (1 + Real.exp (a * b))) := by
  rfl

/-- Surrogate harvested RF power obtained by substituting `ehLogisticSurrogate` into the
non-linear EH transfer relation. -/
noncomputable def surrogateHarvestedPower (Pth a b c x : ℝ) : ℝ :=
  Pth * (ehLogisticSurrogate a b c x - 1 / (1 + Real.exp (a * b))) /
    (1 - 1 / (1 + Real.exp (a * b)))

theorem surrogateHarvestedPower_def (Pth a b c x : ℝ) :
    surrogateHarvestedPower Pth a b c x =
      Pth * (ehLogisticSurrogate a b c x - 1 / (1 + Real.exp (a * b))) /
        (1 - 1 / (1 + Real.exp (a * b))) := by
  rfl

private lemma one_sub_inv_one_add_exp_pos' (a b : ℝ) :
    0 < 1 - 1 / (1 + Real.exp (a * b)) := by
  have hpos : 0 < 1 + Real.exp (a * b) := by positivity
  have heq : 1 - 1 / (1 + Real.exp (a * b)) = Real.exp (a * b) / (1 + Real.exp (a * b)) := by
    field_simp; ring
  rw [heq]
  positivity

private lemma one_add_exp_mul_one_sub_pos_of_two {a b ζ : ℝ} (hζ : 0 < ζ)
    (hsmall : 0 < 1 + Real.exp (a * b) * (1 - 2 * ζ)) :
    0 < 1 + Real.exp (a * b) * (1 - ζ) := by
  have hE : 0 < Real.exp (a * b) * ζ := mul_pos (Real.exp_pos (a * b)) hζ
  linarith

private lemma surrogate_shifted_mean_pos {k1 a b ζ : ℝ} (hk1 : 0 < k1) (hζ : 0 < ζ)
    (h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ)) :
    0 < (1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
        1 / (1 + Real.exp (a * b)) := by
  set E := Real.exp (a * b)
  have hE : 0 < E := Real.exp_pos (a * b)
  have h1E : 0 < 1 + E := by positivity
  have hgt1 : 1 < (1 + E) / (1 + E * (1 - ζ)) := by
    rw [one_lt_div h1]
    nlinarith [mul_pos hE hζ]
  have hrpow : 1 < ((1 + E) / (1 + E * (1 - ζ))) ^ k1 := Real.one_lt_rpow hgt1 hk1
  rw [Real.div_rpow h1E.le h1.le] at hrpow
  have hrew :
      (1 + E) ^ (k1 - 1) / (1 + E * (1 - ζ)) ^ k1 - 1 / (1 + E) =
        ((1 + E) ^ k1 / (1 + E * (1 - ζ)) ^ k1 - 1) / (1 + E) := by
    rw [Real.rpow_sub h1E, Real.rpow_one]
    have h1E_ne : 1 + E ≠ 0 := h1E.ne'
    have h1k_ne : (1 + E * (1 - ζ)) ^ k1 ≠ 0 := (Real.rpow_pos_of_pos h1 k1).ne'
    field_simp
  rw [hrew]
  exact div_pos (sub_pos.mpr hrpow) h1E

private lemma surrogate_variance_num_pos {k1 a b ζ : ℝ} (hk1 : 0 < k1) (hζ : 0 < ζ)
    (hsmall : 0 < 1 + Real.exp (a * b) * (1 - 2 * ζ)) :
    0 < (1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - 2 * ζ)) ^ k1 -
        (1 + Real.exp (a * b)) ^ (2 * k1 - 2) /
          (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1) := by
  have h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ) := one_add_exp_mul_one_sub_pos_of_two hζ hsmall
  set E := Real.exp (a * b)
  have hE : 0 < E := Real.exp_pos (a * b)
  have h1E : 0 < 1 + E := by positivity
  have hquad : (1 + E) * (1 + E * (1 - 2 * ζ)) < (1 + E * (1 - ζ)) ^ 2 := by
    have hsq : (1 + E * (1 - ζ)) ^ 2 - (1 + E) * (1 + E * (1 - 2 * ζ)) = (E * ζ) ^ 2 := by ring
    have hpos : 0 < (E * ζ) ^ 2 := pow_pos (mul_pos hE hζ) 2
    linarith
  have hbase_lt :
      ((1 + E) / (1 + E * (1 - ζ))) ^ 2 < (1 + E) / (1 + E * (1 - 2 * ζ)) := by
    rw [div_pow, div_lt_div_iff₀ (pow_pos h1 2) hsmall]
    nlinarith
  have hrpow_lt :
      (((1 + E) / (1 + E * (1 - ζ))) ^ 2) ^ k1 < ((1 + E) / (1 + E * (1 - 2 * ζ))) ^ k1 :=
    Real.rpow_lt_rpow (sq_nonneg _) hbase_lt hk1
  have hterm1 :
      (((1 + E) / (1 + E * (1 - 2 * ζ))) ^ k1) / (1 + E) ^ 2 =
        (1 + E) ^ (k1 - 2) / (1 + E * (1 - 2 * ζ)) ^ k1 := by
    rw [Real.div_rpow h1E.le hsmall.le, Real.rpow_sub h1E, Real.rpow_two]
    have h1E_ne : (1 + E) ^ 2 ≠ 0 := by positivity
    have h2_ne : (1 + E * (1 - 2 * ζ)) ^ k1 ≠ 0 := (Real.rpow_pos_of_pos hsmall k1).ne'
    field_simp
  have hterm2 :
      ((((1 + E) / (1 + E * (1 - ζ))) ^ 2) ^ k1) / (1 + E) ^ 2 =
        (1 + E) ^ (2 * k1 - 2) / (1 + E * (1 - ζ)) ^ (2 * k1) := by
    have hdiv_nonneg : 0 ≤ (1 + E) / (1 + E * (1 - ζ)) := by positivity
    rw [← Real.rpow_natCast ((1 + E) / (1 + E * (1 - ζ))) 2,
      ← Real.rpow_mul hdiv_nonneg, Nat.cast_two, Real.div_rpow h1E.le h1.le,
      Real.rpow_sub h1E, Real.rpow_two]
    have h1E_ne : (1 + E) ^ 2 ≠ 0 := by positivity
    have h1_ne : (1 + E * (1 - ζ)) ^ (2 * k1) ≠ 0 := (Real.rpow_pos_of_pos h1 (2 * k1)).ne'
    field_simp
  have hdiff_pos :
      0 < (((1 + E) / (1 + E * (1 - 2 * ζ))) ^ k1) / (1 + E) ^ 2 -
          ((((1 + E) / (1 + E * (1 - ζ))) ^ 2) ^ k1) / (1 + E) ^ 2 := by
    rw [← sub_div]
    exact div_pos (sub_pos.mpr hrpow_lt) (by positivity)
  rwa [hterm1, hterm2] at hdiff_pos

/-- Strict positivity of the repaired Gamma shape parameter `harvestedPowerShape` under
$k_1 > 0$, $\zeta > 0$, and $1 + e^{ab}(1 - 2\zeta) > 0$. -/
theorem harvestedPowerShape_pos {k1 a b ζ : ℝ} (hk1 : 0 < k1) (hζ : 0 < ζ)
    (hsmall : 0 < 1 + Real.exp (a * b) * (1 - 2 * ζ)) :
    0 < harvestedPowerShape k1 a b ζ := by
  rw [harvestedPowerShape_def]
  have h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ) := one_add_exp_mul_one_sub_pos_of_two hζ hsmall
  have hnum : 0 < ((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      1 / (1 + Real.exp (a * b))) ^ 2 :=
    pow_pos (surrogate_shifted_mean_pos hk1 hζ h1) 2
  exact div_pos hnum (surrogate_variance_num_pos hk1 hζ hsmall)

/-- Strict positivity of `harvestedPowerScaleUnscaled` under $k_1 > 0$, $\zeta > 0$, and
$1 + e^{ab}(1 - 2\zeta) > 0$. -/
theorem harvestedPowerScaleUnscaled_pos {k1 a b ζ : ℝ} (hk1 : 0 < k1) (hζ : 0 < ζ)
    (hsmall : 0 < 1 + Real.exp (a * b) * (1 - 2 * ζ)) :
    0 < harvestedPowerScaleUnscaled k1 a b ζ := by
  rw [harvestedPowerScaleUnscaled_def]
  have h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ) := one_add_exp_mul_one_sub_pos_of_two hζ hsmall
  exact div_pos (surrogate_variance_num_pos hk1 hζ hsmall) (surrogate_shifted_mean_pos hk1 hζ h1)

/-- Strict positivity of the repaired Gamma scale parameter `harvestedPowerScale` under
$P_{th} > 0$, $k_1 > 0$, $\zeta > 0$, and $1 + e^{ab}(1 - 2\zeta) > 0$. -/
theorem harvestedPowerScale_pos {Pth k1 a b ζ : ℝ} (hPth : 0 < Pth) (hk1 : 0 < k1) (hζ : 0 < ζ)
    (hsmall : 0 < 1 + Real.exp (a * b) * (1 - 2 * ζ)) :
    0 < harvestedPowerScale Pth k1 a b ζ := by
  rw [harvestedPowerScale_def]
  exact mul_pos (div_pos hPth (one_sub_inv_one_add_exp_pos' a b))
    (harvestedPowerScaleUnscaled_pos hk1 hζ hsmall)

/-- Strict positivity of `meanHarvestedPower` under $P_{th} > 0$, $k_1 > 0$, $\zeta > 0$, and
$1 + e^{ab}(1 - \zeta) > 0$. -/
theorem meanHarvestedPower_pos {Pth k1 a b ζ : ℝ} (hPth : 0 < Pth) (hk1 : 0 < k1) (hζ : 0 < ζ)
    (h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ)) :
    0 < meanHarvestedPower Pth k1 a b ζ := by
  rw [meanHarvestedPower_def]
  exact mul_pos (div_pos hPth (one_sub_inv_one_add_exp_pos' a b))
    (surrogate_shifted_mean_pos hk1 hζ h1)

/-- Algebraic mean identity $k_{P_H} \theta_{P_H} = \bar{P}_H$ (`\label{eq:meanPH}`). -/
theorem meanHarvestedPower_eq_mul {k1 a b ζ : ℝ} (Pth : ℝ) (hk1 : 0 < k1) (hζ : 0 < ζ)
    (hsmall : 0 < 1 + Real.exp (a * b) * (1 - 2 * ζ)) :
    harvestedPowerShape k1 a b ζ * harvestedPowerScale Pth k1 a b ζ =
      meanHarvestedPower Pth k1 a b ζ := by
  have h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ) := one_add_exp_mul_one_sub_pos_of_two hζ hsmall
  have hm_ne := (surrogate_shifted_mean_pos hk1 hζ h1).ne'
  have hv_ne := (surrogate_variance_num_pos hk1 hζ hsmall).ne'
  rw [harvestedPowerShape_def, harvestedPowerScale_def, harvestedPowerScaleUnscaled_def,
    meanHarvestedPower_def]
  set mTerm :=
    (1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      1 / (1 + Real.exp (a * b))
  set vTerm :=
    (1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - 2 * ζ)) ^ k1 -
      (1 + Real.exp (a * b)) ^ (2 * k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1)
  field_simp

/-- Expectation of the repaired harvested-power Gamma law equals `meanHarvestedPower`
(`\label{eq:meanPH}`). -/
theorem integral_id_gammaMeasure_harvestedPower {Pth k1 a b ζ : ℝ} (hPth : 0 < Pth)
    (hk1 : 0 < k1) (hζ : 0 < ζ) (hsmall : 0 < 1 + Real.exp (a * b) * (1 - 2 * ζ)) :
    ∫ x, x ∂ProbabilityTheory.gammaMeasure (harvestedPowerShape k1 a b ζ)
        (harvestedPowerScale Pth k1 a b ζ)⁻¹ =
      meanHarvestedPower Pth k1 a b ζ := by
  have hkPH : 0 < harvestedPowerShape k1 a b ζ := harvestedPowerShape_pos hk1 hζ hsmall
  have hθPH : 0 < harvestedPowerScale Pth k1 a b ζ :=
    harvestedPowerScale_pos hPth hk1 hζ hsmall
  rw [TauCeti.Probability.integral_id_gammaMeasure hkPH (inv_pos.mpr hθPH), div_inv_eq_mul,
    meanHarvestedPower_eq_mul Pth hk1 hζ hsmall]

/-- Exact moment-matching theorem for the harvested RF power Gamma law (`\label{lemma:PH}`): under
$P_{th}, k_1, \theta_1, \zeta > 0$ and $1 + e^{ab}(1 - 2\zeta) > 0$, the repaired law
$\mathrm{Gamma}(k_{P_H}, \theta_{P_H})$ is a genuine probability measure whose mean and variance
match the exact mean and variance of `surrogateHarvestedPower` under
$\mathrm{Gamma}(k_1, \theta_1)$. -/
theorem lemma_harvestedPower_moment_match {Pth k1 θ1 a b Pt ρ βss βs1 : ℝ} (hPth : 0 < Pth)
    (hk1 : 0 < k1) (hθ1 : 0 < θ1) (hζ : 0 < zetaParam a Pt ρ βss βs1 θ1)
    (hsmall : 0 < 1 + Real.exp (a * b) * (1 - 2 * zetaParam a Pt ρ βss βs1 θ1)) :
    let ζ := zetaParam a Pt ρ βss βs1 θ1
    let kPH := harvestedPowerShape k1 a b ζ
    let θPH := harvestedPowerScale Pth k1 a b ζ
    let c := Pt * ρ * βss * βs1
    IsProbabilityMeasure (ProbabilityTheory.gammaMeasure kPH θPH⁻¹) ∧
      (∫ x, x ∂ProbabilityTheory.gammaMeasure kPH θPH⁻¹ =
        ∫ x, surrogateHarvestedPower Pth a b c x ∂ProbabilityTheory.gammaMeasure k1 θ1⁻¹) ∧
      (ProbabilityTheory.variance id (ProbabilityTheory.gammaMeasure kPH θPH⁻¹) =
        ProbabilityTheory.variance (surrogateHarvestedPower Pth a b c)
          (ProbabilityTheory.gammaMeasure k1 θ1⁻¹)) := by
  intro ζ kPH θPH c
  have hkPH : 0 < kPH := harvestedPowerShape_pos hk1 hζ hsmall
  have hθPH : 0 < θPH := harvestedPowerScale_pos hPth hk1 hζ hsmall
  have hprobPH : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure kPH θPH⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hkPH (inv_pos.mpr hθPH)
  let μ := ProbabilityTheory.gammaMeasure k1 θ1⁻¹
  let _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  have h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ) := one_add_exp_mul_one_sub_pos_of_two hζ hsmall
  let E := Real.exp (a * b)
  have h1E : 0 < 1 + E := by positivity
  let t := E * a * c / (1 + E)
  have ht_lt : t < θ1⁻¹ := by
    rw [div_lt_iff₀ h1E, lt_inv_mul_iff₀ hθ1]
    have heq : E * a * c * θ1 = E * ζ := by simp only [c, ζ, E, zetaParam_def]; ring
    linarith
  have h2t_lt : 2 * t < θ1⁻¹ := by
    have hrew : 2 * t = 2 * E * a * c / (1 + E) := by simp only [t]; ring
    rw [hrew, div_lt_iff₀ h1E, lt_inv_mul_iff₀ hθ1]
    have heq : 2 * E * a * c * θ1 = 2 * E * ζ := by simp only [c, ζ, E, zetaParam_def]; ring
    linarith
  have hY_eq : ehLogisticSurrogate a b c = fun x : ℝ ↦ (1 + E)⁻¹ * Real.exp (t * x) := by
    ext x; simp only [ehLogisticSurrogate_def, E, t, div_eq_inv_mul]; congr 2; ring
  have hY_int : Integrable (ehLogisticSurrogate a b c) μ := by
    rw [hY_eq]
    exact (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hk1 (inv_pos.mpr hθ1)
      ht_lt).const_mul _
  have hY_lp : MemLp (ehLogisticSurrogate a b c) 2 μ := by
    have hmeas : AEStronglyMeasurable (ehLogisticSurrogate a b c) μ :=
      hY_int.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hmeas]
    have hsq_eq :
        (fun x : ℝ ↦ (ehLogisticSurrogate a b c x) ^ 2) =
          fun x : ℝ ↦ ((1 + E) ^ 2)⁻¹ * Real.exp ((2 * t) * x) := by
      ext x
      rw [hY_eq]
      dsimp only
      rw [mul_pow, ← inv_pow, ← Real.exp_nat_mul]
      push_cast
      have hexp2 : 2 * (t * x) = 2 * t * x := by ring
      rw [hexp2]
    rw [hsq_eq]
    exact (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hk1 (inv_pos.mpr hθ1)
      h2t_lt).const_mul _
  let S := Pth / (1 - 1 / (1 + Real.exp (a * b)))
  have hsurr_eq :
      surrogateHarvestedPower Pth a b c =
        fun x : ℝ ↦ S * (ehLogisticSurrogate a b c x - 1 / (1 + Real.exp (a * b))) := by
    ext x
    simp only [surrogateHarvestedPower_def, S]
    ring
  refine ⟨hprobPH, ?_, ?_⟩
  · rw [integral_id_gammaMeasure_harvestedPower hPth hk1 hζ hsmall, hsurr_eq, integral_const_mul,
      integral_sub hY_int (integrable_const _)]
    have hconst : ∫ _ : ℝ, (1 / (1 + Real.exp (a * b))) ∂μ = 1 / (1 + Real.exp (a * b)) := by simp
    rw [hconst]
    change meanHarvestedPower Pth k1 a b ζ =
      S * ((∫ x, ehLogisticSurrogate a b (Pt * ρ * βss * βs1) x
        ∂ProbabilityTheory.gammaMeasure k1 θ1⁻¹) - 1 / (1 + Real.exp (a * b)))
    rw [integral_ehLogisticSurrogate hk1 hθ1 h1, meanHarvestedPower_def]
  · rw [TauCeti.Probability.variance_id_gammaMeasure hkPH (inv_pos.mpr hθPH), hsurr_eq,
      variance_const_mul, variance_sub_const hY_lp.aestronglyMeasurable, variance_eq_sub hY_lp]
    have hEY :
        μ[ehLogisticSurrogate a b c] =
          (1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 :=
      integral_ehLogisticSurrogate hk1 hθ1 h1
    have hEY2 :
        μ[(ehLogisticSurrogate a b c) ^ 2] =
          (1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - 2 * ζ)) ^ k1 :=
      integral_sq_ehLogisticSurrogate hk1 hθ1 hsmall
    rw [hEY, hEY2]
    have h2k :
        ((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1) ^ 2 =
          (1 + Real.exp (a * b)) ^ (2 * k1 - 2) /
            (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1) := by
      rw [div_pow, ← Real.rpow_natCast ((1 + Real.exp (a * b)) ^ (k1 - 1)) 2,
        ← Real.rpow_mul h1E.le,
        ← Real.rpow_natCast ((1 + Real.exp (a * b) * (1 - ζ)) ^ k1) 2,
        ← Real.rpow_mul h1.le]
      push_cast
      have he1 : (k1 - 1) * 2 = 2 * k1 - 2 := by ring
      have he2 : k1 * 2 = 2 * k1 := by ring
      rw [he1, he2]
    rw [h2k]
    change kPH / (θPH⁻¹) ^ 2 = _
    simp only [kPH, θPH, harvestedPowerShape_def, harvestedPowerScale_def,
      harvestedPowerScaleUnscaled_def, S]
    have hm_ne := (surrogate_shifted_mean_pos hk1 hζ h1).ne'
    have hv_ne := (surrogate_variance_num_pos hk1 hζ hsmall).ne'
    have hS_ne : Pth / (1 - 1 / (1 + Real.exp (a * b))) ≠ 0 :=
      (div_pos hPth (one_sub_inv_one_add_exp_pos' a b)).ne'
    set mTerm :=
      (1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
        1 / (1 + Real.exp (a * b))
    set vTerm :=
      (1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - 2 * ζ)) ^ k1 -
        (1 + Real.exp (a * b)) ^ (2 * k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1)
    set sTerm := Pth / (1 - 1 / (1 + Real.exp (a * b)))
    field_simp

/-! ### Source Discrepancies: Negative Printed Shape/Scale Parameters and Benchmark
Counterexamples -/

/-- Verbatim printed Gamma shape expression from `\label{eq:kph}` (omitting the factor $2$ in
$1 - 2\zeta$ in the first denominator term). -/
noncomputable def harvestedPowerShapeSource (k1 a b ζ : ℝ) : ℝ :=
  (((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      1 / (1 + Real.exp (a * b))) ^ 2) /
    ((1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      (1 + Real.exp (a * b)) ^ (2 * k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1))

theorem harvestedPowerShapeSource_def (k1 a b ζ : ℝ) :
    harvestedPowerShapeSource k1 a b ζ =
      (((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
          1 / (1 + Real.exp (a * b))) ^ 2) /
        ((1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
          (1 + Real.exp (a * b)) ^ (2 * k1 - 2) /
            (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1)) := by
  rfl

/-- Verbatim printed Gamma scale expression from `\label{eq:thetaph}` (omitting the factor $2$ in
$1 - 2\zeta$ in the first numerator term). -/
noncomputable def harvestedPowerScaleSource (k1 a b ζ : ℝ) : ℝ :=
  ((1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      (1 + Real.exp (a * b)) ^ (2 * k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1)) /
    ((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      1 / (1 + Real.exp (a * b)))

theorem harvestedPowerScaleSource_def (k1 a b ζ : ℝ) :
    harvestedPowerScaleSource k1 a b ζ =
      ((1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
          (1 + Real.exp (a * b)) ^ (2 * k1 - 2) /
            (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1)) /
        ((1 + Real.exp (a * b)) ^ (k1 - 1) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
          1 / (1 + Real.exp (a * b))) := by
  rfl

private lemma source_variance_num_neg {k1 a b ζ : ℝ} (hk1 : 0 < k1) (hζ : 0 < ζ)
    (h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ)) :
    (1 + Real.exp (a * b)) ^ (k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ k1 -
      (1 + Real.exp (a * b)) ^ (2 * k1 - 2) / (1 + Real.exp (a * b) * (1 - ζ)) ^ (2 * k1) < 0 := by
  set E := Real.exp (a * b)
  have hE : 0 < E := Real.exp_pos (a * b)
  have h1E : 0 < 1 + E := by positivity
  let u := (1 + E) / (1 + E * (1 - ζ))
  have hu_gt1 : 1 < u := by
    rw [one_lt_div h1]
    nlinarith [mul_pos hE hζ]
  have huk_gt1 : 1 < u ^ k1 := Real.one_lt_rpow hu_gt1 hk1
  have huk_lt_sq : u ^ k1 < (u ^ k1) ^ 2 := by nlinarith
  have hterm1 :
      u ^ k1 / (1 + E) ^ 2 = (1 + E) ^ (k1 - 2) / (1 + E * (1 - ζ)) ^ k1 := by
    rw [Real.div_rpow h1E.le h1.le, Real.rpow_sub h1E, Real.rpow_two]
    have h1E_ne : (1 + E) ^ 2 ≠ 0 := by positivity
    have h1_ne : (1 + E * (1 - ζ)) ^ k1 ≠ 0 := (Real.rpow_pos_of_pos h1 k1).ne'
    field_simp
  have hterm2 :
      (u ^ k1) ^ 2 / (1 + E) ^ 2 = (1 + E) ^ (2 * k1 - 2) / (1 + E * (1 - ζ)) ^ (2 * k1) := by
    have hu_nonneg : 0 ≤ u := by positivity
    rw [← Real.rpow_natCast (u ^ k1) 2, ← Real.rpow_mul hu_nonneg,
      show k1 * (2 : ℕ) = 2 * k1 by push_cast; ring,
      Real.div_rpow h1E.le h1.le, Real.rpow_sub h1E, Real.rpow_two]
    have h1E_ne : (1 + E) ^ 2 ≠ 0 := by positivity
    have h1_ne : (1 + E * (1 - ζ)) ^ (2 * k1) ≠ 0 := (Real.rpow_pos_of_pos h1 (2 * k1)).ne'
    field_simp
  rw [← hterm1, ← hterm2, ← sub_div]
  exact div_neg_of_neg_of_pos (sub_neg.mpr huk_lt_sq) (by positivity)

/-- For all $k_1 > 0$, $\zeta > 0$, and $1 + e^{ab}(1 - \zeta) > 0$, the printed shape formula
`harvestedPowerShapeSource` is strictly negative. -/
theorem harvestedPowerShapeSource_neg {k1 a b ζ : ℝ} (hk1 : 0 < k1) (hζ : 0 < ζ)
    (h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ)) :
    harvestedPowerShapeSource k1 a b ζ < 0 := by
  rw [harvestedPowerShapeSource_def]
  exact div_neg_of_pos_of_neg (pow_pos (surrogate_shifted_mean_pos hk1 hζ h1) 2)
    (source_variance_num_neg hk1 hζ h1)

/-- For all $k_1 > 0$, $\zeta > 0$, and $1 + e^{ab}(1 - \zeta) > 0$, the printed scale formula
`harvestedPowerScaleSource` is strictly negative. -/
theorem harvestedPowerScaleSource_neg {k1 a b ζ : ℝ} (hk1 : 0 < k1) (hζ : 0 < ζ)
    (h1 : 0 < 1 + Real.exp (a * b) * (1 - ζ)) :
    harvestedPowerScaleSource k1 a b ζ < 0 := by
  rw [harvestedPowerScaleSource_def]
  exact div_neg_of_neg_of_pos (source_variance_num_neg hk1 hζ h1)
    (surrogate_shifted_mean_pos hk1 hζ h1)

private lemma not_isProbabilityMeasure_gammaMeasure_of_neg_right {a r : ℝ} (hr : r < 0) :
    ¬ IsProbabilityMeasure (ProbabilityTheory.gammaMeasure a r) := by
  intro hprob
  have huniv : (ProbabilityTheory.gammaMeasure a r) univ = 1 := measure_univ
  rw [ProbabilityTheory.gammaMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  let c := r ^ a / Real.Gamma a
  by_cases hc : c ≤ 0
  · have hae_zero :
        ProbabilityTheory.gammaPDF a r =ᵐ[volume] (fun _ : ℝ ↦ (0 : ℝ≥0∞)) := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx_ne
      rcases lt_or_ge x 0 with hx | hx
      · exact ProbabilityTheory.gammaPDF_of_neg hx
      · rw [ProbabilityTheory.gammaPDF_of_nonneg hx, ENNReal.ofReal_eq_zero]
        have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx_ne)
        have hpos : 0 ≤ x ^ (a - 1) * Real.exp (-(r * x)) :=
          mul_nonneg (Real.rpow_nonneg hx (a - 1)) (Real.exp_pos _).le
        have hmul : r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) =
            c * (x ^ (a - 1) * Real.exp (-(r * x))) := by ring
        rw [hmul]
        exact mul_nonpos_of_nonpos_of_nonneg hc hpos
    rw [lintegral_congr_ae hae_zero, lintegral_zero] at huniv
    exact zero_ne_one huniv
  · push Not at hc
    let k : ℕ := ⌈1 - a⌉₊
    have hk : 1 - a ≤ (k : ℝ) := Nat.le_ceil (1 - a)
    let δ : ℝ := c * (-r) ^ k / (k.factorial : ℝ)
    have hδ_pos : 0 < δ := by
      have hnr : 0 < -r := neg_pos.mpr hr
      have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      positivity
    have hle_on : ∀ x ∈ Ioi (1 : ℝ), ENNReal.ofReal δ ≤ ProbabilityTheory.gammaPDF a r x := by
      intro x hx
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := zero_lt_one.trans hx1
      rw [ProbabilityTheory.gammaPDF_of_nonneg hx0.le]
      apply ENNReal.ofReal_le_ofReal
      have hy_nonneg : 0 ≤ (-r) * x := mul_nonneg (neg_nonneg.mpr hr.le) hx0.le
      have hexp_ge : ((-r) * x) ^ k / (k.factorial : ℝ) ≤ Real.exp ((-r) * x) :=
        Real.pow_div_factorial_le_exp (x := (-r) * x) hy_nonneg k
      have hrpow_ge : 1 ≤ x ^ ((k : ℝ) + (a - 1)) :=
        Real.one_le_rpow hx1.le (by linarith)
      have hrpow_split : x ^ ((k : ℝ) + (a - 1)) = x ^ k * x ^ (a - 1) := by
        rw [Real.rpow_add hx0, Real.rpow_natCast]
      rw [hrpow_split] at hrpow_ge
      have h1 :
          δ ≤ (c * (-r) ^ k / (k.factorial : ℝ)) * (x ^ k * x ^ (a - 1)) :=
        le_mul_of_one_le_right hδ_pos.le hrpow_ge
      have h2 :
          (c * (-r) ^ k / (k.factorial : ℝ)) * (x ^ k * x ^ (a - 1)) =
            (c * x ^ (a - 1)) * (((-r) * x) ^ k / (k.factorial : ℝ)) := by
        rw [mul_pow]
        ring
      have h3 :
          (c * x ^ (a - 1)) * (((-r) * x) ^ k / (k.factorial : ℝ)) ≤
            r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) := by
        have hcx : 0 ≤ c * x ^ (a - 1) := mul_nonneg hc.le (Real.rpow_nonneg hx0.le _)
        have hneg : (-r) * x = -(r * x) := by ring
        rw [← hneg]
        exact mul_le_mul_of_nonneg_left hexp_ge hcx
      exact h1.trans (h2.le.trans h3)
    have htop :
        ⊤ ≤ ∫⁻ x, ProbabilityTheory.gammaPDF a r x := by
      calc
        (⊤ : ℝ≥0∞) = ENNReal.ofReal δ * ⊤ :=
          (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hδ_pos).ne').symm
        _ = ENNReal.ofReal δ * volume (Ioi (1 : ℝ)) := by rw [Real.volume_Ioi]
        _ = ∫⁻ _ in Ioi (1 : ℝ), ENNReal.ofReal δ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Ioi (1 : ℝ), ProbabilityTheory.gammaPDF a r x :=
          setLIntegral_mono' measurableSet_Ioi hle_on
        _ ≤ ∫⁻ x, ProbabilityTheory.gammaPDF a r x :=
          setLIntegral_le_lintegral _ _
    rw [huniv] at htop
    exact absurd htop (by simp)

private lemma tableI_nakagamiMean_sq_prod :
    nakagamiMean (7 / 2 : ℝ) 1 ^ 2 * nakagamiMean (2 : ℝ) 1 ^ 2 = 144 / 175 := by
  have hG_half_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG_half_sq : Real.Gamma (1 / 2 : ℝ) ^ 2 = Real.pi := by
    rw [Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG2]
    norm_num
  have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  have hG72 : Real.Gamma (7 / 2 : ℝ) = (15 / 8 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG52]
    ring
  rw [nakagamiMean_def, nakagamiMean_def]
  rw [show (7 / 2 : ℝ) + 1 / 2 = 4 by norm_num, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
    hG4, hG72, hG52, hG2, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    Real.sq_sqrt (by norm_num)]
  field_simp
  norm_num

/-- Concrete benchmark counterexample on the Table I simulation parameters ($a = 150$,
$b = 0.014$, $P_{th} = 0.024$, $\rho = 0.2$, $P_t = 1$, $\beta_{ss} = \beta_{s1} = 10^{-3}$,
$N = 30$, $m_{ss} = 3.5$, $m_{s1} = 2$): both printed formulas `harvestedPowerShapeSource` and
`harvestedPowerScaleSource` evaluate to strictly negative real numbers and fail to define a
probability measure. -/
theorem erratum_lemma_PH_source_neg_tableI :
    let μss := nakagamiMean (7 / 2 : ℝ) 1
    let μs1 := nakagamiMean (2 : ℝ) 1
    let kX1 := gammaShapeX1 30 μss μs1
    let θX1 := gammaScaleX1 μss μs1
    let k1 := k1Param kX1 θX1
    let θ1 := theta1Param kX1 θX1
    let ζ := zetaParam 150 1 (1 / 5) (1 / 1000) (1 / 1000) θ1
    harvestedPowerShapeSource k1 150 (14 / 1000) ζ < 0 ∧
      harvestedPowerScaleSource k1 150 (14 / 1000) ζ < 0 ∧
      ¬ IsProbabilityMeasure
          (ProbabilityTheory.gammaMeasure
            (harvestedPowerShapeSource k1 150 (14 / 1000) ζ)
            (harvestedPowerScaleSource k1 150 (14 / 1000) ζ)⁻¹) := by
  intro μss μs1 kX1 θX1 k1 θ1 ζ
  have hkX1 : 0 < kX1 := gammaShapeX1_nakagamiMean_pos (by decide) (by norm_num) (by norm_num)
  have hθX1 : 0 < θX1 := gammaScaleX1_nakagamiMean_pos (by norm_num) (by norm_num)
  have hk1 : 0 < k1 := k1Param_pos hkX1 hθX1
  have hθ1 : 0 < θ1 := theta1Param_pos hkX1 hθX1
  have hζ_pos : 0 < ζ :=
    zetaParam_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ1
  have hζ_lt_one : ζ < 1 := by
    have hp : μss ^ 2 * μs1 ^ 2 = 144 / 175 := tableI_nakagamiMean_sq_prod
    have hkX1_val : kX1 = 4320 / 31 := by
      simp only [kX1, gammaShapeX1_def, hp]
      norm_num
    have hθX1_sq : θX1 ^ 2 = 961 / 25200 := by
      simp only [θX1, gammaScaleX1_def]
      rw [div_pow, mul_pow, hp]
      norm_num
    have hθ1_val : θ1 = 90241 / 4200 := by
      change theta1Param kX1 θX1 = 90241 / 4200
      rw [theta1Param_eq hkX1 hθX1, hθX1_sq, hkX1_val]
      norm_num
    simp only [ζ, zetaParam_def, hθ1_val]
    norm_num
  have h1 : 0 < 1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - ζ) := by
    have hsub : 0 < 1 - ζ := sub_pos.mpr hζ_lt_one
    positivity
  have hshape_neg : harvestedPowerShapeSource k1 150 (14 / 1000) ζ < 0 :=
    harvestedPowerShapeSource_neg hk1 hζ_pos h1
  have hscale_neg : harvestedPowerScaleSource k1 150 (14 / 1000) ζ < 0 :=
    harvestedPowerScaleSource_neg hk1 hζ_pos h1
  refine ⟨hshape_neg, hscale_neg, ?_⟩
  exact not_isProbabilityMeasure_gammaMeasure_of_neg_right (inv_lt_zero.mpr hscale_neg)

/-- Benchmark refutation on Table I parameters showing that the unscaled product
`harvestedPowerShape * harvestedPowerScaleUnscaled` does not equal `meanHarvestedPower`,
confirming the need to absorb the scaling factor $\frac{P_{th}}{1 - (1 + e^{ab})^{-1}}$ into
`harvestedPowerScale`. -/
theorem erratum_remark_meanPH_unscaled_ne :
    let μss := nakagamiMean (7 / 2 : ℝ) 1
    let μs1 := nakagamiMean (2 : ℝ) 1
    let kX1 := gammaShapeX1 30 μss μs1
    let θX1 := gammaScaleX1 μss μs1
    let k1 := k1Param kX1 θX1
    let θ1 := theta1Param kX1 θX1
    let ζ := zetaParam 150 1 (1 / 5) (1 / 1000) (1 / 1000) θ1
    harvestedPowerShape k1 150 (14 / 1000) ζ *
        harvestedPowerScaleUnscaled k1 150 (14 / 1000) ζ ≠
      meanHarvestedPower (24 / 1000) k1 150 (14 / 1000) ζ := by
  intro μss μs1 kX1 θX1 k1 θ1 ζ
  have hkX1 : 0 < kX1 := gammaShapeX1_nakagamiMean_pos (by decide) (by norm_num) (by norm_num)
  have hθX1 : 0 < θX1 := gammaScaleX1_nakagamiMean_pos (by norm_num) (by norm_num)
  have hk1 : 0 < k1 := k1Param_pos hkX1 hθX1
  have hθ1 : 0 < θ1 := theta1Param_pos hkX1 hθX1
  have hζ_pos : 0 < ζ :=
    zetaParam_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ1
  have h2ζ_lt_one : 2 * ζ < 1 := by
    have hp : μss ^ 2 * μs1 ^ 2 = 144 / 175 := tableI_nakagamiMean_sq_prod
    have hkX1_val : kX1 = 4320 / 31 := by
      simp only [kX1, gammaShapeX1_def, hp]
      norm_num
    have hθX1_sq : θX1 ^ 2 = 961 / 25200 := by
      simp only [θX1, gammaScaleX1_def]
      rw [div_pow, mul_pow, hp]
      norm_num
    have hθ1_val : θ1 = 90241 / 4200 := by
      change theta1Param kX1 θX1 = 90241 / 4200
      rw [theta1Param_eq hkX1 hθX1, hθX1_sq, hkX1_val]
      norm_num
    simp only [ζ, zetaParam_def, hθ1_val]
    norm_num
  have hsmall : 0 < 1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - 2 * ζ) := by
    have hsub : 0 < 1 - 2 * ζ := sub_pos.mpr h2ζ_lt_one
    positivity
  have h1 : 0 < 1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - ζ) :=
    one_add_exp_mul_one_sub_pos_of_two hζ_pos hsmall
  have hm_pos := surrogate_shifted_mean_pos (a := 150) (b := 14 / 1000) hk1 hζ_pos h1
  have hv_ne := (surrogate_variance_num_pos (a := 150) (b := 14 / 1000) hk1 hζ_pos hsmall).ne'
  have hunscaled_mul :
      harvestedPowerShape k1 150 (14 / 1000) ζ *
          harvestedPowerScaleUnscaled k1 150 (14 / 1000) ζ =
        (1 + Real.exp (150 * (14 / 1000 : ℝ))) ^ (k1 - 1) /
            (1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - ζ)) ^ k1 -
          1 / (1 + Real.exp (150 * (14 / 1000 : ℝ))) := by
    rw [harvestedPowerShape_def, harvestedPowerScaleUnscaled_def]
    have hm_ne := hm_pos.ne'
    set mTerm :=
      (1 + Real.exp (150 * (14 / 1000 : ℝ))) ^ (k1 - 1) /
          (1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - ζ)) ^ k1 -
        1 / (1 + Real.exp (150 * (14 / 1000 : ℝ)))
    set vTerm :=
      (1 + Real.exp (150 * (14 / 1000 : ℝ))) ^ (k1 - 2) /
          (1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - 2 * ζ)) ^ k1 -
        (1 + Real.exp (150 * (14 / 1000 : ℝ))) ^ (2 * k1 - 2) /
          (1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - ζ)) ^ (2 * k1)
    field_simp
  rw [hunscaled_mul, meanHarvestedPower_def]
  intro heq
  have hexp_gt1 : 1 < Real.exp (150 * (14 / 1000 : ℝ)) :=
    Real.one_lt_exp_iff.mpr (by norm_num)
  have hden_gt_half :
      (1 / 2 : ℝ) < 1 - 1 / (1 + Real.exp (150 * (14 / 1000 : ℝ))) := by
    have hpos : 0 < 1 + Real.exp (150 * (14 / 1000 : ℝ)) := by positivity
    rw [lt_sub_iff_add_lt, show (1 / 2 : ℝ) + 1 / (1 + Real.exp (150 * (14 / 1000 : ℝ))) < 1 ↔
      1 / (1 + Real.exp (150 * (14 / 1000 : ℝ))) < 1 / 2 by constructor <;> intro h <;> linarith]
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    linarith
  have hscale_lt1 :
      (24 / 1000 : ℝ) / (1 - 1 / (1 + Real.exp (150 * (14 / 1000 : ℝ)))) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  nlinarith

end Papers.arxiv_2204_01900
