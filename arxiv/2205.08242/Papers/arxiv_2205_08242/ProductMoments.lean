module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Bulla, Shahid M Shah, "Outage
   Analysis of Energy Efficiency in a Finite-Element-IRS Aided Communication System",
   arXiv:2205.08242 (v1), https://arxiv.org/abs/2205.08242. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Chi.Moments
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Rice
public import TauCeti.Probability.Distributions.NoncentralChi.Moments
public import TauCeti.Probability.Distributions.NoncentralChi.PDF
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Probability.Independence.Integration

/-!
# Rician and Rayleigh Envelope Laws and Product Moments for Cascaded IRS Channels

This module formalizes the single-link Rician and Rayleigh envelope densities, the derivation of
the Rayleigh($1/\sqrt{2}$) envelope law from $\mathcal{CN}(0, 1)$, the exact $k$-th raw moment
formulas for independent Rayleigh and Rician channel amplitude products via Kummer's confluent
hypergeometric function `SpecialFunctions.confluentHypergeometric`, and the exact modified-Bessel
mean and variance formulas for independent Rician products from Aaqib Bulla and Shahid M. Shah,
*Outage Analysis of Energy Efficiency in a Finite-Element-IRS Aided Communication System*,
arXiv:2205.08242v1, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_08242.ricianPDF`, `Papers.arxiv_2205_08242.integral_ricianPDF_Ioi_eq_one`,
  `Papers.arxiv_2205_08242.ricianPDFPaper`, and
  `Papers.arxiv_2205_08242.integral_ricianPDFPaper_two_zero_ne_one`: Normalized Rician density,
  identification with `TauCeti.Probability.noncentralChiPDFReal`, unit integral, and comparison
  with the unnormalized prefactor $u/\hat{\sigma}$.
* `Papers.arxiv_2205_08242.rayleighPDF`,
  `Papers.arxiv_2205_08242.map_norm_standardProperComplexGaussian_eq_chiMeasure`,
  `Papers.arxiv_2205_08242.integral_rayleigh_product_eq`, and
  `Papers.arxiv_2205_08242.variance_rayleigh_product_eq`: Rayleigh density, $\mathcal{CN}(0, 1)$
  modulus law, and Rayleigh($1/\sqrt{2}$) product mean $\pi/4$ and variance $1 - \pi^2/16$.
* `Papers.arxiv_2205_08242.rayleighProductMomentFormula`,
  `Papers.arxiv_2205_08242.integral_pow_mul_of_hasLaw_chiMeasure_two`,
  `Papers.arxiv_2205_08242.confluentHypergeometric_one_eq_tsum`,
  `Papers.arxiv_2205_08242.ricianProductMomentFormula`, and
  `Papers.arxiv_2205_08242.integral_pow_mul_of_hasLaw_rician`: Exact $k$-th raw moment identities
  for independent Rayleigh and Rician products via `SpecialFunctions.confluentHypergeometric`.
* `Papers.arxiv_2205_08242.ricianBesselFactor`,
  `Papers.arxiv_2205_08242.confluentHypergeometric_three_halves_one_eq_bessel`,
  `Papers.arxiv_2205_08242.integral_of_hasLaw_rician_eq_bessel`,
  `Papers.arxiv_2205_08242.ricianProductMean`, `Papers.arxiv_2205_08242.ricianProductVar`,
  `Papers.arxiv_2205_08242.integral_rician_product_eq`,
  `Papers.arxiv_2205_08242.variance_rician_product_eq`,
  `Papers.arxiv_2205_08242.ricianProductMeanPaper`,
  `Papers.arxiv_2205_08242.ricianProductVarByPower`,
  `Papers.arxiv_2205_08242.integral_rician_product_eq_by_power`,
  `Papers.arxiv_2205_08242.variance_rician_product_eq_by_power`, and
  `Papers.arxiv_2205_08242.not_exists_omega_matching_paper_rician_mean_and_var`:
  Exact Kummer-to-Bessel identity, Bessel-form Rician product mean and variance under both
  inverse-power and total-power scale conventions, and mutual inconsistency of the mixed pair.

## Source correspondence

* Section III-A (lines 237–252 of `Outage_IRS_EE.tex`):
  * Equation (9) (line 240): `ricianPDF`, `ricianPDF_eq_noncentralChiPDFReal`,
    `integral_ricianPDF_Ioi_eq_one`, `ricianPDFPaper`, `integral_ricianPDFPaper_Ioi_eq`,
    `integral_ricianPDFPaper_two_zero_ne_one`.
  * Product mean and variance (lines 248–252): `ricianBesselFactor`,
    `confluentHypergeometric_three_halves_one_eq_bessel`, `integral_of_hasLaw_rician_eq_bessel`,
    `ricianProductMean`, `ricianProductVar`, `integral_rician_product_eq`,
    `variance_rician_product_eq`, `ricianProductMeanPaper`, `ricianProductVarByPower`,
    `integral_rician_product_eq_by_power`, `variance_rician_product_eq_by_power`,
    `not_exists_omega_matching_paper_rician_mean_and_var`,
    `not_exists_omega_matching_paper_rician_mean_and_var_unit_power`,
    `not_exists_omega_matching_paper_rician_mean_and_var_rayleigh`.
* Section III-B (lines 285–305 of `Outage_IRS_EE.tex`):
  * Equation (16) (lines 285–290): `rayleighPDF`, `ricianPDF_zero_eq_rayleighPDF`,
    `rayleighPDF_eq_chiPDFReal`, `integral_rayleighPDF_Ioi_eq_one`,
    `map_norm_standardProperComplexGaussian_eq_chiMeasure`,
    `hasLaw_norm_standardProperComplexGaussian`.
  * Rayleigh product moments (line 304): `integral_rayleigh_eq`, `integral_sq_rayleigh_eq`,
    `integral_rayleigh_product_eq`, `variance_rayleigh_product_eq`.
* Section III-C (lines 331–340 of `Outage_IRS_EE.tex`):
  * Equation (23) (lines 332–336): `confluentHypergeometric_one_eq_tsum`,
    `ricianProductMomentFormula`, `integral_pow_of_hasLaw_rician`,
    `integral_pow_mul_of_hasLaw_rician`,
    `ricianProductMomentFormula_zero_eq_rayleighProductMomentFormula`.
  * Equation (24) (lines 337–340): `rayleighProductMomentFormula`,
    `integral_pow_mul_of_hasLaw_chiMeasure_two`,
    `rayleighProductMomentFormula_one_div_sqrt_two_one`,
    `rayleighProductMomentFormula_one_div_sqrt_two_two`,
    `rayleighProductMomentFormula_one_div_sqrt_two_three`.

## Formalization notes

* Equation (9) (line 240, `arXiv:2205.08242v1`) prints prefactor $u / \hat{\sigma}$ instead of
  $u / \hat{\sigma}^2$, giving integral $\hat{\sigma}$ (`integral_ricianPDFPaper_Ioi_eq`,
  counterexample `integral_ricianPDFPaper_two_zero_ne_one`).
* Lines 249–250 (`arXiv:2205.08242v1`) mix the total-power scale convention
  $\Omega_m = \mathrm{E}[\alpha_m^2]$ in $E[x_i]$ (`ricianProductMeanPaper`) with the
  inverse-power convention $\Omega_m = (2 s_m^2)^{-1}$ in $\mathrm{Var}[x_i]$ (`ricianProductVar`).
  Whenever $16 s_1^4 s_2^4 (K_1 + 1)(K_2 + 1) \ne 1$, no positive $(\Omega_1, \Omega_2)$ satisfies
  both formulas simultaneously (`not_exists_omega_matching_paper_rician_mean_and_var`).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08242

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators ComplexOrder Real NNReal

/-! ### Part 1: Rician Envelope PDF and Normalization -/

/-- Normalized Rician probability density function
$f(u) = \frac{u}{\hat{\sigma}^2}\exp\left(-\frac{u^2 + A^2}{2\hat{\sigma}^2}\right)
I_0\left(\frac{uA}{\hat{\sigma}^2}\right)$ for $u > 0$ (and $0$ for $u \le 0$). -/
def ricianPDF (σ_hat A u : ℝ) : ℝ :=
  if 0 < u then
    (u / σ_hat ^ 2) * Real.exp (-(u ^ 2 + A ^ 2) / (2 * σ_hat ^ 2)) *
      Real.besselI 0 (u * A / σ_hat ^ 2)
  else 0

/-- Definitional expansion of `ricianPDF`. -/
theorem ricianPDF_def (σ_hat A u : ℝ) :
    ricianPDF σ_hat A u =
      if 0 < u then
        (u / σ_hat ^ 2) * Real.exp (-(u ^ 2 + A ^ 2) / (2 * σ_hat ^ 2)) *
          Real.besselI 0 (u * A / σ_hat ^ 2)
      else 0 := by rfl

/-- Evaluation of `ricianPDF` on the positive half-line $u > 0$. -/
theorem ricianPDF_of_pos {σ_hat A u : ℝ} (hu : 0 < u) :
    ricianPDF σ_hat A u =
      (u / σ_hat ^ 2) * Real.exp (-(u ^ 2 + A ^ 2) / (2 * σ_hat ^ 2)) *
        Real.besselI 0 (u * A / σ_hat ^ 2) := by
  rw [ricianPDF]; exact ite_eq_left_iff.mpr fun h ↦ absurd hu h

/-- The Rician density `ricianPDF` vanishes on the nonpositive half-line $u \le 0$. -/
@[simp, grind =]
theorem ricianPDF_of_nonpos {σ_hat A u : ℝ} (hu : u ≤ 0) : ricianPDF σ_hat A u = 0 := by
  rw [ricianPDF]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hu)

/-- For $\hat{\sigma} > 0$, $A \ge 0$, and $u > 0$, `ricianPDF` coincides with `TauCeti`'s
degree-two noncentral chi density `noncentralChiPDFReal 2 (A / σ_hat) σ_hat u`. -/
theorem ricianPDF_eq_noncentralChiPDFReal {σ_hat A u : ℝ} (hσ : 0 < σ_hat) (hA : 0 ≤ A)
    (hu : 0 < u) :
    ricianPDF σ_hat A u =
      TauCeti.Probability.noncentralChiPDFReal 2 (A.toNNReal / σ_hat.toNNReal) σ_hat u := by
  rw [TauCeti.Probability.noncentralChiPDFReal_two_div_scale_eq_besselI A.toNNReal hσ hu,
    Real.coe_toNNReal A hA, ricianPDF_of_pos hu]

/-- For $\hat{\sigma} > 0$ and $A \ge 0$, `ricianPDF` agrees everywhere on $\mathbb{R}$ with
`TauCeti.Probability.noncentralChiPDFReal 2 (A.toNNReal / σ_hat.toNNReal) σ_hat`. -/
theorem ricianPDF_eq_noncentralChiPDFReal_all {σ_hat A : ℝ} (hσ : 0 < σ_hat) (hA : 0 ≤ A)
    (u : ℝ) :
    ricianPDF σ_hat A u =
      TauCeti.Probability.noncentralChiPDFReal 2 (A.toNNReal / σ_hat.toNNReal) σ_hat u := by
  rcases lt_or_ge 0 u with hu | hu
  · exact ricianPDF_eq_noncentralChiPDFReal hσ hA hu
  · rw [ricianPDF_of_nonpos hu, TauCeti.Probability.noncentralChiPDFReal_of_nonpos hu]

/-- The Rician density `ricianPDF` is everywhere nonnegative for $\hat{\sigma} > 0$, $A \ge 0$. -/
theorem ricianPDF_nonneg {σ_hat A : ℝ} (hσ : 0 < σ_hat) (hA : 0 ≤ A) (u : ℝ) :
    0 ≤ ricianPDF σ_hat A u := by
  rw [ricianPDF_eq_noncentralChiPDFReal_all hσ hA u]
  exact TauCeti.Probability.noncentralChiPDFReal_nonneg _ _ _ _

/-- The normalized Rician density `ricianPDF σ_hat A` integrates to $1$ over $(0, \infty)$ for
all $\hat{\sigma} > 0$ and $A \ge 0$. -/
theorem integral_ricianPDF_Ioi_eq_one {σ_hat A : ℝ} (hσ : 0 < σ_hat) (hA : 0 ≤ A) :
    ∫ u in Ioi 0, ricianPDF σ_hat A u = 1 := by
  let δ : ℝ≥0 := A.toNNReal / σ_hat.toNNReal
  let _ : IsProbabilityMeasure (TauCeti.Probability.noncentralChiMeasure 2 δ σ_hat) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (k := 2) (δ := δ) (by norm_num) hσ
  have hdens : TauCeti.Probability.noncentralChiMeasure 2 δ σ_hat =
      volume.withDensity fun u ↦
        ENNReal.ofReal (TauCeti.Probability.noncentralChiPDFReal 2 δ σ_hat u) := by
    rw [TauCeti.Probability.noncentralChiMeasure_eq_withDensity (k := 2) (δ := δ) (by norm_num) hσ]
    exact congrArg volume.withDensity
      (funext (TauCeti.Probability.noncentralChiPDF_eq_ofReal 2 δ σ_hat))
  have hcompl : ∀ u ∉ Ioi (0 : ℝ), TauCeti.Probability.noncentralChiPDFReal 2 δ σ_hat u = 0 :=
    fun _ hu ↦ TauCeti.Probability.noncentralChiPDFReal_of_nonpos (not_lt.mp hu)
  have hrew : ∫ u in Ioi 0, ricianPDF σ_hat A u =
      ∫ u in Ioi 0, TauCeti.Probability.noncentralChiPDFReal 2 δ σ_hat u :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦ ricianPDF_eq_noncentralChiPDFReal hσ hA hu
  rw [hrew, setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hint := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
    (TauCeti.Probability.measurable_noncentralChiPDFReal 2 δ σ_hat).aemeasurable
    (ae_of_all _ (TauCeti.Probability.noncentralChiPDFReal_nonneg 2 δ σ_hat)) (fun _ : ℝ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at hint
  rw [← hint, ← hdens, integral_const, probReal_univ, one_smul]

/-- The unnormalized Rician density expression with prefactor $u / \hat{\sigma}$ instead of
$u / \hat{\sigma}^2$. -/
def ricianPDFPaper (σ_hat A u : ℝ) : ℝ :=
  if 0 < u then
    (u / σ_hat) * Real.exp (-(u ^ 2 + A ^ 2) / (2 * σ_hat ^ 2)) *
      Real.besselI 0 (u * A / σ_hat ^ 2)
  else 0

/-- Definitional expansion of `ricianPDFPaper`. -/
theorem ricianPDFPaper_def (σ_hat A u : ℝ) :
    ricianPDFPaper σ_hat A u =
      if 0 < u then
        (u / σ_hat) * Real.exp (-(u ^ 2 + A ^ 2) / (2 * σ_hat ^ 2)) *
          Real.besselI 0 (u * A / σ_hat ^ 2)
      else 0 := by rfl

/-- For $\hat{\sigma} \ne 0$, `ricianPDFPaper` equals $\hat{\sigma}$ times `ricianPDF`. -/
theorem ricianPDFPaper_eq_mul_ricianPDF {σ_hat : ℝ} (hσ : σ_hat ≠ 0) (A u : ℝ) :
    ricianPDFPaper σ_hat A u = σ_hat * ricianPDF σ_hat A u := by
  rw [ricianPDFPaper, ricianPDF]; split_ifs <;> [field_simp [hσ]; simp]

/-- Over $(0, \infty)$, `ricianPDFPaper σ_hat A` integrates to $\hat{\sigma}$ for all
$\hat{\sigma} > 0$ and $A \ge 0$. -/
theorem integral_ricianPDFPaper_Ioi_eq {σ_hat A : ℝ} (hσ : 0 < σ_hat) (hA : 0 ≤ A) :
    ∫ u in Ioi 0, ricianPDFPaper σ_hat A u = σ_hat := by
  have hfun : (fun u ↦ ricianPDFPaper σ_hat A u) = fun u ↦ σ_hat * ricianPDF σ_hat A u :=
    funext (ricianPDFPaper_eq_mul_ricianPDF hσ.ne' A)
  rw [hfun, integral_const_mul, integral_ricianPDF_Ioi_eq_one hσ hA, mul_one]

/-- Concrete counterexample to unit normalization of `ricianPDFPaper` at $\hat{\sigma} = 2$,
$A = 0$. -/
theorem integral_ricianPDFPaper_two_zero_ne_one :
    ∫ u in Ioi 0, ricianPDFPaper 2 0 u ≠ 1 := by
  rw [integral_ricianPDFPaper_Ioi_eq (by norm_num) (by norm_num)]; norm_num

/-! ### Part 2: Rayleigh Envelope PDF and $\mathcal{CN}(0, 1)$ Derivation -/

/-- Rayleigh probability density function
$f(v) = \frac{v}{\tilde{\sigma}}\exp\left(-\frac{v^2}{2\tilde{\sigma}}\right)$ for $v > 0$ (and $0$
for $v \le 0$), where $\tilde{\sigma}$ denotes the multipath component power parameter. -/
def rayleighPDF (σ_tilde v : ℝ) : ℝ :=
  if 0 < v then (v / σ_tilde) * Real.exp (-(v ^ 2 / (2 * σ_tilde))) else 0

/-- Definitional expansion of `rayleighPDF`. -/
theorem rayleighPDF_def (σ_tilde v : ℝ) :
    rayleighPDF σ_tilde v =
      if 0 < v then (v / σ_tilde) * Real.exp (-(v ^ 2 / (2 * σ_tilde))) else 0 := by rfl

/-- Evaluation of `rayleighPDF` on the positive half-line $v > 0$. -/
theorem rayleighPDF_of_pos {σ_tilde v : ℝ} (hv : 0 < v) :
    rayleighPDF σ_tilde v = (v / σ_tilde) * Real.exp (-(v ^ 2 / (2 * σ_tilde))) := by
  rw [rayleighPDF]; exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

/-- `rayleighPDF` vanishes on the nonpositive half-line $v \le 0$. -/
@[simp, grind =]
theorem rayleighPDF_of_nonpos {σ_tilde v : ℝ} (hv : v ≤ 0) : rayleighPDF σ_tilde v = 0 := by
  rw [rayleighPDF]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hv)

/-- At zero LOS amplitude $A = 0$, the Rician density `ricianPDF σ_hat 0` reduces to the Rayleigh
density `rayleighPDF (σ_hat ^ 2)`. -/
theorem ricianPDF_zero_eq_rayleighPDF (σ_hat v : ℝ) :
    ricianPDF σ_hat 0 v = rayleighPDF (σ_hat ^ 2) v := by
  rw [ricianPDF, rayleighPDF]
  split_ifs
  · simp only [zero_pow two_ne_zero, add_zero, mul_zero, zero_div, Real.besselI_zero, ↓reduceIte,
      mul_one, neg_div]
  · rfl

/-- For scale parameter $\hat{\rho} > 0$ and $v > 0$, `rayleighPDF (ρ_hat ^ 2) v` coincides with
`TauCeti`'s canonical degree-two central chi density `chiPDFReal 2 ρ_hat v`. -/
theorem rayleighPDF_eq_chiPDFReal {ρ_hat v : ℝ} (hρ : 0 < ρ_hat) (hv : 0 < v) :
    rayleighPDF (ρ_hat ^ 2) v = TauCeti.Probability.chiPDFReal 2 ρ_hat v := by
  rw [← ricianPDF_zero_eq_rayleighPDF, ricianPDF_eq_noncentralChiPDFReal hρ le_rfl hv,
    Real.toNNReal_zero, zero_div, TauCeti.Probability.noncentralChiPDFReal_zero_noncentrality]

/-- For $\tilde{\sigma} > 0$, the Rayleigh density `rayleighPDF σ_tilde` integrates to $1$ over
$(0, \infty)$. -/
theorem integral_rayleighPDF_Ioi_eq_one {σ_tilde : ℝ} (hσ : 0 < σ_tilde) :
    ∫ v in Ioi 0, rayleighPDF σ_tilde v = 1 := by
  have hfun : rayleighPDF σ_tilde = ricianPDF (√σ_tilde) 0 :=
    funext fun v ↦ by rw [ricianPDF_zero_eq_rayleighPDF, Real.sq_sqrt hσ.le]
  rw [hfun]; exact integral_ricianPDF_Ioi_eq_one (Real.sqrt_pos.mpr hσ) le_rfl

/-- The modulus $\|z_0\|$ of a standard proper complex Gaussian $\mathcal{CN}(0, 1)$ random variable
has the Rayleigh distribution (`chiMeasure 2 (1 / √2)`) with scale parameter
$\hat{\rho} = 1 / \sqrt{2}$. -/
theorem map_norm_standardProperComplexGaussian_eq_chiMeasure :
    (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)).map (fun z ↦ ‖z 0‖) =
      TauCeti.Probability.chiMeasure 2 (1 / √2) := by
  have hi : 0 < ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re := by
    rw [Matrix.one_apply_eq, Complex.one_re]; exact zero_lt_one
  rw [TauCeti.Probability.map_norm_eval_properComplexGaussianMeasure _ Matrix.PosSemidef.one 0 hi]
  simp only [Pi.zero_apply, nnNorm_zero, zero_div,
    TauCeti.Probability.noncentralChiMeasure_zero_noncentrality, Matrix.one_apply_eq,
    Complex.one_re, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Random-variable formulation of `map_norm_standardProperComplexGaussian_eq_chiMeasure`: if
$Z \sim \mathcal{CN}(0, 1)$, then $\|Z_0\| \sim \mathrm{Rayleigh}(1/\sqrt{2})$. -/
theorem hasLaw_norm_standardProperComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Fin 1 → ℂ}
    (hZ : ProbabilityTheory.HasLaw Z
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin 1 → ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ ‖Z ω 0‖)
      (TauCeti.Probability.chiMeasure 2 (1 / √2)) P := by
  have hi : 0 < ((1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re := by
    rw [Matrix.one_apply_eq, Complex.one_re]; exact zero_lt_one
  simpa only [Pi.zero_apply, nnNorm_zero, zero_div,
    TauCeti.Probability.noncentralChiMeasure_zero_noncentrality, Matrix.one_apply_eq,
    Complex.one_re, Real.sqrt_div zero_le_one, Real.sqrt_one] using
    hZ.norm_eval_properComplexGaussianMeasure Matrix.PosSemidef.one 0 hi

/-- The mean of a single Rayleigh($1/\sqrt{2}$) envelope (`chiMeasure 2 (1 / √2)`) is
$\sqrt{\pi} / 2$. -/
theorem integral_rayleigh_eq :
    ∫ x, x ∂TauCeti.Probability.chiMeasure 2 (1 / √2) = √Real.pi / 2 := by
  rw [TauCeti.Probability.integral_id_chiMeasure (by norm_num) (by positivity)]
  rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by ring, show (2 : ℝ) / 2 = 1 by norm_num,
    Real.Gamma_one, div_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    one_div_mul_cancel (Real.sqrt_pos.mpr zero_lt_two).ne']
  ring

/-- The second raw moment of a single Rayleigh($1/\sqrt{2}$) envelope (`chiMeasure 2 (1 / √2)`) is
$1$. -/
theorem integral_sq_rayleigh_eq :
    ∫ x, x ^ 2 ∂TauCeti.Probability.chiMeasure 2 (1 / √2) = 1 := by
  rw [TauCeti.Probability.integral_sq_chiMeasure (by norm_num) (by positivity), div_pow, one_pow,
    Real.sq_sqrt zero_le_two]
  norm_num

/-- For two independent Rayleigh($1/\sqrt{2}$) channel envelopes $\alpha, \beta$, their product
$\alpha \beta$ has mean $\pi / 4$. -/
theorem integral_rayleigh_product_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : Ω → ℝ}
    (hα : ProbabilityTheory.HasLaw α (TauCeti.Probability.chiMeasure 2 (1 / √2)) P)
    (hβ : ProbabilityTheory.HasLaw β (TauCeti.Probability.chiMeasure 2 (1 / √2)) P)
    (hindep : α ⟂ᵢ[P] β) :
    ∫ ω, (α ω * β ω) ∂P = Real.pi / 4 := by
  have hmap_α := integral_map hα.aemeasurable (aestronglyMeasurable_id (μ := P.map α))
  have hmap_β := integral_map hβ.aemeasurable (aestronglyMeasurable_id (μ := P.map β))
  simp only [id_eq] at hmap_α hmap_β
  rw [hindep.integral_fun_mul_eq_mul_integral
      hα.aemeasurable.aestronglyMeasurable hβ.aemeasurable.aestronglyMeasurable,
    ← hmap_α, hα.map_eq, ← hmap_β, hβ.map_eq, integral_rayleigh_eq]
  calc (√Real.pi / 2) * (√Real.pi / 2) = (√Real.pi) ^ 2 / 4 := by ring
    _ = Real.pi / 4 := by rw [Real.sq_sqrt Real.pi_nonneg]

/-- For two independent Rayleigh($1/\sqrt{2}$) channel envelopes $\alpha, \beta$ on a probability
space, their product $\alpha \beta$ has variance $1 - \pi^2 / 16$. -/
theorem variance_rayleigh_product_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α β : Ω → ℝ}
    (hα : ProbabilityTheory.HasLaw α (TauCeti.Probability.chiMeasure 2 (1 / √2)) P)
    (hβ : ProbabilityTheory.HasLaw β (TauCeti.Probability.chiMeasure 2 (1 / √2)) P)
    (hindep : α ⟂ᵢ[P] β) :
    ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P = 1 - Real.pi ^ 2 / 16 := by
  have hsq_meas : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  have hindep_sq : (fun ω ↦ α ω ^ 2) ⟂ᵢ[P] (fun ω ↦ β ω ^ 2) := hindep.comp hsq_meas hsq_meas
  have hint_sq_chi : Integrable (fun x : ℝ ↦ x ^ 2) (TauCeti.Probability.chiMeasure 2 (1 / √2)) :=
    TauCeti.Probability.integrable_pow_chiMeasure 2 (1 / √2) 2
  have hint_α2 : Integrable (fun ω ↦ α ω ^ 2) P :=
    (integrable_map_measure hsq_meas.aestronglyMeasurable hα.aemeasurable).mp
      (hα.map_eq.symm ▸ hint_sq_chi)
  have hint_β2 : Integrable (fun ω ↦ β ω ^ 2) P :=
    (integrable_map_measure hsq_meas.aestronglyMeasurable hβ.aemeasurable).mp
      (hβ.map_eq.symm ▸ hint_sq_chi)
  have hint_prod_sq : Integrable (fun ω ↦ (α ω * β ω) ^ 2) P :=
    (hindep_sq.integrable_mul hint_α2 hint_β2).congr
      (ae_of_all _ fun ω ↦ by simp [Pi.mul_apply, mul_pow])
  have hLp : MemLp (fun ω ↦ α ω * β ω) 2 P :=
    (memLp_two_iff_integrable_sq
      (hα.aemeasurable.mul hβ.aemeasurable).aestronglyMeasurable).mpr hint_prod_sq
  have hE_α2 : ∫ ω, α ω ^ 2 ∂P = 1 := by
    rw [← integral_map hα.aemeasurable hsq_meas.aestronglyMeasurable, hα.map_eq,
      integral_sq_rayleigh_eq]
  have hE_β2 : ∫ ω, β ω ^ 2 ∂P = 1 := by
    rw [← integral_map hβ.aemeasurable hsq_meas.aestronglyMeasurable, hβ.map_eq,
      integral_sq_rayleigh_eq]
  have hE_prod_sq : ∫ ω, (α ω * β ω) ^ 2 ∂P = 1 := by
    rw [show (fun ω ↦ (α ω * β ω) ^ 2) = fun ω ↦ α ω ^ 2 * β ω ^ 2 from
        funext fun ω ↦ mul_pow (α ω) (β ω) 2,
      hindep_sq.integral_fun_mul_eq_mul_integral
        hint_α2.aestronglyMeasurable hint_β2.aestronglyMeasurable, hE_α2, hE_β2, mul_one]
  rw [ProbabilityTheory.variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  rw [hE_prod_sq, integral_rayleigh_product_eq hα hβ hindep]; ring

/-! ### Part 3: Exact Raw Moments of Rayleigh and Rician Products -/

/-- Closed-form $k$-th raw moment $(4\rho^4)^{k/2} [\Gamma(k/2 + 1)]^2$ of the product of two
independent Rayleigh random variables with scale parameter $\rho > 0$. -/
def rayleighProductMomentFormula (ρ : ℝ) (k : ℕ) : ℝ :=
  (4 * ρ ^ 4) ^ ((k : ℝ) / 2) * (Real.Gamma ((k : ℝ) / 2 + 1)) ^ 2

/-- Definitional expansion of `rayleighProductMomentFormula`. -/
theorem rayleighProductMomentFormula_def (ρ : ℝ) (k : ℕ) :
    rayleighProductMomentFormula ρ k =
      (4 * ρ ^ 4) ^ ((k : ℝ) / 2) * (Real.Gamma ((k : ℝ) / 2 + 1)) ^ 2 := by rfl

/-- At order $k = 0$, the Rayleigh product raw moment formula equals $1$. -/
@[simp, grind =]
theorem rayleighProductMomentFormula_zero (ρ : ℝ) :
    rayleighProductMomentFormula ρ 0 = 1 := by
  simp [rayleighProductMomentFormula]

/-- For scale parameter $\rho > 0$ and any order $k \in \mathbb{N}$, the Rayleigh product raw
moment is strictly positive. -/
theorem rayleighProductMomentFormula_pos {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ) :
    0 < rayleighProductMomentFormula ρ k := by
  rw [rayleighProductMomentFormula]
  have h1 : 0 < (4 * ρ ^ 4) ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Measure-theoretic derivation of the $k$-th raw moment of the product of two independent
Rayleigh random variables $\alpha, \beta$ with scale parameter $\rho > 0$:
$\mathrm{E}[(\alpha \beta)^k] = (4\rho^4)^{k/2}[\Gamma(k/2 + 1)]^2$. -/
theorem integral_pow_mul_of_hasLaw_chiMeasure_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : Ω → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hind : IndepFun α β P)
    (hα : HasLaw α (TauCeti.Probability.chiMeasure 2 ρ) P)
    (hβ : HasLaw β (TauCeti.Probability.chiMeasure 2 ρ) P) (k : ℕ) :
    ∫ ω, (α ω * β ω) ^ k ∂P = rayleighProductMomentFormula ρ k := by
  simp_rw [mul_pow]
  rw [hind.integral_fun_comp_mul_comp (f := fun x : ℝ ↦ x ^ k) (g := fun x : ℝ ↦ x ^ k)
    hα.aemeasurable hβ.aemeasurable (by fun_prop) (by fun_prop)]
  have hmom (X : Ω → ℝ) (hX : HasLaw X (TauCeti.Probability.chiMeasure 2 ρ) P) :
      ∫ ω, X ω ^ k ∂P =
        ρ ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2 + 1) := by
    rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ k), hX.integral_comp (by fun_prop),
      TauCeti.Probability.integral_pow_chiMeasure (by norm_num : (0 : ℝ) < 2) hρ k,
      show (2 + (k : ℝ)) / 2 = (k : ℝ) / 2 + 1 by ring, show (2 : ℝ) / 2 = 1 by norm_num,
      Real.Gamma_one, div_one]
  rw [hmom α hα, hmom β hβ, rayleighProductMomentFormula]
  have hρ_pow : ρ ^ k = (ρ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]; congr 1; ring
  have hscale : (ρ ^ k * (2 : ℝ) ^ ((k : ℝ) / 2)) * (ρ ^ k * (2 : ℝ) ^ ((k : ℝ) / 2)) =
      (4 * ρ ^ 4) ^ ((k : ℝ) / 2) := by
    rw [hρ_pow, ← Real.mul_rpow (sq_nonneg ρ) zero_le_two,
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  calc
    (ρ ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2 + 1)) *
        (ρ ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2 + 1))
      = ((ρ ^ k * (2 : ℝ) ^ ((k : ℝ) / 2)) * (ρ ^ k * (2 : ℝ) ^ ((k : ℝ) / 2))) *
          (Real.Gamma ((k : ℝ) / 2 + 1)) ^ 2 := by ring
    _ = (4 * ρ ^ 4) ^ ((k : ℝ) / 2) * (Real.Gamma ((k : ℝ) / 2 + 1)) ^ 2 := by rw [hscale]

private theorem four_mul_one_div_sqrt_two_pow_four : 4 * (1 / √2 : ℝ) ^ 4 = 1 := by
  have hsq : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  calc 4 * (1 / √2 : ℝ) ^ 4 = 4 * ((1 / √2 : ℝ) ^ 2) ^ 2 := by ring
    _ = 4 * (1 / 2 : ℝ) ^ 2 := by rw [hsq]
    _ = 1 := by norm_num

/-- At normalized Rayleigh scale $\rho = 1 / \sqrt{2}$, the first raw moment of the Rayleigh
channel product is $\pi / 4$. -/
theorem rayleighProductMomentFormula_one_div_sqrt_two_one :
    rayleighProductMomentFormula (1 / √2) 1 = Real.pi / 4 := by
  rw [rayleighProductMomentFormula, four_mul_one_div_sqrt_two_pow_four, Real.one_rpow, one_mul,
    Nat.cast_one, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq,
    mul_pow, Real.sq_sqrt Real.pi_nonneg]
  ring

/-- At normalized Rayleigh scale $\rho = 1 / \sqrt{2}$, the second raw moment of the Rayleigh
channel product is $1$. -/
theorem rayleighProductMomentFormula_one_div_sqrt_two_two :
    rayleighProductMomentFormula (1 / √2) 2 = 1 := by
  rw [rayleighProductMomentFormula, four_mul_one_div_sqrt_two_pow_four, Real.one_rpow, one_mul,
    Nat.cast_ofNat, show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, one_pow]

/-- At normalized Rayleigh scale $\rho = 1 / \sqrt{2}$, the third raw moment of the Rayleigh
channel product is $9\pi / 16$. -/
theorem rayleighProductMomentFormula_one_div_sqrt_two_three :
    rayleighProductMomentFormula (1 / √2) 3 = 9 * Real.pi / 16 := by
  rw [rayleighProductMomentFormula, four_mul_one_div_sqrt_two_pow_four, Real.one_rpow, one_mul,
    Nat.cast_ofNat, show (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 + 1 ≠ 0),
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
  calc (((1 : ℝ) / 2 + 1) * (1 / 2 * √Real.pi)) ^ 2 = (9 / 16 : ℝ) * (√Real.pi) ^ 2 := by ring
    _ = 9 * Real.pi / 16 := by rw [Real.sq_sqrt Real.pi_nonneg]; ring

private theorem ascPochhammer_eval_eq_gamma_div {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (ascPochhammer ℝ j).eval a = Real.Gamma (a + j) / Real.Gamma a := by
  induction j with
  | zero => simp [div_self (Real.Gamma_pos_of_pos ha).ne']
  | succ j ih =>
    have haj : 0 < a + (j : ℝ) := by positivity
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one haj.ne',
      mul_comm (a + (j : ℝ)), mul_div_right_comm]

/-- Series expansion of Kummer's confluent hypergeometric function ${}_1\mathrm{F}_1(a; 1; K)$
in terms of Gamma ratios for $a > 0$ and any $K \in \mathbb{R}$. -/
theorem confluentHypergeometric_one_eq_tsum {a : ℝ} (ha : 0 < a) (K : ℝ) :
    SpecialFunctions.confluentHypergeometric a (1 : ℝ) K =
      ∑' j : ℕ, (Real.Gamma (a + j) / Real.Gamma a) * (K ^ j / ((j.factorial : ℝ) ^ 2)) := by
  rw [congr_fun (SpecialFunctions.confluentHypergeometric_eq_tsum (𝔸 := ℝ) a (1 : ℝ)) K]
  refine tsum_congr fun j ↦ ?_
  have h1 : (ascPochhammer ℝ j).eval (1 : ℝ) = (j.factorial : ℝ) := by
    rw [ascPochhammer_eval_eq_gamma_div zero_lt_one j, Real.Gamma_one, div_one, add_comm,
      Real.Gamma_nat_eq_factorial]
  have hcoeff :
      SpecialFunctions.confluentHypergeometricCoefficient a (1 : ℝ) j =
        ((j.factorial : ℝ)⁻¹) * (ascPochhammer ℝ j).eval a *
          ((ascPochhammer ℝ j).eval (1 : ℝ))⁻¹ := rfl
  rw [hcoeff, ascPochhammer_eval_eq_gamma_div ha j, h1, smul_eq_mul]
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hfac]

/-- Closed-form $k$-th raw moment of the product of two independent Rician channel amplitudes with
Rician factors $K_1, K_2$ and root-mean-square envelopes
$\hat{r}_1 = \sqrt{\mathrm{E}[\alpha^2]}$, $\hat{r}_2 = \sqrt{\mathrm{E}[\beta^2]}$. -/
def ricianProductMomentFormula (r₁ r₂ K₁ K₂ : ℝ) (k : ℕ) : ℝ :=
  (r₁ ^ k * r₂ ^ k * (Real.Gamma (1 + (k : ℝ) / 2)) ^ 2 * Real.exp (-K₁ - K₂)) /
      (((1 + K₁) * (1 + K₂)) ^ ((k : ℝ) / 2)) *
    SpecialFunctions.confluentHypergeometric (1 + (k : ℝ) / 2) (1 : ℝ) K₁ *
    SpecialFunctions.confluentHypergeometric (1 + (k : ℝ) / 2) (1 : ℝ) K₂

/-- Definitional expansion of `ricianProductMomentFormula`. -/
theorem ricianProductMomentFormula_def (r₁ r₂ K₁ K₂ : ℝ) (k : ℕ) :
    ricianProductMomentFormula r₁ r₂ K₁ K₂ k =
      (r₁ ^ k * r₂ ^ k * (Real.Gamma (1 + (k : ℝ) / 2)) ^ 2 * Real.exp (-K₁ - K₂)) /
          (((1 + K₁) * (1 + K₂)) ^ ((k : ℝ) / 2)) *
        SpecialFunctions.confluentHypergeometric (1 + (k : ℝ) / 2) (1 : ℝ) K₁ *
        SpecialFunctions.confluentHypergeometric (1 + (k : ℝ) / 2) (1 : ℝ) K₂ := by rfl

private theorem coe_sqrt_two_mul_sq (K : ℝ≥0) :
    (((√(2 * (K : ℝ))).toNNReal : ℝ)) ^ 2 = 2 * (K : ℝ) := by
  change max (√(2 * (K : ℝ))) 0 ^ 2 = 2 * (K : ℝ)
  rw [max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

private theorem integral_sq_of_hasLaw_rician
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : Ω → ℝ}
    {K : ℝ≥0} {s : ℝ} (hs : 0 < s)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K : ℝ))).toNNReal s) P) :
    ∫ ω, α ω ^ 2 ∂P = 2 * s ^ 2 * ((K : ℝ) + 1) := by
  rw [TauCeti.Probability.integral_sq_of_hasLaw_noncentralChiMeasure
    (by norm_num : (0 : ℝ) ≤ 2) hs hα, coe_sqrt_two_mul_sq K]
  ring

private theorem sqrt_inv_two_mul_sq {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    √((2 * s₁ ^ 2)⁻¹ * (2 * s₂ ^ 2)⁻¹) = (2 * s₁ * s₂)⁻¹ := by
  rw [← mul_inv, show 2 * s₁ ^ 2 * (2 * s₂ ^ 2) = (2 * s₁ * s₂) ^ 2 by ring,
    Real.sqrt_inv, Real.sqrt_sq (by positivity)]

/-- Single-variable Rician $k$-th raw moment identity: for a Rician random variable $\alpha$ on
$(\Omega, P)$ modeled by a degree-two noncentral chi law with noncentrality $\delta = \sqrt{2K}$
($K \ge 0$) and scale $s > 0$,
$\mathrm{E}[\alpha^k] = \frac{(\sqrt{\mathrm{E}[\alpha^2]})^k \Gamma(1 + k/2) e^{-K}}
{(1 + K)^{k/2}} {}_1\mathrm{F}_1(1 + k/2; 1; K)$. -/
theorem integral_pow_of_hasLaw_rician
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : Ω → ℝ}
    {K : ℝ≥0} {s : ℝ} (hs : 0 < s)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K : ℝ))).toNNReal s) P)
    (k : ℕ) :
    ∫ ω, α ω ^ k ∂P =
      ((√(∫ ω, α ω ^ 2 ∂P)) ^ k * Real.Gamma (1 + (k : ℝ) / 2) * Real.exp (-(K : ℝ)) /
        (1 + (K : ℝ)) ^ ((k : ℝ) / 2)) *
        SpecialFunctions.confluentHypergeometric (1 + (k : ℝ) / 2) (1 : ℝ) (K : ℝ) := by
  have h1K_pos : 0 < 1 + (K : ℝ) := by positivity
  have hδ_sq := coe_sqrt_two_mul_sq K
  have hsq : ∫ ω, α ω ^ 2 ∂P = (s * √2) ^ 2 * (1 + (K : ℝ)) := by
    rw [integral_sq_of_hasLaw_rician hs hα, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hscale_pow : s ^ k * (2 : ℝ) ^ ((k : ℝ) / 2) =
      (√(∫ ω, α ω ^ 2 ∂P)) ^ k / (1 + (K : ℝ)) ^ ((k : ℝ) / 2) := by
    rw [hsq, Real.sqrt_mul (sq_nonneg (s * √2)),
      Real.sqrt_sq (mul_nonneg hs.le (Real.sqrt_nonneg 2)), mul_pow,
      Real.sqrt_eq_rpow (1 + (K : ℝ)), ← Real.rpow_mul_natCast h1K_pos.le,
      show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos h1K_pos _).ne',
      mul_pow, Real.sqrt_eq_rpow 2, ← Real.rpow_mul_natCast zero_le_two,
      show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring]
  have hk_pos : 0 < 1 + (k : ℝ) / 2 := by positivity
  have hΓ_pos : 0 < Real.Gamma (1 + (k : ℝ) / 2) := Real.Gamma_pos_of_pos hk_pos
  rw [TauCeti.Probability.integral_pow_of_hasLaw_noncentralChiMeasure
    (by norm_num : (0 : ℝ) ≤ 2) hs hα k,
    confluentHypergeometric_one_eq_tsum hk_pos (K : ℝ), ← tsum_mul_left]
  congr 1; ext j
  rw [show (((√(2 * (K : ℝ))).toNNReal : ℝ)) ^ 2 / 2 = (K : ℝ) by rw [hδ_sq]; ring,
    show -(((√(2 * (K : ℝ))).toNNReal : ℝ)) ^ 2 / 2 = -(K : ℝ) by rw [hδ_sq]; ring]
  have hΓ_bot : Real.Gamma ((2 + 2 * (j : ℝ)) / 2) = (j.factorial : ℝ) := by
    rw [show (2 + 2 * (j : ℝ)) / 2 = (j : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial]
  have hfac_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_zero,
      show 1 + (0 : ℝ) / 2 + (j : ℝ) = (j : ℝ) + 1 by ring,
      show 1 + (0 : ℝ) / 2 = 1 by ring, show (0 : ℝ) / 2 = 0 by ring,
      Real.Gamma_nat_eq_factorial, Real.Gamma_one, Real.rpow_zero, pow_zero]
    field_simp [hfac_ne]
  · simp only [hk, ↓reduceIte]
    rw [hΓ_bot, show (2 + 2 * (j : ℝ) + (k : ℝ)) / 2 = (1 + (k : ℝ) / 2) + (j : ℝ) by ring,
      hscale_pow]
    have h1K_ne : (1 + (K : ℝ)) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1K_pos _).ne'
    field_simp [hfac_ne, hΓ_pos.ne', h1K_ne]

/-- Measure-theoretic derivation of the $k$-th raw moment of the product of two independent Rician
channel amplitudes $\alpha, \beta$ with Rician factors $K_1, K_2 \ge 0$, scales $s_1, s_2 > 0$,
and root-mean-square envelopes $\hat{r}_1 = \sqrt{\mathrm{E}[\alpha^2]}$,
$\hat{r}_2 = \sqrt{\mathrm{E}[\beta^2]}$. -/
theorem integral_pow_mul_of_hasLaw_rician
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : Ω → ℝ}
    {K₁ K₂ : ℝ≥0} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₁ : ℝ))).toNNReal s₁) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₂ : ℝ))).toNNReal s₂) P) (k : ℕ) :
    ∫ ω, (α ω * β ω) ^ k ∂P =
      ricianProductMomentFormula (√(∫ ω, α ω ^ 2 ∂P)) (√(∫ ω, β ω ^ 2 ∂P))
        (K₁ : ℝ) (K₂ : ℝ) k := by
  simp_rw [mul_pow]
  rw [hind.integral_fun_comp_mul_comp (f := fun x : ℝ ↦ x ^ k) (g := fun x : ℝ ↦ x ^ k)
      hα.aemeasurable hβ.aemeasurable (by fun_prop) (by fun_prop),
    integral_pow_of_hasLaw_rician hs₁ hα k, integral_pow_of_hasLaw_rician hs₂ hβ k,
    ricianProductMomentFormula,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 1 + K₁) (by positivity : (0 : ℝ) ≤ 1 + K₂),
    show -(K₁ : ℝ) - (K₂ : ℝ) = -(K₁ : ℝ) + -(K₂ : ℝ) by ring, Real.exp_add]
  ring

/-- Consistency between Rician and Rayleigh raw moments: when $K_1 = K_2 = 0$ and the
root-mean-square envelopes equal the Rayleigh value $\hat{r}_1 = \hat{r}_2 = \rho\sqrt{2}$, the
Rician product raw moment formula reduces to the Rayleigh product raw moment formula. -/
theorem ricianProductMomentFormula_zero_eq_rayleighProductMomentFormula (ρ : ℝ) (k : ℕ) :
    ricianProductMomentFormula (ρ * √2) (ρ * √2) 0 0 k =
      rayleighProductMomentFormula ρ k := by
  rw [ricianProductMomentFormula, rayleighProductMomentFormula,
    SpecialFunctions.confluentHypergeometric_zero, mul_one, mul_one]
  simp only [neg_zero, sub_zero, Real.exp_zero, mul_one, add_zero, Real.one_rpow, div_one]
  have hpow : (ρ * √2) ^ k * (ρ * √2) ^ k = (4 * ρ ^ 4) ^ ((k : ℝ) / 2) := by
    have h4 : 4 * ρ ^ 4 = ((ρ * √2) ^ 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
    rw [← mul_pow, ← sq (ρ * √2), h4, ← Real.rpow_natCast ((ρ * √2) ^ 2) 2,
      ← Real.rpow_mul (sq_nonneg _),
      show (2 : ℕ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [show 1 + (k : ℝ) / 2 = (k : ℝ) / 2 + 1 by ring, hpow]

/-! ### Part 4: Exact Bessel-Form Rician Product Mean & Variance and Scale-Convention Analysis -/

/-- Auxiliary Bessel factor $J(K) = (K + 1) I_0(K / 2) + K I_1(K / 2)$ appearing in the mean and
variance of the product of two independent Rician channel amplitudes. -/
def ricianBesselFactor (K : ℝ) : ℝ :=
  (K + 1) * Real.besselI 0 (K / 2) + K * Real.besselI 1 (K / 2)

/-- Definitional expansion of `ricianBesselFactor`. -/
theorem ricianBesselFactor_def (K : ℝ) :
    ricianBesselFactor K = (K + 1) * Real.besselI 0 (K / 2) + K * Real.besselI 1 (K / 2) := by rfl

/-- At Rician factor $K = 0$ (the Rayleigh limit), $J(0) = 1$. -/
@[simp, grind =]
theorem ricianBesselFactor_zero : ricianBesselFactor 0 = 1 := by simp [ricianBesselFactor]

/-- For $K \ge 0$, the Bessel factor $J(K)$ is at least $1$. -/
theorem one_le_ricianBesselFactor {K : ℝ} (hK : 0 ≤ K) : 1 ≤ ricianBesselFactor K := by
  rw [ricianBesselFactor]
  have h1 : 1 ≤ (K + 1) * Real.besselI 0 (K / 2) := by
    nlinarith [Real.one_le_besselI_zero_left (K / 2)]
  have h2 : 0 ≤ K * Real.besselI 1 (K / 2) := by
    rcases hK.eq_or_lt' with rfl | hK_pos
    · simp
    · exact mul_nonneg hK (Real.besselI_pos (by norm_num) (half_pos hK_pos)).le
  linarith

/-- For $K \ge 0$, the Bessel factor $J(K)$ is strictly positive. -/
theorem ricianBesselFactor_pos {K : ℝ} (hK : 0 ≤ K) : 0 < ricianBesselFactor K :=
  zero_lt_one.trans_le (one_le_ricianBesselFactor hK)

private theorem hasSum_exp_mul_one_add_two_mul (u : ℝ) :
    HasSum (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) / (n.factorial : ℝ)) * u ^ n)
      (Real.exp u * (1 + 2 * u)) := by
  have hexp : HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
    simpa only [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (Real.summable_pow_div_factorial u).hasSum
  have hshift : HasSum (fun n : ℕ ↦ (2 * (n : ℝ) / (n.factorial : ℝ)) * u ^ n)
      (2 * u * Real.exp u) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_div, zero_mul, sub_zero]
    refine (hexp.mul_left (2 * u)).congr_fun fun n ↦ ?_
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hfac, hn1]
  rw [show Real.exp u * (1 + 2 * u) = Real.exp u + 2 * u * Real.exp u by ring]
  exact (hexp.add hshift).congr_fun fun n ↦ by ring

private theorem integral_cos_half_pow_two_mul (n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, (Real.cos (θ / 2)) ^ (2 * n) =
      2 * Real.pi * Real.Gamma ((n : ℝ) + 1 / 2) / (√Real.pi * (n.factorial : ℝ)) := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, Nat.factorial_zero, Nat.cast_one]
    have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsq]; ring
  | succ n ih =>
    have hu : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ (Real.cos (t / 2)) ^ (2 * n + 1))
          (-(((2 * n + 1 : ℕ) : ℝ) / 2) * (Real.cos (θ / 2)) ^ (2 * n) * Real.sin (θ / 2)) θ := by
      intro θ _
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_cos (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
      convert hcos.pow (2 * n + 1) using 1
      simp only [Nat.add_sub_cancel]; ring
    have hv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ 2 * Real.sin (t / 2)) (Real.cos (θ / 2)) θ := by
      intro θ _
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
      convert hsin.const_mul 2 using 1; ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
    have hbdry : (Real.cos (Real.pi / 2)) ^ (2 * n + 1) * (2 * Real.sin (Real.pi / 2)) -
        (Real.cos (-Real.pi / 2)) ^ (2 * n + 1) * (2 * Real.sin (-Real.pi / 2)) = 0 := by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero _)]; ring
    have hsub : ∀ θ : ℝ,
        (-(((2 * n + 1 : ℕ) : ℝ) / 2) * (Real.cos (θ / 2)) ^ (2 * n) * Real.sin (θ / 2)) *
          (2 * Real.sin (θ / 2)) =
        -(((2 * n + 1 : ℕ) : ℝ) *
          ((Real.cos (θ / 2)) ^ (2 * n) - (Real.cos (θ / 2)) ^ (2 * (n + 1)))) := fun θ ↦ by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      calc (-(((2 * n + 1 : ℕ) : ℝ) / 2) * (Real.cos (θ / 2)) ^ (2 * n) * Real.sin (θ / 2)) *
            (2 * Real.sin (θ / 2))
          = -(((2 * n + 1 : ℕ) : ℝ) * ((Real.cos (θ / 2)) ^ (2 * n) * Real.sin (θ / 2) ^ 2)) := by
            ring
        _ = -(((2 * n + 1 : ℕ) : ℝ) *
              ((Real.cos (θ / 2)) ^ (2 * n) * (1 - Real.cos (θ / 2) ^ 2))) := by
            rw [Real.sin_sq]
        _ = -(((2 * n + 1 : ℕ) : ℝ) *
              ((Real.cos (θ / 2)) ^ (2 * n) - (Real.cos (θ / 2)) ^ (2 * n) *
                (Real.cos (θ / 2)) ^ 2)) := by ring
    have h1 : ∫ θ in (-Real.pi)..Real.pi, (Real.cos (θ / 2)) ^ (2 * (n + 1)) =
        ((2 * n + 1 : ℕ) : ℝ) *
          ((∫ θ in (-Real.pi)..Real.pi, (Real.cos (θ / 2)) ^ (2 * n)) -
           (∫ θ in (-Real.pi)..Real.pi, (Real.cos (θ / 2)) ^ (2 * (n + 1)))) := by
      calc ∫ θ in (-Real.pi)..Real.pi, (Real.cos (θ / 2)) ^ (2 * (n + 1))
          = 0 - ∫ θ in (-Real.pi)..Real.pi,
              (-(((2 * n + 1 : ℕ) : ℝ) / 2) * (Real.cos (θ / 2)) ^ (2 * n) * Real.sin (θ / 2)) *
                (2 * Real.sin (θ / 2)) := by rw [← hbdry, ← hibp]; rfl
        _ = ((2 * n + 1 : ℕ) : ℝ) *
              ((∫ θ in (-Real.pi)..Real.pi, (Real.cos (θ / 2)) ^ (2 * n)) -
               (∫ θ in (-Real.pi)..Real.pi, (Real.cos (θ / 2)) ^ (2 * (n + 1)))) := by
            rw [zero_sub]
            simp_rw [hsub, intervalIntegral.integral_neg, neg_neg,
              intervalIntegral.integral_const_mul]
            rw [intervalIntegral.integral_sub
              ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hI : ∫ θ in (-Real.pi)..Real.pi, (Real.cos (θ / 2)) ^ (2 * (n + 1)) =
        (((2 * n + 1 : ℕ) : ℝ) / (2 * (n + 1 : ℕ) : ℝ)) *
          ∫ θ in (-Real.pi)..Real.pi, (Real.cos (θ / 2)) ^ (2 * n) := by
      have hden : (2 * ((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, eq_div_iff hden]
      push_cast at h1 ⊢; linarith
    rw [hI, ih]
    have hnh : 0 < (n : ℝ) + 1 / 2 := by positivity
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [show ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one hnh.ne', Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp [hfac_ne, hsq, hn1]

/-- Kummer-to-Bessel identity linking Kummer's confluent hypergeometric function at $(3/2, 1)$
to the modified Bessel factor `ricianBesselFactor`:
$$e^{-K} {}_1\mathrm{F}_1\!\left(\frac{3}{2}; 1; K\right) = e^{-K/2} J(K)$$
for all $K \in \mathbb{R}$. -/
theorem confluentHypergeometric_three_halves_one_eq_bessel (K : ℝ) :
    Real.exp (-K) * SpecialFunctions.confluentHypergeometric (3 / 2 : ℝ) (1 : ℝ) K =
      Real.exp (-(K / 2)) * ricianBesselFactor K := by
  let x : ℝ := K / 2
  have hK : K = 2 * x := by simp only [x]; ring
  have hI0 : ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) =
      2 * Real.pi * Real.besselI 0 x := by
    simpa only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] using
      Real.integral_exp_mul_cos_mul_cos x 0
  have hI1 : ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) * Real.cos θ =
      2 * Real.pi * Real.besselI 1 x := by
    simpa only [Nat.cast_one, one_mul] using Real.integral_exp_mul_cos_mul_cos x 1
  have hBessel_int :
      2 * Real.pi * Real.exp x * ricianBesselFactor K =
        ∫ θ in (-Real.pi)..Real.pi,
          Real.exp (K * (Real.cos (θ / 2)) ^ 2) * (1 + 2 * (K * (Real.cos (θ / 2)) ^ 2)) := by
    have hcont0 : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (x * Real.cos θ))
        volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hcont1 : IntervalIntegrable (fun θ : ℝ ↦ Real.exp (x * Real.cos θ) * Real.cos θ)
        volume (-Real.pi) Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hlin : 2 * Real.pi * ricianBesselFactor K =
        ∫ θ in (-Real.pi)..Real.pi,
          Real.exp (x * Real.cos θ) * (1 + 2 * x * (1 + Real.cos θ)) := by
      rw [ricianBesselFactor, show K / 2 = x from rfl]
      calc 2 * Real.pi * ((K + 1) * Real.besselI 0 x + K * Real.besselI 1 x)
          = (K + 1) * (2 * Real.pi * Real.besselI 0 x) + K * (2 * Real.pi * Real.besselI 1 x) := by
            ring
        _ = (∫ θ in (-Real.pi)..Real.pi, (K + 1) * Real.exp (x * Real.cos θ)) +
              (∫ θ in (-Real.pi)..Real.pi, K * (Real.exp (x * Real.cos θ) * Real.cos θ)) := by
            rw [← hI0, ← hI1, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
        _ = ∫ θ in (-Real.pi)..Real.pi,
              Real.exp (x * Real.cos θ) * (1 + 2 * x * (1 + Real.cos θ)) := by
            rw [← intervalIntegral.integral_add (hcont0.const_mul _) (hcont1.const_mul _)]
            congr 1; ext θ; rw [hK]; ring
    calc 2 * Real.pi * Real.exp x * ricianBesselFactor K
        = ∫ θ in (-Real.pi)..Real.pi,
            Real.exp x * (Real.exp (x * Real.cos θ) * (1 + 2 * x * (1 + Real.cos θ))) := by
          rw [show 2 * Real.pi * Real.exp x * ricianBesselFactor K =
              Real.exp x * (2 * Real.pi * ricianBesselFactor K) by ring,
            hlin, ← intervalIntegral.integral_const_mul]
      _ = ∫ θ in (-Real.pi)..Real.pi,
            Real.exp (K * (Real.cos (θ / 2)) ^ 2) * (1 + 2 * (K * (Real.cos (θ / 2)) ^ 2)) := by
          congr 1; ext θ
          have hcos2 : 1 + Real.cos θ = 2 * (Real.cos (θ / 2)) ^ 2 := by
            have h := Real.cos_two_mul (θ / 2)
            rw [show 2 * (θ / 2) = θ by ring] at h; linarith
          rw [← mul_assoc, ← Real.exp_add,
            show x + x * Real.cos θ = x * (1 + Real.cos θ) by ring, hcos2, hK]
          ring_nf
  let μ : Measure ℝ := volume.restrict (Ioc (-Real.pi) Real.pi)
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℕ → ℝ → ℝ := fun n θ ↦
    ((2 * (n : ℝ) + 1) / (n.factorial : ℝ)) * (K * (Real.cos (θ / 2)) ^ 2) ^ n
  let bound : ℕ → ℝ → ℝ := fun n _ ↦ ((2 * (n : ℝ) + 1) / (n.factorial : ℝ)) * |K| ^ n
  have hF_bound : ∀ n, ∀ᵐ θ ∂μ, ‖F n θ‖ ≤ bound n θ := fun n ↦ ae_of_all _ fun θ ↦ by
    simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_pow]
    rw [abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ) + 1) / (n.factorial : ℝ))]
    gcongr
    have hcos_le : |Real.cos (θ / 2)| ^ 2 ≤ 1 := by
      have h1 : |Real.cos (θ / 2)| ≤ 1 := Real.abs_cos_le_one (θ / 2)
      nlinarith [abs_nonneg (Real.cos (θ / 2))]
    calc |K| * |Real.cos (θ / 2)| ^ 2 ≤ |K| * 1 := mul_le_mul_of_nonneg_left hcos_le (abs_nonneg K)
      _ = |K| := mul_one _
  have hsum_int := MeasureTheory.hasSum_integral_of_dominated_convergence bound
    (fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable) hF_bound
    (ae_of_all _ fun _ ↦ (hasSum_exp_mul_one_add_two_mul |K|).summable)
    (integrable_const (∑' n : ℕ, ((2 * (n : ℝ) + 1) / (n.factorial : ℝ)) * |K| ^ n))
    (ae_of_all _ fun θ ↦ hasSum_exp_mul_one_add_two_mul (K * (Real.cos (θ / 2)) ^ 2))
  have hterm_int : ∀ n : ℕ,
      ∫ θ, F n θ ∂μ =
        2 * Real.pi * ((Real.Gamma ((3 / 2 : ℝ) + n) / Real.Gamma (3 / 2 : ℝ)) *
          (K ^ n / ((n.factorial : ℝ) ^ 2))) := fun n ↦ by
    rw [show ∫ θ, F n θ ∂μ = ∫ θ in (-Real.pi)..Real.pi, F n θ from
        (intervalIntegral.integral_of_le hpi_le).symm]
    have hF_eq : ∀ θ : ℝ, F n θ =
        (((2 * (n : ℝ) + 1) / (n.factorial : ℝ)) * K ^ n) * (Real.cos (θ / 2)) ^ (2 * n) :=
      fun θ ↦ by simp only [F, mul_pow, ← pow_mul]; ring
    simp_rw [hF_eq, intervalIntegral.integral_const_mul, integral_cos_half_pow_two_mul]
    have hnh : 0 < (n : ℝ) + 1 / 2 := by positivity
    have hΓ32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    have hΓn32 :
        Real.Gamma ((3 / 2 : ℝ) + n) = ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
      rw [show (3 / 2 : ℝ) + (n : ℝ) = ((n : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one hnh.ne']
    have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hΓ32, hΓn32]; field_simp [hsq, hfac]
  have hRHS_eq :
      2 * Real.pi * Real.exp x * ricianBesselFactor K =
        2 * Real.pi * SpecialFunctions.confluentHypergeometric (3 / 2 : ℝ) (1 : ℝ) K := by
    rw [hBessel_int, intervalIntegral.integral_of_le hpi_le, ← hsum_int.tsum_eq,
      confluentHypergeometric_one_eq_tsum (by norm_num : (0 : ℝ) < 3 / 2) K, ← tsum_mul_left]
    exact tsum_congr hterm_int
  have hcancel : Real.exp x * ricianBesselFactor K =
      SpecialFunctions.confluentHypergeometric (3 / 2 : ℝ) (1 : ℝ) K :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  calc Real.exp (-K) * SpecialFunctions.confluentHypergeometric (3 / 2 : ℝ) (1 : ℝ) K
      = (Real.exp (-K) * Real.exp x) * ricianBesselFactor K := by rw [← hcancel]; ring
    _ = Real.exp (-K + x) * ricianBesselFactor K := by rw [← Real.exp_add]
    _ = Real.exp (-(K / 2)) * ricianBesselFactor K := by congr 2; simp only [x]; ring

/-- Closed-form Bessel representation of the first moment of a Rician random variable
$\alpha \sim \mathrm{noncentralChiMeasure}\;2\;\sqrt{2K}\;s$:
$\mathrm{E}[\alpha] = s \sqrt{\pi / 2}\, e^{-K / 2} J(K)$. -/
theorem integral_of_hasLaw_rician_eq_bessel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : Ω → ℝ}
    {K : ℝ≥0} {s : ℝ} (hs : 0 < s)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K : ℝ))).toNNReal s) P) :
    ∫ ω, α ω ∂P =
      s * √(Real.pi / 2) * Real.exp (-((K : ℝ) / 2)) * ricianBesselFactor (K : ℝ) := by
  have h1 := integral_pow_of_hasLaw_rician hs hα 1
  simp only [pow_one, Nat.cast_one] at h1
  have h1K_pos : 0 < 1 + (K : ℝ) := by positivity
  have hsq : ∫ ω, α ω ^ 2 ∂P = (s * √2) ^ 2 * (1 + (K : ℝ)) := by
    rw [integral_sq_of_hasLaw_rician hs hα, mul_pow, Real.sq_sqrt zero_le_two]; ring
  have hratio : √(∫ ω, α ω ^ 2 ∂P) / (1 + (K : ℝ)) ^ ((1 : ℝ) / 2) = s * √2 := by
    rw [hsq, Real.sqrt_mul (sq_nonneg (s * √2)),
      Real.sqrt_sq (mul_nonneg hs.le (Real.sqrt_nonneg 2)),
      ← Real.sqrt_eq_rpow (1 + (K : ℝ)),
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr h1K_pos).ne']
  have hΓ32 : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hsqrt_comb : s * √2 * (√Real.pi / 2) = s * √(Real.pi / 2) := by
    rw [Real.sqrt_div Real.pi_nonneg 2]
    have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [h2]
    exact Real.sq_sqrt zero_le_two
  rw [h1, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, hΓ32]
  calc √(∫ ω, α ω ^ 2 ∂P) * (√Real.pi / 2) * Real.exp (-(K : ℝ)) /
          (1 + (K : ℝ)) ^ ((1 : ℝ) / 2) *
          SpecialFunctions.confluentHypergeometric (3 / 2 : ℝ) (1 : ℝ) (K : ℝ)
      = (√(∫ ω, α ω ^ 2 ∂P) / (1 + (K : ℝ)) ^ ((1 : ℝ) / 2)) * (√Real.pi / 2) *
          (Real.exp (-(K : ℝ)) *
            SpecialFunctions.confluentHypergeometric (3 / 2 : ℝ) (1 : ℝ) (K : ℝ)) := by ring
    _ = (s * √2 * (√Real.pi / 2)) *
          (Real.exp (-((K : ℝ) / 2)) * ricianBesselFactor (K : ℝ)) := by
        rw [hratio, confluentHypergeometric_three_halves_one_eq_bessel (K : ℝ)]
    _ = s * √(Real.pi / 2) * Real.exp (-((K : ℝ) / 2)) * ricianBesselFactor (K : ℝ) := by
        rw [hsqrt_comb]; ring

/-! #### Inverse-Power Scale Convention ($\Omega_m = (2 s_m^2)^{-1}$) -/

/-- Closed-form mean
$E[\alpha\beta] = \frac{\pi e^{(-K_1 - K_2)/2}}{4 \sqrt{\Omega_1 \Omega_2}} J(K_1) J(K_2)$
of the product of two independent Rician random variables under the inverse-power scale
convention $\Omega_m = (2 s_m^2)^{-1}$. -/
def ricianProductMean (K₁ K₂ Ω₁ Ω₂ : ℝ) : ℝ :=
  (Real.pi * Real.exp ((-K₁ - K₂) / 2)) / (4 * √(Ω₁ * Ω₂)) *
    (ricianBesselFactor K₁ * ricianBesselFactor K₂)

/-- Definitional expansion of `ricianProductMean`. -/
theorem ricianProductMean_def (K₁ K₂ Ω₁ Ω₂ : ℝ) :
    ricianProductMean K₁ K₂ Ω₁ Ω₂ =
      (Real.pi * Real.exp ((-K₁ - K₂) / 2)) / (4 * √(Ω₁ * Ω₂)) *
        (ricianBesselFactor K₁ * ricianBesselFactor K₂) := by rfl

/-- For $K_1, K_2 \ge 0$ and $\Omega_1, \Omega_2 > 0$, `ricianProductMean` is strictly positive. -/
theorem ricianProductMean_pos {K₁ K₂ Ω₁ Ω₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂) : 0 < ricianProductMean K₁ K₂ Ω₁ Ω₂ := by
  rw [ricianProductMean]
  have := ricianBesselFactor_pos hK₁; have := ricianBesselFactor_pos hK₂; positivity

/-- In the unit-scale Rayleigh limit $K_1 = K_2 = 0$, $\Omega_1 = \Omega_2 = 1$,
`ricianProductMean` reduces to $\pi / 4$. -/
@[simp, grind =]
theorem ricianProductMean_zero : ricianProductMean 0 0 1 1 = Real.pi / 4 := by
  simp [ricianProductMean]

/-- Closed-form variance
$\mathrm{Var}[\alpha\beta] = \frac{16(K_1 + 1)(K_2 + 1) - \pi^2 e^{-K_1 - K_2} J(K_1)^2 J(K_2)^2}
{16 \Omega_1 \Omega_2}$ of the product of two independent Rician random variables under the
inverse-power scale convention $\Omega_m = (2 s_m^2)^{-1}$. -/
def ricianProductVar (K₁ K₂ Ω₁ Ω₂ : ℝ) : ℝ :=
  (16 * (K₁ + 1) * (K₂ + 1) -
      Real.pi ^ 2 * Real.exp (-K₁ - K₂) *
        (ricianBesselFactor K₁ ^ 2 * ricianBesselFactor K₂ ^ 2)) /
    (16 * Ω₁ * Ω₂)

/-- Definitional expansion of `ricianProductVar`. -/
theorem ricianProductVar_def (K₁ K₂ Ω₁ Ω₂ : ℝ) :
    ricianProductVar K₁ K₂ Ω₁ Ω₂ =
      (16 * (K₁ + 1) * (K₂ + 1) -
          Real.pi ^ 2 * Real.exp (-K₁ - K₂) *
            (ricianBesselFactor K₁ ^ 2 * ricianBesselFactor K₂ ^ 2)) /
        (16 * Ω₁ * Ω₂) := by rfl

/-- In the unit-scale Rayleigh limit $K_1 = K_2 = 0$, $\Omega_1 = \Omega_2 = 1$,
`ricianProductVar` reduces to $1 - \pi^2 / 16$. -/
@[simp, grind =]
theorem ricianProductVar_zero : ricianProductVar 0 0 1 1 = 1 - Real.pi ^ 2 / 16 := by
  simp [ricianProductVar]; ring

/-- The Rayleigh-limit product variance `ricianProductVar 0 0 1 1 = 1 - \pi^2 / 16` is strictly
positive. -/
theorem ricianProductVar_zero_pos : 0 < ricianProductVar 0 0 1 1 := by
  rw [ricianProductVar_zero]; nlinarith [Real.pi_lt_four, Real.pi_pos]

/-- Exact mean of the product of two independent Rician channel amplitudes under the inverse-power
scale convention $\Omega_m = (2 s_m^2)^{-1}$. -/
theorem integral_rician_product_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : Ω → ℝ}
    {K₁ K₂ : ℝ≥0} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₁ : ℝ))).toNNReal s₁) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₂ : ℝ))).toNNReal s₂) P) :
    ∫ ω, α ω * β ω ∂P =
      ricianProductMean (K₁ : ℝ) (K₂ : ℝ) (2 * s₁ ^ 2)⁻¹ (2 * s₂ ^ 2)⁻¹ := by
  rw [hind.integral_fun_mul_eq_mul_integral
      hα.aemeasurable.aestronglyMeasurable hβ.aemeasurable.aestronglyMeasurable,
    integral_of_hasLaw_rician_eq_bessel hs₁ hα, integral_of_hasLaw_rician_eq_bessel hs₂ hβ,
    ricianProductMean, sqrt_inv_two_mul_sq hs₁ hs₂]
  have hsqrt_pi : √(Real.pi / 2) * √(Real.pi / 2) = Real.pi / 2 :=
    Real.mul_self_sqrt (by positivity)
  have hexp : Real.exp (-((K₁ : ℝ) / 2)) * Real.exp (-((K₂ : ℝ) / 2)) =
      Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs12 : 2 * s₁ * s₂ ≠ 0 := by positivity
  calc s₁ * √(Real.pi / 2) * Real.exp (-((K₁ : ℝ) / 2)) * ricianBesselFactor (K₁ : ℝ) *
        (s₂ * √(Real.pi / 2) * Real.exp (-((K₂ : ℝ) / 2)) * ricianBesselFactor (K₂ : ℝ))
      = s₁ * s₂ * (√(Real.pi / 2) * √(Real.pi / 2)) *
          (Real.exp (-((K₁ : ℝ) / 2)) * Real.exp (-((K₂ : ℝ) / 2))) *
          (ricianBesselFactor (K₁ : ℝ) * ricianBesselFactor (K₂ : ℝ)) := by ring
    _ = s₁ * s₂ * (Real.pi / 2) * Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2) *
          (ricianBesselFactor (K₁ : ℝ) * ricianBesselFactor (K₂ : ℝ)) := by rw [hsqrt_pi, hexp]
    _ = Real.pi * Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2) / (4 * (2 * s₁ * s₂)⁻¹) *
          (ricianBesselFactor (K₁ : ℝ) * ricianBesselFactor (K₂ : ℝ)) := by
        field_simp [hs12]; ring

private theorem memLp_two_mul_of_hasLaw_rician
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : Ω → ℝ}
    {K₁ K₂ : ℝ≥0} {s₁ s₂ : ℝ} (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₁ : ℝ))).toNNReal s₁) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₂ : ℝ))).toNNReal s₂) P) :
    MemLp (fun ω ↦ α ω * β ω) 2 P := by
  have hsq_meas : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  have hint_prod_sq : Integrable (fun ω ↦ (α ω * β ω) ^ 2) P :=
    ((hind.comp hsq_meas hsq_meas).integrable_mul
      (TauCeti.Probability.integrable_pow_of_hasLaw_noncentralChiMeasure hα 2)
      (TauCeti.Probability.integrable_pow_of_hasLaw_noncentralChiMeasure hβ 2)).congr
      (ae_of_all _ fun ω ↦ by simp [Pi.mul_apply, mul_pow])
  exact (memLp_two_iff_integrable_sq
    (hα.aemeasurable.mul hβ.aemeasurable).aestronglyMeasurable).mpr hint_prod_sq

/-- Exact variance of the product of two independent Rician channel amplitudes under the
inverse-power scale convention $\Omega_m = (2 s_m^2)^{-1}$. -/
theorem variance_rician_product_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α β : Ω → ℝ}
    {K₁ K₂ : ℝ≥0} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₁ : ℝ))).toNNReal s₁) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₂ : ℝ))).toNNReal s₂) P) :
    ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P =
      ricianProductVar (K₁ : ℝ) (K₂ : ℝ) (2 * s₁ ^ 2)⁻¹ (2 * s₂ ^ 2)⁻¹ := by
  have hLp := memLp_two_mul_of_hasLaw_rician hind hα hβ
  have hsq_meas : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  have hind_sq : (fun ω ↦ α ω ^ 2) ⟂ᵢ[P] (fun ω ↦ β ω ^ 2) := hind.comp hsq_meas hsq_meas
  have hα2_int := TauCeti.Probability.integrable_pow_of_hasLaw_noncentralChiMeasure hα 2
  have hβ2_int := TauCeti.Probability.integrable_pow_of_hasLaw_noncentralChiMeasure hβ 2
  have hE_prod_sq : ∫ ω, (α ω * β ω) ^ 2 ∂P =
      4 * s₁ ^ 2 * s₂ ^ 2 * ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) := by
    rw [show (fun ω ↦ (α ω * β ω) ^ 2) = fun ω ↦ α ω ^ 2 * β ω ^ 2 from
        funext fun ω ↦ mul_pow (α ω) (β ω) 2,
      hind_sq.integral_fun_mul_eq_mul_integral
        hα2_int.aestronglyMeasurable hβ2_int.aestronglyMeasurable,
      integral_sq_of_hasLaw_rician hs₁ hα, integral_sq_of_hasLaw_rician hs₂ hβ]
    ring
  rw [ProbabilityTheory.variance_eq_sub hLp]
  simp only [Pi.pow_apply]
  rw [hE_prod_sq, integral_rician_product_eq hs₁ hs₂ hind hα hβ,
    ricianProductMean, ricianProductVar, sqrt_inv_two_mul_sq hs₁ hs₂]
  have hexp_sq : (Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2)) ^ 2 =
      Real.exp (-(K₁ : ℝ) - (K₂ : ℝ)) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hs1 : s₁ ≠ 0 := hs₁.ne'
  have hs2 : s₂ ≠ 0 := hs₂.ne'
  have hsq_term :
      (Real.pi * Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2) / (4 * (2 * s₁ * s₂)⁻¹) *
        (ricianBesselFactor (K₁ : ℝ) * ricianBesselFactor (K₂ : ℝ))) ^ 2 =
      (s₁ ^ 2 * s₂ ^ 2 / 4) * Real.pi ^ 2 * Real.exp (-(K₁ : ℝ) - (K₂ : ℝ)) *
        (ricianBesselFactor (K₁ : ℝ) ^ 2 * ricianBesselFactor (K₂ : ℝ) ^ 2) := by
    rw [← hexp_sq]; field_simp [hs1, hs2]; ring
  rw [hsq_term]; field_simp [hs1, hs2]; ring

private theorem noncentralChiMeasure_Ioo_pos {δ : ℝ≥0} {s a b : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hab : a < b) :
    0 < TauCeti.Probability.noncentralChiMeasure 2 δ s (Ioo a b) := by
  rw [TauCeti.Probability.noncentralChiMeasure_eq_withDensity (by norm_num : (0 : ℝ) < 2) hs,
    withDensity_apply _ measurableSet_Ioo]
  refine (setLIntegral_pos_iff
    (TauCeti.Probability.measurable_noncentralChiPDF 2 δ s)).mpr ?_
  have hsub :
      Ioo a b ⊆ Function.support (TauCeti.Probability.noncentralChiPDF 2 δ s) ∩ Ioo a b := by
    intro x hx
    refine ⟨?_, hx⟩
    rw [TauCeti.Probability.support_noncentralChiPDF (by norm_num : (0 : ℝ) ≤ 2)
      (Or.inl (by norm_num)) hs]
    exact lt_trans ha hx.1
  exact lt_of_lt_of_le (by simp [Real.volume_Ioo, sub_pos.mpr hab]) (measure_mono hsub)

/-- The product of two independent Rician random variables with positive scales has strictly
positive variance. -/
theorem variance_rician_product_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α β : Ω → ℝ}
    {K₁ K₂ : ℝ≥0} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₁ : ℝ))).toNNReal s₁) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₂ : ℝ))).toNNReal s₂) P) :
    0 < ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P := by
  refine lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) ?_
  intro hzero
  have hae : ∀ᵐ ω ∂P, α ω * β ω = ∫ x, α x * β x ∂P :=
    ProbabilityTheory.ae_eq_integral_of_variance_eq_zero
      (memLp_two_mul_of_hasLaw_rician hind hα hβ) hzero.symm
  set μ : ℝ := ∫ x, α x * β x ∂P
  let a : ℝ := if μ ≤ 1 then 2 else 1 / 4
  let b : ℝ := if μ ≤ 1 then 3 else 1 / 2
  have ha_pos : 0 < a := by dsimp [a]; split_ifs <;> norm_num
  have hab : a < b := by dsimp [a, b]; split_ifs <;> norm_num
  have hdisj : ∀ ω, α ω ∈ Ioo a b → β ω ∈ Ioo a b → α ω * β ω ≠ μ := by
    intro ω hωα hωβ
    dsimp [a, b] at hωα hωβ
    split_ifs at hωα hωβ with hμ
    · have : 4 < α ω * β ω := by nlinarith [hωα.1, hωβ.1]
      linarith
    · have : α ω * β ω < 1 / 4 := by nlinarith [hωα.1, hωα.2, hωβ.1, hωβ.2]
      linarith
  have hα_pos : 0 < P (α ⁻¹' Ioo a b) := by
    rw [← Measure.map_apply_of_aemeasurable hα.aemeasurable measurableSet_Ioo, hα.map_eq]
    exact noncentralChiMeasure_Ioo_pos hs₁ ha_pos hab
  have hβ_pos : 0 < P (β ⁻¹' Ioo a b) := by
    rw [← Measure.map_apply_of_aemeasurable hβ.aemeasurable measurableSet_Ioo, hβ.map_eq]
    exact noncentralChiMeasure_Ioo_pos hs₂ ha_pos hab
  have hinter_pos : 0 < P (α ⁻¹' Ioo a b ∩ β ⁻¹' Ioo a b) := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind
      (Ioo a b) (Ioo a b) measurableSet_Ioo measurableSet_Ioo]
    exact ENNReal.mul_pos hα_pos.ne' hβ_pos.ne'
  have hsub : α ⁻¹' Ioo a b ∩ β ⁻¹' Ioo a b ⊆ {ω | α ω * β ω ≠ μ} :=
    fun ω ⟨h1, h2⟩ ↦ hdisj ω h1 h2
  exact (ne_of_gt hinter_pos) (measure_mono_null hsub (by simpa only [ae_iff, not_not] using hae))

/-- For all $K_1, K_2 \ge 0$ and $\Omega_1, \Omega_2 > 0$, the Rician product variance
`ricianProductVar K₁ K₂ Ω₁ Ω₂` is strictly positive. -/
theorem ricianProductVar_pos {K₁ K₂ Ω₁ Ω₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂) : 0 < ricianProductVar K₁ K₂ Ω₁ Ω₂ := by
  let k₁ : ℝ≥0 := ⟨K₁, hK₁⟩
  let k₂ : ℝ≥0 := ⟨K₂, hK₂⟩
  let s₁ : ℝ := (√(2 * Ω₁))⁻¹
  let s₂ : ℝ := (√(2 * Ω₂))⁻¹
  have hs₁ : 0 < s₁ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hs₂ : 0 < s₂ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  let μ₁ := TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (k₁ : ℝ))).toNNReal s₁
  let μ₂ := TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (k₂ : ℝ))).toNNReal s₂
  have _ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (by norm_num) hs₁
  have _ : IsProbabilityMeasure μ₂ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiMeasure (by norm_num) hs₂
  have hα : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μ₁ (μ₁.prod μ₂) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hβ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ₂ (μ₁.prod μ₂) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (μ₁.prod μ₂) := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [show (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id from rfl, Measure.map_fst_prod,
      Measure.map_snd_prod]
  have hvar := variance_rician_product_eq hs₁ hs₂ hind hα hβ
  have hpos := variance_rician_product_pos hs₁ hs₂ hind hα hβ
  have hΩ₁_eq : (2 * s₁ ^ 2)⁻¹ = Ω₁ := by
    dsimp [s₁]; rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp [hΩ₁.ne']
  have hΩ₂_eq : (2 * s₂ ^ 2)⁻¹ = Ω₂ := by
    dsimp [s₂]; rw [inv_pow, Real.sq_sqrt (by positivity)]; field_simp [hΩ₂.ne']
  rw [hΩ₁_eq, hΩ₂_eq] at hvar
  exact hvar ▸ hpos

/-! #### Total-Power Scale Convention ($\tilde{\Omega}_m = \mathrm{E}[\alpha_m^2]$) -/

/-- Closed-form mean
$E[\alpha\beta] = \frac{\pi e^{(-K_1 - K_2)/2} \sqrt{\Omega_1 \Omega_2}}
{4 \sqrt{(K_1 + 1)(K_2 + 1)}} J(K_1) J(K_2)$
of the product of two independent Rician random variables under the total-power scale convention
$\Omega_m = \mathrm{E}[\alpha_m^2] = 2 s_m^2 (K_m + 1)$. -/
def ricianProductMeanPaper (K₁ K₂ Ω₁ Ω₂ : ℝ) : ℝ :=
  (Real.pi * Real.exp ((-K₁ - K₂) / 2) * √(Ω₁ * Ω₂)) / (4 * √((K₁ + 1) * (K₂ + 1))) *
    (ricianBesselFactor K₁ * ricianBesselFactor K₂)

/-- Definitional expansion of `ricianProductMeanPaper`. -/
theorem ricianProductMeanPaper_def (K₁ K₂ Ω₁ Ω₂ : ℝ) :
    ricianProductMeanPaper K₁ K₂ Ω₁ Ω₂ =
      (Real.pi * Real.exp ((-K₁ - K₂) / 2) * √(Ω₁ * Ω₂)) / (4 * √((K₁ + 1) * (K₂ + 1))) *
        (ricianBesselFactor K₁ * ricianBesselFactor K₂) := by rfl

/-- For $K_1, K_2 \ge 0$ and $\Omega_1, \Omega_2 > 0$, `ricianProductMeanPaper` is strictly
positive. -/
theorem ricianProductMeanPaper_pos {K₁ K₂ Ω₁ Ω₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂) : 0 < ricianProductMeanPaper K₁ K₂ Ω₁ Ω₂ := by
  rw [ricianProductMeanPaper]
  have := ricianBesselFactor_pos hK₁; have := ricianBesselFactor_pos hK₂; positivity

/-- In the unit-power Rayleigh limit $K_1 = K_2 = 0$, $\Omega_1 = \Omega_2 = 1$,
`ricianProductMeanPaper` reduces to $\pi / 4$. -/
@[simp, grind =]
theorem ricianProductMeanPaper_zero : ricianProductMeanPaper 0 0 1 1 = Real.pi / 4 := by
  simp [ricianProductMeanPaper]

/-- Closed-form variance
$\mathrm{Var}[\alpha\beta] = \Omega_1 \Omega_2 \frac{16(K_1 + 1)(K_2 + 1) -
\pi^2 e^{-K_1 - K_2} J(K_1)^2 J(K_2)^2}{16 (K_1 + 1)(K_2 + 1)}$
of the product of two independent Rician random variables under the total-power scale convention
$\Omega_m = \mathrm{E}[\alpha_m^2] = 2 s_m^2 (K_m + 1)$. -/
def ricianProductVarByPower (K₁ K₂ Ω₁ Ω₂ : ℝ) : ℝ :=
  (Ω₁ * Ω₂) *
    (16 * (K₁ + 1) * (K₂ + 1) -
      Real.pi ^ 2 * Real.exp (-K₁ - K₂) *
        (ricianBesselFactor K₁ ^ 2 * ricianBesselFactor K₂ ^ 2)) /
    (16 * (K₁ + 1) * (K₂ + 1))

/-- Definitional expansion of `ricianProductVarByPower`. -/
theorem ricianProductVarByPower_def (K₁ K₂ Ω₁ Ω₂ : ℝ) :
    ricianProductVarByPower K₁ K₂ Ω₁ Ω₂ =
      (Ω₁ * Ω₂) *
        (16 * (K₁ + 1) * (K₂ + 1) -
          Real.pi ^ 2 * Real.exp (-K₁ - K₂) *
            (ricianBesselFactor K₁ ^ 2 * ricianBesselFactor K₂ ^ 2)) /
        (16 * (K₁ + 1) * (K₂ + 1)) := by rfl

/-- In the unit-power Rayleigh limit $K_1 = K_2 = 0$, $\Omega_1 = \Omega_2 = 1$,
`ricianProductVarByPower` reduces to $1 - \pi^2 / 16$. -/
@[simp, grind =]
theorem ricianProductVarByPower_zero : ricianProductVarByPower 0 0 1 1 = 1 - Real.pi ^ 2 / 16 := by
  simp [ricianProductVarByPower]; ring

/-- For $K_1, K_2 \ge 0$ and $\Omega_1, \Omega_2 > 0$, `ricianProductVarByPower` is strictly
positive. -/
theorem ricianProductVarByPower_pos {K₁ K₂ Ω₁ Ω₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂) : 0 < ricianProductVarByPower K₁ K₂ Ω₁ Ω₂ := by
  have hpos := ricianProductVar_pos hK₁ hK₂ one_pos one_pos
  rw [ricianProductVar] at hpos
  have hnum : 0 < 16 * (K₁ + 1) * (K₂ + 1) -
      Real.pi ^ 2 * Real.exp (-K₁ - K₂) *
        (ricianBesselFactor K₁ ^ 2 * ricianBesselFactor K₂ ^ 2) := by linarith
  rw [ricianProductVarByPower]; positivity

/-- Exact mean of the product of two independent Rician channel amplitudes parameterized by their
total powers $\mathrm{E}[\alpha^2]$ and $\mathrm{E}[\beta^2]$. -/
theorem integral_rician_product_eq_by_power
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : Ω → ℝ}
    {K₁ K₂ : ℝ≥0} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₁ : ℝ))).toNNReal s₁) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₂ : ℝ))).toNNReal s₂) P) :
    ∫ ω, α ω * β ω ∂P =
      ricianProductMeanPaper (K₁ : ℝ) (K₂ : ℝ) (∫ ω, α ω ^ 2 ∂P) (∫ ω, β ω ^ 2 ∂P) := by
  rw [integral_rician_product_eq hs₁ hs₂ hind hα hβ, integral_sq_of_hasLaw_rician hs₁ hα,
    integral_sq_of_hasLaw_rician hs₂ hβ, ricianProductMean, ricianProductMeanPaper,
    sqrt_inv_two_mul_sq hs₁ hs₂]
  have hsqrt_pow :
      √(2 * s₁ ^ 2 * ((K₁ : ℝ) + 1) * (2 * s₂ ^ 2 * ((K₂ : ℝ) + 1))) =
        2 * s₁ * s₂ * √(((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1)) := by
    rw [show 2 * s₁ ^ 2 * ((K₁ : ℝ) + 1) * (2 * s₂ ^ 2 * ((K₂ : ℝ) + 1)) =
        (2 * s₁ * s₂) ^ 2 * (((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsqrt_pow]
  have hK_sqrt : √(((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1)) ≠ 0 := by positivity
  have hs12 : 2 * s₁ * s₂ ≠ 0 := by positivity
  field_simp [hK_sqrt, hs12]

/-- Exact variance of the product of two independent Rician channel amplitudes parameterized by
their total powers $\mathrm{E}[\alpha^2]$ and $\mathrm{E}[\beta^2]$. -/
theorem variance_rician_product_eq_by_power
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α β : Ω → ℝ}
    {K₁ K₂ : ℝ≥0} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₁ : ℝ))).toNNReal s₁) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₂ : ℝ))).toNNReal s₂) P) :
    ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P =
      ricianProductVarByPower (K₁ : ℝ) (K₂ : ℝ) (∫ ω, α ω ^ 2 ∂P) (∫ ω, β ω ^ 2 ∂P) := by
  rw [variance_rician_product_eq hs₁ hs₂ hind hα hβ, integral_sq_of_hasLaw_rician hs₁ hα,
    integral_sq_of_hasLaw_rician hs₂ hβ, ricianProductVar, ricianProductVarByPower]
  have hs1 : s₁ ≠ 0 := hs₁.ne'
  have hs2 : s₂ ≠ 0 := hs₂.ne'
  have hK1 : (K₁ : ℝ) + 1 ≠ 0 := by positivity
  have hK2 : (K₂ : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hs1, hs2, hK1, hK2]

/-! #### Mutual Inconsistency of Mixed Scale Conventions for Rician Mean and Variance -/

/-- Whenever $16 s_1^4 s_2^4 (K_1 + 1)(K_2 + 1) \ne 1$, no positive parameter pair
$(\Omega_1, \Omega_2)$ can simultaneously make the total-power mean formula
`ricianProductMeanPaper` equal $\mathrm{E}[\alpha\beta]$ and the inverse-power variance formula
`ricianProductVar` equal $\mathrm{Var}[\alpha\beta]$. -/
theorem not_exists_omega_matching_paper_rician_mean_and_var
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α β : Ω → ℝ}
    {K₁ K₂ : ℝ≥0} {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₁ : ℝ))).toNNReal s₁) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * (K₂ : ℝ))).toNNReal s₂) P)
    (hne : 16 * s₁ ^ 4 * s₂ ^ 4 * ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) ≠ 1) :
    ¬ ∃ Ω₁ Ω₂ : ℝ, 0 < Ω₁ ∧ 0 < Ω₂ ∧
      ricianProductMeanPaper (K₁ : ℝ) (K₂ : ℝ) Ω₁ Ω₂ = ∫ ω, α ω * β ω ∂P ∧
      ricianProductVar (K₁ : ℝ) (K₂ : ℝ) Ω₁ Ω₂ =
        ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P := by
  rintro ⟨Ω₁, Ω₂, hΩ₁, hΩ₂, hmean, hvar⟩
  rw [integral_rician_product_eq hs₁ hs₂ hind hα hβ,
    ricianProductMeanPaper, ricianProductMean, sqrt_inv_two_mul_sq hs₁ hs₂] at hmean
  have hJ1 : 0 < ricianBesselFactor (K₁ : ℝ) := ricianBesselFactor_pos K₁.coe_nonneg
  have hJ2 : 0 < ricianBesselFactor (K₂ : ℝ) := ricianBesselFactor_pos K₂.coe_nonneg
  have hfac_ne :
      Real.pi * Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2) *
        (ricianBesselFactor (K₁ : ℝ) * ricianBesselFactor (K₂ : ℝ)) ≠ 0 := by positivity
  have hsqrt_eq :
      √(Ω₁ * Ω₂) / (4 * √(((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1))) = 1 / (4 * (2 * s₁ * s₂)⁻¹) := by
    apply mul_left_cancel₀ hfac_ne
    calc Real.pi * Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2) *
          (ricianBesselFactor (K₁ : ℝ) * ricianBesselFactor (K₂ : ℝ)) *
          (√(Ω₁ * Ω₂) / (4 * √(((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1))))
        = Real.pi * Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2) * √(Ω₁ * Ω₂) /
            (4 * √(((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1))) *
            (ricianBesselFactor (K₁ : ℝ) * ricianBesselFactor (K₂ : ℝ)) := by ring
      _ = Real.pi * Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2) / (4 * (2 * s₁ * s₂)⁻¹) *
            (ricianBesselFactor (K₁ : ℝ) * ricianBesselFactor (K₂ : ℝ)) := hmean
      _ = Real.pi * Real.exp ((-(K₁ : ℝ) - (K₂ : ℝ)) / 2) *
            (ricianBesselFactor (K₁ : ℝ) * ricianBesselFactor (K₂ : ℝ)) *
            (1 / (4 * (2 * s₁ * s₂)⁻¹)) := by ring
  have hprod_mean : Ω₁ * Ω₂ = 4 * s₁ ^ 2 * s₂ ^ 2 * ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) := by
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hsqrt_eq
    simp only [div_pow, one_pow, mul_pow] at hsq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have hK_pos : ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) ≠ 0 := by positivity
    have hs12 : 2 * s₁ * s₂ ≠ 0 := by positivity
    have h1 : Ω₁ * Ω₂ = ((2 * s₁ * s₂) ^ 2) * (((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1)) := by
      field_simp [hK_pos, hs12] at hsq ⊢; linarith
    linarith
  have hvar_pos := variance_rician_product_pos hs₁ hs₂ hind hα hβ
  rw [variance_rician_product_eq hs₁ hs₂ hind hα hβ, ricianProductVar, ricianProductVar] at hvar
  rw [variance_rician_product_eq hs₁ hs₂ hind hα hβ, ricianProductVar] at hvar_pos
  have hnum_ne :
      16 * ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) -
        Real.pi ^ 2 * Real.exp (-(K₁ : ℝ) - (K₂ : ℝ)) *
          (ricianBesselFactor (K₁ : ℝ) ^ 2 * ricianBesselFactor (K₂ : ℝ) ^ 2) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hvar_pos; exact lt_irrefl 0 hvar_pos
  have hs1 : s₁ ≠ 0 := hs₁.ne'
  have hs2 : s₂ ≠ 0 := hs₂.ne'
  have hprod_var : Ω₁ * Ω₂ = (4 * s₁ ^ 2 * s₂ ^ 2)⁻¹ := by
    have hden1 : 16 * Ω₁ * Ω₂ ≠ 0 := by positivity
    have hden2 : 16 * (2 * s₁ ^ 2)⁻¹ * (2 * s₂ ^ 2)⁻¹ ≠ 0 := by positivity
    have heq : 16 * Ω₁ * Ω₂ = 16 * (2 * s₁ ^ 2)⁻¹ * (2 * s₂ ^ 2)⁻¹ :=
      (mul_left_cancel₀ hnum_ne ((div_eq_div_iff hden1 hden2).mp hvar)).symm
    field_simp [hs1, hs2] at heq ⊢; linarith
  have hcontra : 16 * s₁ ^ 4 * s₂ ^ 4 * ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) = 1 := by
    have h2 : 4 * s₁ ^ 2 * s₂ ^ 2 * ((K₁ : ℝ) + 1) * ((K₂ : ℝ) + 1) = (4 * s₁ ^ 2 * s₂ ^ 2)⁻¹ :=
      hprod_mean.symm.trans hprod_var
    field_simp [hs1, hs2] at h2; linarith
  exact hne hcontra

/-- Concrete counterexample on unit-power Rician channels ($K_1 = K_2 = 1$, $s_1 = s_2 = 1/2$, so
$\mathrm{E}[\alpha^2] = \mathrm{E}[\beta^2] = 1$): no positive pair $(\Omega_1, \Omega_2)$ makes
`ricianProductMeanPaper` and `ricianProductVar` simultaneously equal to
$(\mathrm{E}[\alpha\beta], \mathrm{Var}[\alpha\beta])$. -/
theorem not_exists_omega_matching_paper_rician_mean_and_var_unit_power
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α β : Ω → ℝ}
    (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * ((1 : ℝ≥0) : ℝ))).toNNReal (1 / 2)) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * ((1 : ℝ≥0) : ℝ))).toNNReal (1 / 2)) P) :
    ¬ ∃ Ω₁ Ω₂ : ℝ, 0 < Ω₁ ∧ 0 < Ω₂ ∧
      ricianProductMeanPaper 1 1 Ω₁ Ω₂ = ∫ ω, α ω * β ω ∂P ∧
      ricianProductVar 1 1 Ω₁ Ω₂ = ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P :=
  not_exists_omega_matching_paper_rician_mean_and_var (by norm_num) (by norm_num)
    hind hα hβ (by norm_num)

/-- Concrete counterexample on unnormalized Rayleigh channels ($K_1 = K_2 = 0$, $s_1 = s_2 = 1$):
no positive pair $(\Omega_1, \Omega_2)$ makes `ricianProductMeanPaper` and `ricianProductVar`
simultaneously equal to $(\mathrm{E}[\alpha\beta], \mathrm{Var}[\alpha\beta])$. -/
theorem not_exists_omega_matching_paper_rician_mean_and_var_rayleigh
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α β : Ω → ℝ}
    (hind : IndepFun α β P)
    (hα : HasLaw α
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * ((0 : ℝ≥0) : ℝ))).toNNReal 1) P)
    (hβ : HasLaw β
      (TauCeti.Probability.noncentralChiMeasure 2 (√(2 * ((0 : ℝ≥0) : ℝ))).toNNReal 1) P) :
    ¬ ∃ Ω₁ Ω₂ : ℝ, 0 < Ω₁ ∧ 0 < Ω₂ ∧
      ricianProductMeanPaper 0 0 Ω₁ Ω₂ = ∫ ω, α ω * β ω ∂P ∧
      ricianProductVar 0 0 Ω₁ Ω₂ = ProbabilityTheory.variance (fun ω ↦ α ω * β ω) P :=
  not_exists_omega_matching_paper_rician_mean_and_var (by norm_num) (by norm_num)
    hind hα hβ (by norm_num)

end Papers.arxiv_2205_08242
