module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Moments.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.Distributions.Frechet
public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import TauCeti.Probability.Distributions.Gumbel.Reflection
public import TauCeti.Probability.Distributions.Gumbel.Transforms
public import TauCeti.Probability.Distributions.Hypoexponential.Basic
public import TauCeti.Probability.Distributions.Hypoexponential.PDF
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Distributions.Weibull.Hazard
public import TauCeti.Probability.Distributions.Weibull.Transforms

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Base Distributions and Hypoexponential Preliminaries

Formalizes Section 2 of Therar Kadri and Amina Halat, *"The New Mixed Hypoexponential-G Family"*
(`arXiv:2211.06585v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Hypoexponential distribution with distinct rates** (Section 2.1, Theorem 1, `\label{difexp}`):
   the partial-fraction product weights $P_i = \prod_{j \neq i} (1 - \alpha_i / \alpha_j)$,
   their algebraic identity $P_i^{-1} = \prod_{j \neq i} \alpha_j / (\alpha_j - \alpha_i)$,
   sum-to-one property $\sum_i P_i^{-1} = 1$, and the density representation
   $f_{S_n}(t) = \sum_{i=1}^n f_{X_i}(t) / P_i$ for $t > 0$ via
   `TauCeti.Probability.hypoexponentialPDFReal_of_injective`.
2. **The six base distributions** (Section 2.2, Definitions 1–6):
   Weibull (`TauCeti.Probability.weibullMeasure`), Fréchet
   (`ProbabilityTheory.frechetScaleMeasure`), Pareto (`ProbabilityTheory.paretoMeasure`),
   Power (`powerMeasure` on $(0, 1/k)$), minimum-convention Gumbel
   (`minGumbelMeasure k lam := (TauCeti.Probability.gumbelMeasure (-k) lam).neg`), and
   maximum-convention Extreme Value (`TauCeti.Probability.gumbelMeasure`), together with their
   exact PDFs, CDFs, reliability (`survivalFun`), hazard rates, raw moments, and MGFs.

## Main declarations

* `Papers.«arxiv-2211.06585».hypoWeight`, `Papers.«arxiv-2211.06585».inv_hypoWeight_eq_prod_div`,
  `Papers.«arxiv-2211.06585».sum_inv_hypoWeight_eq_one`,
  `Papers.«arxiv-2211.06585».hypoexponentialPDFReal_eq_sum_div_hypoWeight`,
  `Papers.«arxiv-2211.06585».hypoexponential_sum_hasPDF_and_formula`.
* Weibull: `weibull3PDFReal`, `weibull3PDFReal_of_gt`, `weibullMeasure_map_add_eq_withDensity`,
  `cdf_weibull_eq`, `survivalFun_weibull_eq`, `hazard_weibull_eq`, `moment_weibull_eq`,
  `mgf_weibull_eq`.
* Fréchet: `frechet3PDFReal`, `frechet3PDFReal_of_gt`,
  `frechetScaleMeasure_map_add_eq_withDensity`, `cdf_frechet_eq`, `survivalFun_frechet_eq`,
  `moment_frechet_eq`, `not_integrable_exp_mul_frechet_of_pos`.
* Pareto: `cdf_pareto_eq`, `survivalFun_pareto_eq`, `moment_pareto_eq`,
  `not_integrable_exp_mul_pareto_of_pos`, `mgf_pareto_eq`.
* Power: `powerPDFReal`, `powerPDF`, `powerMeasure`, `isProbabilityMeasure_powerMeasure`,
  `cdf_powerMeasure_eq`, `survivalFun_powerMeasure_eq`, `moment_power_eq`,
  `integrable_exp_mul_powerMeasure`, `mgf_power_eq`.
* Minimum Gumbel: `minGumbelPDFReal`, `minGumbelPDF`, `minGumbelMeasure`,
  `isProbabilityMeasure_minGumbelMeasure`, `minGumbelPDFReal_eq_gumbelPDFReal_neg`,
  `measurable_minGumbelPDFReal`, `minGumbelPDFReal_nonneg`, `withDensity_minGumbelPDFReal_eq`,
  `integrable_minGumbelPDFReal`, `integral_minGumbelPDFReal_eq_one`,
  `integrable_exp_mul_minGumbelMeasure`, `not_integrable_exp_mul_minGumbel_of_le`,
  `cdf_minGumbel_eq`, `survivalFun_minGumbel_eq`, `mgf_minGumbel_eq`, `moment_minGumbel_eq`,
  `integrable_pow_minGumbelMeasure`.
* Extreme Value (Maximum Gumbel): `cdf_extremeValue_eq`, `survivalFun_extremeValue_eq`,
  `mgf_extremeValue_eq`, `moment_extremeValue_eq`, `integrable_pow_gumbelMeasure`.

## Source correspondence

* `Amina.tex`, Section 2.1 (`\label{difexp}`) and Section 2.2
  (Definitions 1–6, lines 160–340).

## Formalization Notes

* Several summary-table formulas in Section 2.2 of `arXiv:2211.06585v1` differ from the
  underlying distribution definitions (e.g. Weibull MGF/moment exponents, Fréchet
  reliability/MGF/moment scale, Power CDF/reliability parameter inversion, and Gumbel
  CDF/reliability/MGF signs). The theorems here formalize the mathematically valid identities;
  see `Papers/arxiv-2211.06585/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2211_06585

/-! ### Section 2.1: Hypoexponential Distribution with Distinct Rates -/

section Hypoexponential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The partial-fraction denominator $P_i = \prod_{j \neq i} (1 - \alpha_i / \alpha_j)$ appearing
in the distinct-rate hypoexponential density (`\label{difexp}`). -/
def hypoWeight (α : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ univ.erase i, (1 - α i / α j)

/-- Definitional unfolding of `hypoWeight`. -/
theorem hypoWeight_def (α : ι → ℝ) (i : ι) :
    hypoWeight α i = ∏ j ∈ univ.erase i, (1 - α i / α j) := rfl

/-- When all rates are nonzero and pairwise distinct, `hypoWeight α i` is nonzero. -/
theorem hypoWeight_ne_zero {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (hinj : Function.Injective α)
    (i : ι) : hypoWeight α i ≠ 0 := by
  rw [hypoWeight_def, prod_ne_zero_iff]
  intro j hj
  have hsub : α j - α i ≠ 0 := sub_ne_zero.mpr (hinj.ne (mem_erase.mp hj).1)
  rw [show 1 - α i / α j = (α j - α i) / α j by field_simp [hα j]]
  exact div_ne_zero hsub (hα j)

/-- Algebraic equivalence between the reciprocal weight $P_i^{-1}$ and the classical
partial-fraction product $\prod_{j \neq i} \alpha_j / (\alpha_j - \alpha_i)$. -/
theorem inv_hypoWeight_eq_prod_div {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (hinj : Function.Injective α)
    (i : ι) : (hypoWeight α i)⁻¹ = ∏ j ∈ univ.erase i, α j / (α j - α i) := by
  rw [hypoWeight_def, ← prod_inv_distrib]
  refine prod_congr rfl fun j hj ↦ ?_
  have hsub : α j - α i ≠ 0 := sub_ne_zero.mpr (hinj.ne (mem_erase.mp hj).1)
  field_simp [hα j, hsub]

/-- **Theorem 1 (`\label{difexp}`)**: For pairwise distinct positive rates $\alpha$, the
hypoexponential density on $(0, \infty)$ equals $\sum_{i} f_{X_i}(t) / P_i$, where
$f_{X_i}(t) = \alpha_i e^{-\alpha_i t}$ is the rate-$\alpha_i$ exponential density. -/
theorem hypoexponentialPDFReal_eq_sum_div_hypoWeight {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) {t : ℝ} (ht : 0 < t) :
    TauCeti.Probability.hypoexponentialPDFReal α t =
      ∑ i, exponentialPDFReal (α i) t / hypoWeight α i := by
  rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective hα hinj ht]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold exponentialPDFReal
  rw [gammaPDFReal, ite_eq_left ht.le, div_eq_mul_inv,
    inv_hypoWeight_eq_prod_div (fun j ↦ (hα j).ne') hinj i]
  simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]

/-- Almost-everywhere equality between the hypoexponential density and the linear combination
$\sum_i P_i^{-1} f_{X_i}(t)$ on $\mathbb{R}$. -/
theorem hypoexponentialPDFReal_ae_eq_sum_inv_mul {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) :
    TauCeti.Probability.hypoexponentialPDFReal α =ᵐ[volume]
      fun t ↦ ∑ i, (hypoWeight α i)⁻¹ * exponentialPDFReal (α i) t := by
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [TauCeti.Probability.hypoexponentialPDFReal_of_nonpos α ht.le]
    symm; refine sum_eq_zero fun i _ ↦ ?_
    unfold exponentialPDFReal; simp [gammaPDFReal, not_le.mpr ht]
  · rw [hypoexponentialPDFReal_eq_sum_div_hypoWeight hα hinj ht]
    exact sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv, mul_comm]

private lemma integral_finset_sum_real {κ : Type*} (s : Finset κ) (g : κ → ℝ → ℝ)
    (hg : ∀ i ∈ s, Integrable (g i)) :
    Integrable (fun t ↦ ∑ i ∈ s, g i t) ∧ ∫ t, ∑ i ∈ s, g i t = ∑ i ∈ s, ∫ t, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rcases ih fun i hi ↦ hg i (mem_insert_of_mem hi) with ⟨hint, heq⟩
    have ha_int := hg a (mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hint, by rw [integral_add ha_int hint, heq]⟩

/-- The reciprocal partial-fraction weights $P_i^{-1}$ sum to $1$ for any nonempty family of
pairwise distinct positive rates. -/
theorem sum_inv_hypoWeight_eq_one [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) :
    ∑ i, (hypoWeight α i)⁻¹ = 1 := by
  have hint_exp (i : ι) : Integrable (exponentialPDFReal (α i)) := by
    let _ := isProbabilityMeasure_expMeasure (hα i)
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (expMeasure (α i)) := integrable_const 1
    rw [TauCeti.Probability.integrable_expMeasure_iff (hα i)] at h1
    simpa only [smul_eq_mul, mul_one] using h1
  have htot_exp (i : ι) : ∫ t, exponentialPDFReal (α i) t = 1 := by
    let _ := isProbabilityMeasure_expMeasure (hα i)
    have h1 : ∫ _ : ℝ, (1 : ℝ) ∂expMeasure (α i) = 1 := by simp
    rw [TauCeti.Probability.integral_expMeasure_eq (hα i)] at h1
    simpa only [smul_eq_mul, mul_one] using h1
  have h1 := TauCeti.Probability.integral_hypoexponentialPDFReal_eq_one hα
  rw [integral_congr_ae (hypoexponentialPDFReal_ae_eq_sum_inv_mul hα hinj),
    (integral_finset_sum_real univ _ fun i _ ↦ (hint_exp i).const_mul _).2] at h1
  simpa only [integral_const_mul, htot_exp, mul_one] using h1

/-- **Theorem 1 (`\label{difexp}`, random-variable form)**: The sum $S_n = \sum_i X_i$ of
independent exponential variables with distinct positive rates $\alpha_i$ has law
`hypoexponentialMeasure α`, possesses a Lebesgue density (`HasPDF`), and its density agrees
almost everywhere with `ENNReal.ofReal (∑ i, exponentialPDFReal (α i) t / hypoWeight α i)`. -/
theorem hypoexponential_sum_hasPDF_and_formula [Nonempty ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hinj : Function.Injective α) (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (expMeasure (α i)) P) :
    HasPDF (fun ω ↦ ∑ i, X i ω) P ∧
      pdf (fun ω ↦ ∑ i, X i ω) P =ᵐ[volume]
        fun t ↦ ENNReal.ofReal (∑ i, exponentialPDFReal (α i) t / hypoWeight α i) := by
  have hsum := hindep.hasLaw_sum_hypoexponentialMeasure hX
  refine ⟨TauCeti.Probability.hasPDF_of_hasLaw_hypoexponentialMeasure hsum, ?_⟩
  filter_upwards [TauCeti.Probability.pdf_eq_hypoexponentialPDF_of_hasLaw_hypoexponentialMeasure
    hsum, hypoexponentialPDFReal_ae_eq_sum_inv_mul hα hinj] with t ht1 ht2
  rw [ht1, TauCeti.Probability.hypoexponentialPDF_eq_ofReal, ht2]
  congr 1; exact sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv, mul_comm]

end Hypoexponential

/-! ### Section 2.2: The Six Base Distributions -/

section BaseWeibull

/-- **Definition 1 (3-parameter Weibull)**: Real-valued shifted Weibull PDF
$f(t) = \frac{\lambda}{k} \left(\frac{t - \gamma}{k}\right)^{\lambda - 1}
\exp\!\left(-\left(\frac{t - \gamma}{k}\right)^\lambda\right)$ for $t > \gamma$, and $0$ for
$t \le \gamma$. -/
def weibull3PDFReal (shape scale loc t : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal shape scale (t - loc)

/-- **Definition 1 (3-parameter Weibull)**: Explicit formula of `weibull3PDFReal` for
`loc < t`. -/
theorem weibull3PDFReal_of_gt {shape scale loc t : ℝ} (hshape : 0 < shape) (hscale : 0 < scale)
    (ht : loc < t) :
    weibull3PDFReal shape scale loc t =
      (shape / scale) * ((t - loc) / scale) ^ (shape - 1) *
        Real.exp (-(((t - loc) / scale) ^ shape)) :=
  TauCeti.Probability.weibullPDFReal_of_pos hshape hscale (sub_pos.mpr ht)

/-- **Definition 1 (3-parameter Weibull)**: Translating `weibullMeasure shape scale` by `loc`
yields Lebesgue measure with density `weibull3PDFReal shape scale loc`. -/
theorem weibullMeasure_map_add_eq_withDensity (shape scale loc : ℝ) :
    (TauCeti.Probability.weibullMeasure shape scale).map (fun x ↦ x + loc) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (weibull3PDFReal shape scale loc t)) := by
  rw [TauCeti.Probability.weibullMeasure_def, Measure.map_add_right_withDensity]
  simp_rw [TauCeti.Probability.weibullPDF_eq_ofReal, weibull3PDFReal]

/-- **Definition 1 (Weibull)**: CDF of `weibullMeasure shape scale` for `0 < t`. -/
theorem cdf_weibull_eq {shape scale t : ℝ} (hshape : 0 < shape) (hscale : 0 < scale) (ht : 0 < t) :
    cdf (TauCeti.Probability.weibullMeasure shape scale) t =
      1 - Real.exp (-(t / scale) ^ shape) := by
  rw [TauCeti.Probability.cdf_weibullMeasure_eq hshape hscale t, ite_eq_right (not_le.mpr ht)]

/-- **Definition 1 (Weibull)**: Reliability function
$R(t) = 1 - F(t) = e^{-(t / \mathrm{scale})^{\mathrm{shape}}}$. -/
theorem survivalFun_weibull_eq {shape scale t : ℝ}
    (hshape : 0 < shape) (hscale : 0 < scale) (ht : 0 < t) :
    survivalFun (TauCeti.Probability.weibullMeasure shape scale) t =
      Real.exp (-(t / scale) ^ shape) := by
  rw [survivalFun_def, cdf_weibull_eq hshape hscale ht]; ring

/-- **Definition 1 (Weibull)**: Hazard rate function $h(t) = f(t) / R(t)$. -/
theorem hazard_weibull_eq {shape scale t : ℝ}
    (hshape : 0 < shape) (hscale : 0 < scale) (ht : 0 < t) :
    TauCeti.Probability.weibullPDFReal shape scale t /
      survivalFun (TauCeti.Probability.weibullMeasure shape scale) t =
        (shape / scale) * (t / scale) ^ (shape - 1) := by
  rw [survivalFun_def]; exact TauCeti.Probability.weibullPDFReal_div_one_sub_cdf hshape hscale ht

/-- **Definition 1 (Weibull)**: $n$-th raw moment
$E[X^n] = \mathrm{scale}^n \Gamma(1 + n / \mathrm{shape})$. -/
theorem moment_weibull_eq {shape scale : ℝ} (hshape : 0 < shape) (hscale : 0 < scale) (n : ℕ) :
    ∫ x, x ^ n ∂TauCeti.Probability.weibullMeasure shape scale =
      scale ^ n * Real.Gamma (1 + (n : ℝ) / shape) :=
  TauCeti.Probability.integral_pow_weibullMeasure hshape hscale n

/-- **Definition 1 (Weibull)**: Moment generating function
$\Phi(t) = \sum_{n=0}^\infty \frac{t^n \mathrm{scale}^n}{n!} \Gamma(1 + n / \mathrm{shape})$
for $\mathrm{shape} > 1$. -/
theorem mgf_weibull_eq {shape scale : ℝ} (hshape : 1 < shape) (hscale : 0 < scale) (t : ℝ) :
    mgf id (TauCeti.Probability.weibullMeasure shape scale) t =
      ∑' n : ℕ, (t ^ n * scale ^ n / (n.factorial : ℝ)) * Real.Gamma (1 + (n : ℝ) / shape) := by
  rw [TauCeti.Probability.mgf_id_weibullMeasure_of_one_lt hshape hscale t]
  exact tsum_congr fun n ↦ by rw [mul_pow]; ring

end BaseWeibull

section BaseFrechet

/-- **Definition 2 (3-parameter Fréchet)**: Real-valued shifted Fréchet PDF
$f(t) = \frac{k}{\lambda} \left(\frac{t - \gamma}{\lambda}\right)^{-1 - k}
\exp\!\left(-\left(\frac{t - \gamma}{\lambda}\right)^{-k}\right)$ for $t > \gamma$, and $0$ for
$t \le \gamma$. -/
def frechet3PDFReal (k lam loc t : ℝ) : ℝ :=
  frechetPDFReal k lam (t - loc)

/-- **Definition 2 (3-parameter Fréchet)**: Explicit formula of `frechet3PDFReal` for
`loc < t`. -/
theorem frechet3PDFReal_of_gt {k lam loc t : ℝ} (hk : 0 < k) (hlam : 0 < lam) (ht : loc < t) :
    frechet3PDFReal k lam loc t =
      (k / lam) * ((t - loc) / lam) ^ (-1 - k) * Real.exp (-(((t - loc) / lam) ^ (-k))) := by
  rw [frechet3PDFReal, frechetPDFReal_of_pos hk hlam (sub_pos.mpr ht)]
  have hexp : -k - 1 = -1 - k := by ring
  rw [hexp]

/-- **Definition 2 (3-parameter Fréchet)**: Translating `frechetScaleMeasure k lam` by `loc`
yields Lebesgue measure with density `frechet3PDFReal k lam loc`. -/
theorem frechetScaleMeasure_map_add_eq_withDensity (k lam loc : ℝ) :
    (frechetScaleMeasure k lam).map (fun x ↦ x + loc) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (frechet3PDFReal k lam loc t)) := by
  rw [frechetScaleMeasure_def, Measure.map_add_right_withDensity]
  simp_rw [frechetPDF_eq_ofReal, frechet3PDFReal]

/-- **Definition 2 (Fréchet)**: CDF of `frechetScaleMeasure k lam` for `0 < t`. -/
theorem cdf_frechet_eq {k lam t : ℝ} (hk : 0 < k) (hlam : 0 < lam) (ht : 0 < t) :
    cdf (frechetScaleMeasure k lam) t = Real.exp (-(t / lam) ^ (-k)) :=
  cdf_frechetScaleMeasure_of_pos hk hlam ht

/-- **Definition 2 (Fréchet)**: Reliability function
$R(t) = 1 - e^{-(t / \lambda)^{-k}}$ for `0 < t`. -/
theorem survivalFun_frechet_eq {k lam t : ℝ} (hk : 0 < k) (hlam : 0 < lam) (ht : 0 < t) :
    survivalFun (frechetScaleMeasure k lam) t = 1 - Real.exp (-(t / lam) ^ (-k)) := by
  rw [survivalFun_def, cdf_frechet_eq hk hlam ht]

/-- **Definition 2 (Fréchet)**: $n$-th raw moment
$E[X^n] = \lambda^n \Gamma(1 - n / k)$ for $n < k$. -/
theorem moment_frechet_eq {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) {n : ℕ} (hnk : (n : ℝ) < k) :
    ∫ x, x ^ n ∂frechetScaleMeasure k lam = lam ^ n * Real.Gamma (1 - (n : ℝ) / k) := by
  rw [frechetScaleMeasure_eq_map_inv_weibullMeasure hk hlam,
    integral_map measurable_inv.aemeasurable (by fun_prop)]
  have hae : (fun x : ℝ ↦ (x⁻¹) ^ n) =ᵐ[TauCeti.Probability.weibullMeasure k lam⁻¹]
      fun x : ℝ ↦ x ^ (-(n : ℝ)) := by
    filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure k lam⁻¹] with x hx
    rw [← rpow_natCast, inv_rpow hx.le, rpow_neg hx.le]
  rw [integral_congr_ae hae,
    TauCeti.Probability.integral_rpow_weibullMeasure hk (inv_pos.mpr hlam) (by linarith),
    inv_rpow hlam.le, rpow_neg hlam.le, inv_inv, rpow_natCast, sub_eq_add_neg, neg_div]

/-- **Definition 2 (Fréchet)**: The moment generating function does not exist for any `t > 0`,
because the heavy right tail $x^{-1 - k}$ makes $e^{t x}$ non-integrable. -/
theorem not_integrable_exp_mul_frechet_of_pos {k lam t : ℝ}
    (hk : 0 < k) (hlam : 0 < lam) (ht : 0 < t) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (frechetScaleMeasure k lam) := by
  intro hint
  rw [integrable_frechetScaleMeasure_iff] at hint
  set m : ℕ := ⌈k⌉₊ + 2
  set c : ℝ := (k / lam) * Real.exp (-1) * ((t * lam) ^ m / (m.factorial : ℝ))
  have hc : 0 < c := by positivity
  have hm_ge : k + 1 ≤ (m : ℝ) := by
    have := Nat.le_ceil k; simp only [m, Nat.cast_add, Nat.cast_ofNat]; linarith
  have hconst : IntegrableOn (fun _ : ℝ ↦ c) (Ioi lam) volume := by
    refine hint.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hlam.trans hx
    have hu_ge : 1 ≤ x / lam := (one_le_div hlam).mpr hx.le
    have hu_pos : 0 < x / lam := by positivity
    rw [Real.norm_of_nonneg hc.le, smul_eq_mul, frechetPDFReal_of_pos hk hlam hx_pos]
    have hexp1 : Real.exp (-1) ≤ Real.exp (-(x / lam) ^ (-k)) :=
      Real.exp_le_exp.mpr (neg_le_neg (by
        rw [rpow_neg hu_pos.le]; exact inv_le_one_of_one_le₀ (one_le_rpow hu_ge hk.le)))
    have hexp2 := Real.pow_div_factorial_le_exp (t * x) (by positivity) m
    have htx : (t * x) ^ m = (t * lam) ^ m * (x / lam) ^ (m : ℝ) := by
      rw [rpow_natCast, ← mul_pow, mul_assoc, mul_div_cancel₀ _ hlam.ne']
    have hpow : 1 ≤ (x / lam) ^ (-k - 1) * (x / lam) ^ (m : ℝ) := by
      rw [← rpow_add hu_pos]; exact one_le_rpow hu_ge (by linarith)
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * ((x / lam) ^ (-k - 1) * (x / lam) ^ (m : ℝ)) := mul_le_mul_of_nonneg_left hpow hc.le
      _ = (k / lam) * (x / lam) ^ (-k - 1) * Real.exp (-1) * ((t * x) ^ m / (m.factorial : ℝ)) := by
          simp only [c, htx]; ring
      _ ≤ _ := by gcongr
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hfin
  · exact hc.ne' (eNorm_eq_zero.mp h0)
  · simp [Real.volume_Ioi] at hfin

end BaseFrechet

section BasePareto

/-- **Definition 3 (Pareto)**: CDF of `paretoMeasure lam k` for `lam ≤ t`. -/
theorem cdf_pareto_eq {lam k t : ℝ} (hlam : 0 < lam) (hk : 0 < k) (ht : lam ≤ t) :
    cdf (paretoMeasure lam k) t = 1 - (lam / t) ^ k := by
  rw [TauCeti.Probability.cdf_paretoMeasure_eq hlam hk t, ite_eq_right (not_lt.mpr ht)]

/-- **Definition 3 (Pareto)**: Reliability function $R(t) = (\lambda / t)^k$ for `lam ≤ t`. -/
theorem survivalFun_pareto_eq {lam k t : ℝ} (hlam : 0 < lam) (hk : 0 < k) (ht : lam ≤ t) :
    survivalFun (paretoMeasure lam k) t = (lam / t) ^ k := by
  rw [survivalFun_def, cdf_pareto_eq hlam hk ht]; ring

/-- **Definition 3 (Pareto)**: $n$-th raw moment $E[X^n] = \lambda^n \frac{k}{k - n}$
for $n < k$. -/
theorem moment_pareto_eq {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) {n : ℕ} (hnk : (n : ℝ) < k) :
    ∫ x, x ^ n ∂paretoMeasure lam k = lam ^ n * (k / (k - n)) := by
  have h := TauCeti.Probability.integral_rpow_paretoMeasure hlam hk hnk
  simp only [rpow_natCast] at h; rw [h]; ring

/-- **Definition 3 (Pareto)**: The moment generating function does not exist for any `t > 0`. -/
theorem not_integrable_exp_mul_pareto_of_pos {lam k t : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) (ht : 0 < t) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (paretoMeasure lam k) := by
  rw [TauCeti.Probability.integrable_exp_mul_id_paretoMeasure_iff hlam hk]
  exact not_le.mpr ht

/-- **Definition 3 (Pareto)**: Moment generating function
$\Phi(t) = k (-\lambda t)^k \Gamma(-k, -\lambda t)$ for $t < 0$. -/
theorem mgf_pareto_eq {lam k t : ℝ} (hlam : 0 < lam) (hk : 0 < k) (ht : t < 0) :
    mgf id (paretoMeasure lam k) t =
      k * (-(lam * t)) ^ k * Real.upperIncompleteGamma (-k) (-(lam * t)) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  rw [mgf, TauCeti.Probability.integral_paretoMeasure_eq hlam.le hk.le]
  simp_rw [id_eq, smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici lam) fun x hx ↦ by
        rw [paretoPDFReal, ite_eq_right (by simpa [Set.mem_Ici] using hx), zero_mul],
      integral_Ici_eq_integral_Ioi]
  have hsub : ∫ x in Ioi lam, paretoPDFReal lam k x * Real.exp (t * x) =
      (k * lam ^ k) * ∫ x in Ioi lam, x ^ (-k - 1) * Real.exp (-((-t) * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [paretoPDFReal, ite_eq_left (le_of_lt hx), show -(k + 1) = -k - 1 by ring,
      neg_mul, neg_neg, mul_assoc]
  rw [hsub, Real.integral_Ioi_rpow_mul_exp_neg_mul (-k) hnt hlam.le, neg_neg,
    show -t * lam = -(lam * t) by ring, ← mul_assoc, mul_assoc k, ← mul_rpow hlam.le hnt.le,
    show lam * -t = -(lam * t) by ring]

end BasePareto

section BasePower

/-- **Definition 4 (Power)**: Real-valued PDF $f(t) = \lambda k^\lambda t^{\lambda - 1}$ on
$(0, 1/k)$ and $0$ otherwise. -/
def powerPDFReal (k lam t : ℝ) : ℝ :=
  if 0 < k ∧ 0 < lam ∧ 0 < t ∧ t < 1 / k then
    lam * k ^ lam * t ^ (lam - 1)
  else 0

/-- Extended nonnegative Power PDF. -/
def powerPDF (k lam t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (powerPDFReal k lam t)

/-- The Power distribution measure on `ℝ` with domain parameter `k > 0` (supported on `(0, 1/k)`)
and shape parameter `lam > 0`. -/
def powerMeasure (k lam : ℝ) : Measure ℝ :=
  volume.withDensity (powerPDF k lam)

/-- On $(0, 1/k)$ at positive parameters, `powerPDFReal k lam t` takes its explicit formula. -/
theorem powerPDFReal_of_mem {k lam t : ℝ} (hk : 0 < k) (hlam : 0 < lam)
    (ht0 : 0 < t) (htk : t < 1 / k) :
    powerPDFReal k lam t = lam * k ^ lam * t ^ (lam - 1) := by
  rw [powerPDFReal, ite_eq_left ⟨hk, hlam, ht0, htk⟩]

/-- Outside $(0, 1/k)$, `powerPDFReal k lam t` vanishes. -/
theorem powerPDFReal_of_not_mem {k lam t : ℝ} (h : ¬ (0 < k ∧ 0 < lam ∧ 0 < t ∧ t < 1 / k)) :
    powerPDFReal k lam t = 0 := by
  rw [powerPDFReal, ite_eq_right h]

/-- `powerPDFReal` is everywhere nonnegative. -/
theorem powerPDFReal_nonneg (k lam t : ℝ) : 0 ≤ powerPDFReal k lam t := by
  rw [powerPDFReal]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg h.2.1.le (rpow_nonneg h.1.le _)) (rpow_nonneg h.2.2.1.le _)
  · exact le_rfl

/-- `powerPDFReal` is measurable. -/
@[fun_prop]
theorem measurable_powerPDFReal (k lam : ℝ) : Measurable (powerPDFReal k lam) := by
  unfold powerPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- `powerPDF` is measurable. -/
@[fun_prop]
theorem measurable_powerPDF (k lam : ℝ) : Measurable (powerPDF k lam) :=
  (measurable_powerPDFReal k lam).ennreal_ofReal

/-- Definite integral of `powerPDFReal k lam` over $(0, t]$ for $0 \le t \le 1/k$. -/
theorem integral_powerPDFReal_Ioc {k lam t : ℝ} (hk : 0 < k) (hlam : 0 < lam)
    (ht0 : 0 ≤ t) (htk : t ≤ 1 / k) :
    ∫ x in Ioc 0 t, powerPDFReal k lam x = (k * t) ^ lam := by
  rw [← intervalIntegral.integral_of_le ht0]
  have heq : ∫ x in (0 : ℝ)..t, powerPDFReal k lam x =
      ∫ x in (0 : ℝ)..t, (lam * k ^ lam) * x ^ (lam - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume.ae_ne 0).and (volume.ae_ne (1 / k))] with x ⟨hx0, hxk⟩ hx
    rw [uIoc_of_le ht0] at hx
    exact powerPDFReal_of_mem hk hlam (lt_of_le_of_ne hx.1.le hx0.symm)
      (lt_of_le_of_ne (hx.2.trans htk) hxk)
  rw [heq, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < lam - 1)), Real.zero_rpow (by linarith),
    show lam - 1 + 1 = lam by ring, sub_zero, mul_rpow hk.le ht0]
  field_simp [hlam.ne']

/-- `powerPDFReal k lam` integrates to $1$ on $\mathbb{R}$. -/
theorem integral_powerPDFReal_eq_one {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    ∫ x, powerPDFReal k lam x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 (1 / k))
      fun x hx ↦ powerPDFReal_of_not_mem fun h ↦ hx ⟨h.2.2.1, h.2.2.2.le⟩,
    integral_powerPDFReal_Ioc hk hlam (one_div_nonneg.mpr hk.le) le_rfl,
    mul_one_div_cancel hk.ne', Real.one_rpow]

/-- `powerPDFReal k lam` is Lebesgue integrable for all parameters. -/
theorem integrable_powerPDFReal (k lam : ℝ) : Integrable (powerPDFReal k lam) := by
  by_cases h : 0 < k ∧ 0 < lam
  · rcases h with ⟨hk, hlam⟩
    have hint : IntervalIntegrable (fun x ↦ (lam * k ^ lam) * x ^ (lam - 1)) volume 0 (1 / k) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < lam - 1)).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (one_div_nonneg.mpr hk.le)] at hint
    exact (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra hnot
      exact hx (powerPDFReal_of_not_mem fun h' ↦ hnot ⟨h'.2.2.1, h'.2.2.2⟩)).mp
      (hint.congr_fun (fun x hx ↦ (powerPDFReal_of_mem hk hlam hx.1 hx.2).symm) measurableSet_Ioo)
  · rw [show powerPDFReal k lam = fun _ ↦ 0 from
      funext fun x ↦ powerPDFReal_of_not_mem fun h' ↦ h ⟨h'.1, h'.2.1⟩]
    exact integrable_zero ℝ ℝ volume

/-- For positive parameters `k` and `lam`, `powerMeasure k lam` is a probability measure. -/
theorem isProbabilityMeasure_powerMeasure {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    IsProbabilityMeasure (powerMeasure k lam) where
  measure_univ := by
    rw [powerMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [powerPDF]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_powerPDFReal k lam)
        (ae_of_all _ (powerPDFReal_nonneg k lam)), integral_powerPDFReal_eq_one hk hlam,
      ENNReal.ofReal_one]

/-- **Definition 4 (Power)**: CDF of `powerMeasure k lam` is $0$ for $t \le 0$, $(kt)^\lambda$ for
$0 < t < 1/k$, and $1$ for $1/k \le t$. -/
theorem cdf_powerMeasure_eq {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) (t : ℝ) :
    cdf (powerMeasure k lam) t =
      if t ≤ 0 then 0 else if t < 1 / k then (k * t) ^ lam else 1 := by
  have hp := isProbabilityMeasure_powerMeasure hk hlam
  rw [cdf_eq_real, measureReal_def, powerMeasure, withDensity_apply _ measurableSet_Iic]
  simp_rw [powerPDF]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (powerPDFReal_nonneg k lam))
      (measurable_powerPDFReal k lam).aestronglyMeasurable]
  have hzero (b : ℝ) (hb : b ≤ 0) : ∫ x in Iic b, powerPDFReal k lam x = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun x hx ↦
      powerPDFReal_of_not_mem fun h ↦ not_lt.mpr (hx.trans hb) h.2.2.1)
  split_ifs with ht0 htk
  · exact hzero t ht0
  · have htpos : 0 < t := not_le.mp ht0
    rw [← Iic_union_Ioc_eq_Iic htpos.le, setIntegral_union (Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc (integrable_powerPDFReal k lam).integrableOn
        (integrable_powerPDFReal k lam).integrableOn,
      hzero 0 le_rfl, zero_add, integral_powerPDFReal_Ioc hk hlam htpos.le htk.le]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Iic t) fun x hx ↦
        powerPDFReal_of_not_mem fun h ↦ hx (h.2.2.2.le.trans (not_lt.mp htk)),
      integral_powerPDFReal_eq_one hk hlam]

/-- **Definition 4 (Power)**: Reliability function $R(t) = 1 - (kt)^\lambda$ for
$0 < t \le 1/k$. -/
theorem survivalFun_powerMeasure_eq {k lam t : ℝ} (hk : 0 < k) (hlam : 0 < lam)
    (ht0 : 0 < t) (htk : t ≤ 1 / k) :
    survivalFun (powerMeasure k lam) t = 1 - (k * t) ^ lam := by
  rw [survivalFun_def, cdf_powerMeasure_eq hk hlam t, ite_eq_right (not_le.mpr ht0)]
  rcases eq_or_lt_of_le htk with rfl | hlt
  · rw [ite_eq_right (lt_irrefl _), mul_one_div_cancel hk.ne', Real.one_rpow, sub_self]
  · rw [ite_eq_left hlt]

private lemma integral_powerMeasure_eq (k lam : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂powerMeasure k lam = ∫ x in Ioc 0 (1 / k), powerPDFReal k lam x * g x := by
  rw [show powerMeasure k lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (powerPDFReal k lam x) from rfl,
    TauCeti.Probability.integral_withDensity_ofReal (F := ℝ)
      (measurable_powerPDFReal k lam).aemeasurable (ae_of_all _ (powerPDFReal_nonneg k lam))]
  simp_rw [smul_eq_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 (1 / k)) fun x hx ↦ by
    rw [powerPDFReal_of_not_mem fun h ↦ hx ⟨h.2.2.1, h.2.2.2.le⟩, zero_mul]]

/-- **Definition 4 (Power)**: $n$-th raw moment $E[X^n] = k^{-n} \frac{\lambda}{n + \lambda}$. -/
theorem moment_power_eq {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) (n : ℕ) :
    ∫ x, x ^ n ∂powerMeasure k lam = k ^ (-(n : ℝ)) * (lam / ((n : ℝ) + lam)) := by
  rw [integral_powerMeasure_eq, ← intervalIntegral.integral_of_le (one_div_nonneg.mpr hk.le)]
  have heq : ∫ x in (0 : ℝ)..1 / k, powerPDFReal k lam x * x ^ n =
      ∫ x in (0 : ℝ)..1 / k, (lam * k ^ lam) * x ^ ((n : ℝ) + lam - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(volume.ae_ne 0).and (volume.ae_ne (1 / k))] with x ⟨hx0, hxk⟩ hx
    rw [uIoc_of_le (one_div_nonneg.mpr hk.le)] at hx
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1.le hx0.symm
    rw [powerPDFReal_of_mem hk hlam hx_pos (lt_of_le_of_ne hx.2 hxk), ← rpow_natCast, mul_assoc,
      ← rpow_add hx_pos, show lam - 1 + (n : ℝ) = (n : ℝ) + lam - 1 by ring]
  rw [heq, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < (n : ℝ) + lam - 1)),
    Real.zero_rpow (by linarith), sub_zero, show (n : ℝ) + lam - 1 + 1 = (n : ℝ) + lam by ring,
    one_div, inv_rpow hk.le, rpow_add hk, rpow_neg hk.le]
  field_simp [hk.ne', show (n : ℝ) + lam ≠ 0 by positivity]

/-- **Definition 4 (Power)**: Exponential moments $e^{t x}$ are integrable under `powerMeasure`
for every real `t`, because the distribution is supported on the bounded interval $(0, 1/k)$. -/
theorem integrable_exp_mul_powerMeasure {k lam : ℝ} (_hk : 0 < k) (_hlam : 0 < lam) (t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (powerMeasure k lam) := by
  rw [show powerMeasure k lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (powerPDFReal k lam x) from rfl,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_powerPDFReal k lam).aemeasurable (ae_of_all _ (powerPDFReal_nonneg k lam))]
  refine ((integrable_powerPDFReal k lam).const_mul (Real.exp (|t| / k))).mono'
    ((measurable_powerPDFReal k lam).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (powerPDFReal_nonneg k lam x) (Real.exp_pos _).le)]
  by_cases hx : 0 < x ∧ x < 1 / k
  · have htx : t * x ≤ |t| / k := by
      calc t * x ≤ |t| * x := mul_le_mul_of_nonneg_right (le_abs_self t) hx.1.le
        _ ≤ |t| * (1 / k) := mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg t)
        _ = |t| / k := by ring
    rw [mul_comm (Real.exp (|t| / k))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htx) (powerPDFReal_nonneg k lam x)
  · rw [powerPDFReal_of_not_mem fun h ↦ hx ⟨h.2.2.1, h.2.2.2⟩, zero_mul, mul_zero]

/-- **Definition 4 (Power)**: Moment generating function
$\Phi(t) = \frac{-\lambda k^\lambda}{(-t)^\lambda}
(\Gamma(\lambda, -t/k) - \Gamma(\lambda))$ for $t < 0$. -/
theorem mgf_power_eq {k lam t : ℝ} (hk : 0 < k) (hlam : 0 < lam) (ht : t < 0) :
    mgf id (powerMeasure k lam) t =
      (-(lam * k ^ lam) / (-t) ^ lam) *
        (Real.upperIncompleteGamma lam (-t / k) - Real.Gamma lam) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  have hint0 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hlam hnt le_rfl
  have h0 := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hlam hnt
  have h1 := Real.integral_Ioi_rpow_mul_exp_neg_mul lam hnt (one_div_nonneg.mpr hk.le)
  rw [show -t * (1 / k) = -t / k by ring] at h1
  rw [← Ioc_union_Ioi_eq_Ioi (one_div_nonneg.mpr hk.le),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint0.mono_set Ioc_subset_Ioi_self)
      (hint0.mono_set (Ioi_subset_Ioi (one_div_nonneg.mpr hk.le)))] at h0
  have hIoc : ∫ x in Ioc 0 (1 / k), powerPDFReal k lam x * Real.exp (t * x) =
      (lam * k ^ lam) * ∫ x in Ioc 0 (1 / k), x ^ (lam - 1) * Real.exp (-((-t) * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [volume.ae_ne (1 / k)] with x hxk hx
    rw [powerPDFReal_of_mem hk hlam hx.1 (lt_of_le_of_ne hx.2 hxk), mul_assoc, neg_mul, neg_neg]
  rw [mgf]; simp_rw [id_eq]
  rw [integral_powerMeasure_eq, hIoc,
    show ∫ x in Ioc 0 (1 / k), x ^ (lam - 1) * Real.exp (-((-t) * x)) =
      (-t) ^ (-lam) * Real.Gamma lam - (-t) ^ (-lam) * Real.upperIncompleteGamma lam (-t / k)
      by linarith, rpow_neg hnt.le]; ring

end BasePower

section BaseGumbelAndExtremeValue

/-- **Definition 5 (Minimum-convention Gumbel)**: Real-valued PDF
$f(t) = \frac{1}{\lambda} \exp\left(\frac{t - k}{\lambda} - e^{(t - k)/\lambda}\right)$
for $\lambda > 0$, and $0$ for $\lambda \le 0$. -/
def minGumbelPDFReal (k lam t : ℝ) : ℝ :=
  if 0 < lam then (1 / lam) * Real.exp ((t - k) / lam - Real.exp ((t - k) / lam)) else 0

/-- Definitional unfolding of `minGumbelPDFReal`. -/
theorem minGumbelPDFReal_def (k lam t : ℝ) :
    minGumbelPDFReal k lam t =
      if 0 < lam then
        (1 / lam) * Real.exp ((t - k) / lam - Real.exp ((t - k) / lam))
      else 0 := rfl

/-- Extended nonnegative minimum-convention Gumbel PDF. -/
def minGumbelPDF (k lam t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (minGumbelPDFReal k lam t)

/-- The minimum-convention Gumbel measure on `ℝ` with location `k` and scale `lam`, defined
canonically as the reflection `(TauCeti.Probability.gumbelMeasure (-k) lam).neg`. -/
def minGumbelMeasure (k lam : ℝ) : Measure ℝ :=
  (TauCeti.Probability.gumbelMeasure (-k) lam).neg

/-- Definitional unfolding of `minGumbelMeasure`. -/
theorem minGumbelMeasure_def (k lam : ℝ) :
    minGumbelMeasure k lam = (TauCeti.Probability.gumbelMeasure (-k) lam).neg := rfl

/-- `minGumbelPDFReal k lam t` equals `gumbelPDFReal (-k) lam (-t)`. -/
theorem minGumbelPDFReal_eq_gumbelPDFReal_neg (k lam t : ℝ) :
    minGumbelPDFReal k lam t = TauCeti.Probability.gumbelPDFReal (-k) lam (-t) := by
  by_cases hlam : 0 < lam
  · rw [minGumbelPDFReal, ite_eq_left hlam, TauCeti.Probability.gumbelPDFReal_of_pos hlam]
    have harg : -((-t - -k) / lam) = (t - k) / lam := by ring
    rw [harg, ← Real.exp_add, sub_eq_add_neg, one_div]; ring
  · rw [minGumbelPDFReal, ite_eq_right hlam,
      TauCeti.Probability.gumbelPDFReal_of_nonpos (not_lt.mp hlam)]

/-- `minGumbelPDFReal k lam` is measurable. -/
@[fun_prop]
theorem measurable_minGumbelPDFReal (k lam : ℝ) : Measurable (minGumbelPDFReal k lam) := by
  rw [show minGumbelPDFReal k lam = fun t ↦ TauCeti.Probability.gumbelPDFReal (-k) lam (-t) from
    funext (minGumbelPDFReal_eq_gumbelPDFReal_neg k lam)]
  exact (TauCeti.Probability.measurable_gumbelPDFReal (-k) lam).comp measurable_neg

/-- `minGumbelPDFReal` is everywhere nonnegative. -/
theorem minGumbelPDFReal_nonneg (k lam t : ℝ) : 0 ≤ minGumbelPDFReal k lam t := by
  rw [minGumbelPDFReal_eq_gumbelPDFReal_neg]
  exact TauCeti.Probability.gumbelPDFReal_nonneg (-k) lam (-t)

/-- `volume.withDensity (ENNReal.ofReal ∘ minGumbelPDFReal k lam)` equals
`minGumbelMeasure k lam`. -/
theorem withDensity_minGumbelPDFReal_eq (k lam : ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (minGumbelPDFReal k lam x)) =
      minGumbelMeasure k lam := by
  rw [minGumbelMeasure, Measure.neg_def, TauCeti.Probability.gumbelMeasure_eq_withDensity]
  change _ = (volume.withDensity (TauCeti.Probability.gumbelPDF (-k) lam)).map
    (MeasurableEquiv.neg ℝ)
  rw [MeasurableEquiv.map_withDensity]
  have hneg : Measure.map (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) = volume :=
    Measure.map_neg_eq_self volume
  rw [hneg]
  congr 1; funext x
  rw [TauCeti.Probability.gumbelPDF_eq_ofReal, minGumbelPDFReal_eq_gumbelPDFReal_neg]; rfl

/-- `minGumbelPDFReal k lam` is Lebesgue integrable for all parameters. -/
theorem integrable_minGumbelPDFReal (k lam : ℝ) : Integrable (minGumbelPDFReal k lam) := by
  rw [show minGumbelPDFReal k lam = fun t ↦ TauCeti.Probability.gumbelPDFReal (-k) lam (-t) from
    funext (minGumbelPDFReal_eq_gumbelPDFReal_neg k lam)]
  exact (TauCeti.Probability.integrable_gumbelPDFReal (-k) lam).comp_neg

/-- `minGumbelPDFReal k lam` integrates to $1$ for positive scale `lam`. -/
theorem integral_minGumbelPDFReal_eq_one {lam : ℝ} (hlam : 0 < lam) (k : ℝ) :
    ∫ x, minGumbelPDFReal k lam x = 1 := by
  simp_rw [minGumbelPDFReal_eq_gumbelPDFReal_neg]
  rw [MeasureTheory.integral_neg_eq_self (TauCeti.Probability.gumbelPDFReal (-k) lam) volume]
  exact TauCeti.Probability.integral_gumbelPDFReal_eq_one hlam (-k)

private lemma integrable_exp_mul_minGumbel_iff {lam : ℝ} (hlam : 0 < lam) (k t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (minGumbelMeasure k lam) ↔ -1 / lam < t := by
  rw [minGumbelMeasure, Measure.neg_def,
    integrable_map_measure (by fun_prop) measurable_neg.aemeasurable,
    show (fun x : ℝ ↦ Real.exp (t * x)) ∘ Neg.neg = fun x : ℝ ↦ Real.exp (-t * x) from
      funext fun x ↦ by simp only [Function.comp_apply, mul_neg, neg_mul],
    TauCeti.Probability.integrable_exp_mul_id_gumbelMeasure_iff hlam, neg_div]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exponential moments $e^{t x}$ are integrable under `minGumbelMeasure k lam` for
`-1 / lam < t`. -/
theorem integrable_exp_mul_minGumbelMeasure {lam : ℝ} (hlam : 0 < lam) (k t : ℝ)
    (ht : -1 / lam < t) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (minGumbelMeasure k lam) :=
  (integrable_exp_mul_minGumbel_iff hlam k t).2 ht

/-- **Definition 5 (Gumbel)**: Exponential moments $e^{t x}$ are not integrable under
`minGumbelMeasure k lam` when `t ≤ -1 / lam`. -/
theorem not_integrable_exp_mul_minGumbel_of_le {lam : ℝ} (hlam : 0 < lam) (k : ℝ) {t : ℝ}
    (ht : t ≤ -1 / lam) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (minGumbelMeasure k lam) := by
  rw [integrable_exp_mul_minGumbel_iff hlam k t]; exact not_lt.mpr ht

/-- For positive scale, `minGumbelMeasure k lam` is a probability measure. -/
theorem isProbabilityMeasure_minGumbelMeasure {lam : ℝ} (hlam : 0 < lam) (k : ℝ) :
    IsProbabilityMeasure (minGumbelMeasure k lam) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hlam (-k)
  rw [minGumbelMeasure, Measure.neg_def]; infer_instance

/-- **Definition 5 (Gumbel)**: CDF of `minGumbelMeasure k lam` is
$F(t) = 1 - \exp(-e^{(t - k)/\lambda})$. -/
theorem cdf_minGumbel_eq {lam : ℝ} (hlam : 0 < lam) (k t : ℝ) :
    cdf (minGumbelMeasure k lam) t = 1 - Real.exp (-Real.exp ((t - k) / lam)) := by
  rw [minGumbelMeasure, TauCeti.Probability.cdf_neg_gumbelMeasure_eq hlam (-k) t]; ring_nf

/-- **Definition 5 (Gumbel)**: Reliability function $R(t) = \exp(-e^{(t - k)/\lambda})$. -/
theorem survivalFun_minGumbel_eq {lam : ℝ} (hlam : 0 < lam) (k t : ℝ) :
    survivalFun (minGumbelMeasure k lam) t = Real.exp (-Real.exp ((t - k) / lam)) := by
  rw [survivalFun_def, cdf_minGumbel_eq hlam k t]; ring

/-- **Definition 5 (Gumbel)**: MGF $\Phi(t) = \Gamma(1 + \lambda t) e^{k t}$
for $-1/\lambda < t$. -/
theorem mgf_minGumbel_eq {lam : ℝ} (hlam : 0 < lam) (k t : ℝ) (ht : -1 / lam < t) :
    mgf id (minGumbelMeasure k lam) t = Real.Gamma (1 + lam * t) * Real.exp (k * t) := by
  have hneg_t : -t < 1 / lam := by rw [neg_div] at ht; linarith
  rw [mgf, minGumbelMeasure, Measure.neg_def,
    integral_map measurable_neg.aemeasurable (by fun_prop),
    show (fun x : ℝ ↦ Real.exp (t * id (-x))) = fun x : ℝ ↦ Real.exp (-t * id x) from
      funext fun x ↦ by simp only [id_eq]; ring_nf,
    ← mgf, TauCeti.Probability.mgf_id_gumbelMeasure hlam hneg_t,
    show -k * -t = k * t by ring, show 1 - lam * -t = 1 + lam * t by ring, mul_comm]

/-- **Definition 5 (Gumbel)**: $n$-th raw moment integral representation. -/
theorem moment_minGumbel_eq (k lam : ℝ) (n : ℕ) :
    ∫ t, t ^ n ∂minGumbelMeasure k lam = ∫ t, t ^ n * minGumbelPDFReal k lam t := by
  rw [← withDensity_minGumbelPDFReal_eq, TauCeti.Probability.integral_withDensity_ofReal
      (F := ℝ) (measurable_minGumbelPDFReal k lam).aemeasurable
      (ae_of_all _ (minGumbelPDFReal_nonneg k lam))]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [smul_eq_mul, mul_comm])

private lemma integrable_pow_of_integrable_exp {μ : Measure ℝ} {ε : ℝ} (hε : 0 < ε)
    (hpos : Integrable (fun x : ℝ ↦ Real.exp (ε * x)) μ)
    (hneg : Integrable (fun x : ℝ ↦ Real.exp (-ε * x)) μ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ := by
  refine ((hpos.add hneg).const_mul ((n.factorial : ℝ) / ε ^ n)).mono' (by fun_prop) ?_
  filter_upwards with x
  have hexp_abs : Real.exp (ε * |x|) ≤ Real.exp (ε * x) + Real.exp (-ε * x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_pow, Pi.add_apply]
  calc |x| ^ n = (ε * |x|) ^ n / (n.factorial : ℝ) * ((n.factorial : ℝ) / ε ^ n) := by
        rw [mul_pow]; field_simp [hε.ne']
    _ ≤ (n.factorial : ℝ) / ε ^ n * Real.exp (ε * |x|) := by
        rw [mul_comm]; gcongr; exact Real.pow_div_factorial_le_exp (ε * |x|) (by positivity) n
    _ ≤ (n.factorial : ℝ) / ε ^ n * (Real.exp (ε * x) + Real.exp (-ε * x)) := by gcongr

/-- **Definition 5 (Gumbel)**: All polynomial moments $x^n$ are integrable under
`minGumbelMeasure k lam` for `0 < lam`. -/
theorem integrable_pow_minGumbelMeasure {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (minGumbelMeasure k lam) := by
  have hε : 0 < 1 / (2 * lam) := by positivity
  have hlt : 1 / (2 * lam) < 1 / lam := one_div_lt_one_div_of_lt hlam (by linarith)
  exact integrable_pow_of_integrable_exp hε
    (integrable_exp_mul_minGumbelMeasure hlam k _ (by rw [neg_div]; linarith))
    (integrable_exp_mul_minGumbelMeasure hlam k _ (by rw [neg_div]; linarith)) n

/-- **Definition 6 (Extreme Value / Maximum Gumbel)**: CDF of `gumbelMeasure k lam` is
$F(t) = \exp(-e^{-(t - k)/\lambda})$. -/
theorem cdf_extremeValue_eq {lam : ℝ} (hlam : 0 < lam) (k t : ℝ) :
    cdf (TauCeti.Probability.gumbelMeasure k lam) t =
      Real.exp (-Real.exp (-((t - k) / lam))) :=
  TauCeti.Probability.cdf_gumbelMeasure_eq hlam k t

/-- **Definition 6 (Extreme Value)**: Reliability function
$R(t) = 1 - \exp(-e^{-(t - k)/\lambda})$. -/
theorem survivalFun_extremeValue_eq {lam : ℝ} (hlam : 0 < lam) (k t : ℝ) :
    survivalFun (TauCeti.Probability.gumbelMeasure k lam) t =
      1 - Real.exp (-Real.exp (-((t - k) / lam))) := by
  rw [survivalFun_def, cdf_extremeValue_eq hlam k t]

private lemma gumbelMeasure_eq_withDensity_ofReal (k lam : ℝ) :
    TauCeti.Probability.gumbelMeasure k lam =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.gumbelPDFReal k lam x) := by
  rw [TauCeti.Probability.gumbelMeasure_eq_withDensity]; congr 1
  exact funext (TauCeti.Probability.gumbelPDF_eq_ofReal k lam)

/-- **Definition 6 (Extreme Value)**: MGF $\Phi(t) = e^{kt} \Gamma(1 - \lambda t)$ for
$t < 1 / \lambda$, together with its integral formula. -/
theorem mgf_extremeValue_eq {lam : ℝ} (hlam : 0 < lam) (k t : ℝ) (ht : t < 1 / lam) :
    mgf id (TauCeti.Probability.gumbelMeasure k lam) t =
      Real.exp (k * t) * Real.Gamma (1 - lam * t) ∧
      mgf id (TauCeti.Probability.gumbelMeasure k lam) t =
        ∫ x, Real.exp (x * t) * TauCeti.Probability.gumbelPDFReal k lam x := by
  refine ⟨TauCeti.Probability.mgf_id_gumbelMeasure hlam ht, ?_⟩
  rw [mgf, gumbelMeasure_eq_withDensity_ofReal, TauCeti.Probability.integral_withDensity_ofReal
    (F := ℝ) (TauCeti.Probability.measurable_gumbelPDFReal k lam).aemeasurable
    (ae_of_all _ (TauCeti.Probability.gumbelPDFReal_nonneg k lam))]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [id_eq, smul_eq_mul]; ring_nf)

/-- **Definition 6 (Extreme Value)**: $n$-th raw moment integral representation. -/
theorem moment_extremeValue_eq (k lam : ℝ) (n : ℕ) :
    ∫ t, t ^ n ∂TauCeti.Probability.gumbelMeasure k lam =
      ∫ t, t ^ n * TauCeti.Probability.gumbelPDFReal k lam t := by
  rw [gumbelMeasure_eq_withDensity_ofReal, TauCeti.Probability.integral_withDensity_ofReal
    (F := ℝ) (TauCeti.Probability.measurable_gumbelPDFReal k lam).aemeasurable
    (ae_of_all _ (TauCeti.Probability.gumbelPDFReal_nonneg k lam))]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [smul_eq_mul, mul_comm])

/-- **Definition 6 (Extreme Value)**: All polynomial moments $x^n$ are integrable under
`TauCeti.Probability.gumbelMeasure k lam` for `0 < lam`. -/
theorem integrable_pow_gumbelMeasure {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (TauCeti.Probability.gumbelMeasure k lam) := by
  have hε : 0 < 1 / (2 * lam) := by positivity
  have hlt : 1 / (2 * lam) < 1 / lam := one_div_lt_one_div_of_lt hlam (by linarith)
  exact integrable_pow_of_integrable_exp hε
    ((TauCeti.Probability.integrable_exp_mul_id_gumbelMeasure_iff hlam).2 hlt)
    ((TauCeti.Probability.integrable_exp_mul_id_gumbelMeasure_iff hlam).2
      (by have : 0 < 1 / lam := one_div_pos.mpr hlam; linarith)) n

end BaseGumbelAndExtremeValue

end Papers.arxiv_2211_06585
