module

public import Papers.arxiv_2211_06585.BaseDistributions
public import Papers.arxiv_2211_06585.MixedTG

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The New Mixed Hypoexponential-G Family: MHP, MHG, and MHE

Formalizes Sections 5.4–5.6 of Therar Kadri and Amina Halat, *"The New Mixed Hypoexponential-G
Family"* (`arXiv:2211.06585v1`), constructing the Mixed Hypoexponential Power (`MHP`), Mixed
Hypoexponential Gumbel (`MHG`), and Mixed Hypoexponential Extreme Value (`MHE`) distributions as
change-of-variables pushforwards of `TauCeti.Probability.hypoexponentialMeasure` and deriving
their PDFs, transformed partial-fraction weights, density nonnegativity, probability-measure
instances, CDFs, reliability functions, hazard rates, raw moments, and moment generating
functions:

1. **Mixed Hypoexponential Power (`MHP`, Section 5.4)**:
   $Y_i = c e^{-X_i} \sim \mathrm{Power}(k, \lambda_i)$ with $k = 1/c$, $\lambda_i = \alpha_i$,
   and $PP_i = \prod_{j \neq i} (1 - \lambda_i / \lambda_j)$.
2. **Mixed Hypoexponential Gumbel (`MHG`, Section 5.5)**:
   $Y_i = c \ln X_i \sim \mathrm{MinGumbel}(k_i, \lambda)$ with $\lambda = c > 0$,
   $k_i = -c \ln \alpha_i$, and $PG_i = \prod_{j \neq i} (1 - e^{(-k_i + k_j)/\lambda})$.
3. **Mixed Hypoexponential Extreme Value (`MHE`, Section 5.6)**:
   $Y_i = c \ln X_i \sim \mathrm{Gumbel}(k_i, \lambda)$ with $\lambda = -c > 0$ ($c < 0$),
   $k_i = -c \ln \alpha_i$, and $PE_i = \prod_{j \neq i} (1 - e^{(k_i - k_j)/\lambda})$.

## Main declarations

* `mhpWeight`, `mhpPDFReal`, `mhpMeasure`, `pushforward_expPDFReal_mul_exp_neg`,
  `hypoexponentialMeasure_map_mul_exp_neg_eq_mhpMeasure`, `mhpPDFReal_nonneg`,
  `isProbabilityMeasure_mhpMeasure`, `cdf_mhpMeasure`, `survivalFun_mhpMeasure`,
  `hazard_mhpMeasure`, `moment_mhpMeasure`, `mgf_mhpMeasure`,
  `mgf_mhpMeasure_eq_upperIncompleteGamma`.
* `mhgWeight`, `mhgWeight_eq_hypoWeight`, `mhgPDFReal`, `mhgMeasure`,
  `pushforward_expPDFReal_mul_log_pos`, `hypoexponentialMeasure_map_mul_log_pos_eq_mhgMeasure`,
  `mhgPDFReal_nonneg`, `isProbabilityMeasure_mhgMeasure`, `cdf_mhgMeasure`,
  `survivalFun_mhgMeasure`, `hazard_mhgMeasure`, `moment_mhgMeasure`, `mgf_mhgMeasure`.
* `mheWeight`, `mheWeight_eq_hypoWeight`, `mhePDFReal`, `mheMeasure`,
  `pushforward_expPDFReal_mul_log_neg`, `hypoexponentialMeasure_map_mul_log_neg_eq_mheMeasure`,
  `mhePDFReal_nonneg`, `isProbabilityMeasure_mheMeasure`, `cdf_mheMeasure`,
  `survivalFun_mheMeasure`, `hazard_mheMeasure`, `moment_mheMeasure`, `mgf_mheMeasure`.

## Source correspondence

* `Amina.tex`, Section 5.4 (lines 1114–1146), Section 5.5
  (lines 1171–1210), and Section 5.6 (lines 1234–1289).

## Formalization Notes

* Section 5.5 Corollary (line 1207) inherits the minimum-Gumbel CDF/reliability swap from
  Section 2.2. Theorem `cdf_mhgMeasure` formalizes the corrected formula; see
  `Papers/arxiv-2211.06585/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2211_06585

private lemma hypoexponentialMeasure_eq_withDensity_ofReal {ι : Type*} [Fintype ι] [Nonempty ι]
    {α : ι → ℝ} (_hα : ∀ i, 0 < α i) :
    TauCeti.Probability.hypoexponentialMeasure α =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.hypoexponentialPDFReal α x)) := by
  have hpdf_eq : TauCeti.Probability.hypoexponentialPDF α =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.hypoexponentialPDFReal α x) :=
    funext (TauCeti.Probability.hypoexponentialPDF_eq_ofReal α)
  have h_hypo : TauCeti.Probability.hypoexponentialMeasure α =
      volume.withDensity (TauCeti.Probability.hypoexponentialPDF α) := by
    exact TauCeti.Probability.hypoexponentialMeasure_eq_withDensity α
  rw [h_hypo, hpdf_eq]

/-! ### Section 5.4: Mixed Hypoexponential Power Distribution (MHP) -/

section MHP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transformed partial-fraction product $PP_i = \prod_{j \neq i} (1 - \lambda_i / \lambda_j)$
for the Mixed Hypoexponential Power distribution. -/
def mhpWeight (lam : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ univ.erase i, (1 - lam i / lam j)

/-- Real-valued PDF of the Mixed Hypoexponential Power distribution $\mathrm{MHP}(k, \lambda)$. -/
def mhpPDFReal (k : ℝ) (lam : ι → ℝ) (t : ℝ) : ℝ :=
  signedMixedDensity univ (fun i ↦ (mhpWeight lam i)⁻¹)
    (fun i ↦ powerPDFReal k (lam i)) t

/-- Measure of the Mixed Hypoexponential Power distribution $\mathrm{MHP}(k, \lambda)$. -/
def mhpMeasure (k : ℝ) (lam : ι → ℝ) : Measure ℝ :=
  signedMixedMeasure univ (fun i ↦ (mhpWeight lam i)⁻¹)
    (fun i ↦ powerPDFReal k (lam i))

/-- Pointwise change-of-variables identity pushing an exponential density $\mathrm{Exp}(\alpha)$
under $x \mapsto c e^{-x}$ ($c > 0$) to $\mathrm{Power}(1/c, \alpha)$ on $(0, c)$. -/
theorem pushforward_expPDFReal_mul_exp_neg {c α t : ℝ} (hc : 0 < c) (hα : 0 < α) :
    pushforwardDensityU (Ioo 0 c) (exponentialPDFReal α)
      (fun y ↦ -Real.log (y / c)) (fun y ↦ -y⁻¹) t =
      powerPDFReal (1 / c) α t := by
  have hk : 0 < 1 / c := one_div_pos.mpr hc
  have h1k : 1 / (1 / c) = c := one_div_one_div c
  by_cases ht : 0 < t ∧ t < c
  · have htc_pos : 0 < t / c := div_pos ht.1 hc
    have hlog_neg : Real.log (t / c) < 0 := Real.log_neg htc_pos ((div_lt_one hc).mpr ht.2)
    rw [pushforwardDensityU_of_mem ht, powerPDFReal_of_mem hk hα ht.1 (h1k.symm ▸ ht.2)]
    unfold exponentialPDFReal
    rw [gammaPDFReal, ite_eq_left (neg_nonneg.mpr hlog_neg.le)]
    simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
    rw [abs_neg, abs_of_pos (inv_pos.mpr ht.1), mul_neg, neg_neg,
      mul_comm α (Real.log (t / c)), Real.exp_mul, Real.exp_log htc_pos,
      one_div, inv_rpow hc.le, div_rpow ht.1.le hc.le,
      rpow_sub ht.1, rpow_one]
    field_simp [ht.1.ne', hc.ne']
  · rw [pushforwardDensityU_of_notMem ht,
      powerPDFReal_of_not_mem fun h ↦ ht ⟨h.2.2.1, h1k ▸ h.2.2.2⟩]

/-- **Theorem 12 (Section 5.4, MHP PDF & pushforward)**: If $S_n \sim \mathrm{hypoexp}(\alpha)$,
then $c e^{-S_n}$ ($c > 0$) has distribution $\mathrm{MHP}(1/c, \alpha_1, \dots, \alpha_n)$. -/
theorem hypoexponentialMeasure_map_mul_exp_neg_eq_mhpMeasure [Nonempty ι] {c : ℝ} (hc : 0 < c)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) :
    (TauCeti.Probability.hypoexponentialMeasure α).map (fun x : ℝ ↦ c * Real.exp (-x)) =
      mhpMeasure (1 / c) α := by
  have hg_inv : ∀ x > 0, c * Real.exp (-x) ∈ Ioo 0 c ∧ -Real.log (c * Real.exp (-x) / c) = x := by
    intro x hx
    refine ⟨⟨mul_pos hc (Real.exp_pos _), ?_⟩, ?_⟩
    · simpa using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)) hc
    · rw [mul_div_cancel_left₀ _ hc.ne', Real.log_exp, neg_neg]
  have hw_inv :
      ∀ y ∈ Ioo 0 c, 0 < -Real.log (y / c) ∧ c * Real.exp (-(-Real.log (y / c))) = y := by
    intro y hy
    have hpos : 0 < y / c := div_pos hy.1 hc
    refine ⟨neg_pos.mpr (Real.log_neg hpos ((div_lt_one hc).mpr hy.2)), ?_⟩
    rw [neg_neg, Real.exp_log hpos, mul_div_cancel₀ _ hc.ne']
  have hw_deriv : ∀ y ∈ Ioo 0 c, HasDerivAt (fun z ↦ -Real.log (z / c)) (-y⁻¹) y := by
    intro y hy
    have hd : HasDerivAt (fun z ↦ -Real.log (z / c)) (-(1 / c / (y / c))) y :=
      (((hasDerivAt_id y).div_const c).log (div_pos hy.1 hc).ne').neg
    convert hd using 1
    field_simp [hy.1.ne', hc.ne']
  rw [hypoexponentialMeasure_eq_withDensity_ofReal hα,
    map_withDensity_eq_withDensity_of_hasDerivAt_Ioi_set measurableSet_Ioo
      (fun x hx ↦ TauCeti.Probability.hypoexponentialPDFReal_of_nonpos α hx.le)
      (by fun_prop) hg_inv hw_inv hw_deriv]
  unfold mhpMeasure
  rw [signedMixedMeasure_def]
  refine congrArg volume.withDensity (funext fun y ↦ congrArg ENNReal.ofReal ?_)
  by_cases hy : y ∈ Ioo 0 c
  · have hlog_pos : 0 < -Real.log (y / c) := (hw_inv y hy).1
    rw [pushforwardDensityU_of_mem hy,
      hypoexponentialPDFReal_eq_sum_div_hypoWeight hα hinj hlog_pos,
      signedMixedDensity_def, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold mhpWeight
    rw [hypoWeight_def, div_eq_mul_inv,
      mul_comm _ (∏ j ∈ univ.erase i, (1 - α i / α j))⁻¹, mul_assoc]
    congr 1
    have h1 := pushforward_expPDFReal_mul_exp_neg (t := y) hc (hα i)
    rwa [pushforwardDensityU_of_mem hy] at h1
  · rw [pushforwardDensityU_of_notMem hy, signedMixedDensity_def]
    symm
    refine sum_eq_zero fun i _ ↦ ?_
    have h1k : 1 / (1 / c) = c := one_div_one_div c
    rw [powerPDFReal_of_not_mem fun h ↦ hy ⟨h.2.2.1, h1k ▸ h.2.2.2⟩, mul_zero]

/-- Pointwise nonnegativity of the Mixed Hypoexponential Power PDF `mhpPDFReal`. -/
theorem mhpPDFReal_nonneg {k : ℝ} (hk : 0 < k) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (hinj : Function.Injective lam) (t : ℝ) : 0 ≤ mhpPDFReal k lam t := by
  by_cases ht : t ∈ Ioo 0 (1 / k)
  · have hk_inv : 0 < 1 / k := one_div_pos.mpr hk
    have hkt_pos : 0 < k * t := mul_pos hk ht.1
    have hkt_lt : k * t < 1 := by
      simpa [mul_inv_cancel₀ hk.ne'] using mul_lt_mul_of_pos_left ht.2 hk
    have hlog_pos : 0 < -Real.log (k * t) := neg_pos.mpr (Real.log_neg hkt_pos hkt_lt)
    unfold mhpPDFReal
    rw [signedMixedDensity_def]
    have hrewrite : ∑ i, (mhpWeight lam i)⁻¹ * powerPDFReal k (lam i) t =
        TauCeti.Probability.hypoexponentialPDFReal lam (-Real.log (k * t)) * |-t⁻¹| := by
      rw [hypoexponentialPDFReal_eq_sum_div_hypoWeight hlam hinj hlog_pos, Finset.sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      have h1 := pushforward_expPDFReal_mul_exp_neg (t := t) hk_inv (hlam i)
      rw [pushforwardDensityU_of_mem ht, one_div_one_div,
        show t / (1 / k) = k * t by rw [one_div, div_inv_eq_mul, mul_comm]] at h1
      rw [← h1]
      unfold mhpWeight
      rw [hypoWeight_def]
      ring
    rw [hrewrite]
    exact mul_nonneg (TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _) (abs_nonneg _)
  · unfold mhpPDFReal
    rw [signedMixedDensity_def]
    refine le_of_eq (symm (sum_eq_zero fun i _ ↦ ?_))
    rw [powerPDFReal_of_not_mem fun h ↦ ht ⟨h.2.2.1, h.2.2.2⟩, mul_zero]

/-- For $k > 0$ and pairwise distinct positive shapes $\lambda_i$, `mhpMeasure k lam` is a
probability measure. -/
theorem isProbabilityMeasure_mhpMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) :
    IsProbabilityMeasure (mhpMeasure k lam) := by
  have hmap :=
    hypoexponentialMeasure_map_mul_exp_neg_eq_mhpMeasure (one_div_pos.mpr hk) hlam hinj
  rw [one_div_one_div] at hmap
  have hp := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlam
  rw [← hmap]
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, hp.measure_univ]⟩

/-- **Corollary 5 (Section 5.4, MHP CDF)**: For $0 < t < 1/k$,
$F_Z(t) = \sum_{i=1}^n \frac{(kt)^{\lambda_i}}{PP_i}$, and for $t \ge 1/k$, $F_Z(t) = 1$. -/
theorem cdf_mhpMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (t : ℝ) :
    cdf (mhpMeasure k lam) t =
      if t ≤ 0 then 0
      else if t < 1 / k then ∑ i, (k * t) ^ (lam i) / mhpWeight lam i
      else 1 := by
  have hA : ∑ i : ι, (mhpWeight lam i)⁻¹ = 1 := sum_inv_hypoWeight_eq_one hlam hinj
  rw [mhpMeasure, cdf_signedMixedMeasure univ hA
    (fun i _ ↦ measurable_powerPDFReal k (lam i))
    (fun i _ ↦ integrable_powerPDFReal k (lam i))
    (fun i _ x ↦ powerPDFReal_nonneg k (lam i) x)
    (fun i _ ↦ integral_powerPDFReal_eq_one hk (hlam i))
    (mhpPDFReal_nonneg hk hlam hinj) t]
  have hterm (i : ι) :
      cdf (volume.withDensity fun x ↦ ENNReal.ofReal (powerPDFReal k (lam i) x)) t =
        if t ≤ 0 then 0 else if t < 1 / k then (k * t) ^ (lam i) else 1 := by
    have hmeas_eq : (volume.withDensity fun x ↦ ENNReal.ofReal (powerPDFReal k (lam i) x)) =
        powerMeasure k (lam i) := rfl
    rw [hmeas_eq, cdf_powerMeasure_eq hk (hlam i) t]
  simp_rw [hterm]
  split_ifs with ht0 htk
  · simp
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm]
  · simp [hA]

/-- **Section 5.4 (MHP reliability function)**: For $0 < t < 1/k$,
$R_Z(t) = \sum_{i=1}^n \frac{1 - (kt)^{\lambda_i}}{PP_i}$. -/
theorem survivalFun_mhpMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht0 : 0 < t) (htk : t < 1 / k) :
    survivalFun (mhpMeasure k lam) t =
      ∑ i, (1 - (k * t) ^ (lam i)) / mhpWeight lam i := by
  have hA : ∑ i : ι, (mhpWeight lam i)⁻¹ = 1 := sum_inv_hypoWeight_eq_one hlam hinj
  rw [survivalFun_def, cdf_mhpMeasure hk hlam hinj t,
    ite_eq_right (not_le.mpr ht0), ite_eq_left htk]
  nth_rw 1 [← hA]
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Section 5.4 (MHP hazard rate)**: For $0 < t < 1/k$,
$h_Z(t) = \frac{\sum_{i=1}^n \lambda_i k^{\lambda_i} t^{\lambda_i - 1} / PP_i}
{\sum_{i=1}^n (1 - (kt)^{\lambda_i}) / PP_i}$. -/
theorem hazard_mhpMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht0 : 0 < t) (htk : t < 1 / k) :
    mhpPDFReal k lam t / survivalFun (mhpMeasure k lam) t =
      (∑ i, (lam i * k ^ (lam i) * t ^ (lam i - 1)) / mhpWeight lam i) /
        (∑ i, (1 - (k * t) ^ (lam i)) / mhpWeight lam i) := by
  rw [survivalFun_mhpMeasure hk hlam hinj ht0 htk]
  congr 1
  rw [mhpPDFReal, signedMixedDensity_def]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [powerPDFReal_of_mem hk (hlam i) ht0 htk]
  ring

/-- **Section 5.4 (MHP $h$-th raw moment)**:
$E[Z^h] = \sum_{i=1}^n \frac{k^{-h} \frac{\lambda_i}{h + \lambda_i}}{PP_i}$. -/
theorem moment_mhpMeasure {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (h : ℕ) :
    ∫ t, t ^ h ∂mhpMeasure k lam =
      ∑ i, (k ^ (-(h : ℝ)) * (lam i / ((h : ℝ) + lam i))) / mhpWeight lam i := by
  rw [mhpMeasure, moment_signedMixedMeasure univ (fun i ↦ (mhpWeight lam i)⁻¹)
    (fun i _ ↦ measurable_powerPDFReal k (lam i))
    (fun i _ x ↦ powerPDFReal_nonneg k (lam i) x)
    (mhpPDFReal_nonneg hk hlam hinj) h
    (fun i _ ↦ by
      refine ((integrable_powerPDFReal k (lam i)).const_mul ((1 / k) ^ h)).mono'
        ((measurable_id.pow_const h).mul (measurable_powerPDFReal k (lam i))).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (powerPDFReal_nonneg k (lam i) x)]
      by_cases hx : 0 < x ∧ x < 1 / k
      · rw [Real.norm_of_nonneg hx.1.le]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2.le h)
          (powerPDFReal_nonneg k (lam i) x)
      · rw [powerPDFReal_of_not_mem fun h' ↦ hx ⟨h'.2.2.1, h'.2.2.2⟩, mul_zero, mul_zero])]
  refine sum_congr rfl fun i _ ↦ ?_
  have hmeas_eq : (volume.withDensity fun x ↦ ENNReal.ofReal (powerPDFReal k (lam i) x)) =
      powerMeasure k (lam i) := rfl
  rw [hmeas_eq, moment_power_eq hk (hlam i) h]
  ring

/-- **Section 5.4 (MHP MGF)**: For $t < 0$,
$\Phi_Z(t) = \sum_{i=1}^n \frac{-\lambda_i k^{\lambda_i}}{(-t)^{\lambda_i} PP_i}
\left(\int_{-t/k}^\infty u^{\lambda_i - 1} e^{-u}\,du - \Gamma(\lambda_i)\right)$. -/
theorem mgf_mhpMeasure {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : t < 0) :
    mgf id (mhpMeasure k lam) t =
      ∑ i, ((-(lam i * k ^ (lam i)) / (-t) ^ (lam i)) *
        ((∫ u in Ioi (-t / k), u ^ (lam i - 1) * Real.exp (-u)) -
          Real.Gamma (lam i))) / mhpWeight lam i := by
  rw [mhpMeasure, mgf_signedMixedMeasure univ (fun i ↦ (mhpWeight lam i)⁻¹)
    (fun i _ ↦ measurable_powerPDFReal k (lam i))
    (fun i _ x ↦ powerPDFReal_nonneg k (lam i) x)
    (mhpPDFReal_nonneg hk hlam hinj) t
    (fun i _ ↦ by
      have hint := integrable_exp_mul_powerMeasure hk (hlam i) t
      have heq : powerMeasure k (lam i) =
          volume.withDensity fun x ↦ ENNReal.ofReal (powerPDFReal k (lam i) x) := rfl
      rw [heq, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_powerPDFReal k (lam i)).aemeasurable
        (ae_of_all _ fun _ ↦ powerPDFReal_nonneg k (lam i) _)] at hint
      exact hint.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm]))]
  refine sum_congr rfl fun i _ ↦ ?_
  have hmeas_eq : (volume.withDensity fun x ↦ ENNReal.ofReal (powerPDFReal k (lam i) x)) =
      powerMeasure k (lam i) := rfl
  rw [hmeas_eq, mgf_power_eq hk (hlam i) ht,
    Real.upperIncompleteGamma_eq_integral (div_nonneg (neg_pos.mpr ht).le hk.le)]
  ring

/-- **Section 5.4 (MHP MGF in terms of upper incomplete Gamma)**: For $t < 0$,
$\Phi_Z(t) = \sum_{i=1}^n \frac{-\lambda_i k^{\lambda_i}}{(-t)^{\lambda_i} PP_i}
(\Gamma(\lambda_i, -t/k) - \Gamma(\lambda_i))$. -/
theorem mgf_mhpMeasure_eq_upperIncompleteGamma {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : t < 0) :
    mgf id (mhpMeasure k lam) t =
      ∑ i, ((-(lam i * k ^ (lam i)) / (-t) ^ (lam i)) *
        (Real.upperIncompleteGamma (lam i) (-t / k) - Real.Gamma (lam i))) /
        mhpWeight lam i := by
  rw [mgf_mhpMeasure hk hlam hinj ht]
  have hx : 0 ≤ -t / k := div_nonneg (neg_pos.mpr ht).le hk.le
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.upperIncompleteGamma_eq_integral hx]

end MHP

/-! ### Section 5.5: Mixed Hypoexponential Gumbel Distribution (MHG) -/

section MHG

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transformed partial-fraction product
$PG_i = \prod_{j \neq i} (1 - e^{(-k_i + k_j) / \lambda})$
for the Mixed Hypoexponential Gumbel distribution. -/
def mhgWeight (k : ι → ℝ) (lam : ℝ) (i : ι) : ℝ :=
  ∏ j ∈ univ.erase i, (1 - Real.exp ((-k i + k j) / lam))

/-- Under $\alpha_i = e^{-k_i / \lambda}$, the Gumbel product $PG_i$ coincides with $P_i$. -/
theorem mhgWeight_eq_hypoWeight (k : ι → ℝ) (lam : ℝ) (i : ι) :
    mhgWeight k lam i = hypoWeight (fun j ↦ Real.exp (-k j / lam)) i := by
  unfold mhgWeight
  rw [hypoWeight_def]
  refine prod_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Real-valued PDF of the Mixed Hypoexponential Gumbel distribution $\mathrm{MHG}(k, \lambda)$. -/
def mhgPDFReal (k : ι → ℝ) (lam : ℝ) (t : ℝ) : ℝ :=
  signedMixedDensity univ (fun i ↦ (mhgWeight k lam i)⁻¹)
    (fun i ↦ minGumbelPDFReal (k i) lam) t

/-- Measure of the Mixed Hypoexponential Gumbel distribution $\mathrm{MHG}(k, \lambda)$. -/
def mhgMeasure (k : ι → ℝ) (lam : ℝ) : Measure ℝ :=
  signedMixedMeasure univ (fun i ↦ (mhgWeight k lam i)⁻¹)
    (fun i ↦ minGumbelPDFReal (k i) lam)

/-- Pointwise change-of-variables identity pushing an exponential density $\mathrm{Exp}(\alpha)$
under $x \mapsto c \ln x$ ($c > 0$) to $\mathrm{MinGumbel}(-c \ln \alpha, c)$. -/
theorem pushforward_expPDFReal_mul_log_pos {c α t : ℝ} (hc : 0 < c) (hα : 0 < α) :
    pushforwardDensityU univ (exponentialPDFReal α)
      (fun y ↦ Real.exp (y / c)) (fun y ↦ (1 / c) * Real.exp (y / c)) t =
      minGumbelPDFReal (-c * Real.log α) c t := by
  rw [pushforwardDensityU_of_mem (mem_univ t), minGumbelPDFReal_def, ite_eq_left hc]
  unfold exponentialPDFReal
  rw [gammaPDFReal, ite_eq_left (Real.exp_pos _).le]
  simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
  rw [abs_of_pos (mul_pos (one_div_pos.mpr hc) (Real.exp_pos _))]
  have harg : (t - -c * Real.log α) / c = Real.log α + t / c := by
    field_simp [hc.ne']
    ring
  rw [harg, Real.exp_sub, Real.exp_add, Real.exp_log hα, Real.exp_neg]
  ring

/-- **Theorem 13 (Section 5.5, MHG PDF & pushforward)**: If $S_n \sim \mathrm{hypoexp}(\alpha)$,
then $c \ln S_n$ ($c > 0$) has distribution
$\mathrm{MHG}(-c \ln \alpha_1, \dots, -c \ln \alpha_n, c)$. -/
theorem hypoexponentialMeasure_map_mul_log_pos_eq_mhgMeasure [Nonempty ι] {c : ℝ} (hc : 0 < c)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) :
    (TauCeti.Probability.hypoexponentialMeasure α).map (fun x : ℝ ↦ c * Real.log x) =
      mhgMeasure (fun i ↦ -c * Real.log (α i)) c := by
  have hw_eq (i : ι) : mhgWeight (fun j ↦ -c * Real.log (α j)) c i = hypoWeight α i := by
    rw [mhgWeight_eq_hypoWeight]
    congr 1
    funext j
    have harg : -(-c * Real.log (α j)) / c = Real.log (α j) := by field_simp [hc.ne']
    rw [harg, Real.exp_log (hα j)]
  rw [hypoexponentialMeasure_eq_withDensity_ofReal hα,
    map_withDensity_eq_withDensity_of_hasDerivAt_Ioi_set MeasurableSet.univ
      (g := fun x : ℝ ↦ c * Real.log x)
      (w := fun y : ℝ ↦ Real.exp (y / c))
      (w' := fun y : ℝ ↦ (1 / c) * Real.exp (y / c))
      (fun x hx ↦ TauCeti.Probability.hypoexponentialPDFReal_of_nonpos α hx.le)
      (by fun_prop)
      (fun x hx ↦ ⟨mem_univ _, by
        rw [mul_div_cancel_left₀ _ hc.ne', Real.exp_log hx]⟩)
      (fun y _ ↦ ⟨Real.exp_pos (y / c), by
        rw [Real.log_exp, mul_div_cancel₀ _ hc.ne']⟩)
      (fun y _ ↦ by
        convert ((hasDerivAt_id y).div_const c).exp using 1
        · ext z; simp [div_eq_mul_inv]
        · simp [mul_comm])]
  unfold mhgMeasure
  rw [signedMixedMeasure_def]
  refine congrArg volume.withDensity (funext fun y ↦ congrArg ENNReal.ofReal ?_)
  rw [pushforwardDensityU_of_mem (mem_univ y),
    hypoexponentialPDFReal_eq_sum_div_hypoWeight hα hinj (Real.exp_pos _),
    signedMixedDensity_def, Finset.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [hw_eq i, div_eq_mul_inv, mul_comm _ (hypoWeight α i)⁻¹, mul_assoc]
  congr 1
  have h1 := pushforward_expPDFReal_mul_log_pos (t := y) hc (hα i)
  rwa [pushforwardDensityU_of_mem (mem_univ y)] at h1

omit [Fintype ι] [DecidableEq ι] in
private lemma exp_neg_div_injective {lam : ℝ} (hlam : 0 < lam) {k : ι → ℝ}
    (hinj : Function.Injective k) :
    Function.Injective (fun i ↦ Real.exp (-k i / lam)) := by
  intro i j hij
  have h1 := Real.exp_injective hij
  have h2 : k i = k j := by
    have h3 : -k i = -k j := (div_left_inj₀ hlam.ne').mp h1
    linarith
  exact hinj h2

/-- Pointwise nonnegativity of the Mixed Hypoexponential Gumbel PDF `mhgPDFReal`. -/
theorem mhgPDFReal_nonneg {lam : ℝ} (hlam : 0 < lam) {k : ι → ℝ} (hinj : Function.Injective k)
    (t : ℝ) : 0 ≤ mhgPDFReal k lam t := by
  have hα (i : ι) : 0 < Real.exp (-k i / lam) := Real.exp_pos _
  have hinj_α := exp_neg_div_injective hlam hinj
  unfold mhgPDFReal
  rw [signedMixedDensity_def]
  have hrewrite : ∑ i, (mhgWeight k lam i)⁻¹ * minGumbelPDFReal (k i) lam t =
      TauCeti.Probability.hypoexponentialPDFReal (fun j ↦ Real.exp (-k j / lam))
        (Real.exp (t / lam)) * |(1 / lam) * Real.exp (t / lam)| := by
    rw [hypoexponentialPDFReal_eq_sum_div_hypoWeight hα hinj_α (Real.exp_pos _), Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mhgWeight_eq_hypoWeight, div_eq_mul_inv, mul_comm _ (hypoWeight _ i)⁻¹, mul_assoc]
    congr 1
    have h2 := pushforward_expPDFReal_mul_log_pos (t := t) hlam (hα i)
    rw [pushforwardDensityU_of_mem (mem_univ t)] at h2
    have hk_eq : -lam * Real.log (Real.exp (-k i / lam)) = k i := by
      rw [Real.log_exp]
      field_simp [hlam.ne']
    rw [hk_eq] at h2
    exact h2.symm
  rw [hrewrite]
  exact mul_nonneg (TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _) (abs_nonneg _)

/-- For $\lambda > 0$ and pairwise distinct locations $k_i$, `mhgMeasure k lam` is a probability
measure. -/
theorem isProbabilityMeasure_mhgMeasure [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) :
    IsProbabilityMeasure (mhgMeasure k lam) := by
  have hα (i : ι) : 0 < Real.exp (-k i / lam) := Real.exp_pos _
  have hmap := hypoexponentialMeasure_map_mul_log_pos_eq_mhgMeasure hlam hα
    (exp_neg_div_injective hlam hinj)
  have hk_eq : (fun i ↦ -lam * Real.log (Real.exp (-k i / lam))) = k := by
    funext i
    rw [Real.log_exp]
    field_simp [hlam.ne']
  rw [hk_eq] at hmap
  have hp := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hα
  rw [← hmap]
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, hp.measure_univ]⟩

/-- **Corollary 6 (Section 5.5, MHG CDF)**:
$F_Z(t) = \sum_{i=1}^n \frac{1 - \exp(-e^{(t - k_i) / \lambda})}{PG_i}$. -/
theorem cdf_mhgMeasure [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) (t : ℝ) :
    cdf (mhgMeasure k lam) t =
      ∑ i, (1 - Real.exp (-Real.exp ((t - k i) / lam))) / mhgWeight k lam i := by
  have hA : ∑ i : ι, (mhgWeight k lam i)⁻¹ = 1 := by
    simp_rw [mhgWeight_eq_hypoWeight]
    exact sum_inv_hypoWeight_eq_one (fun _ ↦ Real.exp_pos _) (exp_neg_div_injective hlam hinj)
  rw [mhgMeasure, cdf_signedMixedMeasure univ hA
    (fun i _ ↦ measurable_minGumbelPDFReal (k i) lam)
    (fun i _ ↦ integrable_minGumbelPDFReal (k i) lam)
    (fun i _ x ↦ minGumbelPDFReal_nonneg (k i) lam x)
    (fun i _ ↦ integral_minGumbelPDFReal_eq_one hlam (k i))
    (mhgPDFReal_nonneg hlam hinj) t]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [withDensity_minGumbelPDFReal_eq, cdf_minGumbel_eq hlam (k i) t]
  ring

/-- **Section 5.5 (MHG reliability function)**:
$R_Z(t) = \sum_{i=1}^n \frac{\exp(-e^{(t - k_i) / \lambda})}{PG_i}$. -/
theorem survivalFun_mhgMeasure [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) (t : ℝ) :
    survivalFun (mhgMeasure k lam) t =
      ∑ i, Real.exp (-Real.exp ((t - k i) / lam)) / mhgWeight k lam i := by
  have hA : ∑ i : ι, (mhgWeight k lam i)⁻¹ = 1 := by
    simp_rw [mhgWeight_eq_hypoWeight]
    exact sum_inv_hypoWeight_eq_one (fun _ ↦ Real.exp_pos _) (exp_neg_div_injective hlam hinj)
  rw [survivalFun_def, cdf_mhgMeasure hlam hinj t]
  nth_rw 1 [← hA]
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Section 5.5 (MHG hazard rate)**:
$h_Z(t) = \frac{\sum_{i=1}^n \frac{1}{\lambda} \exp(\frac{t - k_i}{\lambda} - e^{(t - k_i)/\lambda})
/ PG_i}
{\sum_{i=1}^n \exp(-e^{(t - k_i)/\lambda}) / PG_i}$. -/
theorem hazard_mhgMeasure [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) (t : ℝ) :
    mhgPDFReal k lam t / survivalFun (mhgMeasure k lam) t =
      (∑ i, ((1 / lam) *
        Real.exp ((t - k i) / lam - Real.exp ((t - k i) / lam))) / mhgWeight k lam i) /
        (∑ i, Real.exp (-Real.exp ((t - k i) / lam)) / mhgWeight k lam i) := by
  rw [survivalFun_mhgMeasure hlam hinj t]
  congr 1
  rw [mhgPDFReal, signedMixedDensity_def]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [minGumbelPDFReal_def, ite_eq_left hlam]
  ring

/-- **Section 5.5 (MHG $h$-th raw moment)**:
$E[Z^h] = \sum_{i=1}^n \frac{1}{PG_i} \int_{-\infty}^{\infty} t^h f_{Y_i}(t)\,dt$. -/
theorem moment_mhgMeasure {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) (h : ℕ) :
    ∫ t, t ^ h ∂mhgMeasure k lam =
      ∑ i, (∫ t, t ^ h * minGumbelPDFReal (k i) lam t) / mhgWeight k lam i := by
  rw [mhgMeasure, moment_signedMixedMeasure univ (fun i ↦ (mhgWeight k lam i)⁻¹)
    (fun i _ ↦ measurable_minGumbelPDFReal (k i) lam)
    (fun i _ x ↦ minGumbelPDFReal_nonneg (k i) lam x)
    (mhgPDFReal_nonneg hlam hinj) h
    (fun i _ ↦ by
      have hint := integrable_pow_minGumbelMeasure hlam (k i) h
      rw [← withDensity_minGumbelPDFReal_eq,
        TauCeti.Probability.integrable_withDensity_ofReal_iff
          (measurable_minGumbelPDFReal (k i) lam).aemeasurable
          (ae_of_all _ fun _ ↦ minGumbelPDFReal_nonneg (k i) lam _)] at hint
      exact hint.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm]))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [withDensity_minGumbelPDFReal_eq, moment_minGumbel_eq (k i) lam h]
  ring

/-- **Section 5.5 (MHG MGF)**: For $-1/\lambda < t$,
$\Phi_Z(t) = \sum_{i=1}^n \frac{\Gamma(1 + \lambda t) e^{k_i t}}{PG_i}$. -/
theorem mgf_mhgMeasure {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) {t : ℝ} (ht : -1 / lam < t) :
    mgf id (mhgMeasure k lam) t =
      ∑ i, (Real.Gamma (1 + lam * t) * Real.exp (k i * t)) / mhgWeight k lam i := by
  rw [mhgMeasure, mgf_signedMixedMeasure univ (fun i ↦ (mhgWeight k lam i)⁻¹)
    (fun i _ ↦ measurable_minGumbelPDFReal (k i) lam)
    (fun i _ x ↦ minGumbelPDFReal_nonneg (k i) lam x)
    (mhgPDFReal_nonneg hlam hinj) t
    (fun i _ ↦ by
      have hint := integrable_exp_mul_minGumbelMeasure hlam (k i) t ht
      rw [← withDensity_minGumbelPDFReal_eq,
        TauCeti.Probability.integrable_withDensity_ofReal_iff
          (measurable_minGumbelPDFReal (k i) lam).aemeasurable
          (ae_of_all _ fun _ ↦ minGumbelPDFReal_nonneg (k i) lam _)] at hint
      exact hint.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm]))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [withDensity_minGumbelPDFReal_eq, mgf_minGumbel_eq hlam (k i) t ht]
  ring

end MHG

/-! ### Section 5.6: Mixed Hypoexponential Extreme Value Distribution (MHE) -/

section MHE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transformed partial-fraction product
$PE_i = \prod_{j \neq i} (1 - e^{(k_i - k_j) / \lambda})$
for the Mixed Hypoexponential Extreme Value distribution. -/
def mheWeight (k : ι → ℝ) (lam : ℝ) (i : ι) : ℝ :=
  ∏ j ∈ univ.erase i, (1 - Real.exp ((k i - k j) / lam))

/-- Under $\alpha_i = e^{k_i / \lambda}$, the Extreme Value product $PE_i$ coincides with $P_i$. -/
theorem mheWeight_eq_hypoWeight (k : ι → ℝ) (lam : ℝ) (i : ι) :
    mheWeight k lam i = hypoWeight (fun j ↦ Real.exp (k j / lam)) i := by
  unfold mheWeight
  rw [hypoWeight_def]
  refine prod_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Real-valued PDF of the Mixed Hypoexponential Extreme Value distribution
$\mathrm{MHE}(k, \lambda)$. -/
def mhePDFReal (k : ι → ℝ) (lam : ℝ) (t : ℝ) : ℝ :=
  signedMixedDensity univ (fun i ↦ (mheWeight k lam i)⁻¹)
    (fun i ↦ TauCeti.Probability.gumbelPDFReal (k i) lam) t

/-- Measure of the Mixed Hypoexponential Extreme Value distribution $\mathrm{MHE}(k, \lambda)$. -/
def mheMeasure (k : ι → ℝ) (lam : ℝ) : Measure ℝ :=
  signedMixedMeasure univ (fun i ↦ (mheWeight k lam i)⁻¹)
    (fun i ↦ TauCeti.Probability.gumbelPDFReal (k i) lam)

/-- Pointwise change-of-variables identity pushing an exponential density $\mathrm{Exp}(\alpha)$
under $x \mapsto c \ln x$ ($c < 0$) to $\mathrm{Gumbel}(-c \ln \alpha, -c)$. -/
theorem pushforward_expPDFReal_mul_log_neg {c α t : ℝ} (hc : c < 0) (hα : 0 < α) :
    pushforwardDensityU univ (exponentialPDFReal α)
      (fun y ↦ Real.exp (y / c)) (fun y ↦ (1 / c) * Real.exp (y / c)) t =
      TauCeti.Probability.gumbelPDFReal (-c * Real.log α) (-c) t := by
  have hlam : 0 < -c := neg_pos.mpr hc
  rw [pushforwardDensityU_of_mem (mem_univ t), TauCeti.Probability.gumbelPDFReal_of_pos hlam]
  unfold exponentialPDFReal
  rw [gammaPDFReal, ite_eq_left (Real.exp_pos _).le]
  simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
  have habs : |(1 / c) * Real.exp (t / c)| = (1 / (-c)) * Real.exp (t / c) := by
    rw [abs_mul, abs_of_neg (one_div_neg.mpr hc), abs_of_pos (Real.exp_pos _)]
    field_simp [hc.ne']
  rw [habs]
  have harg : -((t - -c * Real.log α) / -c) = Real.log α + t / c := by
    field_simp [hc.ne]
    ring
  rw [harg, Real.exp_add, Real.exp_log hα]
  ring

/-- **Theorem 14 (Section 5.6, MHE PDF & pushforward)**: If $S_n \sim \mathrm{hypoexp}(\alpha)$,
then $c \ln S_n$ ($c < 0$) has distribution
$\mathrm{MHE}(-c \ln \alpha_1, \dots, -c \ln \alpha_n, -c)$. -/
theorem hypoexponentialMeasure_map_mul_log_neg_eq_mheMeasure [Nonempty ι] {c : ℝ} (hc : c < 0)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) :
    (TauCeti.Probability.hypoexponentialMeasure α).map (fun x : ℝ ↦ c * Real.log x) =
      mheMeasure (fun i ↦ -c * Real.log (α i)) (-c) := by
  have hw_eq (i : ι) : mheWeight (fun j ↦ -c * Real.log (α j)) (-c) i = hypoWeight α i := by
    rw [mheWeight_eq_hypoWeight]
    congr 1
    funext j
    have harg : (-c * Real.log (α j)) / -c = Real.log (α j) := by
      rw [show -c * Real.log (α j) = -(c * Real.log (α j)) by ring,
        neg_div_neg_eq, mul_div_cancel_left₀ _ hc.ne]
    rw [harg, Real.exp_log (hα j)]
  rw [hypoexponentialMeasure_eq_withDensity_ofReal hα,
    map_withDensity_eq_withDensity_of_hasDerivAt_Ioi_set MeasurableSet.univ
      (g := fun x : ℝ ↦ c * Real.log x)
      (w := fun y : ℝ ↦ Real.exp (y / c))
      (w' := fun y : ℝ ↦ (1 / c) * Real.exp (y / c))
      (fun x hx ↦ TauCeti.Probability.hypoexponentialPDFReal_of_nonpos α hx.le)
      (by fun_prop)
      (fun x hx ↦ ⟨mem_univ _, by
        rw [mul_div_cancel_left₀ _ hc.ne, Real.exp_log hx]⟩)
      (fun y _ ↦ ⟨Real.exp_pos (y / c), by
        rw [Real.log_exp, mul_div_cancel₀ _ hc.ne]⟩)
      (fun y _ ↦ by
        convert ((hasDerivAt_id y).div_const c).exp using 1
        · ext z; simp [div_eq_mul_inv]
        · simp [mul_comm])]
  unfold mheMeasure
  rw [signedMixedMeasure_def]
  refine congrArg volume.withDensity (funext fun y ↦ congrArg ENNReal.ofReal ?_)
  rw [pushforwardDensityU_of_mem (mem_univ y),
    hypoexponentialPDFReal_eq_sum_div_hypoWeight hα hinj (Real.exp_pos _),
    signedMixedDensity_def, Finset.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [hw_eq i, div_eq_mul_inv, mul_comm _ (hypoWeight α i)⁻¹, mul_assoc]
  congr 1
  have h1 := pushforward_expPDFReal_mul_log_neg (t := y) hc (hα i)
  rwa [pushforwardDensityU_of_mem (mem_univ y)] at h1

omit [Fintype ι] [DecidableEq ι] in
private lemma exp_div_injective {lam : ℝ} (hlam : 0 < lam) {k : ι → ℝ}
    (hinj : Function.Injective k) :
    Function.Injective (fun i ↦ Real.exp (k i / lam)) :=
  fun _ _ hij ↦ hinj ((div_left_inj₀ hlam.ne').mp (Real.exp_injective hij))

private lemma withDensity_gumbelPDFReal_eq (k lam : ℝ) :
    (volume.withDensity fun x ↦
      ENNReal.ofReal (TauCeti.Probability.gumbelPDFReal k lam x)) =
      TauCeti.Probability.gumbelMeasure k lam := by
  rw [TauCeti.Probability.gumbelMeasure_eq_withDensity]
  exact congrArg (volume.withDensity)
    (funext fun x ↦ (TauCeti.Probability.gumbelPDF_eq_ofReal k lam x).symm)

/-- Pointwise nonnegativity of the Mixed Hypoexponential Extreme Value PDF `mhePDFReal`. -/
theorem mhePDFReal_nonneg {lam : ℝ} (hlam : 0 < lam) {k : ι → ℝ} (hinj : Function.Injective k)
    (t : ℝ) : 0 ≤ mhePDFReal k lam t := by
  have hα (i : ι) : 0 < Real.exp (k i / lam) := Real.exp_pos _
  have hinj_α := exp_div_injective hlam hinj
  unfold mhePDFReal
  rw [signedMixedDensity_def]
  have hrewrite : ∑ i, (mheWeight k lam i)⁻¹ * TauCeti.Probability.gumbelPDFReal (k i) lam t =
      TauCeti.Probability.hypoexponentialPDFReal (fun j ↦ Real.exp (k j / lam))
        (Real.exp (t / (-lam))) * |(1 / (-lam)) * Real.exp (t / (-lam))| := by
    rw [hypoexponentialPDFReal_eq_sum_div_hypoWeight hα hinj_α (Real.exp_pos _), Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mheWeight_eq_hypoWeight, div_eq_mul_inv, mul_comm _ (hypoWeight _ i)⁻¹, mul_assoc]
    congr 1
    have h2 := pushforward_expPDFReal_mul_log_neg (t := t) (neg_lt_zero.mpr hlam) (hα i)
    rw [pushforwardDensityU_of_mem (mem_univ t)] at h2
    have hk_eq : -(-lam) * Real.log (Real.exp (k i / lam)) = k i := by
      rw [Real.log_exp]
      field_simp [hlam.ne']
    rw [hk_eq, neg_neg] at h2
    exact h2.symm
  rw [hrewrite]
  exact mul_nonneg (TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _) (abs_nonneg _)

/-- For $\lambda > 0$ and pairwise distinct locations $k_i$, `mheMeasure k lam` is a probability
measure. -/
theorem isProbabilityMeasure_mheMeasure [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) :
    IsProbabilityMeasure (mheMeasure k lam) := by
  have hα (i : ι) : 0 < Real.exp (k i / lam) := Real.exp_pos _
  have hmap := hypoexponentialMeasure_map_mul_log_neg_eq_mheMeasure (neg_lt_zero.mpr hlam) hα
    (exp_div_injective hlam hinj)
  have hk_eq : (fun i ↦ -(-lam) * Real.log (Real.exp (k i / lam))) = k := by
    funext i
    rw [Real.log_exp]
    field_simp [hlam.ne']
  rw [hk_eq, neg_neg] at hmap
  have hp := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hα
  rw [← hmap]
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, hp.measure_univ]⟩

/-- **Section 5.6 (MHE CDF)**:
$F_Z(t) = \sum_{i=1}^n \frac{1}{PE_i} e^{-e^{-(t - k_i) / \lambda}}$. -/
theorem cdf_mheMeasure [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) (t : ℝ) :
    cdf (mheMeasure k lam) t =
      ∑ i, (1 / mheWeight k lam i) * Real.exp (-Real.exp (-((t - k i) / lam))) := by
  have hA : ∑ i : ι, (mheWeight k lam i)⁻¹ = 1 := by
    simp_rw [mheWeight_eq_hypoWeight]
    exact sum_inv_hypoWeight_eq_one (fun _ ↦ Real.exp_pos _) (exp_div_injective hlam hinj)
  rw [mheMeasure, cdf_signedMixedMeasure univ hA
    (fun i _ ↦ TauCeti.Probability.measurable_gumbelPDFReal (k i) lam)
    (fun i _ ↦ TauCeti.Probability.integrable_gumbelPDFReal (k i) lam)
    (fun i _ x ↦ TauCeti.Probability.gumbelPDFReal_nonneg (k i) lam x)
    (fun i _ ↦ TauCeti.Probability.integral_gumbelPDFReal_eq_one hlam (k i))
    (mhePDFReal_nonneg hlam hinj) t]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [withDensity_gumbelPDFReal_eq, cdf_extremeValue_eq hlam (k i) t, one_div]

/-- **Section 5.6 (MHE reliability function)**:
$R_Z(t) = \sum_{i=1}^n \frac{1 - e^{-e^{-(t - k_i) / \lambda}}}{PE_i}$. -/
theorem survivalFun_mheMeasure [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) (t : ℝ) :
    survivalFun (mheMeasure k lam) t =
      ∑ i, (1 - Real.exp (-Real.exp (-((t - k i) / lam)))) / mheWeight k lam i := by
  have hA : ∑ i : ι, (mheWeight k lam i)⁻¹ = 1 := by
    simp_rw [mheWeight_eq_hypoWeight]
    exact sum_inv_hypoWeight_eq_one (fun _ ↦ Real.exp_pos _) (exp_div_injective hlam hinj)
  rw [survivalFun_def, cdf_mheMeasure hlam hinj t]
  nth_rw 1 [← hA]
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Section 5.6 (MHE hazard rate)**:
$h_Z(t) = \frac{\sum_{i=1}^n \frac{1}{\lambda} e^{-\frac{t - k_i}{\lambda}}
e^{-e^{-(t - k_i)/\lambda}} / PE_i}
{\sum_{i=1}^n (1 - e^{-e^{-(t - k_i)/\lambda}}) / PE_i}$. -/
theorem hazard_mheMeasure [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) (t : ℝ) :
    mhePDFReal k lam t / survivalFun (mheMeasure k lam) t =
      (∑ i, (Real.exp (-((t - k i) / lam)) *
        Real.exp (-Real.exp (-((t - k i) / lam))) / lam) / mheWeight k lam i) /
        (∑ i, (1 - Real.exp (-Real.exp (-((t - k i) / lam)))) / mheWeight k lam i) := by
  rw [survivalFun_mheMeasure hlam hinj t]
  congr 1
  rw [mhePDFReal, signedMixedDensity_def]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.gumbelPDFReal_of_pos hlam (k i) t]
  ring

/-- **Section 5.6 (MHE $h$-th raw moment)**:
$E[Z^h] = \sum_{i=1}^n \frac{1}{PE_i} \int_{-\infty}^{\infty} t^h f_{Y_i}(t)\,dt$. -/
theorem moment_mheMeasure {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) (h : ℕ) :
    ∫ t, t ^ h ∂mheMeasure k lam =
      ∑ i, (∫ t, t ^ h * TauCeti.Probability.gumbelPDFReal (k i) lam t) /
        mheWeight k lam i := by
  rw [mheMeasure, moment_signedMixedMeasure univ (fun i ↦ (mheWeight k lam i)⁻¹)
    (fun i _ ↦ TauCeti.Probability.measurable_gumbelPDFReal (k i) lam)
    (fun i _ x ↦ TauCeti.Probability.gumbelPDFReal_nonneg (k i) lam x)
    (mhePDFReal_nonneg hlam hinj) h
    (fun i _ ↦ by
      have hint := integrable_pow_gumbelMeasure hlam (k i) h
      rw [← withDensity_gumbelPDFReal_eq,
        TauCeti.Probability.integrable_withDensity_ofReal_iff
          (TauCeti.Probability.measurable_gumbelPDFReal (k i) lam).aemeasurable
          (ae_of_all _ fun _ ↦ TauCeti.Probability.gumbelPDFReal_nonneg (k i) lam _)] at hint
      exact hint.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm]))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [withDensity_gumbelPDFReal_eq, moment_extremeValue_eq (k i) lam h]
  ring

/-- **Section 5.6 (MHE MGF)**: For $t < 1/\lambda$,
$\Phi_Z(t) = \sum_{i=1}^n \frac{e^{k_i t} \Gamma(1 - \lambda t)}{PE_i}$. -/
theorem mgf_mheMeasure {lam : ℝ} (hlam : 0 < lam)
    {k : ι → ℝ} (hinj : Function.Injective k) {t : ℝ} (ht : t < 1 / lam) :
    mgf id (mheMeasure k lam) t =
      ∑ i, (Real.exp (k i * t) * Real.Gamma (1 - lam * t)) / mheWeight k lam i := by
  rw [mheMeasure, mgf_signedMixedMeasure univ (fun i ↦ (mheWeight k lam i)⁻¹)
    (fun i _ ↦ TauCeti.Probability.measurable_gumbelPDFReal (k i) lam)
    (fun i _ x ↦ TauCeti.Probability.gumbelPDFReal_nonneg (k i) lam x)
    (mhePDFReal_nonneg hlam hinj) t
    (fun i _ ↦ by
      have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x))
          (TauCeti.Probability.gumbelMeasure (k i) lam) :=
        (TauCeti.Probability.integrable_exp_mul_id_gumbelMeasure_iff hlam).mpr ht
      rw [← withDensity_gumbelPDFReal_eq,
        TauCeti.Probability.integrable_withDensity_ofReal_iff
          (TauCeti.Probability.measurable_gumbelPDFReal (k i) lam).aemeasurable
          (ae_of_all _ fun _ ↦ TauCeti.Probability.gumbelPDFReal_nonneg (k i) lam _)] at hint
      exact hint.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm]))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [withDensity_gumbelPDFReal_eq, (mgf_extremeValue_eq hlam (k i) t ht).1]
  ring

end MHE

end Papers.arxiv_2211_06585
