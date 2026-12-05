module

public import Papers.arxiv_2211_06585.BaseDistributions
public import Papers.arxiv_2211_06585.MixedTG

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Mixed Hypoexponential Weibull, Fréchet, and Pareto Distributions

Formalizes Sections 5.1, 5.2, and 5.3 of Therar Kadri and Amina Halat,
*"The New Mixed Hypoexponential-G Family"* (`arXiv:2211.06585v1`), constructing the first three
members of the Mixed Hypoexponential-$G$ family as exact change-of-variables pushforwards of
`TauCeti.Probability.hypoexponentialMeasure` and deriving their PDFs, transformed partial-fraction
weights, CDFs, reliability functions, hazard rates, raw moments, and moment generating functions:

1. **Mixed Hypoexponential Weibull (`MHW`, Section 5.1)**:
   $Y_i = X_i^c \sim \mathrm{Weibull}(k, \lambda_i)$ with $k = 1/c$, $\lambda_i = \alpha_i^{-c}$,
   and $PW_i = \prod_{j \neq i} (1 - (\lambda_j / \lambda_i)^k)$.
2. **Mixed Hypoexponential Fréchet (`MHF`, Section 5.2)**:
   $Y_i = X_i^{-c} \sim \mathrm{Frechet}(k, \lambda_i)$ with $k = 1/c$, $\lambda_i = \alpha_i^c$,
   and $PF_i = \prod_{j \neq i} (1 - (\lambda_i / \lambda_j)^k)$.
3. **Mixed Hypoexponential Pareto (`MHT`, Section 5.3)**:
   $Y_i = c e^{X_i} \sim \mathrm{Pareto}(k, \lambda_i)$ with fixed scale $k = c > 0$, distinct
   shapes $\lambda_i = \alpha_i > 0$, and $PT_i = \prod_{j \neq i} (1 - \lambda_i / \lambda_j)$.

## Main declarations

* `mhwWeight`, `mhwWeight_eq_hypoWeight`, `mhwPDFReal`, `mhwMeasure`,
  `pushforward_expPDFReal_rpow`, `hypoexponentialMeasure_map_rpow_eq_mhwMeasure`,
  `isProbabilityMeasure_mhwMeasure`, `mhwPDFReal_nonneg`, `mhw_properties`,
  `cdf_mhwMeasure`, `survivalFun_mhwMeasure`, `hazard_mhwMeasure`, `moment_mhwMeasure`,
  `mgf_mhwMeasure`.
* `mhfWeight`, `mhfWeight_eq_hypoWeight`, `mhfPDFReal`, `mhfMeasure`,
  `pushforward_expPDFReal_rpow_neg`, `hypoexponentialMeasure_map_rpow_neg_eq_mhfMeasure`,
  `mhfPDFReal_nonneg`, `isProbabilityMeasure_mhfMeasure`, `cdf_mhfMeasure`,
  `survivalFun_mhfMeasure`, `hazard_mhfMeasure`, `moment_mhfMeasure`,
  `not_integrable_exp_mul_mhfMeasure_of_pos`.
* `mhtWeight`, `mhtPDFReal`, `mhtMeasure`, `pushforward_expPDFReal_mul_exp`,
  `hypoexponentialMeasure_map_mul_exp_eq_mhtMeasure`, `mhtPDFReal_nonneg`,
  `isProbabilityMeasure_mhtMeasure`, `cdf_mhtMeasure`, `cdf_mhtMeasure_of_lt`,
  `survivalFun_mhtMeasure`, `hazard_mhtMeasure`, `moment_mhtMeasure`, `mgf_mhtMeasure`,
  `mgf_mhtMeasure_eq_upperIncompleteGamma`, `not_integrable_exp_mul_mhtMeasure_of_pos`.

## Source correspondence

* `Amina.tex`, Section 5.1 (`\label{propw}`, lines 887–978),
  Section 5.2 (lines 1003–1038), and Section 5.3 (lines 1063–1090).

## Formalization Notes

* Section 5.1 Theorem `\label{propw}` (line 942) prints $E[Y_i^k]$ instead of $E[Y_i^h]$,
  Section 5.1 Corollary (lines 959–975) swaps shape $k$ and scale $\lambda_i$ in the Weibull
  formulas, Section 5.2 Corollary (line 1032) omits the outer $\sum_{i=1}^n$ in the final
  equality for the Fréchet CDF, and Section 5.3 Corollary (lines 1084–1086) swaps scale $k$ and
  shape $\lambda_i$ in the Pareto CDF formula. Theorems `mhw_properties`, `cdf_mhwMeasure`,
  `survivalFun_mhwMeasure`, `hazard_mhwMeasure`, `moment_mhwMeasure`, `mgf_mhwMeasure`,
  `cdf_mhfMeasure`, `cdf_mhtMeasure`, `survivalFun_mhtMeasure`, `hazard_mhtMeasure`,
  `moment_mhtMeasure`, `mgf_mhtMeasure`, and `mgf_mhtMeasure_eq_upperIncompleteGamma` formalize the
  mathematically valid formulas; see `Papers/arxiv-2211.06585/README.md`
  (`## Formalization Notes`).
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

/-! ### Section 5.1: Mixed Hypoexponential Weibull Distribution (MHW) -/

section MHW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial-fraction product $PW_i = \prod_{j \neq i} (1 - (\lambda_j / \lambda_i)^k)$. -/
def mhwWeight (k : ℝ) (lam : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ univ.erase i, (1 - (lam j / lam i) ^ k)

/-- Under $\alpha_i = \lambda_i^{-k}$, the Weibull product $PW_i$ coincides with $P_i$. -/
theorem mhwWeight_eq_hypoWeight {k : ℝ} {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (i : ι) :
    mhwWeight k lam i = hypoWeight (fun j ↦ (lam j) ^ (-k)) i := by
  unfold mhwWeight; rw [hypoWeight_def]
  refine prod_congr rfl fun j _ ↦ ?_
  congr 1; rw [div_rpow (hlam j).le (hlam i).le, rpow_neg (hlam i).le, rpow_neg (hlam j).le]
  field_simp [(rpow_pos_of_pos (hlam i) k).ne', (rpow_pos_of_pos (hlam j) k).ne']

/-- Real-valued PDF of the Mixed Hypoexponential Weibull distribution $\mathrm{MHW}(k, \lambda)$. -/
def mhwPDFReal (k : ℝ) (lam : ι → ℝ) (t : ℝ) : ℝ :=
  signedMixedDensity univ (fun i ↦ (mhwWeight k lam i)⁻¹)
    (fun i ↦ TauCeti.Probability.weibullPDFReal k (lam i)) t

/-- Measure of the Mixed Hypoexponential Weibull distribution $\mathrm{MHW}(k, \lambda)$. -/
def mhwMeasure (k : ℝ) (lam : ι → ℝ) : Measure ℝ :=
  signedMixedMeasure univ (fun i ↦ (mhwWeight k lam i)⁻¹)
    (fun i ↦ TauCeti.Probability.weibullPDFReal k (lam i))

/-- Pointwise change-of-variables identity pushing an exponential density $\mathrm{Exp}(\alpha)$
under $x \mapsto x^c$ ($c > 0$) to $\mathrm{Weibull}(1/c, \alpha^{-c})$. -/
theorem pushforward_expPDFReal_rpow {c α t : ℝ} (hc : 0 < c) (hα : 0 < α) :
    pushforwardDensityU (Ioi 0) (exponentialPDFReal α)
      (fun y ↦ y ^ (1 / c)) (fun y ↦ (1 / c) * y ^ (1 / c - 1)) t =
      TauCeti.Probability.weibullPDFReal (1 / c) (α ^ (-c)) t := by
  by_cases ht : 0 < t
  · have hk : 0 < 1 / c := one_div_pos.mpr hc
    have hlam : 0 < α ^ (-c) := rpow_pos_of_pos hα (-c)
    rw [pushforwardDensityU_of_mem ht, TauCeti.Probability.weibullPDFReal_of_pos hk hlam ht]
    unfold exponentialPDFReal; rw [gammaPDFReal, ite_eq_left (rpow_nonneg ht.le _)]
    simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
    have hpow1 : (t / α ^ (-c)) ^ (1 / c) = α * t ^ (1 / c) := by
      rw [div_rpow ht.le hlam.le, ← rpow_mul hα.le,
        show -c * (1 / c) = -1 by field_simp [hc.ne'], rpow_neg_one, div_inv_eq_mul, mul_comm]
    have hpow2 : (t / α ^ (-c)) ^ (1 / c - 1) = α * t ^ (1 / c - 1) / α ^ c := by
      rw [div_rpow ht.le hlam.le, ← rpow_mul hα.le,
        show -c * (1 / c - 1) = c - 1 by field_simp [hc.ne']; ring, rpow_sub_one hα.ne']
      field_simp [hα.ne', (rpow_pos_of_pos hα c).ne']
    rw [abs_of_pos (mul_pos hk (rpow_pos_of_pos ht _)), hpow1, hpow2, rpow_neg hα.le]
    field_simp [hc.ne', hα.ne', (rpow_pos_of_pos hα c).ne']
  · rw [pushforwardDensityU_of_notMem ht,
      TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp ht)]

/-- **Section 5.1 (Pushforward characterization of MHW)**: If $S_n \sim \mathrm{hypoexp}(\alpha)$
with pairwise distinct positive rates $\alpha_i$, then $S_n^c$ ($c > 0$) has distribution
$\mathrm{MHW}(1/c, \alpha_1^{-c}, \dots, \alpha_n^{-c})$. -/
theorem hypoexponentialMeasure_map_rpow_eq_mhwMeasure [Nonempty ι] {c : ℝ} (hc : 0 < c)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) :
    (TauCeti.Probability.hypoexponentialMeasure α).map (fun x : ℝ ↦ x ^ c) =
      mhwMeasure (1 / c) (fun i ↦ (α i) ^ (-c)) := by
  have hlam (i : ι) : 0 < (α i) ^ (-c) := rpow_pos_of_pos (hα i) (-c)
  have hw_eq (i : ι) : mhwWeight (1 / c) (fun j ↦ (α j) ^ (-c)) i = hypoWeight α i := by
    rw [mhwWeight_eq_hypoWeight hlam i]; congr 1; funext j
    rw [← rpow_mul (hα j).le, show -c * -(1 / c) = 1 by field_simp [hc.ne'], rpow_one]
  rw [hypoexponentialMeasure_eq_withDensity_ofReal hα,
    map_withDensity_eq_withDensity_of_hasDerivAt_Ioi_set measurableSet_Ioi
      (fun x hx ↦ TauCeti.Probability.hypoexponentialPDFReal_of_nonpos α hx.le) (by fun_prop)
      (fun x hx ↦ ⟨rpow_pos_of_pos hx c, by
        rw [← rpow_mul hx.le, mul_one_div_cancel hc.ne', rpow_one]⟩)
      (fun y hy ↦ ⟨rpow_pos_of_pos hy (1 / c), by
        rw [← rpow_mul hy.le, one_div_mul_cancel hc.ne', rpow_one]⟩)
      (fun y hy ↦ Real.hasDerivAt_rpow_const (Or.inl hy.ne'))]
  unfold mhwMeasure; rw [signedMixedMeasure_def]; congr 1; funext y; congr 1
  by_cases hy : 0 < y
  · rw [pushforwardDensityU_of_mem hy,
      hypoexponentialPDFReal_eq_sum_div_hypoWeight hα hinj (rpow_pos_of_pos hy (1 / c)),
      signedMixedDensity_def, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hw_eq i, div_eq_mul_inv, mul_comm _ (hypoWeight α i)⁻¹, mul_assoc]; congr 1
    have h1 := pushforward_expPDFReal_rpow (t := y) hc (hα i)
    rwa [pushforwardDensityU_of_mem hy] at h1
  · rw [pushforwardDensityU_of_notMem hy, signedMixedDensity_def]
    symm; exact sum_eq_zero fun i _ ↦ by
      rw [TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp hy), mul_zero]

omit [Fintype ι] [DecidableEq ι] in
private lemma inj_rpow_neg {k : ℝ} (hk : 0 < k) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (hinj : Function.Injective lam) : Function.Injective (fun i ↦ (lam i) ^ (-k)) := by
  intro i j hij
  have h1 := congrArg (· ^ (-1 / k)) hij
  rw [← rpow_mul (hlam i).le, ← rpow_mul (hlam j).le,
    show -k * (-1 / k) = 1 by field_simp [hk.ne'], rpow_one, rpow_one] at h1
  exact hinj h1

/-- For $k > 0$ and pairwise distinct positive scales $\lambda_i$, `mhwMeasure k lam` is a
probability measure. -/
theorem isProbabilityMeasure_mhwMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) :
    IsProbabilityMeasure (mhwMeasure k lam) := by
  have hα (i : ι) : 0 < (lam i) ^ (-k) := rpow_pos_of_pos (hlam i) (-k)
  have hmap := hypoexponentialMeasure_map_rpow_eq_mhwMeasure (one_div_pos.mpr hk) hα
    (inj_rpow_neg hk hlam hinj)
  have hlam_eq : (fun i ↦ ((lam i) ^ (-k)) ^ (-(1 / k))) = lam := funext fun i ↦ by
    rw [← rpow_mul (hlam i).le, show -k * -(1 / k) = 1 by field_simp [hk.ne'], rpow_one]
  rw [one_div_one_div, hlam_eq] at hmap; rw [← hmap]
  have hp := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hα
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, hp.measure_univ]⟩

/-- Pointwise nonnegativity of `mhwPDFReal` for $k > 0$ and distinct $\lambda_i > 0$. -/
theorem mhwPDFReal_nonneg {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (t : ℝ) :
    0 ≤ mhwPDFReal k lam t := by
  by_cases ht : 0 < t
  · have hα (i : ι) : 0 < (lam i) ^ (-k) := rpow_pos_of_pos (hlam i) (-k)
    unfold mhwPDFReal; rw [signedMixedDensity_def]
    have hrewrite : ∑ i, (mhwWeight k lam i)⁻¹ * TauCeti.Probability.weibullPDFReal k (lam i) t =
        TauCeti.Probability.hypoexponentialPDFReal (fun j ↦ (lam j) ^ (-k)) (t ^ k) *
          |k * t ^ (k - 1)| := by
      rw [hypoexponentialPDFReal_eq_sum_div_hypoWeight hα (inj_rpow_neg hk hlam hinj)
        (rpow_pos_of_pos ht k), Finset.sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mhwWeight_eq_hypoWeight hlam i, div_eq_mul_inv, mul_comm _ (hypoWeight _ i)⁻¹, mul_assoc]
      congr 1
      have h2 := pushforward_expPDFReal_rpow (c := 1 / k) (t := t) (one_div_pos.mpr hk) (hα i)
      rw [pushforwardDensityU_of_mem ht, one_div_one_div,
        ← rpow_mul (hlam i).le, show -k * -(1 / k) = 1 by field_simp [hk.ne'], rpow_one] at h2
      exact h2.symm
    rw [hrewrite]
    exact mul_nonneg (TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _) (abs_nonneg _)
  · unfold mhwPDFReal; rw [signedMixedDensity_def]
    exact le_of_eq (symm (sum_eq_zero fun i _ ↦ by
      rw [TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp ht), mul_zero]))

private lemma withDensity_weibullPDFReal_eq (k lam : ℝ) :
    (volume.withDensity fun x ↦
      ENNReal.ofReal (TauCeti.Probability.weibullPDFReal k lam x)) =
      TauCeti.Probability.weibullMeasure k lam := by
  rw [TauCeti.Probability.weibullMeasure_def]
  congr 1; funext x; exact (TauCeti.Probability.weibullPDF_eq_ofReal k lam x).symm

/-- **Theorem 9 (`\label{propw}`) & Corollary 2 (Section 5.1)**: CDF, reliability function,
hazard rate, and $h$-th raw moment of $\mathrm{MHW}(k, \lambda)$. -/
theorem mhw_properties [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) :
    (∀ t > 0, cdf (mhwMeasure k lam) t =
      ∑ i, (1 - Real.exp (-(t / lam i) ^ k)) / mhwWeight k lam i) ∧
    (∀ t > 0, survivalFun (mhwMeasure k lam) t =
      ∑ i, Real.exp (-(t / lam i) ^ k) / mhwWeight k lam i) ∧
    (∀ t > 0, mhwPDFReal k lam t / survivalFun (mhwMeasure k lam) t =
      (∑ i, ((k / lam i) * (t / lam i) ^ (k - 1) * Real.exp (-(t / lam i) ^ k)) /
        mhwWeight k lam i) /
      (∑ i, Real.exp (-(t / lam i) ^ k) / mhwWeight k lam i)) ∧
    (∀ h : ℕ, ∫ t, t ^ h ∂mhwMeasure k lam =
      ∑ i, ((lam i) ^ h * Real.Gamma (1 + (h : ℝ) / k)) / mhwWeight k lam i) := by
  have hA : ∑ i : ι, (mhwWeight k lam i)⁻¹ = 1 := by
    simp_rw [mhwWeight_eq_hypoWeight hlam]
    exact sum_inv_hypoWeight_eq_one (fun i ↦ rpow_pos_of_pos (hlam i) (-k))
      (inj_rpow_neg hk hlam hinj)
  have hnn := mhwPDFReal_nonneg hk hlam hinj
  have hm (i : ι) (_ : i ∈ (univ : Finset ι)) :=
    TauCeti.Probability.measurable_weibullPDFReal k (lam i)
  have hi (i : ι) (_ : i ∈ (univ : Finset ι)) :=
    TauCeti.Probability.integrable_weibullPDFReal k (lam i)
  have hp (i : ι) (_ : i ∈ (univ : Finset ι)) (x : ℝ) :=
    TauCeti.Probability.weibullPDFReal_nonneg k (lam i) x
  have ho (i : ι) (_ : i ∈ (univ : Finset ι)) :=
    TauCeti.Probability.integral_weibullPDFReal hk (hlam i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht; rw [mhwMeasure, cdf_signedMixedMeasure univ hA hm hi hp ho hnn t]
    exact sum_congr rfl fun i _ ↦ by
      rw [withDensity_weibullPDFReal_eq, cdf_weibull_eq hk (hlam i) ht]; ring
  · intro t ht; rw [mhwMeasure, survivalFun_signedMixedMeasure univ hA hm hi hp ho hnn t]
    exact sum_congr rfl fun i _ ↦ by
      rw [withDensity_weibullPDFReal_eq, survivalFun_weibull_eq hk (hlam i) ht]; ring
  · intro t ht; rw [mhwPDFReal, mhwMeasure, hazard_signedMixedMeasure univ hA hm hi hp ho hnn t]
    congr 1
    · exact sum_congr rfl fun i _ ↦ by
        rw [TauCeti.Probability.weibullPDFReal_of_pos hk (hlam i) ht]; ring
    · exact sum_congr rfl fun i _ ↦ by
        rw [withDensity_weibullPDFReal_eq, survivalFun_weibull_eq hk (hlam i) ht]; ring
  · intro h; rw [mhwMeasure,
    moment_signedMixedMeasure univ (fun i ↦ (mhwWeight k lam i)⁻¹) hm hp hnn h
      (fun i _ ↦ by
        have hint := TauCeti.Probability.integrable_pow_weibullMeasure k (lam i) h
        rw [TauCeti.Probability.integrable_weibullMeasure_iff] at hint
        exact hint.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm]))]
    exact sum_congr rfl fun i _ ↦ by
      rw [withDensity_weibullPDFReal_eq, moment_weibull_eq hk (hlam i) h]; ring

/-- **Corollary 2 (Section 5.1, MHW CDF)**: For $t > 0$,
$F_Z(t) = \sum_{i=1}^n \frac{1 - e^{-(t/\lambda_i)^k}}{PW_i}$. -/
theorem cdf_mhwMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : 0 < t) :
    cdf (mhwMeasure k lam) t = ∑ i, (1 - Real.exp (-(t / lam i) ^ k)) / mhwWeight k lam i :=
  (mhw_properties hk hlam hinj).1 t ht

/-- **Corollary 2 (Section 5.1, MHW reliability function)**: For $t > 0$,
$R_Z(t) = \sum_{i=1}^n \frac{e^{-(t/\lambda_i)^k}}{PW_i}$. -/
theorem survivalFun_mhwMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : 0 < t) :
    survivalFun (mhwMeasure k lam) t = ∑ i, Real.exp (-(t / lam i) ^ k) / mhwWeight k lam i :=
  (mhw_properties hk hlam hinj).2.1 t ht

/-- **Corollary 2 (Section 5.1, MHW hazard rate)**: For $t > 0$,
$h_Z(t) = \frac{\sum_{i=1}^n \frac{k}{\lambda_i}(t/\lambda_i)^{k-1}e^{-(t/\lambda_i)^k} / PW_i}
{\sum_{i=1}^n e^{-(t/\lambda_i)^k} / PW_i}$. -/
theorem hazard_mhwMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : 0 < t) :
    mhwPDFReal k lam t / survivalFun (mhwMeasure k lam) t =
      (∑ i, ((k / lam i) * (t / lam i) ^ (k - 1) * Real.exp (-(t / lam i) ^ k)) /
        mhwWeight k lam i) / (∑ i, Real.exp (-(t / lam i) ^ k) / mhwWeight k lam i) :=
  (mhw_properties hk hlam hinj).2.2.1 t ht

/-- **Corollary 2 (Section 5.1, MHW $h$-th raw moment)**:
$E[Z^h] = \sum_{i=1}^n \frac{\lambda_i^h \Gamma(1 + h/k)}{PW_i}$. -/
theorem moment_mhwMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (h : ℕ) :
    ∫ t, t ^ h ∂mhwMeasure k lam =
      ∑ i, ((lam i) ^ h * Real.Gamma (1 + (h : ℝ) / k)) / mhwWeight k lam i :=
  (mhw_properties hk hlam hinj).2.2.2 h

/-- **Theorem 9 (`\label{propw}`, MGF for $k > 1$)**:
$\Phi_Z(t) = \sum_{i=1}^n \frac{1}{PW_i} \sum_{m=0}^\infty
\frac{t^m \lambda_i^m}{m!} \Gamma(1 + m/k)$. -/
theorem mgf_mhwMeasure {k : ℝ} (hk : 1 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (t : ℝ) :
    mgf id (mhwMeasure k lam) t =
      ∑ i, (∑' m : ℕ, (t ^ m * (lam i) ^ m / (m.factorial : ℝ)) *
        Real.Gamma (1 + (m : ℝ) / k)) / mhwWeight k lam i := by
  rw [mhwMeasure, mgf_signedMixedMeasure univ (fun i ↦ (mhwWeight k lam i)⁻¹)
    (fun i _ ↦ TauCeti.Probability.measurable_weibullPDFReal k (lam i))
    (fun i _ x ↦ TauCeti.Probability.weibullPDFReal_nonneg k (lam i) x)
    (mhwPDFReal_nonneg (zero_lt_one.trans hk) hlam hinj) t
    (fun i _ ↦ by
      have hint := TauCeti.Probability.integrable_exp_mul_id_weibullMeasure_of_one_lt
        (lam := lam i) hk t
      rw [TauCeti.Probability.integrable_weibullMeasure_iff] at hint
      exact hint.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm]))]
  exact sum_congr rfl fun i _ ↦ by rw [withDensity_weibullPDFReal_eq,
    mgf_weibull_eq hk (hlam i) t]; ring

end MHW

private lemma const_mul_measureReal_le_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {E : Set α} (hE : MeasurableSet E)
    {g : α → ℝ} (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    {c : ℝ} (hc : ∀ x ∈ E, c ≤ g x) :
    c * μ.real E ≤ ∫ x, g x ∂μ := by
  have h1 : ∫ _ in E, c ∂μ = c * μ.real E := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ _ in E, c ∂μ ≤ ∫ x in E, g x ∂μ :=
    setIntegral_mono_on integrableOn_const hg.integrableOn hE hc
  have h3 : ∫ x in E, g x ∂μ ≤ ∫ x, g x ∂μ := by
    rw [← integral_indicator hE]
    exact integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ hg0 x) x) hg
      (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ E <;> simp [hx, hg0 x])
  linarith

private lemma measureReal_pi_univ {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (s : ι → Set ℝ) :
    (Measure.pi μ).real (Set.pi univ s) = ∏ i, (μ i).real (s i) := by
  simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]

private lemma half_le_one_sub_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have h2 : Real.exp (-u) ≤ (u + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : u / 2 * (u + 1) ≤ (1 - (u + 1)⁻¹) * (u + 1) := by
    have hne : u + 1 ≠ 0 := by linarith
    rw [sub_mul, inv_mul_cancel₀ hne]
    nlinarith
  exact le_trans (le_of_mul_le_mul_right h3 (by linarith)) (by linarith)

private lemma mul_le_mul_exp_of_max_le {c b u : ℝ} (hc : 0 < c)
    (hu : max 1 (2 * b / c) ≤ u) :
    b * u ≤ c * Real.exp u := by
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 2 * b / c ≤ u := (le_max_right _ _).trans hu
  have hexp : u ^ 2 / 2 ≤ Real.exp u := by
    have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have hcu : 2 * b ≤ c * u := (div_le_iff₀' hc).mp hu2
  have h1 : b * u ≤ c * (u ^ 2 / 2) := by nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_left hexp hc.le)

private lemma measureReal_expMeasure_Ioc {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (expMeasure r).real (Ioc 0 a) = 1 - Real.exp (-(r * a)) := by
  have hp := isProbabilityMeasure_expMeasure hr
  have h0 := cdf_expMeasure_eq hr 0
  have ha' := cdf_expMeasure_eq hr a
  rw [cdf_eq_real] at h0 ha'
  simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self, ha.le] at h0 ha'
  have hu := measureReal_union (μ := expMeasure r)
    (Iic_disjoint_Ioc (a := (0 : ℝ)) (b := 0) (c := a) le_rfl) measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic ha.le, h0, ha', zero_add] at hu
  exact hu.symm

/-! ### Section 5.2: Mixed Hypoexponential Fréchet Distribution (MHF) -/

section MHF

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial-fraction product $PF_i = \prod_{j \neq i} (1 - (\lambda_i / \lambda_j)^k)$. -/
def mhfWeight (k : ℝ) (lam : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ univ.erase i, (1 - (lam i / lam j) ^ k)

/-- Under $\alpha_i = \lambda_i^k$, the Fréchet product $PF_i$ coincides with $P_i$. -/
theorem mhfWeight_eq_hypoWeight {k : ℝ} {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (i : ι) :
    mhfWeight k lam i = hypoWeight (fun j ↦ (lam j) ^ k) i := by
  unfold mhfWeight; rw [hypoWeight_def]
  exact prod_congr rfl fun j _ ↦ by congr 1; rw [div_rpow (hlam i).le (hlam j).le]

/-- Real-valued PDF of the Mixed Hypoexponential Fréchet distribution $\mathrm{MHF}(k, \lambda)$. -/
def mhfPDFReal (k : ℝ) (lam : ι → ℝ) (t : ℝ) : ℝ :=
  signedMixedDensity univ (fun i ↦ (mhfWeight k lam i)⁻¹) (fun i ↦ frechetPDFReal k (lam i)) t

/-- Measure of the Mixed Hypoexponential Fréchet distribution $\mathrm{MHF}(k, \lambda)$. -/
def mhfMeasure (k : ℝ) (lam : ι → ℝ) : Measure ℝ :=
  signedMixedMeasure univ (fun i ↦ (mhfWeight k lam i)⁻¹) (fun i ↦ frechetPDFReal k (lam i))

/-- Pointwise change-of-variables identity pushing an exponential density $\mathrm{Exp}(\alpha)$
under $x \mapsto x^{-c}$ ($c > 0$) to $\mathrm{Frechet}(1/c, \alpha^c)$. -/
theorem pushforward_expPDFReal_rpow_neg {c α t : ℝ} (hc : 0 < c) (hα : 0 < α) :
    pushforwardDensityU (Ioi 0) (exponentialPDFReal α)
      (fun y ↦ y ^ (-(1 / c))) (fun y ↦ -(1 / c) * y ^ (-(1 / c) - 1)) t =
      frechetPDFReal (1 / c) (α ^ c) t := by
  by_cases ht : 0 < t
  · have hk : 0 < 1 / c := one_div_pos.mpr hc
    have hlam : 0 < α ^ c := rpow_pos_of_pos hα c
    rw [pushforwardDensityU_of_mem ht, frechetPDFReal_of_pos hk hlam ht]
    unfold exponentialPDFReal; rw [gammaPDFReal, ite_eq_left (rpow_nonneg ht.le _)]
    simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
    have habs : |-(1 / c) * t ^ (-(1 / c) - 1)| = (1 / c) * t ^ (-(1 / c) - 1) := by
      rw [abs_mul, abs_neg, abs_of_pos hk, abs_of_pos (rpow_pos_of_pos ht _)]
    have hpow1 : (t / α ^ c) ^ (-(1 / c)) = α * t ^ (-(1 / c)) := by
      rw [div_rpow ht.le hlam.le, ← rpow_mul hα.le,
        show c * -(1 / c) = -1 by field_simp [hc.ne'], rpow_neg_one, div_inv_eq_mul, mul_comm]
    have hpow2 : (t / α ^ c) ^ (-(1 / c) - 1) = t ^ (-(1 / c) - 1) / (α⁻¹ / α ^ c) := by
      rw [div_rpow ht.le hlam.le, ← rpow_mul hα.le,
        show c * (-(1 / c) - 1) = -1 - c by field_simp [hc.ne'], rpow_sub hα, rpow_neg_one]
    rw [habs, hpow1, hpow2]; field_simp [hc.ne', hα.ne', hlam.ne']
  · rw [pushforwardDensityU_of_notMem ht, frechetPDFReal_of_nonpos (not_lt.mp ht)]

/-- **Theorem 10 (Section 5.2, MHF PDF & pushforward)**: If $S_n \sim \mathrm{hypoexp}(\alpha)$,
then $S_n^{-c}$ ($c > 0$) has distribution $\mathrm{MHF}(1/c, \alpha_1^c, \dots, \alpha_n^c)$. -/
theorem hypoexponentialMeasure_map_rpow_neg_eq_mhfMeasure [Nonempty ι] {c : ℝ} (hc : 0 < c)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) :
    (TauCeti.Probability.hypoexponentialMeasure α).map (fun x : ℝ ↦ x ^ (-c)) =
      mhfMeasure (1 / c) (fun i ↦ (α i) ^ c) := by
  have hlam (i : ι) : 0 < (α i) ^ c := rpow_pos_of_pos (hα i) c
  have hw_eq (i : ι) : mhfWeight (1 / c) (fun j ↦ (α j) ^ c) i = hypoWeight α i := by
    rw [mhfWeight_eq_hypoWeight hlam i]; congr 1; funext j
    rw [← rpow_mul (hα j).le, show c * (1 / c) = 1 by field_simp [hc.ne'], rpow_one]
  rw [hypoexponentialMeasure_eq_withDensity_ofReal hα,
    map_withDensity_eq_withDensity_of_hasDerivAt_Ioi_set measurableSet_Ioi
      (fun x hx ↦ TauCeti.Probability.hypoexponentialPDFReal_of_nonpos α hx.le) (by fun_prop)
      (fun x hx ↦ ⟨rpow_pos_of_pos hx (-c), by
        rw [← rpow_mul hx.le, show -c * -(1 / c) = 1 by field_simp [hc.ne'], rpow_one]⟩)
      (fun y hy ↦ ⟨rpow_pos_of_pos hy (-(1 / c)), by
        rw [← rpow_mul hy.le, neg_mul_neg, one_div_mul_cancel hc.ne', rpow_one]⟩)
      (fun y hy ↦ Real.hasDerivAt_rpow_const (Or.inl hy.ne'))]
  unfold mhfMeasure; rw [signedMixedMeasure_def]; congr 1; funext y; congr 1
  by_cases hy : 0 < y
  · rw [pushforwardDensityU_of_mem hy,
      hypoexponentialPDFReal_eq_sum_div_hypoWeight hα hinj (rpow_pos_of_pos hy (-(1 / c))),
      signedMixedDensity_def, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hw_eq i, div_eq_mul_inv, mul_comm _ (hypoWeight α i)⁻¹, mul_assoc]; congr 1
    have h1 := pushforward_expPDFReal_rpow_neg (t := y) hc (hα i)
    rwa [pushforwardDensityU_of_mem hy] at h1
  · rw [pushforwardDensityU_of_notMem hy, signedMixedDensity_def]
    symm; exact sum_eq_zero fun i _ ↦ by
      rw [frechetPDFReal_of_nonpos (not_lt.mp hy), mul_zero]

omit [Fintype ι] [DecidableEq ι] in
private lemma inj_rpow_pos {k : ℝ} (hk : 0 < k) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (hinj : Function.Injective lam) : Function.Injective (fun i ↦ (lam i) ^ k) := by
  intro i j hij
  have h1 := congrArg (· ^ (1 / k)) hij
  rw [← rpow_mul (hlam i).le, ← rpow_mul (hlam j).le,
    mul_one_div_cancel hk.ne', rpow_one, rpow_one] at h1
  exact hinj h1

/-- Pointwise nonnegativity of `mhfPDFReal` for $k > 0$ and distinct $\lambda_i > 0$. -/
theorem mhfPDFReal_nonneg {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (t : ℝ) :
    0 ≤ mhfPDFReal k lam t := by
  by_cases ht : 0 < t
  · have hα (i : ι) : 0 < (lam i) ^ k := rpow_pos_of_pos (hlam i) k
    unfold mhfPDFReal; rw [signedMixedDensity_def]
    have hrewrite : ∑ i, (mhfWeight k lam i)⁻¹ * frechetPDFReal k (lam i) t =
        TauCeti.Probability.hypoexponentialPDFReal (fun j ↦ (lam j) ^ k) (t ^ (-k)) *
          |-k * t ^ (-k - 1)| := by
      rw [hypoexponentialPDFReal_eq_sum_div_hypoWeight hα (inj_rpow_pos hk hlam hinj)
        (rpow_pos_of_pos ht (-k)), Finset.sum_mul]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mhfWeight_eq_hypoWeight hlam i, div_eq_mul_inv, mul_comm _ (hypoWeight _ i)⁻¹, mul_assoc]
      congr 1
      have h2 := pushforward_expPDFReal_rpow_neg (c := 1 / k) (t := t) (one_div_pos.mpr hk) (hα i)
      rw [pushforwardDensityU_of_mem ht, one_div_one_div,
        ← rpow_mul (hlam i).le, mul_one_div_cancel hk.ne', rpow_one] at h2
      exact h2.symm
    rw [hrewrite]
    exact mul_nonneg (TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _) (abs_nonneg _)
  · unfold mhfPDFReal; rw [signedMixedDensity_def]
    exact le_of_eq (symm (sum_eq_zero fun i _ ↦ by
      rw [frechetPDFReal_of_nonpos (not_lt.mp ht), mul_zero]))

/-- For $k > 0$ and pairwise distinct positive scales $\lambda_i$, `mhfMeasure k lam` is a
probability measure. -/
theorem isProbabilityMeasure_mhfMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) :
    IsProbabilityMeasure (mhfMeasure k lam) := by
  have hα (i : ι) : 0 < (lam i) ^ k := rpow_pos_of_pos (hlam i) k
  have hmap := hypoexponentialMeasure_map_rpow_neg_eq_mhfMeasure (one_div_pos.mpr hk) hα
    (inj_rpow_pos hk hlam hinj)
  have hlam_eq : (fun i ↦ ((lam i) ^ k) ^ (1 / k)) = lam := funext fun i ↦ by
    rw [← rpow_mul (hlam i).le, mul_one_div_cancel hk.ne', rpow_one]
  rw [one_div_one_div, hlam_eq] at hmap
  rw [← hmap]
  have hp := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hα
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, hp.measure_univ]⟩

private lemma sum_inv_mhfWeight_eq_one [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) :
    ∑ i : ι, (mhfWeight k lam i)⁻¹ = 1 := by
  simp_rw [mhfWeight_eq_hypoWeight hlam]
  exact sum_inv_hypoWeight_eq_one (fun i ↦ rpow_pos_of_pos (hlam i) k)
    (inj_rpow_pos hk hlam hinj)

private lemma withDensity_frechetPDFReal_eq (k lam : ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (frechetPDFReal k lam x)) =
      frechetScaleMeasure k lam := by
  rw [frechetScaleMeasure_def]; congr 1; funext x; exact (frechetPDF_eq_ofReal k lam x).symm

/-- **Corollary 3 (Section 5.2, MHF CDF)**: For $t > 0$,
$F_Z(t) = \sum_{i=1}^n \frac{e^{-(t/\lambda_i)^{-k}}}{PF_i}$. -/
theorem cdf_mhfMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : 0 < t) :
    cdf (mhfMeasure k lam) t =
      ∑ i, Real.exp (-(t / lam i) ^ (-k)) / mhfWeight k lam i := by
  rw [mhfMeasure, cdf_signedMixedMeasure univ (sum_inv_mhfWeight_eq_one hk hlam hinj)
    (fun i _ ↦ measurable_frechetPDFReal k (lam i))
    (fun i _ ↦ integrable_frechetPDFReal k (lam i))
    (fun i _ x ↦ frechetPDFReal_nonneg k (lam i) x)
    (fun i _ ↦ integral_frechetPDFReal hk (hlam i)) (mhfPDFReal_nonneg hk hlam hinj) t]
  exact sum_congr rfl fun i _ ↦ by
    rw [withDensity_frechetPDFReal_eq, cdf_frechet_eq hk (hlam i) ht]; ring

/-- **Section 5.2 (MHF reliability function)**: For $t > 0$,
$R_Z(t) = \sum_{i=1}^n \frac{1 - e^{-(t/\lambda_i)^{-k}}}{PF_i}$. -/
theorem survivalFun_mhfMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : 0 < t) :
    survivalFun (mhfMeasure k lam) t =
      ∑ i, (1 - Real.exp (-(t / lam i) ^ (-k))) / mhfWeight k lam i := by
  rw [survivalFun_def, cdf_mhfMeasure hk hlam hinj ht]
  have hsplit : ∑ i, (1 - Real.exp (-(t / lam i) ^ (-k))) / mhfWeight k lam i =
      (∑ i, (mhfWeight k lam i)⁻¹) -
        ∑ i, Real.exp (-(t / lam i) ^ (-k)) / mhfWeight k lam i := by
    rw [← Finset.sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, sum_inv_mhfWeight_eq_one hk hlam hinj]

/-- **Section 5.2 (MHF hazard rate function)**: For $t > 0$,
$h_Z(t) = \frac{\sum_{i=1}^n \frac{k}{\lambda_i}(t/\lambda_i)^{-k-1}e^{-(t/\lambda_i)^{-k}} / PF_i}
{\sum_{i=1}^n (1 - e^{-(t/\lambda_i)^{-k}}) / PF_i}$. -/
theorem hazard_mhfMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : 0 < t) :
    mhfPDFReal k lam t / survivalFun (mhfMeasure k lam) t =
      (∑ i, ((k / lam i) * (t / lam i) ^ (-k - 1) * Real.exp (-(t / lam i) ^ (-k))) /
        mhfWeight k lam i) /
      (∑ i, (1 - Real.exp (-(t / lam i) ^ (-k))) / mhfWeight k lam i) := by
  rw [survivalFun_mhfMeasure hk hlam hinj ht, mhfPDFReal, signedMixedDensity_def]
  congr 1; exact sum_congr rfl fun i _ ↦ by rw [frechetPDFReal_of_pos hk (hlam i) ht]; ring

/-- **Section 5.2 (MHF $h$-th raw moment)**: For $h < k$,
$E[Z^h] = \sum_{i=1}^n \frac{\lambda_i^h \Gamma(1 - h / k)}{PF_i}$. -/
theorem moment_mhfMeasure {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {h : ℕ} (hhk : (h : ℝ) < k) :
    ∫ t, t ^ h ∂mhfMeasure k lam =
      ∑ i, ((lam i) ^ h * Real.Gamma (1 - (h : ℝ) / k)) / mhfWeight k lam i := by
  rw [mhfMeasure, moment_signedMixedMeasure univ (fun i ↦ (mhfWeight k lam i)⁻¹)
    (fun i _ ↦ measurable_frechetPDFReal k (lam i))
    (fun i _ x ↦ frechetPDFReal_nonneg k (lam i) x) (mhfPDFReal_nonneg hk hlam hinj) h
    (fun i _ ↦ by
      have hint_w : Integrable (fun y : ℝ ↦ y ^ (-(h : ℝ)))
          (TauCeti.Probability.weibullMeasure k (lam i)⁻¹) :=
        (TauCeti.Probability.integrable_rpow_weibullMeasure_iff hk (inv_pos.mpr (hlam i))
          (-(h : ℝ))).mpr (by linarith)
      have hint_i : Integrable (fun y : ℝ ↦ (y⁻¹) ^ h)
          (TauCeti.Probability.weibullMeasure k (lam i)⁻¹) := hint_w.congr (by
        filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure k (lam i)⁻¹] with y hy
        rw [← rpow_natCast, inv_rpow hy.le, rpow_neg hy.le])
      have hint_f : Integrable (fun x : ℝ ↦ x ^ h) (frechetScaleMeasure k (lam i)) := by
        rw [frechetScaleMeasure_eq_map_inv_weibullMeasure hk (hlam i)]
        exact (integrable_map_measure (by fun_prop) measurable_inv.aemeasurable).mpr hint_i
      rw [integrable_frechetScaleMeasure_iff] at hint_f
      exact hint_f.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm]))]
  exact sum_congr rfl fun i _ ↦ by rw [withDensity_frechetPDFReal_eq,
    moment_frechet_eq hk (hlam i) hhk]; ring

/-- **Section 5.2 (MHF MGF non-existence for $t > 0$)**: For any $t > 0$, $e^{t x}$ is not
integrable under `mhfMeasure k lam` because the heavy Fréchet tail dominates any exponential. -/
theorem not_integrable_exp_mul_mhfMeasure_of_pos [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : 0 < t) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (mhfMeasure k lam) := by
  intro hint
  let α : ι → ℝ := fun i ↦ (lam i) ^ k
  have hα : ∀ i, 0 < α i := fun i ↦ rpow_pos_of_pos (hlam i) k
  have hmap := hypoexponentialMeasure_map_rpow_neg_eq_mhfMeasure
    (one_div_pos.mpr hk) hα (inj_rpow_pos hk hlam hinj)
  have hlam_eq : (fun i ↦ ((lam i) ^ k) ^ (1 / k)) = lam := funext fun i ↦ by
    rw [← rpow_mul (hlam i).le, mul_one_div_cancel hk.ne', rpow_one]
  rw [one_div_one_div, hlam_eq] at hmap
  rw [← hmap] at hint
  have hg1_meas : Measurable (fun x : ℝ ↦ Real.exp (t * x)) := (measurable_id.const_mul t).exp
  have hrpow_meas : Measurable (fun x : ℝ ↦ x ^ (-(1 / k))) := measurable_id.pow_const _
  have hint_hypo : Integrable (fun x : ℝ ↦ Real.exp (t * x ^ (-(1 / k))))
      (TauCeti.Probability.hypoexponentialMeasure α) :=
    (integrable_map_measure hg1_meas.aestronglyMeasurable hrpow_meas.aemeasurable).mp hint
  rw [TauCeti.Probability.hypoexponentialMeasure_eq_map hα] at hint_hypo
  let μ : Measure (ι → ℝ) := Measure.pi fun i ↦ expMeasure (α i)
  let g : (ι → ℝ) → ℝ := fun x ↦ Real.exp (t * (∑ i, x i) ^ (-(1 / k)))
  have hsum_meas : Measurable (fun x : ι → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum univ fun i _ ↦ measurable_pi_apply i
  have hint_pi : Integrable g μ :=
    (integrable_map_measure (hg1_meas.comp hrpow_meas).aestronglyMeasurable
      hsum_meas.aemeasurable).mp hint_hypo
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (α i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hα i)
  let n : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let A : ℝ := ∑ i : ι, α i
  have hA_pos : 0 < A := Finset.sum_pos (fun i _ ↦ hα i) univ_nonempty
  have hA_le : ∀ i, α i ≤ A :=
    fun i ↦ Finset.single_le_sum (fun j _ ↦ (hα j).le) (mem_univ i)
  let m : ℕ := ⌈(n : ℝ) * k⌉₊ + 1
  have hm_gt : (n : ℝ) * k < (m : ℝ) := by
    have := Nat.le_ceil ((n : ℝ) * k)
    simp only [m, Nat.cast_add, Nat.cast_one]
    linarith
  let p : ℝ := (n : ℝ) - (m : ℝ) / k
  have hp_neg : p < 0 := by
    rw [sub_lt_zero, lt_div_iff₀ hk]
    exact hm_gt
  let C : ℝ := (t ^ m * (n : ℝ) ^ (-(m : ℝ) / k)) / (m.factorial : ℝ) * ∏ i : ι, (α i / 2)
  have hC_pos : 0 < C :=
    mul_pos (div_pos (mul_pos (pow_pos ht m) (rpow_pos_of_pos hn_pos _))
      (Nat.cast_pos.mpr (Nat.factorial_pos m)))
      (Finset.prod_pos fun i _ ↦ half_pos (hα i))
  let I : ℝ := ∫ x, g x ∂μ
  let B : ℝ := max 1 ((I + 1) / C)
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let r : ℝ := min A⁻¹ (B ^ (1 / p))
  have hr_pos : 0 < r := lt_min (inv_pos.mpr hA_pos) (rpow_pos_of_pos hB_pos _)
  have hr_le_inv : r ≤ A⁻¹ := min_le_left _ _
  have hr_le_B : r ≤ B ^ (1 / p) := min_le_right _ _
  let E : Set (ι → ℝ) := Set.pi univ (fun _ : ι ↦ Ioc (0 : ℝ) r)
  have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  let c : ℝ := (t * ((n : ℝ) * r) ^ (-(1 / k))) ^ m / (m.factorial : ℝ)
  have h_lower : ∀ x ∈ E, c ≤ g x := by
    intro x hx
    have hx_pos : ∀ i, 0 < x i := fun i ↦ (hx i (mem_univ i)).1
    have hx_le : ∀ i, x i ≤ r := fun i ↦ (hx i (mem_univ i)).2
    have hsum_pos : 0 < ∑ i, x i := Finset.sum_pos (fun i _ ↦ hx_pos i) univ_nonempty
    have hsum_le : ∑ i, x i ≤ (n : ℝ) * r := by
      calc ∑ i, x i ≤ ∑ _ : ι, r := Finset.sum_le_sum fun i _ ↦ hx_le i
        _ = (n : ℝ) * r := by simp [n]
    have hrpow_le : ((n : ℝ) * r) ^ (-(1 / k)) ≤ (∑ i, x i) ^ (-(1 / k)) :=
      rpow_le_rpow_of_nonpos hsum_pos hsum_le (neg_nonpos.mpr (one_div_nonneg.mpr hk.le))
    have hexp_le : Real.exp (t * ((n : ℝ) * r) ^ (-(1 / k))) ≤ g x :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow_le ht.le)
    exact (Real.pow_div_factorial_le_exp (t * ((n : ℝ) * r) ^ (-(1 / k)))
      (by positivity) m).trans hexp_le
  have hμE : ∏ i : ι, (α i * r / 2) ≤ μ.real E := by
    rw [measureReal_pi_univ]
    have hle_i : ∀ i : ι, α i * r / 2 ≤ (expMeasure (α i)).real (Ioc 0 r) := by
      intro i
      rw [measureReal_expMeasure_Ioc (hα i) hr_pos]
      refine half_le_one_sub_exp_neg (mul_pos (hα i) hr_pos).le ?_
      calc α i * r ≤ A * A⁻¹ := mul_le_mul (hA_le i) hr_le_inv hr_pos.le hA_pos.le
        _ = 1 := mul_inv_cancel₀ hA_pos.ne'
    have hprod_le : ∀ s : Finset ι,
        ∏ i ∈ s, (α i * r / 2) ≤ ∏ i ∈ s, (expMeasure (α i)).real (Ioc 0 r) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (hle_i i) ih
          (Finset.prod_nonneg fun j _ ↦ div_nonneg (mul_nonneg (hα j).le hr_pos.le) (by norm_num))
          measureReal_nonneg
    exact hprod_le univ
  have hc_pos : 0 < c := by positivity
  have hle : C * r ^ p ≤ I := by
    have hint_le := const_mul_measureReal_le_integral μ hE_meas hint_pi
      (fun x ↦ (Real.exp_pos _).le) h_lower
    have hmul_le : c * ∏ i : ι, (α i * r / 2) ≤ c * μ.real E :=
      mul_le_mul_of_nonneg_left hμE hc_pos.le
    have hprod_eq : ∏ i : ι, (α i * r / 2) = (∏ i : ι, (α i / 2)) * r ^ (n : ℝ) := by
      rw [show (fun i : ι ↦ α i * r / 2) = fun i : ι ↦ (α i / 2) * r from
          funext fun i ↦ by ring,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← rpow_natCast]
    have hpow_eq : (((n : ℝ) * r) ^ (-(1 / k))) ^ m =
        (n : ℝ) ^ (-(m : ℝ) / k) * r ^ (-(m : ℝ) / k) := by
      rw [← rpow_natCast, ← rpow_mul (by positivity),
        show -(1 / k) * (m : ℝ) = -(m : ℝ) / k by ring, mul_rpow hn_pos.le hr_pos.le]
    have hr_add : r ^ (-(m : ℝ) / k) * r ^ (n : ℝ) = r ^ p := by
      rw [← rpow_add hr_pos, show -(m : ℝ) / k + (n : ℝ) = p by simp [p]; ring]
    have hC_eq : c * ∏ i : ι, (α i * r / 2) = C * r ^ p := by
      simp only [c, C, mul_pow, hpow_eq, hprod_eq]
      rw [← hr_add]
      ring
    linarith
  have hrp_ge : B ≤ r ^ p := by
    have h1 := rpow_le_rpow_of_nonpos hr_pos hr_le_B hp_neg.le
    rwa [← rpow_mul hB_pos.le, one_div_mul_cancel hp_neg.ne, rpow_one] at h1
  have hCB : I + 1 ≤ C * B := by
    have hdiv : (I + 1) / C ≤ B := le_max_right _ _
    exact (div_le_iff₀' hC_pos).mp hdiv
  have hCrp : C * B ≤ C * r ^ p := mul_le_mul_of_nonneg_left hrp_ge hC_pos.le
  linarith

end MHF

/-! ### Section 5.3: Mixed Hypoexponential Pareto Distribution (MHT) -/

section MHT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transformed partial-fraction product $PT_i = \prod_{j \neq i} (1 - \lambda_i / \lambda_j)$. -/
def mhtWeight (lam : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ univ.erase i, (1 - lam i / lam j)

/-- Real-valued PDF of $\mathrm{MHT}(k, \lambda_1, \dots, \lambda_n)$ with fixed scale $k > 0$ and
distinct positive shapes $\lambda_i > 0$. -/
def mhtPDFReal (k : ℝ) (lam : ι → ℝ) (t : ℝ) : ℝ :=
  signedMixedDensity univ (fun i ↦ (mhtWeight lam i)⁻¹) (fun i ↦ paretoPDFReal k (lam i)) t

/-- Measure of $\mathrm{MHT}(k, \lambda_1, \dots, \lambda_n)$. -/
def mhtMeasure (k : ℝ) (lam : ι → ℝ) : Measure ℝ :=
  signedMixedMeasure univ (fun i ↦ (mhtWeight lam i)⁻¹) (fun i ↦ paretoPDFReal k (lam i))

/-- Pointwise change-of-variables identity pushing an exponential density $\mathrm{Exp}(\alpha)$
under $x \mapsto c e^x$ ($c > 0$) to $\mathrm{Pareto}(c, \alpha)$ on $(c, \infty)$. -/
theorem pushforward_expPDFReal_mul_exp {c α t : ℝ} (hc : 0 < c) (hα : 0 < α) (htc : t ≠ c) :
    pushforwardDensityU (Ioi c) (exponentialPDFReal α)
      (fun y ↦ Real.log (y / c)) (fun y ↦ y⁻¹) t = paretoPDFReal c α t := by
  by_cases ht : c < t
  · have htc_pos : 0 < t / c := div_pos (hc.trans ht) hc
    have hlog_pos : 0 < Real.log (t / c) := Real.log_pos ((one_lt_div hc).mpr ht)
    rw [pushforwardDensityU_of_mem ht, paretoPDFReal, ite_eq_left ht.le]
    unfold exponentialPDFReal; rw [gammaPDFReal, ite_eq_left hlog_pos.le]
    simp only [rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]
    rw [abs_of_pos (inv_pos.mpr (hc.trans ht)), Real.exp_neg,
      mul_comm α (Real.log (t / c)), Real.exp_mul, Real.exp_log htc_pos,
      div_rpow (hc.trans ht).le hc.le, rpow_neg (hc.trans ht).le, rpow_add (hc.trans ht), rpow_one]
    field_simp [(hc.trans ht).ne', hc.ne']
  · rw [pushforwardDensityU_of_notMem ht, paretoPDFReal,
      ite_eq_right (not_le.mpr (lt_of_le_of_ne (not_lt.mp ht) htc))]

/-- **Theorem 11 (Section 5.3, MHT pushforward)**: If $S_n \sim \mathrm{hypoexp}(\alpha)$ with
pairwise distinct positive rates $\alpha_i$, then $c e^{S_n}$ ($c > 0$) has distribution
$\mathrm{MHT}(c, \alpha_1, \dots, \alpha_n)$. -/
theorem hypoexponentialMeasure_map_mul_exp_eq_mhtMeasure [Nonempty ι]
    {c : ℝ} (hc : 0 < c) {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) :
    (TauCeti.Probability.hypoexponentialMeasure α).map (fun x : ℝ ↦ c * Real.exp x) =
      mhtMeasure c α := by
  rw [hypoexponentialMeasure_eq_withDensity_ofReal hα,
    map_withDensity_eq_withDensity_of_hasDerivAt_Ioi_set (w' := fun y ↦ y⁻¹) measurableSet_Ioi
      (fun x hx ↦ TauCeti.Probability.hypoexponentialPDFReal_of_nonpos α hx.le) (by fun_prop)
      (fun x hx ↦ ⟨mem_Ioi.mpr (by
        simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr hx) hc), by
        rw [mul_div_cancel_left₀ _ hc.ne', Real.log_exp]⟩)
      (fun y hy ↦ ⟨Real.log_pos ((one_lt_div hc).mpr hy), by
        rw [Real.exp_log (div_pos (hc.trans hy) hc), mul_div_cancel₀ _ hc.ne']⟩)
      (fun y hy ↦ by
        have hd : HasDerivAt (fun y ↦ Real.log (y / c)) ((1 / c) / (y / c)) y :=
          ((hasDerivAt_id y).div_const c).log (div_ne_zero (hc.trans hy).ne' hc.ne')
        convert hd using 1; field_simp [hc.ne', (hc.trans hy).ne'])]
  unfold mhtMeasure; rw [signedMixedMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne c] with y hyc
  congr 1
  by_cases hy : c < y
  · rw [pushforwardDensityU_of_mem hy,
      hypoexponentialPDFReal_eq_sum_div_hypoWeight hα hinj (Real.log_pos ((one_lt_div hc).mpr hy)),
      signedMixedDensity_def, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mhtWeight, ← hypoWeight_def, div_eq_mul_inv, mul_comm _ (hypoWeight α i)⁻¹, mul_assoc]
    congr 1
    have h1 := pushforward_expPDFReal_mul_exp (t := y) hc (hα i) hyc
    rwa [pushforwardDensityU_of_mem hy] at h1
  · have hy_lt : y < c := lt_of_le_of_ne (not_lt.mp hy) hyc
    rw [pushforwardDensityU_of_notMem hy, signedMixedDensity_def]
    symm; exact sum_eq_zero fun i _ ↦ by
      rw [paretoPDFReal, ite_eq_right (not_le.mpr hy_lt), mul_zero]

private lemma mhtPDFReal_nonneg_of_gt {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : k < t) :
    0 ≤ mhtPDFReal k lam t := by
  unfold mhtPDFReal; rw [signedMixedDensity_def]
  have hrewrite : ∑ i, (mhtWeight lam i)⁻¹ * paretoPDFReal k (lam i) t =
      TauCeti.Probability.hypoexponentialPDFReal lam (Real.log (t / k)) * |t⁻¹| := by
    rw [hypoexponentialPDFReal_eq_sum_div_hypoWeight hlam hinj
      (Real.log_pos ((one_lt_div hk).mpr ht)), Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mhtWeight, ← hypoWeight_def, div_eq_mul_inv, mul_comm _ (hypoWeight lam i)⁻¹, mul_assoc]
    congr 1
    have h2 := pushforward_expPDFReal_mul_exp (t := t) hk (hlam i) ht.ne'
    rw [pushforwardDensityU_of_mem ht] at h2; exact h2.symm
  rw [hrewrite]
  exact mul_nonneg (TauCeti.Probability.hypoexponentialPDFReal_nonneg _ _) (abs_nonneg _)

/-- Pointwise nonnegativity of `mhtPDFReal` for scale $k > 0$ and distinct shapes $\lambda_i > 0$.
-/
theorem mhtPDFReal_nonneg {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (t : ℝ) :
    0 ≤ mhtPDFReal k lam t := by
  rcases lt_trichotomy t k with ht_lt | htk | ht_gt
  · unfold mhtPDFReal; rw [signedMixedDensity_def]
    exact le_of_eq (symm (sum_eq_zero fun i _ ↦ by
      rw [paretoPDFReal, ite_eq_right (not_le.mpr ht_lt), mul_zero]))
  · subst htk
    let g : ℝ → ℝ := fun s ↦
      ∑ i, (mhtWeight lam i)⁻¹ * (lam i * t ^ (lam i) * s ^ (-(lam i + 1)))
    have hg_cont : ContinuousAt g t := by
      change ContinuousAt (fun s ↦ ∑ i ∈ univ,
        (mhtWeight lam i)⁻¹ * (lam i * t ^ (lam i) * s ^ (-(lam i + 1)))) t
      induction (univ : Finset ι) using Finset.induction_on with
      | empty => simp [continuousAt_const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuousAt_const.mul (continuousAt_const.mul
          (continuousAt_id.rpow_const (Or.inl hk.ne')))).add ih
    have hg_eq {s : ℝ} (hs : t ≤ s) : g s = mhtPDFReal t lam s := by
      unfold mhtPDFReal; rw [signedMixedDensity_def]
      exact sum_congr rfl fun i _ ↦ by rw [paretoPDFReal, ite_eq_left hs]
    have h_ev : ∀ᶠ s in 𝓝[>] t, 0 ≤ g s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hg_eq (le_of_lt hs)]; exact mhtPDFReal_nonneg_of_gt hk hlam hinj hs
    rw [← hg_eq le_rfl]; exact ge_of_tendsto hg_cont.continuousWithinAt h_ev
  · exact mhtPDFReal_nonneg_of_gt hk hlam hinj ht_gt

/-- For fixed scale $k > 0$ and pairwise distinct positive shapes $\lambda_i$, `mhtMeasure k lam`
is a probability measure. -/
theorem isProbabilityMeasure_mhtMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) :
    IsProbabilityMeasure (mhtMeasure k lam) := by
  rw [← hypoexponentialMeasure_map_mul_exp_eq_mhtMeasure hk hlam hinj]
  have hp := TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure hlam
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, hp.measure_univ]⟩

private lemma paretoPDFReal_integral_and_integrable {k a : ℝ} (hk : 0 < k) (ha : 0 < a) :
    Integrable (paretoPDFReal k a) ∧ ∫ x, paretoPDFReal k a x = 1 := by
  have _ := isProbabilityMeasure_paretoMeasure hk ha
  have hi : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (paretoMeasure k a) := integrable_const 1
  rw [TauCeti.Probability.integrable_paretoMeasure_iff hk.le ha.le] at hi
  have hint : Integrable (paretoPDFReal k a) := by simpa only [smul_eq_mul, mul_one] using hi
  have h1 := lintegral_paretoPDF_eq_one hk ha; unfold paretoPDF at h1
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ paretoPDFReal_nonneg hk.le ha.le _)] at h1
  exact ⟨hint, ENNReal.ofReal_eq_one.mp h1⟩

private lemma cdf_mhtMeasure_eq_sum [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam) (t : ℝ) :
    cdf (mhtMeasure k lam) t = ∑ i, (mhtWeight lam i)⁻¹ * cdf (paretoMeasure k (lam i)) t := by
  have hA : ∑ i : ι, (mhtWeight lam i)⁻¹ = 1 := sum_inv_hypoWeight_eq_one hlam hinj
  rw [mhtMeasure, cdf_signedMixedMeasure univ hA
    (fun i _ ↦ measurable_paretoPDFReal k (lam i))
    (fun i _ ↦ (paretoPDFReal_integral_and_integrable hk (hlam i)).1)
    (fun i _ x ↦ paretoPDFReal_nonneg hk.le (hlam i).le x)
    (fun i _ ↦ (paretoPDFReal_integral_and_integrable hk (hlam i)).2)
    (mhtPDFReal_nonneg hk hlam hinj) t]
  rfl

/-- **Corollary 4 (Section 5.3, MHT CDF)**: For $t \ge k$,
$F_Z(t) = \sum_{i=1}^n \frac{1 - (k / t)^{\lambda_i}}{PT_i}$. -/
theorem cdf_mhtMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : k ≤ t) :
    cdf (mhtMeasure k lam) t =
      ∑ i, (1 - (k / t) ^ (lam i)) / mhtWeight lam i := by
  rw [cdf_mhtMeasure_eq_sum hk hlam hinj t]
  exact sum_congr rfl fun i _ ↦ by rw [cdf_pareto_eq hk (hlam i) ht]; ring

/-- For $t < k$, the CDF of $\mathrm{MHT}(k, \lambda)$ vanishes. -/
theorem cdf_mhtMeasure_of_lt [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : t < k) :
    cdf (mhtMeasure k lam) t = 0 := by
  rw [cdf_mhtMeasure_eq_sum hk hlam hinj t]
  exact sum_eq_zero fun i _ ↦ by
    rw [TauCeti.Probability.cdf_paretoMeasure_eq hk (hlam i) t, ite_eq_left ht, mul_zero]

/-- **Section 5.3 (MHT reliability function)**: For $t \ge k$,
$R_Z(t) = \sum_{i=1}^n \frac{(k / t)^{\lambda_i}}{PT_i}$. -/
theorem survivalFun_mhtMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : k ≤ t) :
    survivalFun (mhtMeasure k lam) t =
      ∑ i, (k / t) ^ (lam i) / mhtWeight lam i := by
  rw [survivalFun_def, cdf_mhtMeasure hk hlam hinj ht]
  have hsplit : ∑ i, (1 - (k / t) ^ (lam i)) / mhtWeight lam i =
      (∑ i, (mhtWeight lam i)⁻¹) - ∑ i, (k / t) ^ (lam i) / mhtWeight lam i := by
    rw [← Finset.sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, show ∑ i : ι, (mhtWeight lam i)⁻¹ = 1 from sum_inv_hypoWeight_eq_one hlam hinj]
  ring

/-- **Section 5.3 (MHT hazard rate function)**: For $t \ge k$,
$h_Z(t) = \frac{\sum_{i=1}^n \lambda_i k^{\lambda_i} t^{-(\lambda_i + 1)} / PT_i}
{\sum_{i=1}^n (k / t)^{\lambda_i} / PT_i}$. -/
theorem hazard_mhtMeasure [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : k ≤ t) :
    mhtPDFReal k lam t / survivalFun (mhtMeasure k lam) t =
      (∑ i, (lam i * k ^ (lam i) * t ^ (-(lam i + 1))) / mhtWeight lam i) /
        (∑ i, (k / t) ^ (lam i) / mhtWeight lam i) := by
  rw [survivalFun_mhtMeasure hk hlam hinj ht, mhtPDFReal, signedMixedDensity_def]
  congr 1; exact sum_congr rfl fun i _ ↦ by rw [paretoPDFReal, ite_eq_left ht]; ring

/-- **Section 5.3 (MHT $h$-th raw moment)**: For $h < \lambda_i$ for all $i$,
$E[Z^h] = \sum_{i=1}^n \frac{k^h \lambda_i / (\lambda_i - h)}{PT_i}$. -/
theorem moment_mhtMeasure {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {h : ℕ} (hh : ∀ i, (h : ℝ) < lam i) :
    ∫ t, t ^ h ∂mhtMeasure k lam =
      ∑ i, (k ^ h * (lam i / (lam i - (h : ℝ)))) / mhtWeight lam i := by
  rw [mhtMeasure, moment_signedMixedMeasure univ (fun i ↦ (mhtWeight lam i)⁻¹)
    (fun i _ ↦ measurable_paretoPDFReal k (lam i))
    (fun i _ x ↦ paretoPDFReal_nonneg hk.le (hlam i).le x)
    (mhtPDFReal_nonneg hk hlam hinj) h
    (fun i _ ↦ by
      have hint := (TauCeti.Probability.integrable_rpow_paretoMeasure_iff hk (hlam i)
        (h : ℝ)).mpr (hh i)
      rw [TauCeti.Probability.integrable_paretoMeasure_iff hk.le (hlam i).le] at hint
      exact hint.congr (ae_of_all _ fun x ↦ by
        simp only [rpow_natCast, smul_eq_mul, mul_comm]))]
  refine sum_congr rfl fun i _ ↦ ?_
  change (mhtWeight lam i)⁻¹ * ∫ x, x ^ h ∂paretoMeasure k (lam i) = _
  rw [moment_pareto_eq hk (hlam i) (hh i)]; ring

/-- **Section 5.3 (MHT MGF)**: For $t < 0$,
$\Phi_Z(t) = \sum_{i=1}^n \frac{\lambda_i (-k t)^{\lambda_i}
\int_{-k t}^\infty u^{-\lambda_i - 1} e^{-u}\,du}{PT_i}$. -/
theorem mgf_mhtMeasure {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : t < 0) :
    mgf id (mhtMeasure k lam) t =
      ∑ i, (lam i * (-(k * t)) ^ (lam i) *
        ∫ u in Ioi (-(k * t)), u ^ (-lam i - 1) * Real.exp (-u)) / mhtWeight lam i := by
  rw [mhtMeasure, mgf_signedMixedMeasure univ (fun i ↦ (mhtWeight lam i)⁻¹)
    (fun i _ ↦ measurable_paretoPDFReal k (lam i))
    (fun i _ x ↦ paretoPDFReal_nonneg hk.le (hlam i).le x)
    (mhtPDFReal_nonneg hk hlam hinj) t
    (fun i _ ↦ by
      have hint := TauCeti.Probability.integrable_exp_mul_id_paretoMeasure_of_nonpos
        hk (hlam i) ht.le
      rw [TauCeti.Probability.integrable_paretoMeasure_iff hk.le (hlam i).le] at hint
      exact hint.congr (ae_of_all _ fun x ↦ by simp only [smul_eq_mul, mul_comm]))]
  refine sum_congr rfl fun i _ ↦ ?_
  change (mhtWeight lam i)⁻¹ * mgf id (paretoMeasure k (lam i)) t = _
  rw [mgf_pareto_eq hk (hlam i) ht,
    Real.upperIncompleteGamma_eq_integral
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le ht.le)),
    div_eq_mul_inv, mul_comm _ (mhtWeight lam i)⁻¹]

/-- **Section 5.3 (MHT MGF via upper incomplete Gamma)**: For $t < 0$,
$\Phi_Z(t) = \sum_{i=1}^n \frac{\lambda_i (-k t)^{\lambda_i}
\Gamma(-\lambda_i, -k t)}{PT_i}$. -/
theorem mgf_mhtMeasure_eq_upperIncompleteGamma {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : t < 0) :
    mgf id (mhtMeasure k lam) t =
      ∑ i, (lam i * (-(k * t)) ^ (lam i) *
        Real.upperIncompleteGamma (-lam i) (-(k * t))) / mhtWeight lam i := by
  rw [mgf_mhtMeasure hk hlam hinj ht]
  have hx : 0 ≤ -(k * t) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le ht.le)
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.upperIncompleteGamma_eq_integral hx]

/-- **Section 5.3 (MHT MGF non-existence for $t > 0$)**: For any $t > 0$, $e^{t x}$ is not
integrable under `mhtMeasure k lam` because the heavy Pareto tail dominates any exponential. -/
theorem not_integrable_exp_mul_mhtMeasure_of_pos [Nonempty ι] {k : ℝ} (hk : 0 < k)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hinj : Function.Injective lam)
    {t : ℝ} (ht : 0 < t) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (mhtMeasure k lam) := by
  intro hint
  rw [← hypoexponentialMeasure_map_mul_exp_eq_mhtMeasure hk hlam hinj,
    TauCeti.Probability.hypoexponentialMeasure_eq_map hlam] at hint
  let μ : Measure (ι → ℝ) := Measure.pi fun i ↦ expMeasure (lam i)
  let g : (ι → ℝ) → ℝ := fun x ↦ Real.exp (t * (k * Real.exp (∑ i, x i)))
  have hg1_meas : Measurable (fun x : ℝ ↦ Real.exp (t * x)) := (measurable_id.const_mul t).exp
  have hg2_meas : Measurable (fun x : ℝ ↦ k * Real.exp x) := measurable_id.exp.const_mul k
  have hsum_meas : Measurable (fun x : ι → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum univ fun i _ ↦ measurable_pi_apply i
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (t * (k * Real.exp x)))
      (μ.map (fun x : ι → ℝ ↦ ∑ i, x i)) :=
    (integrable_map_measure hg1_meas.aestronglyMeasurable hg2_meas.aemeasurable).mp hint
  have hint_pi : Integrable g μ :=
    (integrable_map_measure (hg1_meas.comp hg2_meas).aestronglyMeasurable
      hsum_meas.aemeasurable).mp hint1
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (lam i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hlam i)
  let i₀ : ι := Classical.arbitrary ι
  let I : ℝ := ∫ x, g x ∂μ
  let U : ℝ := max 1 (2 * (lam i₀ + 1) / (t * k))
  let R : ℝ := max U (I + 1)
  have hU_le_R : U ≤ R := le_max_left _ _
  have hI_le_R : I + 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := lt_of_lt_of_le (zero_lt_one.trans_le (le_max_left _ _)) hU_le_R
  let E : Set (ι → ℝ) := Set.pi univ (fun i : ι ↦ if i = i₀ then Ioi R else Ioi (0 : ℝ))
  have hE_meas : MeasurableSet E :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Ioi
  have h_lower : ∀ x ∈ E, Real.exp ((lam i₀ + 1) * R) ≤ g x := by
    intro x hx
    have hx_i₀ : R < x i₀ := by
      have := hx i₀ (mem_univ i₀)
      simpa using this
    have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ by
      have hxi := hx i (mem_univ i)
      dsimp only at hxi
      split_ifs at hxi
      · exact (hR_pos.trans hxi).le
      · exact hxi.le
    have hsum_ge : x i₀ ≤ ∑ i, x i := Finset.single_le_sum (fun i _ ↦ hx_nonneg i) (mem_univ i₀)
    have hR_le_sum : R ≤ ∑ i, x i := hx_i₀.le.trans hsum_ge
    have hu_ge : U ≤ ∑ i, x i := hU_le_R.trans hR_le_sum
    have hlin : (lam i₀ + 1) * R ≤ (lam i₀ + 1) * (∑ i, x i) :=
      mul_le_mul_of_nonneg_left hR_le_sum (by linarith [hlam i₀])
    have hexp : (lam i₀ + 1) * (∑ i, x i) ≤ (t * k) * Real.exp (∑ i, x i) :=
      mul_le_mul_exp_of_max_le (mul_pos ht hk) hu_ge
    exact Real.exp_le_exp.mpr (by linarith [show (t * k) * Real.exp (∑ i, x i) =
      t * (k * Real.exp (∑ i, x i)) by ring])
  have hμE : μ.real E = Real.exp (-(lam i₀ * R)) := by
    rw [measureReal_pi_univ, ← Finset.mul_prod_erase univ _ (mem_univ i₀)]
    simp only [↓reduceIte]
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure (hlam i₀) R, ite_eq_left hR_pos.le]
    have hprod_one :
        ∏ i ∈ univ.erase i₀,
          (expMeasure (lam i)).real (if i = i₀ then Ioi R else Ioi 0) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [ite_eq_right (mem_erase.mp hi).1,
        TauCeti.Probability.measureReal_Ioi_expMeasure (hlam i) 0,
        ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero]
    rw [hprod_one, mul_one]
  have hle := const_mul_measureReal_le_integral μ hE_meas hint_pi
    (fun x ↦ (Real.exp_pos _).le) h_lower
  rw [hμE, ← Real.exp_add, show (lam i₀ + 1) * R + -(lam i₀ * R) = R by ring] at hle
  have hR_exp : R + 1 ≤ Real.exp R := Real.add_one_le_exp R
  linarith

end MHT

end Papers.arxiv_2211_06585
