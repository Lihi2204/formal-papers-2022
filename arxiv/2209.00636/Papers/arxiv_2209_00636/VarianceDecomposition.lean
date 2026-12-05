module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Dustin, Bertrand Clarke, "Testing for
   the Important Components of Posterior Predictive Variance", arXiv:2209.00636 (v1),
   https://arxiv.org/abs/2209.00636. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CondVar
public import PaperLib.Probability.Moments.ConditionalCovariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Posterior Predictive Variance Decompositions ("P-ANOVA")

Formalization of Section 1 (`\eqref{CLTform}`, `\eqref{PIalpha}`, `\eqref{lawtotalvariance}`) and
Section 3.1.1 Proposition 1 (`\label{General_pred_variance_prop}`, `\eqref{Conditional_Var_sum}`,
`\eqref{condensed_var}`, Table 2 `\label{vartable}`) of Dean Dustin and Bertrand Clarke,
*Testing for the Important Components of Posterior Predictive Variance* (`arXiv:2209.00636v1`,
`siuro_article.tex`), proved under standard Lean axioms on
canonical `Mathlib` and `PaperLib` conditional-variance carriers.

## Main declarations

* `Papers.arxiv_2209_00636.predictiveInterval`: closed symmetric prediction interval
  `loc ± width` (`\eqref{PIalpha}`), with `predictiveInterval_coverage`,
  `condVar_sub_condExp_ae_eq`, and `variance_div_sqrt_variance` (`\eqref{CLTform}`).
* `Papers.arxiv_2209_00636.lawTotalVariance_cond`,
  `Papers.arxiv_2209_00636.lawTotalVariance_cond_given`,
  `Papers.arxiv_2209_00636.lawTotalVariance_given`: law of total predictive variance
  (`\eqref{lawtotalvariance}`).
* `Papers.arxiv_2209_00636.factorFiltration`,
  `Papers.arxiv_2209_00636.generalPredVariance_clause_i_telescope`,
  `Papers.arxiv_2209_00636.generalPredVariance_clause_i`,
  `Papers.arxiv_2209_00636.generalPredVariance_clause_i_integral`,
  `Papers.arxiv_2209_00636.factorPredVariance_clause_i`: Proposition 1, Clause (i)
  (`\eqref{Conditional_Var_sum}`, Table 2 `\label{vartable}`).
* `Papers.arxiv_2209_00636.generalPredVariance_clause_ii`,
  `Papers.arxiv_2209_00636.generalPredVariance_clause_ii_integral`,
  `Papers.arxiv_2209_00636.factorPredVariance_clause_ii`: Proposition 1, Clause (ii)
  (`\eqref{condensed_var}`).
* `Papers.arxiv_2209_00636.generalPredVariance_proportion_mem_Icc`,
  `Papers.arxiv_2209_00636.generalPredVariance_proportions_sum_eq_one`,
  `Papers.arxiv_2209_00636.variance_condExp_eq_zero_iff_ae_const`,
  `Papers.arxiv_2209_00636.integral_condVar_eq_zero_iff`: nonnegativity, variance-proportion
  bounds and unit-sum identity, and vanishing characterizations for P-ANOVA components.

## Source correspondence

* `siuro_article.tex` L109–143 (`\eqref{CLTform}`, `\eqref{PIalpha}`):
  `predictiveInterval`, `predictiveInterval_coverage`, `condVar_condExp_eq_zero`,
  `condVar_sub_condExp_ae_eq_add`, `condVar_sub_condExp_ae_eq`, `variance_div_sqrt_variance`.
* `siuro_article.tex` L173–189 (`\eqref{lawtotalvariance}`):
  `lawTotalVariance_cond`, `lawTotalVariance_cond_given`, `lawTotalVariance_given`,
  `variance_condExp_eq_zero_iff_ae_const`, `integral_condVar_eq_zero_iff`.
* `siuro_article.tex` L580–644 (Proposition 1 `\label{General_pred_variance_prop}`,
  `\eqref{Conditional_Var_sum}`, `\eqref{condensed_var}`, Table 2 `\label{vartable}`):
  `factorFiltration`, `generalPredVariance_clause_i_telescope`, `generalPredVariance_clause_i`,
  `generalPredVariance_clause_i_integral`, `factorPredVariance_clause_i`,
  `generalPredVariance_clause_ii`, `generalPredVariance_clause_ii_integral`,
  `factorPredVariance_clause_ii`, `generalPredVariance_proportion_mem_Icc`,
  `generalPredVariance_proportions_sum_eq_one`.

## Formalization Notes

None in the scope of this module (Proposition 1 and Section 1 identities hold unconditionally on
square-integrable random variables).
-/

public section

namespace Papers.arxiv_2209_00636

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped MeasureTheory ProbabilityTheory ENNReal BigOperators

/-! ### 1. Predictive Intervals and Normalized Location-Scale Identity -/

section PredictiveIntervals

/-- Symmetric closed predictive interval `loc ± width` (`\eqref{PIalpha}`). -/
def predictiveInterval (loc width : ℝ) : Set ℝ :=
  Set.Icc (loc - width) (loc + width)

/-- Unfolding formula for `predictiveInterval`. -/
theorem predictiveInterval_def (loc width : ℝ) :
    predictiveInterval loc width = Set.Icc (loc - width) (loc + width) := by
  rfl

/-- Membership characterization for `predictiveInterval`. -/
@[simp, grind =]
theorem mem_predictiveInterval_iff (loc width y : ℝ) :
    y ∈ predictiveInterval loc width ↔ loc - width ≤ y ∧ y ≤ loc + width := by
  rw [predictiveInterval_def]
  exact Set.mem_Icc

/-- Characterization of `predictiveInterval` in terms of absolute deviation from `loc`. -/
theorem mem_predictiveInterval_iff_abs_sub_le (loc width y : ℝ) :
    y ∈ predictiveInterval loc width ↔ |y - loc| ≤ width := by
  rw [mem_predictiveInterval_iff, abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Any point in `predictiveInterval loc width` deviates from `loc` by at most `width`. -/
theorem abs_sub_le_of_mem_predictiveInterval {loc width y : ℝ}
    (hy : y ∈ predictiveInterval loc width) : |y - loc| ≤ width :=
  (mem_predictiveInterval_iff_abs_sub_le loc width y).mp hy

/-- Any point with `|y - loc| < width` belongs to `predictiveInterval loc width`. -/
theorem mem_predictiveInterval_of_abs_sub_lt {loc width y : ℝ} (hy : |y - loc| < width) :
    y ∈ predictiveInterval loc width :=
  (mem_predictiveInterval_iff_abs_sub_le loc width y).mpr hy.le

/-- `predictiveInterval loc width` is nonempty if and only if `0 ≤ width`. -/
@[simp]
theorem nonempty_predictiveInterval_iff (loc width : ℝ) :
    (predictiveInterval loc width).Nonempty ↔ 0 ≤ width := by
  rw [predictiveInterval_def, Set.nonempty_Icc]
  constructor <;> intro h <;> linarith

/-- Metric diameter (width) of `predictiveInterval loc width` equals `2 * width` when `0 ≤ width`
(`siuro_article.tex` L128–129). -/
theorem diam_predictiveInterval {loc width : ℝ} (hw : 0 ≤ width) :
    Metric.diam (predictiveInterval loc width) = 2 * width := by
  rw [predictiveInterval_def, Real.diam_Icc (by linarith)]
  ring

/-- Chebyshev lower bound on predictive coverage in standard-deviation units `c > 0`
(`\eqref{CLTform}`, `\eqref{PIalpha}`). -/
theorem predictiveInterval_coverage {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hvar : 0 < Var[Y; μ]) {c : ℝ} (hc : 0 < c) :
    1 - 1 / c ^ 2 ≤ μ.real {ω | |Y ω - ∫ ω', Y ω' ∂μ| < c * √Var[Y; μ]} := by
  let ε : ℝ := c * √Var[Y; μ]
  have hε : 0 < ε := mul_pos hc (Real.sqrt_pos.mpr hvar)
  have hcheb : μ {ω | ε ≤ |Y ω - ∫ ω', Y ω' ∂μ|} ≤ ENNReal.ofReal (Var[Y; μ] / ε ^ 2) :=
    meas_ge_le_variance_div_sq hY hε
  have hratio : Var[Y; μ] / ε ^ 2 = 1 / c ^ 2 := by
    have hsq : (√Var[Y; μ]) ^ 2 = Var[Y; μ] := Real.sq_sqrt hvar.le
    calc
      Var[Y; μ] / (c * √Var[Y; μ]) ^ 2 = Var[Y; μ] / (c ^ 2 * (√Var[Y; μ]) ^ 2) := by ring
      _ = Var[Y; μ] / (c ^ 2 * Var[Y; μ]) := by rw [hsq]
      _ = 1 / c ^ 2 := by field_simp [hvar.ne', hc.ne']
  rw [hratio] at hcheb
  have hs_null : NullMeasurableSet {ω | |Y ω - ∫ ω', Y ω' ∂μ| < ε} μ :=
    ((hY.aemeasurable.sub_const _).norm).nullMeasurable measurableSet_Iio
  have hcompl : {ω | |Y ω - ∫ ω', Y ω' ∂μ| < ε}ᶜ = {ω | ε ≤ |Y ω - ∫ ω', Y ω' ∂μ|} := by
    ext ω; simp [not_lt]
  have hadd := measure_add_measure_compl₀ hs_null
  rw [measure_univ, hcompl] at hadd
  have hle_real : μ.real {ω | ε ≤ |Y ω - ∫ ω', Y ω' ∂μ|} ≤ 1 / c ^ 2 := by
    rw [measureReal_def]
    calc
      (μ {ω | ε ≤ |Y ω - ∫ ω', Y ω' ∂μ|}).toReal ≤ (ENNReal.ofReal (1 / c ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = 1 / c ^ 2 := ENNReal.toReal_ofReal (by positivity)
  have hsum_real : μ.real {ω | |Y ω - ∫ ω', Y ω' ∂μ| < ε} +
      μ.real {ω | ε ≤ |Y ω - ∫ ω', Y ω' ∂μ|} = 1 := by
    simp only [measureReal_def]
    have hne1 : μ {ω | |Y ω - ∫ ω', Y ω' ∂μ| < ε} ≠ ⊤ := measure_ne_top μ _
    have hne2 : μ {ω | ε ≤ |Y ω - ∫ ω', Y ω' ∂μ|} ≠ ⊤ := measure_ne_top μ _
    rw [← ENNReal.toReal_add hne1 hne2, hadd, ENNReal.toReal_one]
  linarith

/-- Conditional variance of the conditional expectation `μ[Y | mD]` given `mD` is `0`. -/
theorem condVar_condExp_eq_zero {Ω : Type*} {m₀ mD : MeasurableSpace Ω}
    (hmD : mD ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (Y : Ω → ℝ) :
    Var[μ[Y | mD]; μ | mD] = 0 :=
  condVar_of_stronglyMeasurable_eq_zero (hm := hmD) stronglyMeasurable_condExp
    integrable_condExp

/-- Intermediate expansion in Section 1: conditional variance of the centered residual
`Y - μ[Y | mD]` equals `Var[Y; μ | mD] + Var[μ[Y | mD]; μ | mD]`. -/
theorem condVar_sub_condExp_ae_eq_add {Ω : Type*} {m₀ mD : MeasurableSpace Ω}
    (hmD : mD ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) :
    Var[Y - μ[Y | mD]; μ | mD] =ᵐ[μ] Var[Y; μ | mD] + Var[μ[Y | mD]; μ | mD] := by
  have hcov0 : cov[Y, μ[Y | mD]; μ | mD] = 0 := by
    rw [condCov_comm]
    exact condCov_of_stronglyMeasurable_left (hm := hmD) stronglyMeasurable_condExp
      integrable_condExp
  have hYm : MemLp (μ[Y | mD]) 2 μ := hY.condExp one_le_two
  filter_upwards [condVar_sub_ae (m := mD) hY hYm] with ω hω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcov0, Pi.zero_apply,
    mul_zero, sub_zero] at hω ⊢
  exact hω

/-- Conditional variance of the centered residual `Y - μ[Y | mD]` equals `Var[Y; μ | mD]`. -/
theorem condVar_sub_condExp_ae_eq {Ω : Type*} {m₀ mD : MeasurableSpace Ω}
    (hmD : mD ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) :
    Var[Y - μ[Y | mD]; μ | mD] =ᵐ[μ] Var[Y; μ | mD] := by
  filter_upwards [condVar_sub_condExp_ae_eq_add hmD hY] with ω hω
  simp only [Pi.add_apply, condVar_condExp_eq_zero hmD Y, Pi.zero_apply, add_zero] at hω
  exact hω

/-- Unconditional residual variance equals `Var[Y; μ]`. -/
theorem variance_sub_integral_eq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable Y μ) :
    Var[fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ; μ] = Var[Y; μ] :=
  variance_sub_const hY _

/-- Standardized predictive residual `(Y - E[Y]) / √Var[Y]` (`\eqref{CLTform}`) has variance `1`
whenever `0 < Var[Y; μ]`. -/
theorem variance_div_sqrt_variance {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEStronglyMeasurable Y μ) (hvar : 0 < Var[Y; μ]) :
    Var[fun ω ↦ (Y ω - ∫ ω', Y ω' ∂μ) / √Var[Y; μ]; μ] = 1 := by
  simp_rw [div_eq_mul_inv, mul_comm _ (√Var[Y; μ])⁻¹]
  rw [variance_const_mul, variance_sub_integral_eq hY, inv_pow, Real.sq_sqrt hvar.le,
    inv_mul_cancel₀ hvar.ne']

end PredictiveIntervals

/-! ### 2. Law of Total Predictive Variance -/

section LawOfTotalVariance

/-- **Law of total predictive variance** (`\eqref{lawtotalvariance}`), conditional on data `mD`
and a modeling choice σ-algebra `mV`. -/
theorem lawTotalVariance_cond {Ω : Type*} {m₀ mD mV : MeasurableSpace Ω}
    (hmD : mD ≤ m₀) (hmV : mV ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    μ[Var[Y; μ | mD ⊔ mV] | mD] + Var[μ[Y | mD ⊔ mV]; μ | mD] =ᵐ[μ] Var[Y; μ | mD] :=
  condExp_condVar_add_condVar_condExp le_sup_left (sup_le hmD hmV) hY

/-- **Law of total predictive variance** (`\eqref{lawtotalvariance}`), conditional on data `mD`
and a measurable factor `V : Ω → γ`. -/
theorem lawTotalVariance_cond_given {Ω γ : Type*} {mD : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [mγ : MeasurableSpace γ] (hmD : mD ≤ m₀) {V : Ω → γ}
    (hV : Measurable V) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) :
    μ[Var[Y; μ | mD ⊔ mγ.comap V] | mD] + Var[μ[Y | mD ⊔ mγ.comap V]; μ | mD] =ᵐ[μ]
      Var[Y; μ | mD] :=
  lawTotalVariance_cond hmD hV.comap_le hY

/-- **Law of total predictive variance** (`\eqref{lawtotalvariance}`) at fixed data (`mD = ⊥`),
for a measurable factor `V : Ω → γ`. -/
theorem lawTotalVariance_given {Ω γ : Type*} {m₀ : MeasurableSpace Ω}
    [MeasurableSpace γ] {V : Ω → γ} (hV : Measurable V) {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    μ[condVarGiven V Y μ] + Var[condExpGiven V Y μ; μ] = Var[Y; μ] :=
  integral_condVarGiven_add_variance hV hY

end LawOfTotalVariance

/-! ### 3. Proposition 1 (`General_pred_variance_prop`): BMA $K$-Factor P-ANOVA -/

section GeneralPredVariance

/-- Cumulative factor filtration generated by base σ-algebra `mD` together with the first `k`
modeling factors `V 0, ..., V (k - 1)`. -/
@[instance_reducible]
def factorFiltration {Ω : Type*} {K : ℕ} (mD : MeasurableSpace Ω) {α : Fin K → Type*}
    [∀ k, MeasurableSpace (α k)] (V : Π k : Fin K, Ω → α k)
    (k : Fin (K + 1)) : MeasurableSpace Ω :=
  mD ⊔ ⨆ j : Fin k.1, MeasurableSpace.comap (V ⟨j.1, by omega⟩) inferInstance

/-- Unfolding formula for `factorFiltration`. -/
theorem factorFiltration_def {Ω : Type*} {K : ℕ} (mD : MeasurableSpace Ω) {α : Fin K → Type*}
    [∀ k, MeasurableSpace (α k)] (V : Π k : Fin K, Ω → α k) (k : Fin (K + 1)) :
    factorFiltration mD V k =
      mD ⊔ ⨆ j : Fin k.1, MeasurableSpace.comap (V ⟨j.1, by omega⟩) inferInstance := by
  rfl

/-- At step `0`, `factorFiltration` equals the base σ-algebra `mD`. -/
@[simp]
theorem factorFiltration_zero {Ω : Type*} {K : ℕ} (mD : MeasurableSpace Ω) {α : Fin K → Type*}
    [∀ k, MeasurableSpace (α k)] (V : Π k : Fin K, Ω → α k) :
    factorFiltration mD V 0 = mD := by
  simp [factorFiltration_def]

/-- At step `K`, `factorFiltration` adjoins all `K` factors `V 0, ..., V (K - 1)`. -/
theorem factorFiltration_last {Ω : Type*} {K : ℕ} (mD : MeasurableSpace Ω) {α : Fin K → Type*}
    [∀ k, MeasurableSpace (α k)] (V : Π k : Fin K, Ω → α k) :
    factorFiltration mD V (Fin.last K) =
      mD ⊔ ⨆ j : Fin K, MeasurableSpace.comap (V j) inferInstance := by
  rw [factorFiltration_def]
  simp only [Fin.val_last]

/-- Successor step of `factorFiltration` adjoins the factor `V k`. -/
theorem factorFiltration_succ {Ω : Type*} {K : ℕ} (mD : MeasurableSpace Ω) {α : Fin K → Type*}
    [∀ k, MeasurableSpace (α k)] (V : Π k : Fin K, Ω → α k) (k : Fin K) :
    factorFiltration mD V k.succ =
      factorFiltration mD V k.castSucc ⊔ MeasurableSpace.comap (V k) inferInstance := by
  simp only [factorFiltration_def, Fin.val_succ, Fin.val_castSucc]
  refine le_antisymm ?_ ?_
  · refine sup_le (le_sup_left.trans le_sup_left) (iSup_le fun j ↦ ?_)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hj | hj
    · exact (le_iSup (fun j' : Fin k.1 ↦
          MeasurableSpace.comap (V ⟨j'.1, by omega⟩) inferInstance)
        ⟨j.1, hj⟩).trans (le_sup_right.trans le_sup_left)
    · have hidx : (⟨j.1, by omega⟩ : Fin K) = k := Fin.ext hj
      rw [hidx]
      exact le_sup_right
  · refine sup_le (sup_le le_sup_left (iSup_le fun j ↦ ?_)) ?_
    · exact (le_iSup (fun j' : Fin (k.1 + 1) ↦
          MeasurableSpace.comap (V ⟨j'.1, by omega⟩) inferInstance)
        ⟨j.1, Nat.lt_succ_of_lt j.2⟩).trans le_sup_right
    · exact (le_iSup (fun j' : Fin (k.1 + 1) ↦
          MeasurableSpace.comap (V ⟨j'.1, by omega⟩) inferInstance)
        ⟨k.1, Nat.lt_succ_self k.1⟩).trans le_sup_right

/-- At step `1` (`1 ≤ K`), `factorFiltration` adjoins the first factor `V 0`. -/
theorem factorFiltration_one {Ω : Type*} {K : ℕ} (hK : 1 ≤ K) (mD : MeasurableSpace Ω)
    {α : Fin K → Type*} [∀ k, MeasurableSpace (α k)] (V : Π k : Fin K, Ω → α k) :
    factorFiltration mD V ⟨1, by omega⟩ =
      mD ⊔ MeasurableSpace.comap (V ⟨0, hK⟩) inferInstance := by
  simpa using factorFiltration_succ mD V ⟨0, hK⟩

/-- `factorFiltration` is monotone in `k : Fin (K + 1)`. -/
theorem monotone_factorFiltration {Ω : Type*} {K : ℕ} (mD : MeasurableSpace Ω)
    {α : Fin K → Type*} [∀ k, MeasurableSpace (α k)] (V : Π k : Fin K, Ω → α k) :
    Monotone (factorFiltration mD V) := by
  intro a b hab
  rw [factorFiltration_def, factorFiltration_def]
  refine sup_le le_sup_left (iSup_le fun j ↦ ?_)
  exact (le_iSup (fun j' : Fin b.1 ↦
      MeasurableSpace.comap (V ⟨j'.1, by omega⟩) inferInstance)
    ⟨j.1, lt_of_lt_of_le j.2 hab⟩).trans le_sup_right

/-- If `mD ≤ m₀` and each factor `V k` is measurable, every level of `factorFiltration` lies
below `m₀`. -/
theorem factorFiltration_le {Ω : Type*} {K : ℕ} {mD : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (hmD : mD ≤ m₀) {α : Fin K → Type*} [∀ k, MeasurableSpace (α k)]
    {V : Π k : Fin K, Ω → α k} (hV : ∀ k, Measurable (V k)) (k : Fin (K + 1)) :
    factorFiltration mD V k ≤ m₀ := by
  rw [factorFiltration_def]
  exact sup_le hmD (iSup_le fun j ↦ (hV ⟨j.1, by omega⟩).comap_le)

private lemma condExp_condVar_telescope_aux {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    ∀ {K : ℕ} (ℱ : Fin (K + 1) → MeasurableSpace Ω), Monotone ℱ → ℱ (Fin.last K) ≤ m₀ →
      Var[Y; μ | ℱ 0] =ᵐ[μ]
        μ[Var[Y; μ | ℱ (Fin.last K)] | ℱ 0] +
          ∑ k : Fin K, μ[Var[μ[Y | ℱ k.succ]; μ | ℱ k.castSucc] | ℱ 0]
  | 0, ℱ, _, hℱ0 => by
    have hself : μ[Var[Y; μ | ℱ 0] | ℱ 0] = Var[Y; μ | ℱ 0] :=
      condExp_of_stronglyMeasurable hℱ0 stronglyMeasurable_condVar integrable_condVar
    rw [Fin.last_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, hself]
  | n + 1, ℱ, hℱ, hℱn => by
    let ℱ' : Fin (n + 1) → MeasurableSpace Ω := fun j ↦ ℱ j.castSucc
    have hℱ' : Monotone ℱ' := fun a b hab ↦ hℱ (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hℱ'last : ℱ' (Fin.last n) ≤ m₀ := (hℱ (Fin.le_last _)).trans hℱn
    have ih := condExp_condVar_telescope_aux hY ℱ' hℱ' hℱ'last
    have hlast_eq : ℱ' (Fin.last n) = ℱ (Fin.last n).castSucc := rfl
    have h0_eq : ℱ' 0 = ℱ 0 := rfl
    have hstep := condExp_condVar_add_condVar_condExp (μ := μ)
      (hℱ (Fin.castSucc_le_succ (Fin.last n))) (by simpa [Fin.succ_last] using hℱn) hY
    have hcond : μ[Var[Y; μ | ℱ (Fin.last n).castSucc] | ℱ 0] =ᵐ[μ]
        μ[μ[Var[Y; μ | ℱ (Fin.last (n + 1))] | ℱ (Fin.last n).castSucc] +
          Var[μ[Y | ℱ (Fin.last (n + 1))]; μ | ℱ (Fin.last n).castSucc] | ℱ 0] := by
      refine condExp_congr_ae ?_
      simpa [Fin.succ_last] using hstep.symm
    have h0le : ℱ 0 ≤ ℱ (Fin.last n).castSucc := hℱ (Fin.zero_le _)
    have hle_last : ℱ (Fin.last n).castSucc ≤ m₀ := hℱ'last
    have hint1 :
        Integrable (μ[Var[Y; μ | ℱ (Fin.last (n + 1))] | ℱ (Fin.last n).castSucc]) μ :=
      integrable_condExp
    have hint2 :
        Integrable (Var[μ[Y | ℱ (Fin.last (n + 1))]; μ | ℱ (Fin.last n).castSucc]) μ :=
      integrable_condVar
    have hadd := condExp_add hint1 hint2 (ℱ 0)
    have htower := condExp_condExp_of_le (μ := μ) (f := Var[Y; μ | ℱ (Fin.last (n + 1))])
      h0le hle_last
    rw [h0_eq, hlast_eq] at ih
    filter_upwards [ih, hcond, hadd, htower] with ω h1 h2 h3 h4
    simp only [Pi.add_apply, Finset.sum_apply] at h1 h2 h3 h4 ⊢
    rw [h1, h2, h3, h4, Fin.sum_univ_castSucc]
    simp only [ℱ', Fin.castSucc_succ, Fin.succ_last]
    ring

/-- **Proposition 1, Clause (i)** (general telescoping form for all `K : ℕ`):
for any monotone filtration `ℱ : Fin (K + 1) → MeasurableSpace Ω` with `ℱ (Fin.last K) ≤ m₀`,
the conditional predictive variance given `ℱ 0` decomposes into expected terminal conditional
variance plus the `K` between-level variance contributions. -/
theorem generalPredVariance_clause_i_telescope {Ω : Type*} {K : ℕ}
    {m₀ : MeasurableSpace Ω} (ℱ : Fin (K + 1) → MeasurableSpace Ω) (hℱ : Monotone ℱ)
    (hℱK : ℱ (Fin.last K) ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) :
    Var[Y; μ | ℱ 0] =ᵐ[μ]
      μ[Var[Y; μ | ℱ (Fin.last K)] | ℱ 0] +
        ∑ k : Fin K, μ[Var[μ[Y | ℱ k.succ]; μ | ℱ k.castSucc] | ℱ 0] :=
  condExp_condVar_telescope_aux hY ℱ hℱ hℱK

/-- **Proposition 1, Clause (i)** (`\eqref{Conditional_Var_sum}`, for `1 ≤ K`):
separates the outer factor term `Var[μ[Y | ℱ 1]; μ | ℱ 0]` from the inner `K - 1` conditional
variance terms and the residual `μ[Var[Y; μ | ℱ (Fin.last K)] | ℱ 0]`. At `K = 1`, the middle
sum over `Fin 0` vanishes and this recovers `\eqref{lawtotalvariance}`. -/
theorem generalPredVariance_clause_i {Ω : Type*} {K : ℕ} (hK : 1 ≤ K)
    {m₀ : MeasurableSpace Ω} (ℱ : Fin (K + 1) → MeasurableSpace Ω) (hℱ : Monotone ℱ)
    (hℱK : ℱ (Fin.last K) ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) :
    Var[Y; μ | ℱ 0] =ᵐ[μ]
      μ[Var[Y; μ | ℱ (Fin.last K)] | ℱ 0] +
        (∑ k : Fin (K - 1),
          μ[Var[μ[Y | ℱ ⟨k.1 + 2, by omega⟩]; μ | ℱ ⟨k.1 + 1, by omega⟩] | ℱ 0]) +
        Var[μ[Y | ℱ ⟨1, by omega⟩]; μ | ℱ 0] := by
  have h0 : ℱ 0 ≤ m₀ := (hℱ (Fin.zero_le _)).trans hℱK
  have hfirst :
      μ[Var[μ[Y | ℱ ⟨1, by omega⟩]; μ | ℱ 0] | ℱ 0] =
        Var[μ[Y | ℱ ⟨1, by omega⟩]; μ | ℱ 0] :=
    condExp_of_stronglyMeasurable h0 stronglyMeasurable_condVar integrable_condVar
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 1 := ⟨K - 1, by omega⟩
  have htel := generalPredVariance_clause_i_telescope ℱ hℱ hℱK hY
  filter_upwards [htel] with ω hω
  simp only [Pi.add_apply, Finset.sum_apply] at hω ⊢
  rw [hω, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
  have h1 : (1 : Fin (m + 2)) = ⟨1, by omega⟩ := Fin.ext (by simp)
  have houter : μ[Var[μ[Y | ℱ 1]; μ | ℱ 0] | ℱ 0] ω =
      Var[μ[Y | ℱ ⟨1, by omega⟩]; μ | ℱ 0] ω := by
    rw [h1, hfirst]
  have hsum :
      (∑ k : Fin m, μ[Var[μ[Y | ℱ k.succ.succ]; μ | ℱ k.succ.castSucc] | ℱ 0] ω) =
        ∑ k : Fin m,
          μ[Var[μ[Y | ℱ ⟨k.1 + 2, by omega⟩]; μ | ℱ ⟨k.1 + 1, by omega⟩] | ℱ 0] ω := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : k.succ.succ = ⟨k.1 + 2, by omega⟩ := Fin.ext rfl
    have hk2 : k.succ.castSucc = ⟨k.1 + 1, by omega⟩ := Fin.ext rfl
    rw [hk1, hk2]
  rw [houter, hsum]
  change _ = _ + (∑ k : Fin m,
      μ[Var[μ[Y | ℱ ⟨k.1 + 2, by omega⟩]; μ | ℱ ⟨k.1 + 1, by omega⟩] | ℱ 0] ω) + _
  ring

/-- **Proposition 1, Clause (i)** (fixed-data integral form, `ℱ 0 = ⊥`):
gives the scalar predictive variance decomposition `\eqref{Conditional_Var_sum}` for fixed data
`D_n`. -/
theorem generalPredVariance_clause_i_integral {Ω : Type*} {K : ℕ} (hK : 1 ≤ K)
    {m₀ : MeasurableSpace Ω} (ℱ : Fin (K + 1) → MeasurableSpace Ω) (hℱ : Monotone ℱ)
    (hℱ0 : ℱ 0 = ⊥) (hℱK : ℱ (Fin.last K) ≤ m₀) {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ] =
      ∫ ω, Var[Y; μ | ℱ (Fin.last K)] ω ∂μ +
        (∑ k : Fin (K - 1),
          ∫ ω, Var[μ[Y | ℱ ⟨k.1 + 2, by omega⟩]; μ | ℱ ⟨k.1 + 1, by omega⟩] ω ∂μ) +
        Var[μ[Y | ℱ ⟨1, by omega⟩]; μ] := by
  have h1 := integral_congr_ae (generalPredVariance_clause_i hK ℱ hℱ hℱK hY)
  have hbotY : Var[Y; μ | ℱ 0] = fun _ ↦ Var[Y; μ] := by
    rw [hℱ0, condVar_bot hY.aemeasurable]
  have hbotV1 : Var[μ[Y | ℱ ⟨1, by omega⟩]; μ | ℱ 0] =
      fun _ ↦ Var[μ[Y | ℱ ⟨1, by omega⟩]; μ] := by
    rw [hℱ0, condVar_bot integrable_condExp.aemeasurable]
  rw [hbotY, integral_const, smul_eq_mul, probReal_univ, one_mul] at h1
  rw [h1]
  have hadd1 : Integrable (μ[Var[Y; μ | ℱ (Fin.last K)] | ℱ 0]) μ := integrable_condExp
  have hadd2 :
      Integrable (fun ω ↦ ∑ k : Fin (K - 1),
        μ[Var[μ[Y | ℱ ⟨k.1 + 2, by omega⟩]; μ | ℱ ⟨k.1 + 1, by omega⟩] | ℱ 0] ω) μ :=
    integrable_finsetSum Finset.univ fun _ _ ↦ integrable_condExp
  have hadd3 : Integrable (Var[μ[Y | ℱ ⟨1, by omega⟩]; μ | ℱ 0]) μ := integrable_condVar
  simp only [Pi.add_apply, Finset.sum_apply]
  rw [integral_add (hadd1.fun_add hadd2) hadd3, integral_add hadd1 hadd2,
    integral_condExp (hℱ0.le.trans bot_le),
    integral_finsetSum Finset.univ fun _ _ ↦ integrable_condExp]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_condExp (hℱ0.le.trans bot_le)
  · rw [hbotV1, integral_const, smul_eq_mul, probReal_univ, one_mul]

/-- **Proposition 1, Clause (i)** specialized to a family of modeling factors
`V : Π k : Fin K, Ω → α k` with base data σ-algebra `mD`. -/
theorem factorPredVariance_clause_i {Ω : Type*} {K : ℕ} (hK : 1 ≤ K)
    {mD : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] (hmD : mD ≤ m₀) {α : Fin K → Type*}
    [∀ k, MeasurableSpace (α k)] (V : Π k : Fin K, Ω → α k) (hV : ∀ k, Measurable (V k))
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ | mD] =ᵐ[μ]
      μ[Var[Y; μ | factorFiltration mD V (Fin.last K)] | mD] +
        (∑ k : Fin (K - 1),
          μ[Var[μ[Y | factorFiltration mD V ⟨k.1 + 2, by omega⟩]; μ |
              factorFiltration mD V ⟨k.1 + 1, by omega⟩] | mD]) +
        Var[μ[Y | factorFiltration mD V ⟨1, by omega⟩]; μ | mD] := by
  simpa only [factorFiltration_zero] using
    generalPredVariance_clause_i hK (factorFiltration mD V) (monotone_factorFiltration mD V)
      (factorFiltration_le hmD hV (Fin.last K)) hY

/-- **Proposition 1, Clause (ii)** (`\eqref{condensed_var}`, conditional on `ℱ 0`):
condenses the `K`-factor decomposition into the expected within-factor conditional variance and
the between-factor conditional variance of the conditional expectation. -/
theorem generalPredVariance_clause_ii {Ω : Type*} {K : ℕ} {m₀ : MeasurableSpace Ω}
    (ℱ : Fin (K + 1) → MeasurableSpace Ω) (hℱ : Monotone ℱ) (hℱK : ℱ (Fin.last K) ≤ m₀)
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ | ℱ 0] =ᵐ[μ]
      μ[Var[Y; μ | ℱ (Fin.last K)] | ℱ 0] + Var[μ[Y | ℱ (Fin.last K)]; μ | ℱ 0] :=
  (condExp_condVar_add_condVar_condExp (hℱ (Fin.zero_le _)) hℱK hY).symm

/-- **Proposition 1, Clause (ii)** (`\eqref{condensed_var}`, fixed-data integral form `ℱ 0 = ⊥`). -/
theorem generalPredVariance_clause_ii_integral {Ω : Type*} {K : ℕ} {m₀ : MeasurableSpace Ω}
    (ℱ : Fin (K + 1) → MeasurableSpace Ω) (hℱK : ℱ (Fin.last K) ≤ m₀)
    {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ] = ∫ ω, Var[Y; μ | ℱ (Fin.last K)] ω ∂μ + Var[μ[Y | ℱ (Fin.last K)]; μ] :=
  (integral_condVar_add_variance_condExp hℱK hY).symm

/-- **Proposition 1, Clause (ii)** specialized to `factorFiltration mD V`. -/
theorem factorPredVariance_clause_ii {Ω : Type*} {K : ℕ} {mD : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hmD : mD ≤ m₀) {α : Fin K → Type*}
    [∀ k, MeasurableSpace (α k)] (V : Π k : Fin K, Ω → α k) (hV : ∀ k, Measurable (V k))
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    Var[Y; μ | mD] =ᵐ[μ]
      μ[Var[Y; μ | factorFiltration mD V (Fin.last K)] | mD] +
        Var[μ[Y | factorFiltration mD V (Fin.last K)]; μ | mD] := by
  simpa only [factorFiltration_zero] using
    generalPredVariance_clause_ii (factorFiltration mD V) (monotone_factorFiltration mD V)
      (factorFiltration_le hmD hV (Fin.last K)) hY

end GeneralPredVariance

/-! ### 4. Nonnegativity, Variance Proportions, and Vanishing Criteria -/

section VarianceProportionsAndVanishing

/-- Every component `μ[Var[X; μ | m₂] | m₁]` is almost surely nonnegative. -/
theorem component_condExp_condVar_nonneg {Ω : Type*} {m₀ m₁ m₂ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} (X : Ω → ℝ) :
    0 ≤ᵐ[μ] μ[Var[X; μ | m₂] | m₁] :=
  condExp_nonneg (condVar_nonneg m₂ X μ)

/-- Every component `Var[μ[X | m₂]; μ | m₁]` is almost surely nonnegative. -/
theorem component_condVar_condExp_nonneg {Ω : Type*} {m₀ m₁ m₂ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} (X : Ω → ℝ) :
    0 ≤ᵐ[μ] Var[μ[X | m₂]; μ | m₁] :=
  condVar_nonneg m₁ (μ[X | m₂]) μ

/-- Every integrated conditional variance component `∫ ω, Var[X; μ | m] ω ∂μ` is nonnegative. -/
theorem integral_condVar_nonneg {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} (X : Ω → ℝ) :
    0 ≤ ∫ ω, Var[X; μ | m] ω ∂μ :=
  integral_nonneg_of_ae (condVar_nonneg m X μ)

/-- In any two-term nonnegative variance decomposition `V = A + B` with `0 < V`, the variance
proportion `A / V` lies in `[0, 1]`. -/
theorem varianceProportion_mem_Icc {A B V : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : 0 < V)
    (hsum : A + B = V) :
    A / V ∈ Set.Icc 0 1 :=
  ⟨div_nonneg hA hV.le, (div_le_one hV).mpr (by linarith)⟩

/-- Variance proportions of individual P-ANOVA terms in Proposition 1 (fixed-data integral form)
all lie in `[0, 1]` whenever `0 < Var[Y; μ]`. -/
theorem generalPredVariance_proportion_mem_Icc {Ω : Type*} {K : ℕ} (hK : 1 ≤ K)
    {m₀ : MeasurableSpace Ω} (ℱ : Fin (K + 1) → MeasurableSpace Ω) (hℱ : Monotone ℱ)
    (hℱ0 : ℱ 0 = ⊥) (hℱK : ℱ (Fin.last K) ≤ m₀) {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (hvar : 0 < Var[Y; μ]) :
    (∫ ω, Var[Y; μ | ℱ (Fin.last K)] ω ∂μ) / Var[Y; μ] ∈ Set.Icc 0 1 ∧
      (∀ k : Fin (K - 1),
        (∫ ω, Var[μ[Y | ℱ ⟨k.1 + 2, by omega⟩]; μ | ℱ ⟨k.1 + 1, by omega⟩] ω ∂μ) /
          Var[Y; μ] ∈ Set.Icc 0 1) ∧
      Var[μ[Y | ℱ ⟨1, by omega⟩]; μ] / Var[Y; μ] ∈ Set.Icc 0 1 := by
  have hdecomp := generalPredVariance_clause_i_integral hK ℱ hℱ hℱ0 hℱK hY
  have hA0 : 0 ≤ ∫ ω, Var[Y; μ | ℱ (Fin.last K)] ω ∂μ := integral_condVar_nonneg Y
  have hAk : ∀ k : Fin (K - 1),
      0 ≤ ∫ ω, Var[μ[Y | ℱ ⟨k.1 + 2, by omega⟩]; μ | ℱ ⟨k.1 + 1, by omega⟩] ω ∂μ :=
    fun k ↦ integral_condVar_nonneg _
  have hS : 0 ≤ ∑ k : Fin (K - 1),
      ∫ ω, Var[μ[Y | ℱ ⟨k.1 + 2, by omega⟩]; μ | ℱ ⟨k.1 + 1, by omega⟩] ω ∂μ :=
    Finset.sum_nonneg fun k _ ↦ hAk k
  have hV1 : 0 ≤ Var[μ[Y | ℱ ⟨1, by omega⟩]; μ] := variance_nonneg _ _
  refine ⟨varianceProportion_mem_Icc hA0 (add_nonneg hS hV1) hvar (by linarith),
    fun k ↦ ?_,
    varianceProportion_mem_Icc hV1 (add_nonneg hA0 hS) hvar (by linarith)⟩
  have hrest : 0 ≤ (∑ j ∈ Finset.univ.erase k,
      ∫ ω, Var[μ[Y | ℱ ⟨j.1 + 2, by omega⟩]; μ | ℱ ⟨j.1 + 1, by omega⟩] ω ∂μ) :=
    Finset.sum_nonneg fun j _ ↦ hAk j
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin (K - 1) ↦
      ∫ ω, Var[μ[Y | ℱ ⟨j.1 + 2, by omega⟩]; μ | ℱ ⟨j.1 + 1, by omega⟩] ω ∂μ)
    (Finset.mem_univ k)
  exact varianceProportion_mem_Icc (hAk k) (add_nonneg hA0 (add_nonneg hrest hV1)) hvar
    (by linarith)

/-- The `K + 1` variance proportions in Proposition 1 sum to `1` whenever `0 < Var[Y; μ]`
(Sections 3.3, 4.2, and 4.3). -/
theorem generalPredVariance_proportions_sum_eq_one {Ω : Type*} {K : ℕ} (hK : 1 ≤ K)
    {m₀ : MeasurableSpace Ω} (ℱ : Fin (K + 1) → MeasurableSpace Ω) (hℱ : Monotone ℱ)
    (hℱ0 : ℱ 0 = ⊥) (hℱK : ℱ (Fin.last K) ≤ m₀) {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) (hvar : 0 < Var[Y; μ]) :
    (∫ ω, Var[Y; μ | ℱ (Fin.last K)] ω ∂μ) / Var[Y; μ] +
      (∑ k : Fin (K - 1),
        (∫ ω, Var[μ[Y | ℱ ⟨k.1 + 2, by omega⟩]; μ | ℱ ⟨k.1 + 1, by omega⟩] ω ∂μ) /
          Var[Y; μ]) +
      Var[μ[Y | ℱ ⟨1, by omega⟩]; μ] / Var[Y; μ] = 1 := by
  have hdecomp := generalPredVariance_clause_i_integral hK ℱ hℱ hℱ0 hℱK hY
  rw [← Finset.sum_div, ← add_div, ← add_div, ← hdecomp, div_self hvar.ne']

/-- Vanishing between-level variance `Var[μ[Y | m]; μ] = 0` holds iff `μ[Y | m]` is almost
surely equal to the constant `∫ ω, Y ω ∂μ`. -/
theorem variance_condExp_eq_zero_iff_ae_const {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) :
    Var[μ[Y | m]; μ] = 0 ↔ μ[Y | m] =ᵐ[μ] fun _ ↦ ∫ ω, Y ω ∂μ := by
  have hmem : MemLp (μ[Y | m]) 2 μ := hY.condExp one_le_two
  have hint : ∫ ω, μ[Y | m] ω ∂μ = ∫ ω, Y ω ∂μ := integral_condExp hm
  rw [← hint]
  constructor
  · intro h0
    exact ae_eq_integral_of_variance_eq_zero hmem h0
  · intro hae
    have hev : eVar[μ[Y | m]; μ] = 0 :=
      (evariance_eq_zero_iff hmem.aemeasurable).mpr hae
    rw [variance, hev, ENNReal.toReal_zero]

/-- Expected conditional variance `∫ ω, Var[Y; μ | m] ω ∂μ` vanishes iff `Y =ᵐ[μ] μ[Y | m]`. -/
theorem integral_condVar_eq_zero_iff {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) :
    ∫ ω, Var[Y; μ | m] ω ∂μ = 0 ↔ Y =ᵐ[μ] μ[Y | m] := by
  rw [integral_eq_zero_iff_of_nonneg_ae (condVar_nonneg m Y μ) integrable_condVar,
    condVar_ae_eq_zero_iff hm hY]

end VarianceProportionsAndVanishing

end

end Papers.arxiv_2209_00636
