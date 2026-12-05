module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of a special random assignment process", arXiv:2205.01199,
   https://arxiv.org/abs/2205.01199. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.RandomAssignment.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2205_01199.Defs
public import Papers.arxiv_2205_01199.TailAndAnnealed
public import TauCeti.Probability.Distributions.Uniform.Basic

import Papers.arxiv_2205_01199.AsymptoticsHelpers
import Papers.arxiv_2205_01199.ConstantAndUniform
import Papers.arxiv_2205_01199.ExponentialCase
import Papers.arxiv_2205_01199.GeneralAssignment
import Papers.arxiv_2205_01199.PolynomialTailsCase
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# End-to-End Special Assignment Asymptotics (Section 3 of `arXiv:2205.01199`)

This module combines Theorem 1 (`Papers.arxiv_2205_01199.special_assignment_main`) with the four
tail-quantile asymptotics of Section 3 to establish the four explicit asymptotic laws for
$\mathbb{E}[\mathcal{M}_R]$ as $n \to \infty$, together with canonical product-space realizations,
non-vacuity witnesses for `general_iid_assignment_asymp` and Theorem 1, and a concrete Section 4
identity:

1. `Papers.arxiv_2205_01199.special_assignment_const_asymp` (`main.tex:209-211`,
   `\label{asymp_c}`): $\mathbb{E}[\mathcal{M}_R] \sim n \, \log \log n$ when
   $\gamma_{ij} \equiv c > 0$.
2. `Papers.arxiv_2205_01199.special_assignment_exp_asymp` (`main.tex:252-254`, `\label{asymp_e}`):
   $\mathbb{E}[\mathcal{M}_R] \sim 2 n \, \log \log n$ when $\gamma_{ij} \sim \mathrm{Exp}(1)$.
3. `Papers.arxiv_2205_01199.special_assignment_polyTail_asymp` (`main.tex:292-294`,
   `\label{asymp_pt}`): $\mathbb{E}[\mathcal{M}_R] \sim n \, \frac{\log n}{\alpha - 1}$ when
   $\gamma_{ij}$ has density $q(y) \sim a y^{-\alpha}$ ($a > 0$, $\alpha > 1$).
4. `Papers.arxiv_2205_01199.special_assignment_uniform_asymp` (`main.tex:324-327`, following
   `\label{asymp_u}` at `main.tex:320-323`): $\mathbb{E}[\mathcal{M}_R] \sim n \, \log \log n$
   when $\gamma_{ij} \sim U[0, 1]$.
5. Canonical realizations (`special_assignment_const_canonical`,
   `special_assignment_exp_canonical`, `special_assignment_polyTail_canonical`,
   `special_assignment_uniform_canonical`), the non-vacuity witnesses
   `nonvacuous_general_iid_assignment_asymp` and `nonvacuous_special_assignment_main`, and the
   Section 4 identity `annealed_eq_integral_quenchedExpectedMax_exp`.

## Source correspondence

- `main.tex` lines 208–211 (`\label{asymp_c}`), lines 251–255
  (`\label{asymp_e}`), lines 291–295 (`\label{asymp_pt}`), lines 324–327 (following
  `\label{asymp_u}` at lines 320–323), and lines 342, 418 (annealed–quenched identity).
-/

public section

namespace Papers.arxiv_2205_01199

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology

private lemma tendsto_natCast_inv_nhdsGT_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

private lemma abs_log_natCast_inv_eventuallyEq :
    (fun n : ℕ ↦ |Real.log ((n : ℝ))⁻¹|) =ᶠ[atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [Real.log_inv, abs_neg, abs_of_pos (Real.log_pos hn1)]

/-- **Equation (`\ref{asymp_c}`)** (`main.tex:209-211`): for constant $\gamma_{ij} \equiv c > 0$,
$\mathbb{E}[\mathcal{M}_R] \sim n \, \log \log n$ as $n \to \infty$. -/
theorem special_assignment_const_asymp
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {γ h : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hγ : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (γ n) (Measure.dirac c))
    (hh : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (h n)
      (ProbabilityTheory.expMeasure 1))
    (hind : ∀ n, ProbabilityTheory.IndepFun
      (fun ω (ij : Fin n × Fin n) ↦ γ n ij.1 ij.2 ω)
      (fun ω (ij : Fin n × Fin n) ↦ h n ij.1 ij.2 ω) (P n)) :
    (fun n : ℕ ↦ ∫ ω, maxAssignment
      (specialMatrix (fun i j ↦ γ n i j ω) (fun i j ↦ h n i j ω)) ∂(P n)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hmain := special_assignment_main hγ hh hind (tailQuantile_dirac_isSlowlyVaryingAtZero hc)
  have hcomp := (tailQuantile_dirac_isEquivalent hc).comp_tendsto tendsto_natCast_inv_nhdsGT_zero
  have hmul :
      (fun n : ℕ ↦ (n : ℝ) * tailQuantile (Measure.dirac c) ((n : ℝ)⁻¹)) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log |Real.log ((n : ℝ)⁻¹)|) :=
    EventuallyEq.rfl.isEquivalent.mul hcomp
  refine (hmain.trans hmul).congr_right ?_
  filter_upwards [abs_log_natCast_inv_eventuallyEq] with n hn
  rw [hn]

/-- **Equation (`\ref{asymp_e}`)** (`main.tex:252-254`): for standard exponential
$\gamma_{ij} \sim \mathrm{Exp}(1)$, $\mathbb{E}[\mathcal{M}_R] \sim 2 n \, \log \log n$ as
$n \to \infty$. -/
theorem special_assignment_exp_asymp
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {γ h : ∀ n, Fin n → Fin n → Ω n → ℝ}
    (hγ : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (γ n)
      (ProbabilityTheory.expMeasure 1))
    (hh : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (h n)
      (ProbabilityTheory.expMeasure 1))
    (hind : ∀ n, ProbabilityTheory.IndepFun
      (fun ω (ij : Fin n × Fin n) ↦ γ n ij.1 ij.2 ω)
      (fun ω (ij : Fin n × Fin n) ↦ h n ij.1 ij.2 ω) (P n)) :
    (fun n : ℕ ↦ ∫ ω, maxAssignment
      (specialMatrix (fun i j ↦ γ n i j ω) (fun i j ↦ h n i j ω)) ∂(P n)) ~[atTop]
      (fun n : ℕ ↦ 2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hmain := special_assignment_main hγ hh hind tailQuantile_exp_isSlowlyVaryingAtZero
  have hcomp := tailQuantile_exp_isEquivalent.comp_tendsto tendsto_natCast_inv_nhdsGT_zero
  have hmul :
      (fun n : ℕ ↦ (n : ℝ) * tailQuantile (expMeasure 1) ((n : ℝ)⁻¹)) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) * (2 * Real.log |Real.log ((n : ℝ)⁻¹)|)) :=
    EventuallyEq.rfl.isEquivalent.mul hcomp
  refine (hmain.trans hmul).congr_right ?_
  filter_upwards [abs_log_natCast_inv_eventuallyEq] with n hn
  rw [hn]
  ring

/-- **Equation (`\ref{asymp_pt}`)** (`main.tex:292-294`): when $\gamma_{ij} \sim \mu$ has density
$q(y) \sim a y^{-\alpha}$ as $y \to \infty$ with $a > 0$ and $\alpha > 1$,
$\mathbb{E}[\mathcal{M}_R] \sim n \, \frac{\log n}{\alpha - 1}$ as $n \to \infty$. -/
theorem special_assignment_polyTail_asymp
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {γ h : ∀ n, Fin n → Fin n → Ω n → ℝ}
    {μ : Measure ℝ} {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_nonneg : ∀ y > 0, 0 ≤ q y)
    (hμ_eq : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (if 0 < y then q y else 0)))
    {a α : ℝ} (ha : 0 < a) (hα : 1 < α)
    (hq_asymp : q ~[atTop] fun y : ℝ ↦ a * y ^ (-α))
    (hγ : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (γ n) μ)
    (hh : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (h n)
      (ProbabilityTheory.expMeasure 1))
    (hind : ∀ n, ProbabilityTheory.IndepFun
      (fun ω (ij : Fin n × Fin n) ↦ γ n ij.1 ij.2 ω)
      (fun ω (ij : Fin n × Fin n) ↦ h n ij.1 ij.2 ω) (P n)) :
    (fun n : ℕ ↦ ∫ ω, maxAssignment
      (specialMatrix (fun i j ↦ γ n i j ω) (fun i j ↦ h n i j ω)) ∂(P n)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * (Real.log (n : ℝ) / (α - 1))) := by
  have := (hγ 0).isProbabilityMeasure_law
  have hmain := special_assignment_main hγ hh hind
    (tailQuantile_polyTail_isSlowlyVaryingAtZero hq_meas hq_nonneg hμ_eq ha hα hq_asymp)
  have hcomp :=
    (tailQuantile_polyTail_isEquivalent hq_meas hq_nonneg hμ_eq ha hα hq_asymp).comp_tendsto
      tendsto_natCast_inv_nhdsGT_zero
  have hmul :
      (fun n : ℕ ↦ (n : ℝ) * tailQuantile μ ((n : ℝ)⁻¹)) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) * (|Real.log ((n : ℝ)⁻¹)| / (α - 1))) :=
    EventuallyEq.rfl.isEquivalent.mul hcomp
  refine (hmain.trans hmul).congr_right ?_
  filter_upwards [abs_log_natCast_inv_eventuallyEq] with n hn
  rw [hn]

/-- **Section 3.4 asymptotic** (`main.tex:324-327`, following `\label{asymp_u}` at
`main.tex:320-323`): for uniform $\gamma_{ij} \sim U[0, 1]$,
$\mathbb{E}[\mathcal{M}_R] \sim n \, \log \log n$ as $n \to \infty$. -/
theorem special_assignment_uniform_asymp
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)}
    {γ h : ∀ n, Fin n → Fin n → Ω n → ℝ}
    (hγ : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (γ n)
      (TauCeti.Probability.uniformMeasure (0 : ℝ) 1))
    (hh : ∀ n, ProbabilityTheory.IsIIDNonnegAssignment (P n) (h n)
      (ProbabilityTheory.expMeasure 1))
    (hind : ∀ n, ProbabilityTheory.IndepFun
      (fun ω (ij : Fin n × Fin n) ↦ γ n ij.1 ij.2 ω)
      (fun ω (ij : Fin n × Fin n) ↦ h n ij.1 ij.2 ω) (P n)) :
    (fun n : ℕ ↦ ∫ ω, maxAssignment
      (specialMatrix (fun i j ↦ γ n i j ω) (fun i j ↦ h n i j ω)) ∂(P n)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hmain := special_assignment_main hγ hh hind tailQuantile_uniform_isSlowlyVaryingAtZero
  have hcomp := tailQuantile_uniform_isEquivalent.comp_tendsto tendsto_natCast_inv_nhdsGT_zero
  have hmul :
      (fun n : ℕ ↦ (n : ℝ) * tailQuantile
        (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) ((n : ℝ)⁻¹)) ~[atTop]
        (fun n : ℕ ↦ (n : ℝ) * Real.log |Real.log ((n : ℝ)⁻¹)|) :=
    EventuallyEq.rfl.isEquivalent.mul hcomp
  refine (hmain.trans hmul).congr_right ?_
  filter_upwards [abs_log_natCast_inv_eventuallyEq] with n hn
  rw [hn]

/-! ### Canonical product-space realizations and non-vacuity -/

private lemma isIIDNonnegAssignment_comp_measurePreserving
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ₀ : μ (Set.Iio 0) = 0)
    {φ : Ω → (Fin n × Fin n → ℝ)}
    (hφ : MeasurePreserving φ P (canonicalIIDMeasure (Fin n) μ)) :
    IsIIDNonnegAssignment P (fun i j ω ↦ canonicalIIDEntry (Fin n) i j (φ ω)) μ := by
  have hcan := isIIDNonnegAssignment_canonical (Fin n) μ hμ₀
  refine ⟨inferInstance, inferInstance, hcan.measure_Iio_zero, ?_, ?_⟩
  · have hm : ∀ ij : Fin n × Fin n,
        AEMeasurable (fun ω ↦ canonicalIIDEntry (Fin n) ij.1 ij.2 (φ ω)) P := fun ij ↦
      ((measurable_pi_apply ij).comp hφ.measurable).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hm]
    have heq :
        (fun ω (ij : Fin n × Fin n) ↦ canonicalIIDEntry (Fin n) ij.1 ij.2 (φ ω)) = φ := rfl
    rw [heq, hφ.map_eq, canonicalIIDMeasure_apply_def]
    congr 1
    funext ij
    have hmp_ij :
        MeasurePreserving (fun ω ↦ canonicalIIDEntry (Fin n) ij.1 ij.2 (φ ω)) P μ :=
      (measurePreserving_eval (fun _ : Fin n × Fin n ↦ μ) ij).comp hφ
    exact hmp_ij.map_eq.symm
  · intro i j
    exact ((measurePreserving_eval (fun _ : Fin n × Fin n ↦ μ) (i, j)).comp hφ).hasLaw

private lemma isIIDNonnegAssignment_canonical_fst (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ₀ : μ (Set.Iio 0) = 0) :
    IsIIDNonnegAssignment
      ((canonicalIIDMeasure (Fin n) μ).prod (canonicalIIDMeasure (Fin n) (expMeasure 1)))
      (fun i j p ↦ canonicalIIDEntry (Fin n) i j p.1) μ := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact isIIDNonnegAssignment_comp_measurePreserving hμ₀ measurePreserving_fst

private lemma isIIDNonnegAssignment_canonical_snd (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    IsIIDNonnegAssignment
      ((canonicalIIDMeasure (Fin n) μ).prod (canonicalIIDMeasure (Fin n) (expMeasure 1)))
      (fun i j p ↦ canonicalIIDEntry (Fin n) i j p.2) (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact isIIDNonnegAssignment_comp_measurePreserving
    hasPowerLawLowerTail_expMeasure_one.measure_Iio_zero measurePreserving_snd

private lemma indepFun_canonical_prod (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IndepFun
      (fun p (ij : Fin n × Fin n) ↦ canonicalIIDEntry (Fin n) ij.1 ij.2 p.1)
      (fun p (ij : Fin n × Fin n) ↦ canonicalIIDEntry (Fin n) ij.1 ij.2 p.2)
      ((canonicalIIDMeasure (Fin n) μ).prod (canonicalIIDMeasure (Fin n) (expMeasure 1))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact indepFun_prod measurable_id measurable_id

/-- Canonical product-space realization of `special_assignment_const_asymp` (`main.tex:209-211`)
for constant $\gamma_{ij} \equiv c > 0$. -/
theorem special_assignment_const_canonical {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ ↦ ∫ p, maxAssignment
      (specialMatrix (fun i j ↦ canonicalIIDEntry (Fin n) i j p.1)
        (fun i j ↦ canonicalIIDEntry (Fin n) i j p.2)) ∂
      ((canonicalIIDMeasure (Fin n) (Measure.dirac c)).prod
        (canonicalIIDMeasure (Fin n) (expMeasure 1)))) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hdirac_Iio : (Measure.dirac c) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio, Set.indicator_of_notMem (by simp [hc.le])]
  exact special_assignment_const_asymp hc
    (fun n ↦ isIIDNonnegAssignment_canonical_fst n (Measure.dirac c) hdirac_Iio)
    (fun n ↦ isIIDNonnegAssignment_canonical_snd n (Measure.dirac c))
    (fun n ↦ indepFun_canonical_prod n (Measure.dirac c))

/-- Canonical product-space realization of `special_assignment_exp_asymp` (`main.tex:252-254`)
for standard exponential $\gamma_{ij} \sim \mathrm{Exp}(1)$. -/
theorem special_assignment_exp_canonical :
    (fun n : ℕ ↦ ∫ p, maxAssignment
      (specialMatrix (fun i j ↦ canonicalIIDEntry (Fin n) i j p.1)
        (fun i j ↦ canonicalIIDEntry (Fin n) i j p.2)) ∂
      ((canonicalIIDMeasure (Fin n) (expMeasure 1)).prod
        (canonicalIIDMeasure (Fin n) (expMeasure 1)))) ~[atTop]
      (fun n : ℕ ↦ 2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact special_assignment_exp_asymp
    (fun n ↦ isIIDNonnegAssignment_canonical_fst n (expMeasure 1)
      hasPowerLawLowerTail_expMeasure_one.measure_Iio_zero)
    (fun n ↦ isIIDNonnegAssignment_canonical_snd n (expMeasure 1))
    (fun n ↦ indepFun_canonical_prod n (expMeasure 1))

/-- Canonical product-space realization of `special_assignment_polyTail_asymp`
(`main.tex:292-294`) for `ProbabilityTheory.paretoMeasure 1 r` ($a = r$, $\alpha = r + 1$). -/
theorem special_assignment_polyTail_canonical {r : ℝ} (hr : 0 < r) :
    (fun n : ℕ ↦ ∫ p, maxAssignment
      (specialMatrix (fun i j ↦ canonicalIIDEntry (Fin n) i j p.1)
        (fun i j ↦ canonicalIIDEntry (Fin n) i j p.2)) ∂
      ((canonicalIIDMeasure (Fin n) (paretoMeasure 1 r)).prod
        (canonicalIIDMeasure (Fin n) (expMeasure 1)))) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * (Real.log (n : ℝ) / r)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 r) := isProbabilityMeasure_paretoMeasure one_pos hr
  have hpdf_eq : ∀ y : ℝ, (if 0 < y then paretoPDFReal 1 r y else 0) = paretoPDFReal 1 r y := by
    intro y
    split_ifs with hy
    · rfl
    · rw [paretoPDFReal, ite_eq_right (by linarith)]
  have hμ_eq : paretoMeasure 1 r = volume.withDensity
      (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then paretoPDFReal 1 r y else 0)) := by
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal 1 r]
    simp_rw [hpdf_eq]
  have hIio : paretoMeasure 1 r (Set.Iio 0) = 0 := by
    rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_paretoPDF_of_le zero_le_one
  have heqv : paretoPDFReal 1 r ~[atTop] fun y : ℝ ↦ r * y ^ (-(r + 1)) := by
    refine EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    rw [paretoPDFReal, ite_eq_left hy, Real.one_rpow, mul_one]
  have hmain := special_assignment_polyTail_asymp (measurable_paretoPDFReal 1 r)
    (fun y _ ↦ paretoPDFReal_nonneg zero_le_one hr.le y) hμ_eq hr (by linarith : 1 < r + 1) heqv
    (fun n ↦ isIIDNonnegAssignment_canonical_fst n (paretoMeasure 1 r) hIio)
    (fun n ↦ isIIDNonnegAssignment_canonical_snd n (paretoMeasure 1 r))
    (fun n ↦ indepFun_canonical_prod n (paretoMeasure 1 r))
  refine hmain.congr_right (Filter.Eventually.of_forall fun n ↦ ?_)
  simp only [add_sub_cancel_right]

/-- Canonical product-space realization of `special_assignment_uniform_asymp` (`main.tex:324-327`)
for standard uniform $\gamma_{ij} \sim U[0, 1]$. -/
theorem special_assignment_uniform_canonical :
    (fun n : ℕ ↦ ∫ p, maxAssignment
      (specialMatrix (fun i j ↦ canonicalIIDEntry (Fin n) i j p.1)
        (fun i j ↦ canonicalIIDEntry (Fin n) i j p.2)) ∂
      ((canonicalIIDMeasure (Fin n) (TauCeti.Probability.uniformMeasure (0 : ℝ) 1)).prod
        (canonicalIIDMeasure (Fin n) (expMeasure 1)))) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  special_assignment_uniform_asymp
    (fun n ↦ isIIDNonnegAssignment_canonical_fst n
      (TauCeti.Probability.uniformMeasure (0 : ℝ) 1)
      hasPowerLawLowerTail_uniformMeasure_zero_one.measure_Iio_zero)
    (fun n ↦ isIIDNonnegAssignment_canonical_snd n
      (TauCeti.Probability.uniformMeasure (0 : ℝ) 1))
    (fun n ↦ indepFun_canonical_prod n
      (TauCeti.Probability.uniformMeasure (0 : ℝ) 1))

/-- Joint non-vacuity of every hypothesis of `general_iid_assignment_asymp` (`main.tex:183`),
witnessed on the nontrivial canonical product space $(\mathbb{R}^{n \times n},
\mathrm{Exp}(1)^{\otimes})$
with unit exponential weights. -/
theorem nonvacuous_general_iid_assignment_asymp :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (W : ∀ n, Fin n → Fin n → Ω n → ℝ) (ν : Measure ℝ),
      (∀ n ≥ 1, Nontrivial (Ω n)) ∧
      (∀ n, IsIIDNonnegAssignment (P n) (W n) ν) ∧
      IsSlowlyVaryingAtZero (rvTailQuantile ν id) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hν_nonneg : expMeasure 1 (Set.Iio 0) = 0 :=
    hasPowerLawLowerTail_expMeasure_one.measure_Iio_zero
  have hexp_Ici : ∀ x : ℝ, 0 ≤ x → (expMeasure 1).real (Set.Ici x) = Real.exp (-x) := by
    intro x hx
    have hunion : ({x} : Set ℝ) ∪ Set.Ioi x = Set.Ici x := Set.singleton_union.trans Set.insert_Ioi
    have hm := measure_union (μ := expMeasure 1) (s₁ := {x}) (s₂ := Set.Ioi x)
      (by simp) measurableSet_Ioi
    rw [hunion, measure_singleton, zero_add] at hm
    rw [Measure.real, hm, ← Measure.real,
      TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one x,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)), one_mul]
  have hq_eq : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      rvTailQuantile (expMeasure 1) id p = |Real.log p| := by
    intro p hp
    rw [rvTailQuantile_def]
    have hlog_eq : -Real.log p = |Real.log p| := (abs_of_neg (Real.log_neg hp.1 hp.2)).symm
    have hmeas_at : (expMeasure 1).real {x : ℝ | |Real.log p| ≤ id x} = p := by
      have hset : {x : ℝ | |Real.log p| ≤ id x} = Set.Ici (-Real.log p) := by
        ext x; simp [hlog_eq]
      rw [hset, hexp_Ici (-Real.log p) (by linarith [Real.log_neg hp.1 hp.2]),
        neg_neg, Real.exp_log hp.1]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, fun r hr ↦ ?_⟩ (le_of_eq hmeas_at)
      by_contra hr_neg
      push Not at hr_neg
      have h1 : (expMeasure 1).real {x : ℝ | r ≤ id x} = 1 := by
        have hsub : Set.Ici (0 : ℝ) ⊆ {x : ℝ | r ≤ id x} := fun x hx ↦ hr_neg.le.trans hx
        have hge : 1 ≤ (expMeasure 1).real {x : ℝ | r ≤ id x} := by
          have h0 : (expMeasure 1).real (Set.Ici 0) = 1 := by
            rw [hexp_Ici 0 le_rfl, neg_zero, Real.exp_zero]
          calc (1 : ℝ) = (expMeasure 1).real (Set.Ici 0) := h0.symm
            _ ≤ (expMeasure 1).real {x : ℝ | r ≤ id x} :=
                ENNReal.toReal_mono (measure_ne_top (expMeasure 1) _) (measure_mono hsub)
        exact le_antisymm (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using measure_mono (μ := expMeasure 1) (Set.subset_univ _))) hge
      have h2 : (expMeasure 1).real {x : ℝ | r ≤ id x} ≤ p := hr
      linarith [hp.2]
    · refine le_csInf ⟨|Real.log p|, le_of_eq hmeas_at⟩ fun r hr ↦ ?_
      by_contra hlt
      push Not at hlt
      by_cases hr0 : r ≤ 0
      · have hsub : Set.Ici (0 : ℝ) ⊆ {x : ℝ | r ≤ id x} := fun x hx ↦ hr0.trans hx
        have hge : 1 ≤ (expMeasure 1).real {x : ℝ | r ≤ id x} := by
          have h0 : (expMeasure 1).real (Set.Ici 0) = 1 := by
            rw [hexp_Ici 0 le_rfl, neg_zero, Real.exp_zero]
          calc (1 : ℝ) = (expMeasure 1).real (Set.Ici 0) := h0.symm
            _ ≤ (expMeasure 1).real {x : ℝ | r ≤ id x} :=
                ENNReal.toReal_mono (measure_ne_top (expMeasure 1) _) (measure_mono hsub)
        have h2 : (expMeasure 1).real {x : ℝ | r ≤ id x} ≤ p := hr
        linarith [hp.2]
      · push Not at hr0
        have hset : {x : ℝ | r ≤ id x} = Set.Ici r := by ext x; simp
        have hmeas_r : (expMeasure 1).real {x : ℝ | r ≤ id x} = Real.exp (-r) := by
          rw [hset, hexp_Ici r hr0.le]
        have h2 : Real.exp (-r) ≤ p := hmeas_r ▸ hr
        have hlog_r : -r ≤ Real.log p := (Real.le_log_iff_exp_le hp.1).mpr h2
        linarith
  have hev_eq : rvTailQuantile (expMeasure 1) id =ᶠ[𝓝[>] (0 : ℝ)] fun p : ℝ ↦ |Real.log p| := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
    exact hq_eq p hp
  have hsv : IsSlowlyVaryingAtZero (rvTailQuantile (expMeasure 1) id) :=
    (isSlowlyVaryingAtZero_abs_log_div one_pos).congr
      (EventuallyEq.trans (Filter.Eventually.of_forall fun p : ℝ ↦ div_one (|Real.log p|))
        hev_eq.symm)
  refine ⟨fun n ↦ (Fin n × Fin n → ℝ), fun _ ↦ inferInstance,
    fun n ↦ canonicalIIDMeasure (Fin n) (expMeasure 1),
    fun n ↦ canonicalIIDEntry (Fin n), expMeasure 1, ?_, ?_, hsv⟩
  · intro n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  · intro n
    exact isIIDNonnegAssignment_canonical (Fin n) (expMeasure 1) hν_nonneg

/-- Joint non-vacuity of every hypothesis of Theorem 1 (`special_assignment_main`), witnessed on
the nontrivial canonical product space $((\mathbb{R}^{n \times n})^2, \mathrm{Exp}(1)^{\otimes}
\otimes \mathrm{Exp}(1)^{\otimes})$. -/
theorem nonvacuous_special_assignment_main :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (γ h : ∀ n, Fin n → Fin n → Ω n → ℝ) (μ : Measure ℝ),
      (∀ n ≥ 1, Nontrivial (Ω n)) ∧
      (∀ n, IsIIDNonnegAssignment (P n) (γ n) μ) ∧
      (∀ n, IsIIDNonnegAssignment (P n) (h n) (expMeasure 1)) ∧
      (∀ n, IndepFun (fun ω (ij : Fin n × Fin n) ↦ γ n ij.1 ij.2 ω)
        (fun ω (ij : Fin n × Fin n) ↦ h n ij.1 ij.2 ω) (P n)) ∧
      IsSlowlyVaryingAtZero (tailQuantile μ) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨fun n ↦ (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ), fun _ ↦ inferInstance,
    fun n ↦ (canonicalIIDMeasure (Fin n) (expMeasure 1)).prod
      (canonicalIIDMeasure (Fin n) (expMeasure 1)),
    fun n i j p ↦ canonicalIIDEntry (Fin n) i j p.1,
    fun n i j p ↦ canonicalIIDEntry (Fin n) i j p.2,
    expMeasure 1, ?_, ?_, ?_, ?_, tailQuantile_exp_isSlowlyVaryingAtZero⟩
  · intro n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  · intro n
    exact isIIDNonnegAssignment_canonical_fst n (expMeasure 1)
      hasPowerLawLowerTail_expMeasure_one.measure_Iio_zero
  · intro n
    exact isIIDNonnegAssignment_canonical_snd n (expMeasure 1)
  · intro n
    exact indepFun_canonical_prod n (expMeasure 1)

/-- Concrete Section 4 annealed–quenched Fubini identity (`main.tex:342, 418`) for
$\gamma_{ij} \sim \mathrm{Exp}(1)$. -/
theorem annealed_eq_integral_quenchedExpectedMax_exp (n : ℕ) :
    ∫ p : (Fin n × Fin n → ℝ) × (Fin n × Fin n → ℝ),
        maxAssignment (specialMatrix (Function.curry p.1) (Function.curry p.2)) ∂
        ((Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1).prod
          (Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1)) =
      ∫ γ : Fin n × Fin n → ℝ, quenchedExpectedMax (Function.curry γ) ∂
        (Measure.pi fun _ : Fin n × Fin n ↦ expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hpow : Integrable (fun y : ℝ ↦ y) (expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
  have hlog : Integrable (fun y : ℝ ↦ Real.log (1 + y)) (expMeasure 1) := by
    refine hpow.mono'
      ((Real.measurable_log.comp (measurable_const.add measurable_id)).aestronglyMeasurable) ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
    have hnn : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hnn]
    have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y)
    linarith
  exact annealed_eq_integral_quenchedExpectedMax_of_integrable_log (expMeasure 1)
    hasPowerLawLowerTail_expMeasure_one.measure_Iio_zero hlog

end Papers.arxiv_2205_01199
