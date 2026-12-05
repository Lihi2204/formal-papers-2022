module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Zhiquan Bai, Hongjiang Lei,
   Gaofeng Pan, Kyeong Jin Kim, Theodoros A. Tsiftsis, "A New Rate Splitting Strategy for Uplink
   CR-NOMA Systems", arXiv:2204.06157 (v1), https://arxiv.org/abs/2204.06157. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Papers.arxiv_2204_06157.OutageProbability
public import Papers.arxiv_2204_06157.HighSNRAsymptotics

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Comparison, Conditional Outages, and Numerical Examples

Formalization of Section IV of Liu et al., `arXiv:2204.06157v1` under standard Lean axioms:
NH-SIC and QoS-SIC Case II and total outages, `ΔP_out^(II)`, conditional Case II outages
(`ProbabilityTheory.cond`), rate and outage comparisons (Remarks 3–4), Examples 1–2, and
probability-level Remark 1–3 bridges.

## Source correspondence & errata

* `RS_CR_NOMA-arxiv.tex`, `arXiv:2204.06157v1`, Section IV (`RS_CR_NOMA-arxiv.tex:294-345`).
* Eq. (12) (`RS_CR_NOMA-arxiv.tex:303-305`) omits `g₀ > η₀` for `ε₀ ε₁ < 1`; line 312 gives only
  the high-SNR limit for `ε₀ ε₁ ≥ 1`. Exact finite-SNR expressions are proved here.
* Example 2 (`RS_CR_NOMA-arxiv.tex:344`) prints `1 + 200 / 201` for `R̃^(II)`, whereas
  `P₀ g₀ + 1 = 101` yields `log₂(1 + 200 / 101) ≈ 1.575`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2204_06157

/-! ### Private Helpers -/

private lemma threshold_eq_sub_one {P₀ ε₀ g₀ : ℝ} (hτ : 0 < interferenceThreshold P₀ ε₀ g₀) :
    interferenceThreshold P₀ ε₀ g₀ = P₀ / ε₀ * g₀ - 1 := by
  rw [interferenceThreshold_of_pos hτ]; ring

private lemma mul_etaParam_mul {P₀ ε₀ t : ℝ} (hP₀ : P₀ ≠ 0) (hε₀ : ε₀ ≠ 0) :
    P₀ / ε₀ * (etaParam ε₀ P₀ * t) = t := by rw [etaParam_def]; field_simp [hP₀, hε₀]

private lemma mul_etaParam_eq {x y : ℝ} (hx : x ≠ 0) : x * etaParam y x = y := by
  rw [etaParam_def, mul_div_cancel₀ _ hx]

private lemma lowerBound_nonneg {P₀ P₁ ε₀ y : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hε₀ : 0 < ε₀) (hy : etaParam ε₀ P₀ < y) :
    0 ≤ (P₀ / ε₀ * y - 1) / P₁ :=
  div_nonneg (by nlinarith [hy.le, div_pos hP₀ hε₀,
    mul_etaParam_mul (t := 1) hP₀.ne' hε₀.ne']) hP₁.le

private lemma caseII_cond_mem_iff {P₀ P₁ Rhat₀ g₀ g₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) :
    (0 < interferenceThreshold P₀ (targetSnr Rhat₀) g₀ ∧
        interferenceThreshold P₀ (targetSnr Rhat₀) g₀ < P₁ * g₁) ↔
      etaParam (targetSnr Rhat₀) P₀ < g₀ ∧ (P₀ / targetSnr Rhat₀ * g₀ - 1) / P₁ < g₁ := by
  have hε₀ := targetSnr_pos hR₀
  refine ⟨fun ⟨hτ, hgt⟩ ↦ ⟨(interferenceThreshold_pos_iff hP₀ hε₀).mp hτ,
      by rw [div_lt_iff₀ hP₁]; linarith [threshold_eq_sub_one hτ]⟩, fun ⟨hg₀, hg₁⟩ ↦ ?_⟩
  have hτ := (interferenceThreshold_pos_iff hP₀ hε₀).mpr hg₀
  exact ⟨hτ, by rw [div_lt_iff₀ hP₁] at hg₁; linarith [threshold_eq_sub_one hτ]⟩

private lemma rateIIQoSSIC_lt_iff {P₀ P₁ Rhat₁ g₀ g₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hg₀ : 0 ≤ g₀) (hg₁ : 0 ≤ g₁) :
    rateIIQoSSIC P₀ P₁ g₀ g₁ < Rhat₁ ↔ g₁ < targetSnr Rhat₁ * (1 + P₀ * g₀) / P₁ := by
  have hden : 0 < P₀ * g₀ + 1 := by linarith [mul_nonneg hP₀.le hg₀]
  have hq : 0 ≤ P₁ * g₁ / (P₀ * g₀ + 1) := div_nonneg (mul_nonneg hP₁.le hg₁) hden.le
  rw [rateIIQoSSIC_def, logb_two_one_add_lt_iff hq, div_lt_iff₀ hden, lt_div_iff₀ hP₁]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma caseII_qos_mem_iff {P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) :
    (0 < interferenceThreshold P₀ (targetSnr Rhat₀) g₀ ∧
        interferenceThreshold P₀ (targetSnr Rhat₀) g₀ < P₁ * g₁ ∧
        rateIIQoSSIC P₀ P₁ g₀ g₁ < Rhat₁) ↔
      etaParam (targetSnr Rhat₀) P₀ < g₀ ∧ (P₀ / targetSnr Rhat₀ * g₀ - 1) / P₁ < g₁ ∧
        g₁ < targetSnr Rhat₁ * (1 + P₀ * g₀) / P₁ := by
  have hε₀ := targetSnr_pos hR₀; have hη₀ := etaParam_pos hε₀ hP₀
  simp_rw [← and_assoc]
  rw [and_congr_left' (caseII_cond_mem_iff hP₀ hP₁ hR₀), and_assoc, and_assoc]
  refine and_congr_right fun hg₀ ↦ and_congr_right fun hg₁ ↦ ?_
  have hp := lt_of_le_of_lt (lowerBound_nonneg hP₀ hP₁ hε₀ hg₀) hg₁
  exact rateIIQoSSIC_lt_iff hP₀ hP₁ (hη₀.trans hg₀).le hp.le

private lemma upper_sub_lower_eq {P₀ P₁ ε₀ ε₁ y : ℝ} (hP₁ : P₁ ≠ 0) (hε₀ : ε₀ ≠ 0) :
    ε₁ * (1 + P₀ * y) / P₁ - (P₀ / ε₀ * y - 1) / P₁ =
      ((1 + ε₁) + P₀ * y / ε₀ * (ε₀ * ε₁ - 1)) / P₁ := by field_simp [hP₁, hε₀]; ring

private lemma lower_le_upper_Ioo {P₀ P₁ ε₀ ε₁ y : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hy : etaParam ε₀ P₀ < y)
    (h : 1 ≤ ε₀ * ε₁ ∨ y < etaParam ε₀ P₀ * (1 + ε₁)) :
    (P₀ / ε₀ * y - 1) / P₁ ≤ ε₁ * (1 + P₀ * y) / P₁ := by
  rw [← sub_nonneg, upper_sub_lower_eq hP₁.ne' hε₀.ne']
  have hy0 := (etaParam_pos hε₀ hP₀).trans hy
  refine div_nonneg ?_ hP₁.le
  rcases h with hprod | hyb
  · exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr hprod))
  · have hPy : P₀ * y / ε₀ < 1 + ε₁ := by
      rw [mul_div_right_comm, ← mul_etaParam_mul (t := 1 + ε₁) hP₀.ne' hε₀.ne']
      exact mul_lt_mul_of_pos_left hyb (div_pos hP₀ hε₀)
    linarith [mul_pos (mul_pos hP₀ hy0) hε₁,
      show P₀ * y / ε₀ * (ε₀ * ε₁) = P₀ * y * ε₁ by field_simp [hε₀.ne']]

private lemma qos_integrand_eq {P₀ P₁ ε₀ ε₁ y : ℝ} (hP₁ : P₁ ≠ 0) (hε₀ : ε₀ ≠ 0) :
    (Real.exp (-((P₀ / ε₀ * y - 1) / P₁)) - Real.exp (-(ε₁ * (1 + P₀ * y) / P₁))) *
        Real.exp (-y) =
      Real.exp (1 / P₁ - (1 / (P₁ * etaParam ε₀ P₀) + 1) * y) -
        Real.exp (-etaParam ε₁ P₁ - (P₀ * etaParam ε₁ P₁ + 1) * y) := by
  rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
  congr 2 <;> (rw [etaParam_def]; field_simp [hP₁, hε₀]; ring)

private lemma one_div_sub_mul_etaParam {P₁ η₀ : ℝ} (hP₁ : P₁ ≠ 0) (hη₀ : η₀ ≠ 0) :
    1 / P₁ - (1 / (P₁ * η₀) + 1) * η₀ = -η₀ := by field_simp [hP₁, hη₀]; ring

private lemma intervalIntegral_exp_sub_mul (d c a b : ℝ) (hc : c ≠ 0) :
    ∫ y in a..b, Real.exp (d - c * y) = (Real.exp (d - c * a) - Real.exp (d - c * b)) / c := by
  rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ Real.exp d * Real.exp (-(c * y)))
      (fun y _ ↦ by dsimp only; rw [sub_eq_add_neg, Real.exp_add]),
    intervalIntegral.integral_const_mul, intervalIntegral_exp_neg_mul,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hc), mul_div_assoc', mul_sub,
    ← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg, ← sub_eq_add_neg]

private lemma measureReal_qos_strip_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ b : ℝ} {g₀ g₁ : Ω → ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀)
    (hb : etaParam (targetSnr Rhat₀) P₀ ≤ b)
    (hle : ∀ y ∈ Set.Ioo (etaParam (targetSnr Rhat₀) P₀) b,
      (P₀ / targetSnr Rhat₀ * y - 1) / P₁ ≤ targetSnr Rhat₁ * (1 + P₀ * y) / P₁)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real {ω | etaParam (targetSnr Rhat₀) P₀ < g₀ ω ∧ g₀ ω < b ∧
        (P₀ / targetSnr Rhat₀ * g₀ ω - 1) / P₁ < g₁ ω ∧
        g₁ ω < targetSnr Rhat₁ * (1 + P₀ * g₀ ω) / P₁} =
      (∫ y in (etaParam (targetSnr Rhat₀) P₀)..b,
          Real.exp (1 / P₁ - (1 / (P₁ * etaParam (targetSnr Rhat₀) P₀) + 1) * y)) -
        ∫ y in (etaParam (targetSnr Rhat₀) P₀)..b,
          Real.exp (-etaParam (targetSnr Rhat₁) P₁ -
            (P₀ * etaParam (targetSnr Rhat₁) P₁ + 1) * y) := by
  have hε₀ := targetSnr_pos hR₀
  rw [measureReal_strip_Ioo hind hg₀ hg₁ (etaParam_pos hε₀ hP₀).le hb (by fun_prop) (by fun_prop)
      (fun _ hy ↦ lowerBound_nonneg hP₀ hP₁ hε₀ hy.1) hle]
  simp_rw [qos_integrand_eq hP₁.ne' hε₀.ne']
  exact intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

private lemma nullMeasurableSet_of_measurable_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ} (hg₀ : AEMeasurable g₀ P) (hg₁ : AEMeasurable g₁ P)
    (F : (Ω → ℝ) → (Ω → ℝ) → Set Ω)
    (hmeas : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v → MeasurableSet (F u v))
    (hcongr : ∀ {u u' v v' : Ω → ℝ} (ω : Ω),
      u ω = u' ω → v ω = v' ω → (ω ∈ F u v ↔ ω ∈ F u' v')) : NullMeasurableSet (F g₀ g₁) P := by
  refine (hmeas hg₀.measurable_mk hg₁.measurable_mk).nullMeasurableSet.congr ?_
  filter_upwards [hg₀.ae_eq_mk, hg₁.ae_eq_mk] with ω h0 h1; exact (hcongr ω h0 h1).symm

private lemma measureReal_union_case_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ} (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) (F₂ : (Ω → ℝ) → (Ω → ℝ) → Set Ω)
    (hF₂ : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v → MeasurableSet (F₂ u v))
    (hc₂ : ∀ {u u' v v' : Ω → ℝ} (ω : Ω), u ω = u' ω → v ω = v' ω → (ω ∈ F₂ u v ↔ ω ∈ F₂ u' v'))
    (hd12 : Disjoint (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) (F₂ g₀ g₁))
    (hd23 : Disjoint (F₂ g₀ g₁) (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁)) :
    P.real (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ∪ F₂ g₀ g₁ ∪
        outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) =
      P.real (outageEventI P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) + P.real (F₂ g₀ g₁) +
        P.real (outageEventIII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) := by
  have _ := isProbabilityMeasure_expMeasure zero_lt_one; have _ := hg₀.isProbabilityMeasure
  have h2 := nullMeasurableSet_of_measurable_ae hg₀.aemeasurable hg₁.aemeasurable F₂ hF₂ hc₂
  have h3 := nullMeasurableSet_of_measurable_ae hg₀.aemeasurable hg₁.aemeasurable
    (outageEventIII P₀ P₁ Rhat₀ Rhat₁) (fun hu hv ↦ measurableSet_outageEventIII hu hv)
    (fun ω h0 h1 ↦ by simp only [outageEventIII_def, mem_ofPred_eq, h0, h1])
  rw [measureReal_union₀ h3 (Disjoint.union_left
      (outageEventI_disjoint_III P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) hd23).aedisjoint,
    measureReal_union₀ h2 hd12.aedisjoint]

private lemma logb_two_enclosure {y lo hi : ℝ} (num den a₁ b₁ a₂ b₂ : ℕ)
    (hy : y = Real.logb 2 ((num : ℝ) / (den : ℝ)))
    (hpos : 0 < num ∧ 0 < den ∧ 0 < b₁ ∧ 0 < b₂)
    (hbnd : lo < (a₁ : ℝ) / (b₁ : ℝ) ∧ (a₂ : ℝ) / (b₂ : ℝ) < hi)
    (hlt₁ : 2 ^ a₁ * den ^ b₁ < num ^ b₁) (hlt₂ : num ^ b₂ < 2 ^ a₂ * den ^ b₂) :
    lo < y ∧ y < hi := by
  subst hy; obtain ⟨hnum, hden, hb₁, hb₂⟩ := hpos
  have hx : 0 < (num : ℝ) / (den : ℝ) := by positivity
  have hpow : ∀ a b : ℕ, b ≠ 0 → ((2 : ℝ) ^ ((a : ℝ) / (b : ℝ))) ^ b = (2 : ℝ) ^ a :=
    fun a b hb ↦ by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb), Real.rpow_natCast]
  refine ⟨lt_trans hbnd.1 ?_, lt_trans ?_ hbnd.2⟩
  · rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx, ← pow_lt_pow_iff_left₀
        (Real.rpow_pos_of_pos (by norm_num) _).le hx.le hb₁.ne',
      hpow a₁ b₁ hb₁.ne', div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast hlt₁
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx, ← pow_lt_pow_iff_left₀
        hx.le (Real.rpow_pos_of_pos (by norm_num) _).le hb₂.ne',
      hpow a₂ b₂ hb₂.ne', div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast hlt₂

/-! ### NH-SIC Case II Outage Probability (Eq. (13)) -/

/-- Membership characterization of the NH-SIC Case II outage event. -/
theorem outageEventIINHSIC_mem_iff {Ω : Type*} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (ω : Ω) :
    ω ∈ outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ↔
      etaParam (targetSnr Rhat₀) P₀ < g₀ ω ∧
        g₀ ω < etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) ∧
        (P₀ / targetSnr Rhat₀ * g₀ ω - 1) / P₁ < g₁ ω ∧
        g₁ ω < targetSnr Rhat₁ * (1 + P₀ * g₀ ω) / P₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁; have hε₀ : 0 < ε₀ := targetSnr_pos hR₀
  have hmul := mul_etaParam_mul (t := 1 + ε₁) hP₀.ne' hε₀.ne'
  rw [outageEventIINHSIC_def, mem_ofPred_eq, rateIINHSIC_def]; simp_rw [max_lt_iff]
  refine ⟨fun ⟨hτ, hgt, hr₁, hr₂⟩ ↦ ?_, fun ⟨hg₀, hg₀_ub, hlb, hub⟩ ↦ ?_⟩
  · obtain ⟨hg₀, hlb, hub⟩ := (caseII_qos_mem_iff hP₀ hP₁ hR₀).mp ⟨hτ, hgt, hr₁⟩
    have h2 := (logb_two_one_add_lt_iff hτ.le).mp hr₂; rw [threshold_eq_sub_one hτ] at h2
    exact ⟨hg₀, by nlinarith [div_pos hP₀ hε₀], hlb, hub⟩
  · obtain ⟨hτ, hgt, hr₁⟩ := (caseII_qos_mem_iff hP₀ hP₁ hR₀).mpr ⟨hg₀, hlb, hub⟩
    have hr₂ : Real.logb 2 (1 + interferenceThreshold P₀ ε₀ (g₀ ω)) < Rhat₁ := by
      rw [logb_two_one_add_lt_iff hτ.le, threshold_eq_sub_one hτ]; nlinarith [div_pos hP₀ hε₀]
    exact ⟨hτ, hgt, hr₁, hr₂⟩

/-- Closed-form NH-SIC Case II outage probability `P̃_out^(II)` (Eq. (13)), exponential gains. -/
theorem outageProbIINHSIC_eq_pOutIINHSICExpr_of_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) = pOutIINHSICExpr P₀ P₁ Rhat₀ Rhat₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁; set η₀ := etaParam ε₀ P₀
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁; have hη₀ := etaParam_pos hε₀ hP₀
  have hset : outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ = {ω | η₀ < g₀ ω ∧ g₀ ω < η₀ * (1 + ε₁) ∧
      (P₀ / ε₀ * g₀ ω - 1) / P₁ < g₁ ω ∧ g₁ ω < ε₁ * (1 + P₀ * g₀ ω) / P₁} := by
    ext ω; exact outageEventIINHSIC_mem_iff hP₀ hP₁ hR₀ ω
  rw [hset, measureReal_qos_strip_Ioo hP₀ hP₁ hR₀ (le_mul_of_one_le_right hη₀.le (by linarith))
      (fun _ hy ↦ lower_le_upper_Ioo hP₀ hP₁ hε₀ hε₁ hy.1
        ((le_or_gt 1 (ε₀ * ε₁)).imp_right fun _ ↦ hy.2)) hind hg₀ hg₁]
  simp_rw [show ∀ d c y : ℝ, Real.exp (d - c * y) = Real.exp d * Real.exp (-(c * y)) from
    fun _ _ _ ↦ by rw [sub_eq_add_neg, Real.exp_add], intervalIntegral.integral_const_mul,
    ← muRepaired_eq_intervalIntegral, pOutIINHSICExpr_def]

/-- Closed-form NH-SIC Case II outage probability `P̃_out^(II)` (Eq. (13)). -/
theorem outageProbIINHSIC_eq_pOutIINHSICExpr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIINHSICExpr P₀ P₁ Rhat₀ Rhat₁ :=
  outageProbIINHSIC_eq_pOutIINHSICExpr_of_exp hP₀ hP₁ hR₀ hR₁
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-- Decomposition of total NH-SIC outage probability into Cases I, II, and III. -/
theorem outageProbNHSIC_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventNHSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      P.real (outageEventI P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) +
        P.real (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) +
        P.real (outageEventIII P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  rw [outageEventNHSIC_def]
  exact measureReal_union_case_three (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)
    (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁) (fun hu hv ↦ measurableSet_outageEventIINHSIC hu hv)
    (fun ω h0 h1 ↦ by simp only [outageEventIINHSIC_def, mem_ofPred_eq, h0, h1])
    (outageEventI_disjoint_IINHSIC _ _ _ _ _ _) (outageEventIINHSIC_disjoint_III _ _ _ _ _ _)

/-- Closed-form total NH-SIC outage probability. -/
theorem outageProbNHSIC_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventNHSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIExpr P₀ P₁ Rhat₀ Rhat₁ + pOutIINHSICExpr P₀ P₁ Rhat₀ Rhat₁ +
        pOutIIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  rw [outageProbNHSIC_eq_add hh, outageProbI_eq_pOutIExpr hP₀ hP₁ hR₀ hR₁ hh,
    outageProbIINHSIC_eq_pOutIINHSICExpr hP₀ hP₁ hR₀ hR₁ hh,
    outageProbIII_eq_pOutIIIExpr hP₀ hP₁ hR₀ hR₁ hh]

/-! ### QoS-SIC Case II Outage Probability (Repaired Eq. (12) & Finite-SNR `ε₀ ε₁ ≥ 1`) -/

/-- Membership characterization of the QoS-SIC Case II outage event. -/
theorem outageEventIIQoSSIC_mem_iff {Ω : Type*} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (ω : Ω) :
    ω ∈ outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ↔
      etaParam (targetSnr Rhat₀) P₀ < g₀ ω ∧
        (P₀ / targetSnr Rhat₀ * g₀ ω - 1) / P₁ < g₁ ω ∧
        g₁ ω < targetSnr Rhat₁ * (1 + P₀ * g₀ ω) / P₁ := by
  rw [outageEventIIQoSSIC_def, mem_ofPred_eq]; exact caseII_qos_mem_iff hP₀ hP₁ hR₀

/-- Ordering of QoS-SIC lower and upper inner bounds on `g₁` when `ε₀ ε₁ < 1`. -/
theorem qosSIC_bounds_lt_iff_below {P₀ P₁ ε₀ ε₁ y : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hε₀ : 0 < ε₀) (hprod : ε₀ * ε₁ < 1) :
    (P₀ / ε₀ * y - 1) / P₁ < ε₁ * (1 + P₀ * y) / P₁ ↔
      y < etaParam ε₀ P₀ * (1 + ε₁) / (1 - ε₀ * ε₁) := by
  have h1m : 0 < 1 - ε₀ * ε₁ := sub_pos.mpr hprod
  have hcancel :
      P₀ / ε₀ * (1 - ε₀ * ε₁) * (etaParam ε₀ P₀ * (1 + ε₁) / (1 - ε₀ * ε₁)) = 1 + ε₁ := by
    rw [etaParam_def]; field_simp [hP₀.ne', hε₀.ne', h1m.ne']
  have hid : (1 + ε₁) + P₀ * y / ε₀ * (ε₀ * ε₁ - 1) =
      P₀ / ε₀ * (1 - ε₀ * ε₁) * (etaParam ε₀ P₀ * (1 + ε₁) / (1 - ε₀ * ε₁) - y) := by
    rw [mul_sub (P₀ / ε₀ * (1 - ε₀ * ε₁)), hcancel]; ring
  rw [← sub_pos, upper_sub_lower_eq hP₁.ne' hε₀.ne', div_pos_iff_of_pos_right hP₁,
    hid, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- Repaired Eq. (12): exact QoS-SIC Case II outage probability for `ε₀ * ε₁ < 1` (exponential). -/
theorem outageProbIIQoSSIC_eq_below_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : targetSnr Rhat₀ * targetSnr Rhat₁ < 1)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) =
      pOutIIQoSSICBelowExpr P₀ P₁ Rhat₀ Rhat₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁
  set η₀ := etaParam ε₀ P₀; set B := η₀ * (1 + ε₁) / (1 - ε₀ * ε₁)
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀; have hη₁ := etaParam_pos hε₁ hP₁
  have hη₀_le_B : η₀ ≤ B := by
    dsimp only [B]; rw [le_div_iff₀ (sub_pos.mpr hprod)]; nlinarith [hη₀, mul_pos hε₀ hε₁]
  have hset : outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ = {ω | η₀ < g₀ ω ∧ g₀ ω < B ∧
      (P₀ / ε₀ * g₀ ω - 1) / P₁ < g₁ ω ∧ g₁ ω < ε₁ * (1 + P₀ * g₀ ω) / P₁} := by
    ext ω; rw [outageEventIIQoSSIC_mem_iff hP₀ hP₁ hR₀ ω, mem_ofPred_eq]
    exact ⟨fun ⟨h0, hl, hu⟩ ↦ ⟨h0, (qosSIC_bounds_lt_iff_below hP₀ hP₁ hε₀ hprod).mp
        (hl.trans hu), hl, hu⟩, fun ⟨h0, _, hl, hu⟩ ↦ ⟨h0, hl, hu⟩⟩
  rw [hset, measureReal_qos_strip_Ioo hP₀ hP₁ hR₀ hη₀_le_B
      (fun _ hy ↦ ((qosSIC_bounds_lt_iff_below hP₀ hP₁ hε₀ hprod).mpr hy.2).le) hind hg₀ hg₁,
    intervalIntegral_exp_sub_mul _ _ _ _ (by positivity),
    intervalIntegral_exp_sub_mul _ _ _ _ (by positivity),
    one_div_sub_mul_etaParam hP₁.ne' hη₀.ne', pOutIIQoSSICBelowExpr_def]

/-- Repaired Eq. (12): exact QoS-SIC Case II outage probability for `ε₀ * ε₁ < 1`. -/
theorem outageProbIIQoSSIC_eq_below {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : targetSnr Rhat₀ * targetSnr Rhat₁ < 1)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIIQoSSICBelowExpr P₀ P₁ Rhat₀ Rhat₁ :=
  outageProbIIQoSSIC_eq_below_of_exp hP₀ hP₁ hR₀ hR₁ hprod
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-- Exact finite-SNR QoS-SIC Case II outage probability for `1 ≤ ε₀ * ε₁` (exponential). -/
theorem outageProbIIQoSSIC_eq_above_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : 1 ≤ targetSnr Rhat₀ * targetSnr Rhat₁)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) =
      pOutIIQoSSICAboveExpr P₀ P₁ Rhat₀ Rhat₁ := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁
  set η₀ := etaParam ε₀ P₀; set η₁ := etaParam ε₁ P₁
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀; have hη₁ := etaParam_pos hε₁ hP₁
  have hset : outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      {ω | η₀ < g₀ ω ∧ (P₀ / ε₀ * g₀ ω - 1) / P₁ < g₁ ω ∧ g₁ ω < ε₁ * (1 + P₀ * g₀ ω) / P₁} := by
    ext ω; exact outageEventIIQoSSIC_mem_iff hP₀ hP₁ hR₀ ω
  rw [hset, measureReal_strip_Ioi_bounded hind hg₀ hg₁ (a := η₀)
      (L := fun y ↦ (P₀ / ε₀ * y - 1) / P₁) (U := fun y ↦ ε₁ * (1 + P₀ * y) / P₁)
      hη₀.le (by fun_prop) (by fun_prop) (fun _ hy ↦ lowerBound_nonneg hP₀ hP₁ hε₀ hy)
      (fun _ hy ↦ lower_le_upper_Ioo hP₀ hP₁ hε₀ hε₁ hy (Or.inl hprod)),
    setIntegral_congr_fun measurableSet_Ioi (g := fun y : ℝ ↦
        Real.exp (1 / P₁ - (1 / (P₁ * η₀) + 1) * y) - Real.exp (-η₁ - (P₀ * η₁ + 1) * y))
      (fun y _ ↦ qos_integrand_eq hP₁.ne' hε₀.ne'),
    integral_sub (integrableOn_exp_add_neg_mul_Ioi _ (by positivity) _)
      (integrableOn_exp_add_neg_mul_Ioi _ (by positivity) _),
    integral_exp_add_neg_mul_Ioi _ (by positivity) _,
    integral_exp_add_neg_mul_Ioi _ (by positivity) _, one_div_sub_mul_etaParam hP₁.ne' hη₀.ne',
    show -η₁ - (P₀ * η₁ + 1) * η₀ = -η₁ * (1 + ε₀) - η₀ by
      have hPη := mul_etaParam_eq (y := ε₀) hP₀.ne'; linear_combination -η₁ * hPη,
    show Real.exp (-η₀) / (1 / (P₁ * η₀) + 1) = P₁ * ε₀ * Real.exp (-η₀) / (P₀ + ε₀ * P₁) by
      dsimp only [η₀, ε₀]; rw [etaParam_def]; field_simp [hP₀.ne', hP₁.ne', hε₀.ne'],
    show Real.exp (-η₁ * (1 + ε₀) - η₀) / (P₀ * η₁ + 1) =
        P₁ * Real.exp (-η₁ * (1 + ε₀) - η₀) / (P₀ * ε₁ + P₁) by
      dsimp only [η₁]; rw [etaParam_def]; field_simp [hP₁.ne'], pOutIIQoSSICAboveExpr_def]

/-- Exact finite-SNR QoS-SIC Case II outage probability for `1 ≤ ε₀ * ε₁`. -/
theorem outageProbIIQoSSIC_eq_above {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : 1 ≤ targetSnr Rhat₀ * targetSnr Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIIQoSSICAboveExpr P₀ P₁ Rhat₀ Rhat₁ :=
  outageProbIIQoSSIC_eq_above_of_exp hP₀ hP₁ hR₀ hR₁ hprod
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-- Decomposition of total QoS-SIC outage probability into Cases I, II, and III. -/
theorem outageProbQoSSIC_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventQoSSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      P.real (outageEventI P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) +
        P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) +
        P.real (outageEventIII P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  rw [outageEventQoSSIC_def]
  exact measureReal_union_case_three (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)
    (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁) (fun hu hv ↦ measurableSet_outageEventIIQoSSIC hu hv)
    (fun ω h0 h1 ↦ by simp only [outageEventIIQoSSIC_def, mem_ofPred_eq, h0, h1])
    (outageEventI_disjoint_IIQoSSIC _ _ _ _ _ _) (outageEventIIQoSSIC_disjoint_III _ _ _ _ _ _)

/-- Closed-form total QoS-SIC outage probability for `ε₀ * ε₁ < 1`. -/
theorem outageProbQoSSIC_eq_below {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : targetSnr Rhat₀ * targetSnr Rhat₁ < 1)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventQoSSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIExpr P₀ P₁ Rhat₀ Rhat₁ + pOutIIQoSSICBelowExpr P₀ P₁ Rhat₀ Rhat₁ +
        pOutIIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  rw [outageProbQoSSIC_eq_add hh, outageProbI_eq_pOutIExpr hP₀ hP₁ hR₀ hR₁ hh,
    outageProbIIQoSSIC_eq_below hP₀ hP₁ hR₀ hR₁ hprod hh,
    outageProbIII_eq_pOutIIIExpr hP₀ hP₁ hR₀ hR₁ hh]

/-- Closed-form total QoS-SIC outage probability for `1 ≤ ε₀ * ε₁`. -/
theorem outageProbQoSSIC_eq_above {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : 1 ≤ targetSnr Rhat₀ * targetSnr Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventQoSSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIExpr P₀ P₁ Rhat₀ Rhat₁ + pOutIIQoSSICAboveExpr P₀ P₁ Rhat₀ Rhat₁ +
        pOutIIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  rw [outageProbQoSSIC_eq_add hh, outageProbI_eq_pOutIExpr hP₀ hP₁ hR₀ hR₁ hh,
    outageProbIIQoSSIC_eq_above hP₀ hP₁ hR₀ hR₁ hprod hh,
    outageProbIII_eq_pOutIIIExpr hP₀ hP₁ hR₀ hR₁ hh]

/-! ### Rate Dominance, Outage Difference `ΔP_out^(II)`, and Remarks 3–4 -/

/-- Remark 4 (QoS-SIC): in Case II, `R̃^(II) < R^(II)`. -/
theorem rateIIQoSSIC_lt_rateCaseII {P₀ P₁ ε₀ g₀ g₁ : ℝ}
    (hP₀ : 0 < P₀) (hε₀ : 0 < ε₀) (hτ : 0 < interferenceThreshold P₀ ε₀ g₀)
    (hgt : interferenceThreshold P₀ ε₀ g₀ < P₁ * g₁) :
    rateIIQoSSIC P₀ P₁ g₀ g₁ < rateCaseII P₀ P₁ ε₀ g₀ g₁ := by
  have hg₀_gt := (interferenceThreshold_pos_iff hP₀ hε₀).mp hτ
  have hden₀ : 0 < P₀ * g₀ + 1 := by linarith [mul_pos hP₀ ((etaParam_pos hε₀ hP₀).trans hg₀_gt)]
  have hq : 0 < 1 + P₁ * g₁ / (P₀ * g₀ + 1) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg (hτ.trans hgt).le hden₀.le)
  rw [rateIIQoSSIC_def,
    rateCaseII_eq_logb_joint hP₀ hε₀ ((etaParam_pos hε₀ hP₀).trans hg₀_gt).le hτ hgt]
  refine Real.logb_lt_logb (by norm_num) hq ?_
  rw [show 1 + P₁ * g₁ / (P₀ * g₀ + 1) = (1 + P₀ * g₀ + P₁ * g₁) / (P₀ * g₀ + 1) by
      field_simp [hden₀.ne']; ring,
    div_lt_div_iff₀ hden₀ (by linarith : (0 : ℝ) < 1 + ε₀)]
  rw [etaParam_def, div_lt_iff₀' hP₀] at hg₀_gt; nlinarith [hτ.trans hgt]

/-- Remark 4 (NH-SIC): in Case II, `R̄^(II) < R^(II)`. -/
theorem rateIINHSIC_lt_rateCaseII {P₀ P₁ ε₀ g₀ g₁ : ℝ}
    (hP₀ : 0 < P₀) (hε₀ : 0 < ε₀) (hτ : 0 < interferenceThreshold P₀ ε₀ g₀)
    (hgt : interferenceThreshold P₀ ε₀ g₀ < P₁ * g₁) :
    rateIINHSIC P₀ P₁ ε₀ g₀ g₁ < rateCaseII P₀ P₁ ε₀ g₀ g₁ := by
  have hg₀ := (etaParam_pos hε₀ hP₀).trans ((interferenceThreshold_pos_iff hP₀ hε₀).mp hτ)
  have hterm_pos : 0 < Real.logb 2 (1 + (P₁ * g₁ - interferenceThreshold P₀ ε₀ g₀) /
      (P₀ * g₀ + interferenceThreshold P₀ ε₀ g₀ + 1)) := Real.logb_pos (by norm_num)
    (lt_add_of_pos_right 1 (div_pos (sub_pos.mpr hgt) (by linarith [mul_pos hP₀ hg₀])))
  rw [rateIINHSIC_def, max_lt_iff]
  exact ⟨rateIIQoSSIC_lt_rateCaseII hP₀ hε₀ hτ hgt, by rw [rateCaseII_def]; linarith⟩

/-- Case II outage event inclusion: RS outage implies NH-SIC outage. -/
theorem outageEventII_subset_outageEventIINHSIC {Ω : Type*} {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    {g₀ g₁ : Ω → ℝ} (hP₀ : 0 < P₀) (hR₀ : 0 < Rhat₀) :
    outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ⊆ outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ := by
  intro ω hω; rw [outageEventII_def, mem_ofPred_eq] at hω
  rw [outageEventIINHSIC_def, mem_ofPred_eq]
  exact ⟨hω.1, hω.2.1,
    (rateIINHSIC_lt_rateCaseII hP₀ (targetSnr_pos hR₀) hω.1 hω.2.1).trans hω.2.2⟩

/-- Case II outage event inclusion: NH-SIC outage implies QoS-SIC outage. -/
theorem outageEventIINHSIC_subset_outageEventIIQoSSIC {Ω : Type*} {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    {g₀ g₁ : Ω → ℝ} :
    outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ⊆ outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ := by
  intro ω hω; rw [outageEventIINHSIC_def, mem_ofPred_eq] at hω
  rw [outageEventIIQoSSIC_def, mem_ofPred_eq]
  have hr := hω.2.2; rw [rateIINHSIC_def, max_lt_iff] at hr; exact ⟨hω.1, hω.2.1, hr.1⟩

/-- Case II outage event inclusion: RS outage implies QoS-SIC outage. -/
theorem outageEventII_subset_outageEventIIQoSSIC {Ω : Type*} {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    {g₀ g₁ : Ω → ℝ} (hP₀ : 0 < P₀) (hR₀ : 0 < Rhat₀) :
    outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ ⊆ outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ :=
  (outageEventII_subset_outageEventIINHSIC hP₀ hR₀).trans
    outageEventIINHSIC_subset_outageEventIIQoSSIC

/-- Exact probability gap `P̃_out^(II) - P_out^(II) = ΔP_out^(II)` for exponential gains. -/
theorem outageProbIINHSIC_sub_outageProbII_eq_delta_of_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) -
        P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁) = deltaPOutIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  rw [outageProbIINHSIC_eq_pOutIINHSICExpr_of_exp hP₀ hP₁ hR₀ hR₁ hind hg₀ hg₁,
    outageProbII_eq_pOutIIExpr_of_exp hP₀ hP₁ hR₀ hR₁ hind hg₀ hg₁,
    pOutIINHSICExpr_sub_pOutIIExpr]

/-- Exact probability gap `P̃_out^(II) - P_out^(II) = ΔP_out^(II)`. -/
theorem outageProbIINHSIC_sub_outageProbII_eq_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) -
        P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      deltaPOutIIExpr P₀ P₁ Rhat₀ Rhat₁ :=
  outageProbIINHSIC_sub_outageProbII_eq_delta_of_exp hP₀ hP₁ hR₀ hR₁
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-- Eq. (14): integral representation of the NH-SIC minus RS Case II outage difference. -/
theorem outageProbIINHSIC_sdiff_outageProbII_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)) \
        outageEventII P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      ∫ y in (etaParam (targetSnr Rhat₀) P₀)..
          (etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁)),
        (Real.exp (-(((1 + targetSnr Rhat₀) * (1 + targetSnr Rhat₁) -
            (1 + P₀ * y)) / P₁)) -
          Real.exp (-(targetSnr Rhat₁ * (1 + P₀ * y) / P₁))) * Real.exp (-y) := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁; set η₀ := etaParam ε₀ P₀
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁; have hη₀ := etaParam_pos hε₀ hP₀
  let L : ℝ → ℝ := fun y ↦ ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁
  let U : ℝ → ℝ := fun y ↦ ε₁ * (1 + P₀ * y) / P₁
  let g₀ : Ω → ℝ := fun ω ↦ channelGain (h ω 0); let g₁ : Ω → ℝ := fun ω ↦ channelGain (h ω 1)
  have hset : outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ \
      outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁ =
      {ω | η₀ < g₀ ω ∧ g₀ ω < η₀ * (1 + ε₁) ∧ L (g₀ ω) ≤ g₁ ω ∧ g₁ ω < U (g₀ ω)} := by
    ext ω; rw [Set.mem_sdiff, outageEventIINHSIC_mem_iff hP₀ hP₁ hR₀ ω,
      outageEventII_mem_iff hP₀ hP₁ hR₀ ω, mem_ofPred_eq]
    exact ⟨fun ⟨⟨h0l, h0r, h1l, h1r⟩, hnot⟩ ↦
        ⟨h0l, h0r, not_lt.mp fun hlt ↦ hnot ⟨h0l, h0r, h1l, hlt⟩, h1r⟩,
      fun ⟨h0l, h0r, hL, h1r⟩ ↦ ⟨⟨h0l, h0r, ((caseII_bounds_lt_iff hP₀ hP₁ hε₀).mpr h0r).trans_le
        hL, h1r⟩, fun h ↦ (not_lt.mpr hL) h.2.2.2⟩⟩
  rw [hset]
  refine measureReal_strip_Ioo_left_le (indepFun_channelGain hh) (hasLaw_channelGain_zero hh)
    (hasLaw_channelGain_one hh) hη₀.le (le_mul_of_one_le_right hη₀.le (by linarith))
    (by fun_prop) (by fun_prop) (fun _ hy ↦ (lowerBound_nonneg hP₀ hP₁ hε₀ hy.1).trans
      ((caseII_bounds_lt_iff hP₀ hP₁ hε₀).mpr hy.2).le) fun y hy ↦ by
      dsimp only [L, U]; rw [div_le_div_iff_of_pos_right hP₁]
      have hPg := mul_lt_mul_of_pos_left hy.1 hP₀; rw [mul_etaParam_eq hP₀.ne'] at hPg
      nlinarith [hε₁]

/-- Strict positivity `0 < ΔP_out^(II)` for all positive transmit powers and target rates. -/
theorem deltaPOutIIExpr_pos {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    0 < deltaPOutIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  obtain ⟨Ω, _, P, _, h, hh⟩ := exists_crNomaChannel_witness
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁; set η₀ := etaParam ε₀ P₀
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁; have hη₀ := etaParam_pos hε₀ hP₀
  let g₀ : Ω → ℝ := fun ω ↦ channelGain (h ω 0); let g₁ : Ω → ℝ := fun ω ↦ channelGain (h ω 1)
  let E₁ := outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁ g₀ g₁
  let E₂ := outageEventII P₀ P₁ Rhat₀ Rhat₁ g₀ g₁
  have hII := nullMeasurableSet_of_measurable_ae (hasLaw_channelGain_zero hh).aemeasurable
    (hasLaw_channelGain_one hh).aemeasurable (outageEventII P₀ P₁ Rhat₀ Rhat₁)
    (fun hu hv ↦ measurableSet_outageEventII hu hv)
    (fun ω h0 h1 ↦ by simp only [outageEventII_def, mem_ofPred_eq, h0, h1])
  have hu := measureReal_union₀ hII (disjoint_sdiff_self_left : Disjoint (E₁ \ E₂) E₂).aedisjoint
    (measure_ne_top _ _) (measure_ne_top _ _)
  rw [Set.sdiff_union_of_subset (outageEventII_subset_outageEventIINHSIC hP₀ hR₀)] at hu
  rw [← outageProbIINHSIC_sub_outageProbII_eq_delta hP₀ hP₁ hR₀ hR₁ hh,
    ← eq_sub_of_add_eq hu.symm,
    outageProbIINHSIC_sdiff_outageProbII_eq_integral hP₀ hP₁ hR₀ hR₁ hh]
  have hab : η₀ < η₀ * (1 + ε₁) := lt_mul_of_one_lt_right hη₀ (by linarith)
  have hlt : ∀ y, η₀ < y →
      ((1 + ε₀) * (1 + ε₁) - (1 + P₀ * y)) / P₁ < ε₁ * (1 + P₀ * y) / P₁ := fun y hy ↦ by
    have hPy : ε₀ < P₀ * y := by
      have := mul_lt_mul_of_pos_left hy hP₀; rwa [mul_etaParam_eq hP₀.ne'] at this
    rw [div_lt_div_iff_of_pos_right hP₁]; nlinarith [hε₁]
  refine intervalIntegral.integral_pos hab (Continuous.continuousOn (by fun_prop))
    (fun y hy ↦ mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (neg_le_neg (hlt y hy.1).le))) (Real.exp_pos _).le)
    ⟨η₀ * (1 + ε₁), right_mem_Icc.mpr hab.le, mul_pos (sub_pos.mpr
      (Real.exp_lt_exp.mpr (neg_lt_neg (hlt _ hab)))) (Real.exp_pos _)⟩

/-- Nonnegativity `0 ≤ ΔP_out^(II)` for positive transmit powers and target rates. -/
theorem deltaPOutIIExpr_nonneg {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    0 ≤ deltaPOutIIExpr P₀ P₁ Rhat₀ Rhat₁ := (deltaPOutIIExpr_pos hP₀ hP₁ hR₀ hR₁).le

/-- Remark 3 (Case II vs NH-SIC): `P_out^(II) < P̃_out^(II)`. -/
theorem outageProbII_lt_outageProbIINHSIC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) <
      P.real (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  have := outageProbIINHSIC_sub_outageProbII_eq_delta hP₀ hP₁ hR₀ hR₁ hh
  linarith [deltaPOutIIExpr_pos hP₀ hP₁ hR₀ hR₁]

/-- Remark 3 (Total outage vs NH-SIC): proposed RS strictly outperforms NH-SIC. -/
theorem outageProbRS_lt_outageProbNHSIC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventRS P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) <
      P.real (outageEventNHSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  rw [outageProbRS_eq_add hh, outageProbNHSIC_eq_add hh]
  linarith [outageProbII_lt_outageProbIINHSIC hP₀ hP₁ hR₀ hR₁ hh]

/-- Case II vs QoS-SIC: `P_out^(II) < P̄_out^(II)`. -/
theorem outageProbII_lt_outageProbIIQoSSIC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventII P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) <
      P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  have _ := hh.isProbabilityMeasure
  exact (outageProbII_lt_outageProbIINHSIC hP₀ hP₁ hR₀ hR₁ hh).trans_le
    (measureReal_mono outageEventIINHSIC_subset_outageEventIIQoSSIC (measure_ne_top _ _))

/-- Total outage vs QoS-SIC: proposed RS strictly outperforms QoS-SIC. -/
theorem outageProbRS_lt_outageProbQoSSIC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventRS P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) <
      P.real (outageEventQoSSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  rw [outageProbRS_eq_add hh, outageProbQoSSIC_eq_add hh]
  linarith [outageProbII_lt_outageProbIIQoSSIC hP₀ hP₁ hR₀ hR₁ hh]

/-! ### Conditional Case II Outage Probabilities -/

/-- Exact probability `Pr{τ > 0, P₁ g₁ > τ}` of Case II for exponential channel gains. -/
theorem caseIIProb_eq_caseIIProbExpr_of_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ : ℝ} {g₀ g₁ : Ω → ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀)
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) :
    P.real (caseIIConditionEvent P₀ P₁ Rhat₀ g₀ g₁) = caseIIProbExpr P₀ P₁ Rhat₀ := by
  set ε₀ := targetSnr Rhat₀; set η₀ := etaParam ε₀ P₀
  have hε₀ := targetSnr_pos hR₀; have hη₀ := etaParam_pos hε₀ hP₀
  have hset : caseIIConditionEvent P₀ P₁ Rhat₀ g₀ g₁ =
      {ω | η₀ < g₀ ω ∧ (P₀ / ε₀ * g₀ ω - 1) / P₁ < g₁ ω} := by
    ext ω; rw [caseIIConditionEvent_def, mem_ofPred_eq, mem_ofPred_eq]
    exact caseII_cond_mem_iff hP₀ hP₁ hR₀
  rw [hset, measureReal_strip_Ioi_gt hind hg₀ hg₁ (a := η₀)
      (L := fun y ↦ (P₀ / ε₀ * y - 1) / P₁) hη₀.le (by fun_prop)
      (fun _ hy ↦ lowerBound_nonneg hP₀ hP₁ hε₀ hy),
    setIntegral_congr_fun measurableSet_Ioi
      (g := fun y : ℝ ↦ Real.exp (1 / P₁ - (1 / (P₁ * η₀) + 1) * y)) (fun y _ ↦ by
        dsimp only [η₀]; rw [← Real.exp_add, etaParam_def]; congr 1
        field_simp [hP₁.ne', hε₀.ne']; ring),
    integral_exp_add_neg_mul_Ioi _ (by positivity) _,
    one_div_sub_mul_etaParam hP₁.ne' hη₀.ne', caseIIProbExpr_def]
  dsimp only [η₀, ε₀]; field_simp [hP₁.ne', hη₀.ne']

/-- Exact probability `Pr{τ > 0, P₁ g₁ > τ}` of Case II (Section IV, line 321). -/
theorem caseIIProb_eq_caseIIProbExpr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (caseIIConditionEvent P₀ P₁ Rhat₀
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      caseIIProbExpr P₀ P₁ Rhat₀ :=
  caseIIProb_eq_caseIIProbExpr_of_exp hP₀ hP₁ hR₀
    (indepFun_channelGain hh) (hasLaw_channelGain_zero hh) (hasLaw_channelGain_one hh)

/-- Strict positivity of `caseIIProbExpr`. -/
theorem caseIIProbExpr_pos {P₀ P₁ Rhat₀ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) :
    0 < caseIIProbExpr P₀ P₁ Rhat₀ := by
  have hη₀ := etaParam_pos (targetSnr_pos hR₀) hP₀; rw [caseIIProbExpr_def]; positivity

private lemma cond_caseII_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ : ℝ} {h : Ω → Fin 2 → ℂ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) {E : Set Ω}
    (hsub : E ⊆ caseIIConditionEvent P₀ P₁ Rhat₀
      (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))
    {v : ℝ} (hv : P.real E = v) :
    (P[|caseIIConditionEvent P₀ P₁ Rhat₀
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))]).real E =
      v / caseIIProbExpr P₀ P₁ Rhat₀ := by
  have hs := nullMeasurableSet_of_measurable_ae
    (hasLaw_channelGain_zero hh).aemeasurable (hasLaw_channelGain_one hh).aemeasurable
    (caseIIConditionEvent P₀ P₁ Rhat₀) (fun hu hv ↦ measurableSet_caseIIConditionEvent hu hv)
    (fun ω h0 h1 ↦ by simp only [caseIIConditionEvent_def, mem_ofPred_eq, h0, h1])
  rw [measureReal_def, ← ProbabilityTheory.cond_toMeasurable_eq P,
    ProbabilityTheory.cond_apply (measurableSet_toMeasurable P _), measure_toMeasurable,
    measure_congr (hs.toMeasurable_ae_eq.inter EventuallyEqSet.rfl), Set.inter_eq_right.mpr hsub,
    ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv,
    ← measureReal_def, ← measureReal_def, hv, caseIIProb_eq_caseIIProbExpr hP₀ hP₁ hR₀ hh]

/-- Conditional Case II outage probability `P_out^((II), con)` for the proposed RS scheme. -/
theorem cond_outageEventII_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    (P[|caseIIConditionEvent P₀ P₁ Rhat₀
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))]).real
        (outageEventII P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIIExpr P₀ P₁ Rhat₀ Rhat₁ / caseIIProbExpr P₀ P₁ Rhat₀ :=
  cond_caseII_eq hP₀ hP₁ hR₀ hh (fun _ hω ↦ by
    simp only [outageEventII_def, caseIIConditionEvent_def, mem_ofPred_eq] at hω ⊢
    exact ⟨hω.1, hω.2.1⟩) (outageProbII_eq_pOutIIExpr hP₀ hP₁ hR₀ hR₁ hh)

/-- Conditional Case II outage probability `P̃_out^((II), con)` for the NH-SIC benchmark. -/
theorem cond_outageEventIINHSIC_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    (P[|caseIIConditionEvent P₀ P₁ Rhat₀
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))]).real
        (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIINHSICExpr P₀ P₁ Rhat₀ Rhat₁ / caseIIProbExpr P₀ P₁ Rhat₀ :=
  cond_caseII_eq hP₀ hP₁ hR₀ hh (fun _ hω ↦ by
    simp only [outageEventIINHSIC_def, caseIIConditionEvent_def, mem_ofPred_eq] at hω ⊢
    exact ⟨hω.1, hω.2.1⟩) (outageProbIINHSIC_eq_pOutIINHSICExpr hP₀ hP₁ hR₀ hR₁ hh)

/-- Conditional Case II outage probability `P̄_out^((II), con)` for QoS-SIC (`ε₀ * ε₁ < 1`). -/
theorem cond_outageEventIIQoSSIC_eq_below {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : targetSnr Rhat₀ * targetSnr Rhat₁ < 1)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    (P[|caseIIConditionEvent P₀ P₁ Rhat₀
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))]).real
        (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIIQoSSICBelowExpr P₀ P₁ Rhat₀ Rhat₁ / caseIIProbExpr P₀ P₁ Rhat₀ :=
  cond_caseII_eq hP₀ hP₁ hR₀ hh (fun _ hω ↦ by
    simp only [outageEventIIQoSSIC_def, caseIIConditionEvent_def, mem_ofPred_eq] at hω ⊢
    exact ⟨hω.1, hω.2.1⟩) (outageProbIIQoSSIC_eq_below hP₀ hP₁ hR₀ hR₁ hprod hh)

/-- Conditional Case II outage probability `P̄_out^((II), con)` for QoS-SIC (`1 ≤ ε₀ * ε₁`). -/
theorem cond_outageEventIIQoSSIC_eq_above {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : 1 ≤ targetSnr Rhat₀ * targetSnr Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    (P[|caseIIConditionEvent P₀ P₁ Rhat₀
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))]).real
        (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      pOutIIQoSSICAboveExpr P₀ P₁ Rhat₀ Rhat₁ / caseIIProbExpr P₀ P₁ Rhat₀ :=
  cond_caseII_eq hP₀ hP₁ hR₀ hh (fun _ hω ↦ by
    simp only [outageEventIIQoSSIC_def, caseIIConditionEvent_def, mem_ofPred_eq] at hω ⊢
    exact ⟨hω.1, hω.2.1⟩) (outageProbIIQoSSIC_eq_above hP₀ hP₁ hR₀ hR₁ hprod hh)

/-- Strict conditional Case II outage advantage of RS over NH-SIC. -/
theorem cond_outageEventII_lt_cond_outageEventIINHSIC {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    (P[|caseIIConditionEvent P₀ P₁ Rhat₀
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))]).real
        (outageEventII P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) <
      (P[|caseIIConditionEvent P₀ P₁ Rhat₀
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))]).real
          (outageEventIINHSIC P₀ P₁ Rhat₀ Rhat₁
            (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  rw [cond_outageEventII_eq hP₀ hP₁ hR₀ hR₁ hh, cond_outageEventIINHSIC_eq hP₀ hP₁ hR₀ hR₁ hh,
    div_lt_div_iff_of_pos_right (caseIIProbExpr_pos hP₀ hP₁ hR₀),
    ← outageProbII_eq_pOutIIExpr hP₀ hP₁ hR₀ hR₁ hh,
    ← outageProbIINHSIC_eq_pOutIINHSICExpr hP₀ hP₁ hR₀ hR₁ hh]
  exact outageProbII_lt_outageProbIINHSIC hP₀ hP₁ hR₀ hR₁ hh

/-- Strict conditional Case II outage advantage of RS over QoS-SIC. -/
theorem cond_outageEventII_lt_cond_outageEventIIQoSSIC {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    (P[|caseIIConditionEvent P₀ P₁ Rhat₀
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))]).real
        (outageEventII P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) <
      (P[|caseIIConditionEvent P₀ P₁ Rhat₀
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))]).real
          (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
            (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  have hqos := cond_caseII_eq hP₀ hP₁ hR₀ hh
    (E := outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
      (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))
    (fun _ hω ↦ by
      simp only [outageEventIIQoSSIC_def, caseIIConditionEvent_def, mem_ofPred_eq] at hω ⊢
      exact ⟨hω.1, hω.2.1⟩) rfl
  rw [cond_outageEventII_eq hP₀ hP₁ hR₀ hR₁ hh, hqos,
    div_lt_div_iff_of_pos_right (caseIIProbExpr_pos hP₀ hP₁ hR₀),
    ← outageProbII_eq_pOutIIExpr hP₀ hP₁ hR₀ hR₁ hh]
  exact outageProbII_lt_outageProbIIQoSSIC hP₀ hP₁ hR₀ hR₁ hh

/-! ### Examples 1 and 2 (`RS_CR_NOMA-arxiv.tex:329,344`) -/

/-- Example 1 (`RS_CR_NOMA-arxiv.tex:329`): exact rate identities and decimal bounds. -/
theorem example1_rates :
    targetSnr 2 = 3 ∧ interferenceThreshold 1 3 10 = 7 / 3 ∧
      rateIIQoSSIC 1 10 10 10 = Real.logb 2 (1 + 100 / 11) ∧
      (3.334 : ℝ) < rateIIQoSSIC 1 10 10 10 ∧ rateIIQoSSIC 1 10 10 10 < (3.336 : ℝ) ∧
      rateIINHSIC 1 10 3 10 10 = rateIIQoSSIC 1 10 10 10 ∧
      rateCaseII 1 10 3 10 10 = Real.logb 2 (1 + 293 / 40) + Real.logb 2 (1 + 7 / 3) ∧
      (4.793 : ℝ) < rateCaseII 1 10 3 10 10 ∧ rateCaseII 1 10 3 10 10 < (4.795 : ℝ) ∧
      rateIINHSIC 1 10 3 10 10 < rateCaseII 1 10 3 10 10 := by
  have hε₀ : targetSnr 2 = 3 := by rw [targetSnr_def]; norm_num
  have hτ : interferenceThreshold 1 3 10 = 7 / 3 := by rw [interferenceThreshold_def]; norm_num
  have hqos : rateIIQoSSIC 1 10 10 10 = Real.logb 2 (1 + 100 / 11) := by
    rw [rateIIQoSSIC_def]; norm_num
  have hnh : rateIINHSIC 1 10 3 10 10 = rateIIQoSSIC 1 10 10 10 := by
    rw [rateIINHSIC_def, hτ, hqos, max_eq_left]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hrs : rateCaseII 1 10 3 10 10 =
      Real.logb 2 (1 + 293 / 40) + Real.logb 2 (1 + 7 / 3) := by
    rw [rateCaseII_def, hτ]; norm_num
  have ⟨hq1, hq2⟩ := logb_two_enclosure (y := rateIIQoSSIC 1 10 10 10) (lo := 3.334) (hi := 3.336)
    111 11 677 203 427 128 (by rw [hqos]; norm_num) (by norm_num) (by norm_num)
    (by rw [show (2 : ℕ) ^ 677 = 2 ^ 225 * 2 ^ 225 * 2 ^ 227 by simp only [← pow_add]]; norm_num)
    (by rw [show (2 : ℕ) ^ 427 = 2 ^ 213 * 2 ^ 214 by simp only [← pow_add]]; norm_num)
  have ⟨hr1, hr2⟩ := logb_two_enclosure (y := rateCaseII 1 10 3 10 10) (lo := 4.793) (hi := 4.795)
    111 4 139 29 187 39 (by rw [hrs, ← Real.logb_mul (by norm_num) (by norm_num)]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hε₀, hτ, hqos, hq1, hq2, hnh, hrs, hr1, hr2, rateIINHSIC_lt_rateCaseII
    (by norm_num) (by norm_num) (by rw [hτ]; norm_num) (by rw [hτ]; norm_num)⟩

/-- Example 2 (`RS_CR_NOMA-arxiv.tex:344`): exact rate identities (`200 / 101`) and bounds. -/
theorem example2_rates :
    interferenceThreshold 10 3 10 = 97 / 3 ∧
      rateIIQoSSIC 10 20 10 10 = Real.logb 2 (1 + 200 / 101) ∧
      (1.575 : ℝ) < rateIIQoSSIC 10 20 10 10 ∧ rateIIQoSSIC 10 20 10 10 < (1.576 : ℝ) ∧
      rateIIQoSSIC 10 20 10 10 < Real.logb 2 (1 + 97 / 3) ∧
      rateIINHSIC 10 20 3 10 10 = Real.logb 2 (1 + 97 / 3) ∧
      (5.058 : ℝ) < rateIINHSIC 10 20 3 10 10 ∧ rateIINHSIC 10 20 3 10 10 < (5.060 : ℝ) ∧
      rateCaseII 10 20 3 10 10 = Real.logb 2 (1 + 503 / 400) + Real.logb 2 (1 + 97 / 3) ∧
      (6.232 : ℝ) < rateCaseII 10 20 3 10 10 ∧ rateCaseII 10 20 3 10 10 < (6.234 : ℝ) ∧
      rateIINHSIC 10 20 3 10 10 < rateCaseII 10 20 3 10 10 := by
  have hτ : interferenceThreshold 10 3 10 = 97 / 3 := by rw [interferenceThreshold_def]; norm_num
  have hqos : rateIIQoSSIC 10 20 10 10 = Real.logb 2 (1 + 200 / 101) := by
    rw [rateIIQoSSIC_def]; norm_num
  have hqos_lt_τ : rateIIQoSSIC 10 20 10 10 < Real.logb 2 (1 + 97 / 3) := by
    rw [hqos]; exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hnh : rateIINHSIC 10 20 3 10 10 = Real.logb 2 (1 + 97 / 3) := by
    rw [rateIINHSIC_def, hτ, max_eq_right hqos_lt_τ.le]
  have hrs : rateCaseII 10 20 3 10 10 =
      Real.logb 2 (1 + 503 / 400) + Real.logb 2 (1 + 97 / 3) := by
    rw [rateCaseII_def, hτ]; norm_num
  have ⟨hq1, hq2⟩ := logb_two_enclosure (y := rateIIQoSSIC 10 20 10 10) (lo := 1.575)
    (hi := 1.576) 301 101 115 73 52 33 (by rw [hqos]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ⟨hn1, hn2⟩ := logb_two_enclosure (y := rateIINHSIC 10 20 3 10 10) (lo := 5.058)
    (hi := 5.060) 100 3 86 17 339 67 (by rw [hnh]; norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by rw [show (2 : ℕ) ^ 339 = 2 ^ 169 * 2 ^ 170 by simp only [← pow_add]]; norm_num)
  have ⟨hr1, hr2⟩ := logb_two_enclosure (y := rateCaseII 10 20 3 10 10) (lo := 6.232)
    (hi := 6.234) 301 4 187 30 480 77
    (by rw [hrs, ← Real.logb_mul (by norm_num) (by norm_num)]; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [show (2 : ℕ) ^ 480 = 2 ^ 240 * 2 ^ 240 by simp only [← pow_add]]; norm_num)
  exact ⟨hτ, hqos, hq1, hq2, hqos_lt_τ, hnh, hn1, hn2, hrs, hr1, hr2, rateIINHSIC_lt_rateCaseII
    (by norm_num) (by norm_num) (by rw [hτ]; norm_num) (by rw [hτ]; norm_num)⟩

/-! ### Probability-Level Bridges to Remarks 1–3 -/

/-- Probability-level Remark 1 (`P_out^(I)`): `P_out^(I) ~ η₁` as `P → ∞`. -/
theorem outageProbI_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    (fun P ↦ μ.real (outageEventI (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) ~[atTop]
      (fun P ↦ etaParam (targetSnr Rhat₁) P) :=
  (pOutIExpr_isEquivalent hκ hR₀ hR₁).congr_left <| (eventually_gt_atTop (0 : ℝ)).mono
    fun _ hP ↦ (outageProbI_eq_pOutIExpr (mul_pos hκ hP) hP hR₀ hR₁ hh).symm

/-- Probability-level Remark 1 (`P_out^(II)`): `P_out^(II) ~ ε₀ ε₁² (1 + ε₀) / (2 κ P²)`. -/
theorem outageProbII_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    (fun P ↦ μ.real (outageEventII (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) ~[atTop]
      (fun P ↦ targetSnr Rhat₀ * targetSnr Rhat₁ ^ 2 *
        (1 + targetSnr Rhat₀) / (2 * κ * P ^ 2)) :=
  (pOutIIExpr_isEquivalent hκ hR₀ hR₁).congr_left <| (eventually_gt_atTop (0 : ℝ)).mono
    fun _ hP ↦ (outageProbII_eq_pOutIIExpr (mul_pos hκ hP) hP hR₀ hR₁ hh).symm

/-- Probability-level Remark 1 (`P_out^(III)`): `P_out^(III) ~ ε₀ ε₁ (1 + ε₀ / 2) / (κ P²)`. -/
theorem outageProbIII_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    (fun P ↦ μ.real (outageEventIII (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) ~[atTop]
      (fun P ↦ targetSnr Rhat₀ * targetSnr Rhat₁ *
        (1 + targetSnr Rhat₀ / 2) / (κ * P ^ 2)) :=
  (pOutIIIExpr_isEquivalent hκ hR₀ hR₁).congr_left <| (eventually_gt_atTop (0 : ℝ)).mono
    fun _ hP ↦ (outageProbIII_eq_pOutIIIExpr (mul_pos hκ hP) hP hR₀ hR₁ hh).symm

/-- Probability-level Remark 1 (`P_out`): total RS outage satisfies `P_out ~ η₁` as `P → ∞`. -/
theorem outageProbRS_isEquivalent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    (fun P ↦ μ.real (outageEventRS (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) ~[atTop]
      (fun P ↦ etaParam (targetSnr Rhat₁) P) :=
  (pOutExpr_isEquivalent hκ hR₀ hR₁).congr_left <| (eventually_gt_atTop (0 : ℝ)).mono
    fun _ hP ↦ (outageProbRS_eq_pOutExpr (mul_pos hκ hP) hP hR₀ hR₁ hh).symm

/-- Probability-level Remark 2: proposed RS achieves diversity gain `1` for all
`Rhat₀, Rhat₁ > 0`. -/
theorem diversityGain_outageProbRS {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    Tendsto (fun P ↦ -Real.log (μ.real (outageEventRS (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) / Real.log P)
      atTop (𝓝 1) :=
  (diversityGain_pOutExpr hκ hR₀ hR₁).congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun _ hP ↦ by
    dsimp only; rw [outageProbRS_eq_pOutExpr (mul_pos hκ hP) hP hR₀ hR₁ hh]

/-- Probability-level Remark 3: the Case II outage gap `ΔP_out^(II)` vanishes as `P → ∞`. -/
theorem tendsto_deltaPOutIIProb_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    Tendsto (fun P ↦
        μ.real (outageEventIINHSIC (κ * P) P Rhat₀ Rhat₁
            (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) -
          μ.real (outageEventII (κ * P) P Rhat₀ Rhat₁
            (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))))
      atTop (𝓝 0) :=
  (tendsto_deltaPOutIIExpr_zero hκ hR₀ hR₁).congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hP ↦ by
      dsimp only; rw [outageProbIINHSIC_sub_outageProbII_eq_delta (mul_pos hκ hP) hP hR₀ hR₁ hh]

/-- Exact total outage gap between NH-SIC and RS equals `ΔP_out^(II)`. -/
theorem outageProbNHSIC_sub_outageProbRS_eq_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    P.real (outageEventNHSIC P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) -
        P.real (outageEventRS P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) =
      deltaPOutIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  rw [outageProbNHSIC_eq_add hh, outageProbRS_eq_add hh,
    ← outageProbIINHSIC_sub_outageProbII_eq_delta hP₀ hP₁ hR₀ hR₁ hh]
  ring

/-- Probability-level Remark 3 (`RS_CR_NOMA-arxiv.tex:324`): the total outage probability gap
between NH-SIC and RS vanishes as `P → ∞`. -/
theorem tendsto_outageProbNHSIC_sub_outageProbRS_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    Tendsto (fun P ↦
        μ.real (outageEventNHSIC (κ * P) P Rhat₀ Rhat₁
            (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) -
          μ.real (outageEventRS (κ * P) P Rhat₀ Rhat₁
            (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))))
      atTop (𝓝 0) :=
  (tendsto_deltaPOutIIExpr_zero hκ hR₀ hR₁).congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hP ↦ by
      dsimp only
      rw [outageProbNHSIC_sub_outageProbRS_eq_delta (mul_pos hκ hP) hP hR₀ hR₁ hh]

/-- Probability-level Remark 3 (`RS_CR_NOMA-arxiv.tex:324`): NH-SIC and RS total outage
probabilities are asymptotically equivalent at high SNR (`P_out^(NH-SIC) ~ P_out^(RS)`). -/
theorem outageProbNHSIC_isEquivalent_outageProbRS {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    (fun P ↦ μ.real (outageEventNHSIC (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) ~[atTop]
      (fun P ↦ μ.real (outageEventRS (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) := by
  have hε₁ : 0 < targetSnr Rhat₁ := targetSnr_pos hR₁
  have hO : (fun P : ℝ ↦ 1 / P) =O[atTop] (fun P ↦ etaParam (targetSnr Rhat₁) P) := by
    have heq : (fun P : ℝ ↦ 1 / P) =
        fun P ↦ (targetSnr Rhat₁)⁻¹ * etaParam (targetSnr Rhat₁) P := by
      ext P; rw [etaParam_def]; field_simp [hε₁.ne']
    rw [heq]
    exact (isBigO_refl (fun P ↦ etaParam (targetSnr Rhat₁) P) atTop).const_mul_left _
  have h1sq : (fun P : ℝ ↦ (1 / P) ^ 2) =o[atTop] (fun P : ℝ ↦ 1 / P) := by
    have h1 : (fun P : ℝ ↦ 1 / P) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).mpr (by
        simpa only [one_div] using
          (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ))))
    simpa only [sq, one_mul] using h1.mul_isBigO (isBigO_refl (fun P : ℝ ↦ 1 / P) atTop)
  have hdelta_o : (fun P ↦ deltaPOutIIExpr (κ * P) P Rhat₀ Rhat₁) =o[atTop]
      (fun P ↦ etaParam (targetSnr Rhat₁) P) :=
    ((deltaPOutIIExpr_isBigO_invSq hκ hR₀ hR₁).trans_isLittleO h1sq).trans_isBigO hO
  have hRS := outageProbRS_isEquivalent hκ hR₀ hR₁ hh
  have hNH_eq : (fun P ↦ μ.real (outageEventNHSIC (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) ~[atTop]
      (fun P ↦ etaParam (targetSnr Rhat₁) P) := by
    refine (hRS.isLittleO.add hdelta_o).congr' ?_ EventuallyEq.rfl |>.isEquivalent
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have hsub := outageProbNHSIC_sub_outageProbRS_eq_delta (mul_pos hκ hP) hP hR₀ hR₁ hh
    linarith
  exact hNH_eq.trans hRS.symm

/-- Probability-level QoS-SIC Case II high-SNR floor when `1 ≤ ε₀ ε₁`. -/
theorem tendsto_outageProbIIQoSSIC_above {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : 1 ≤ targetSnr Rhat₀ * targetSnr Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    Tendsto (fun P ↦ μ.real (outageEventIIQoSSIC (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))))
      atTop (𝓝 (pOutIIQoSSICAsympExpr κ 1 Rhat₀ Rhat₁)) :=
  (tendsto_pOutIIQoSSICAboveExpr hκ hR₀ hR₁).congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hP ↦
      (outageProbIIQoSSIC_eq_above (mul_pos hκ hP) hP hR₀ hR₁ hprod hh).symm

/-- Probability-level QoS-SIC total outage high-SNR floor when `1 ≤ ε₀ ε₁` (Remark 2). -/
theorem tendsto_outageProbQoSSIC_above {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : 1 ≤ targetSnr Rhat₀ * targetSnr Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    Tendsto (fun P ↦ μ.real (outageEventQoSSIC (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))))
      atTop (𝓝 (pOutIIQoSSICAsympExpr κ 1 Rhat₀ Rhat₁)) := by
  have h1 : Tendsto (fun P ↦ pOutIExpr (κ * P) P Rhat₀ Rhat₁) atTop (𝓝 0) :=
    (pOutIExpr_isEquivalent hκ hR₀ hR₁).isBigO.trans_tendsto
      (by simpa only [etaParam_def, div_eq_mul_inv, mul_zero] using
        tendsto_inv_atTop_zero.const_mul (targetSnr Rhat₁))
  have h3 : Tendsto (fun P ↦ pOutIIIExpr (κ * P) P Rhat₀ Rhat₁) atTop (𝓝 0) :=
    (pOutIIIExpr_isLittleO_inv hκ hR₀ hR₁).isBigO.trans_tendsto
      (by simpa only [one_div] using tendsto_inv_atTop_zero)
  have hsum : Tendsto (fun P ↦ pOutIExpr (κ * P) P Rhat₀ Rhat₁ +
      pOutIIQoSSICAboveExpr (κ * P) P Rhat₀ Rhat₁ + pOutIIIExpr (κ * P) P Rhat₀ Rhat₁)
      atTop (𝓝 (0 + pOutIIQoSSICAsympExpr κ 1 Rhat₀ Rhat₁ + 0)) :=
    (h1.add (tendsto_pOutIIQoSSICAboveExpr hκ hR₀ hR₁)).add h3
  rw [zero_add, add_zero] at hsum
  refine hsum.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun _ hP ↦ ?_
  dsimp only
  exact (outageProbQoSSIC_eq_above (mul_pos hκ hP) hP hR₀ hR₁ hprod hh).symm

/-- Probability-level Remark 2: QoS-SIC Case II diversity gain drops to `0` when `1 < ε₀ ε₁`. -/
theorem diversityGain_outageProbIIQoSSIC_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : 1 < targetSnr Rhat₀ * targetSnr Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    Tendsto (fun P ↦ -Real.log (μ.real (outageEventIIQoSSIC (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) / Real.log P)
      atTop (𝓝 0) :=
  (diversityGain_pOutIIQoSSICAboveExpr_zero hκ hR₀ hR₁ hprod).congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hP ↦ by
      dsimp only
      rw [outageProbIIQoSSIC_eq_above (mul_pos hκ hP) hP hR₀ hR₁ hprod.le hh]

/-- Probability-level Remark 2: total QoS-SIC diversity gain drops to `0` when `1 < ε₀ ε₁`. -/
theorem diversityGain_outageProbQoSSIC_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h : Ω → Fin 2 → ℂ} {κ Rhat₀ Rhat₁ : ℝ}
    (hκ : 0 < κ) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : 1 < targetSnr Rhat₀ * targetSnr Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    Tendsto (fun P ↦ -Real.log (μ.real (outageEventQoSSIC (κ * P) P Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) / Real.log P)
      atTop (𝓝 0) := by
  let L := pOutIIQoSSICAsympExpr κ 1 Rhat₀ Rhat₁
  have hL : 0 < L := pOutIIQoSSICAsympExpr_pos_of_one_lt hκ hprod
  have hcont : ContinuousAt Real.log L := Real.continuousAt_log hL.ne'
  have hlog : Tendsto (fun P ↦ -Real.log (μ.real (outageEventQoSSIC (κ * P) P Rhat₀ Rhat₁
      (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))))
      atTop (𝓝 (-Real.log L)) :=
    (hcont.tendsto.comp (tendsto_outageProbQoSSIC_above hκ hR₀ hR₁ hprod.le hh)).neg
  exact hlog.div_atTop Real.tendsto_log_atTop

end Papers.arxiv_2204_06157

end

end
