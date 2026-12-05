module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyuan Jerry Lin, Raul Astudillo, Peter I.
   Frazier, Eytan Bakshy, "Preference Exploration for Efficient Bayesian Optimization with
   Multiple Outcomes", arXiv:2203.11382 (v1), https://arxiv.org/abs/2203.11382. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11382.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Probit Comparison Noise Regret Bounds (Lemmas 1–3 and Theorem 2)

This module proves the probit comparison noise bounds and Theorem 2 from Lin, Astudillo, Frazier,
and Bakshy (`arXiv:2203.11382v1`):
- standard normal tail bound `1 - Φ(s) ≤ (1 / 2) exp (-s² / 2)` for `s ≥ 0` and
  `s (1 - Φ(s)) ≤ C / √2`,
- Lemma 1 (`lemma_probit_bound`): pointwise probit-smoothed maximum lower bound
  `Φ((r₁ - r₂) / (√2 λ)) r₁ + Φ((r₂ - r₁) / (√2 λ)) r₂ ≥ max r₁ r₂ - λ C`,
- Fubini representation `eubo_pos_eq_integral` of `EUBO_λ` for `λ > 0`,
- Lemma 2 (`lemma_eubo_probit_bound`): `EUBO_λ(y₁, y₂) ≥ EUBO_0(y₁, y₂) - λ C`,
- Lemma 3 (`eubo_le_lookaheadValue`): `W_λ(y₁, y₂) ≥ EUBO_λ(y₁, y₂)` for all `λ ∈ ℝ`,
- Theorem 2 (`theorem_2` and `theorem_2_euclidean`): any maximizer `(y₁^*, y₂^*)` of noiseless
  `EUBO_0` achieves one-step value of information `V_λ(y₁^*, y₂^*)` within `λ C` of the noiseless
  optimum `sup_{(y₁, y₂) ∈ 𝒮 ×ˢ 𝒮} V_0(y₁, y₂)`.

## Main declarations

- `Papers.arxiv_2203_11382.gaussianReal_one_sub_cdf_le`: normal upper-tail exponential bound.
- `Papers.arxiv_2203_11382.mul_one_sub_cdf_le`: bound `s (1 - Φ(s)) ≤ C / √2` for `s ≥ 0`.
- `Papers.arxiv_2203_11382.lemma_probit_bound`: Lemma 1.
- `Papers.arxiv_2203_11382.eubo_pos_eq_integral`: integral formula for `EUBO_λ` when `λ > 0`.
- `Papers.arxiv_2203_11382.lemma_eubo_probit_bound`: Lemma 2.
- `Papers.arxiv_2203_11382.eubo_le_lookaheadValue`: Lemma 3.
- `Papers.arxiv_2203_11382.theorem_2`: Theorem 2 on compact spaces.
- `Papers.arxiv_2203_11382.theorem_2_euclidean`: Theorem 2 on `EuclideanSpace ℝ (Fin k)`.

## Source correspondence

- `paper.tex` Section 4.1: Theorem 2.
- `sm.tex` Section 2.2 (, ,
  , , `\eqref{eq:lemma2}`): Lemmas 1–3 and Theorem 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11382

open MeasureTheory ProbabilityTheory Set

section GaussianTail

private lemma integral_Ioi_gaussianPDFReal_shift_left (s : ℝ) :
    ∫ t in Ioi s, gaussianPDFReal 0 1 t = ∫ u in Ioi 0, gaussianPDFReal 0 1 (s + u) := by
  have hmap : Measure.map (fun u : ℝ ↦ s + u) volume = volume :=
    map_add_left_eq_self volume s
  have hpre : (fun u : ℝ ↦ s + u) ⁻¹' Ioi s = Ioi (0 : ℝ) := by
    ext u
    simp
  have hf : AEStronglyMeasurable (gaussianPDFReal 0 1)
      (Measure.map (fun u : ℝ ↦ s + u) volume) := by
    rw [hmap]
    exact (integrable_gaussianPDFReal 0 1).aestronglyMeasurable
  have hg : AEMeasurable (fun u : ℝ ↦ s + u) volume :=
    (measurable_const.add measurable_id).aemeasurable
  calc
    ∫ t in Ioi s, gaussianPDFReal 0 1 t
      = ∫ t in Ioi s, gaussianPDFReal 0 1 t ∂(Measure.map (fun u : ℝ ↦ s + u) volume) := by
          rw [hmap]
    _ = ∫ u in (fun u : ℝ ↦ s + u) ⁻¹' Ioi s, gaussianPDFReal 0 1 (s + u) :=
          setIntegral_map measurableSet_Ioi hf hg
    _ = ∫ u in Ioi 0, gaussianPDFReal 0 1 (s + u) := by
          rw [hpre]

private lemma gaussianPDFReal_zero_one_add_le {s u : ℝ} (hs : 0 ≤ s) (hu : 0 < u) :
    gaussianPDFReal 0 1 (s + u) ≤ Real.exp (-s ^ 2 / 2) * gaussianPDFReal 0 1 u := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  have hsq : -((s + u) ^ 2) / 2 ≤ -s ^ 2 / 2 + -(u ^ 2) / 2 := by
    have hsu : 0 ≤ s * u := mul_nonneg hs hu.le
    linarith [show (s + u) ^ 2 = s ^ 2 + 2 * (s * u) + u ^ 2 by ring]
  have hexp : Real.exp (-((s + u) ^ 2) / 2) ≤ Real.exp (-s ^ 2 / 2) * Real.exp (-(u ^ 2) / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hsq
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-((s + u) ^ 2) / 2)
      ≤ (√(2 * Real.pi))⁻¹ * (Real.exp (-s ^ 2 / 2) * Real.exp (-(u ^ 2) / 2)) :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = Real.exp (-s ^ 2 / 2) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2)) := by ring

/-- Upper tail bound `1 - Φ(s) ≤ (1 / 2) exp (-s² / 2)` for the standard normal CDF and `s ≥ 0`. -/
theorem gaussianReal_one_sub_cdf_le {s : ℝ} (hs : 0 ≤ s) :
    1 - cdf (gaussianReal 0 1) s ≤ (1 / 2) * Real.exp (-s ^ 2 / 2) := by
  have hcdf_eq : 1 - cdf (gaussianReal 0 1) s = ∫ t in Ioi s, gaussianPDFReal 0 1 t := by
    rw [← TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero]
    simp
  have hzero : ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u = 1 / 2 := by
    rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero]
    simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hint_rhs :
      IntegrableOn (fun u ↦ Real.exp (-s ^ 2 / 2) * gaussianPDFReal 0 1 u) (Ioi 0) :=
    ((integrable_gaussianPDFReal 0 1).const_mul _).integrableOn
  have hint_lhs : IntegrableOn (fun u ↦ gaussianPDFReal 0 1 (s + u)) (Ioi 0) := by
    have hcomp : Integrable (fun u ↦ gaussianPDFReal 0 1 (s + u)) :=
      (integrable_gaussianPDFReal 0 1).comp_add_left s
    exact hcomp.integrableOn
  rw [hcdf_eq, integral_Ioi_gaussianPDFReal_shift_left]
  calc
    ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 (s + u)
      ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-s ^ 2 / 2) * gaussianPDFReal 0 1 u :=
        setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun u hu ↦
          gaussianPDFReal_zero_one_add_le hs hu
    _ = Real.exp (-s ^ 2 / 2) * ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u :=
        integral_const_mul _ _
    _ = (1 / 2) * Real.exp (-s ^ 2 / 2) := by rw [hzero]; ring

/-- Elementary normal tail product bound `s (1 - Φ(s)) ≤ C / √2` for `s ≥ 0`. -/
theorem mul_one_sub_cdf_le {s : ℝ} (hs : 0 ≤ s) :
    s * (1 - cdf (gaussianReal 0 1) s) ≤ probitNoiseConstant / Real.sqrt 2 := by
  have hs_exp : s ≤ Real.exp ((s ^ 2 - 1) / 2) := by
    have hsq : 0 ≤ (s - 1) ^ 2 := sq_nonneg (s - 1)
    have hlin : s ≤ (s ^ 2 - 1) / 2 + 1 := by
      linarith [show (s - 1) ^ 2 = s ^ 2 - 2 * s + 1 by ring]
    exact hlin.trans (Real.add_one_le_exp _)
  have hprod : s * Real.exp (-s ^ 2 / 2) ≤ Real.exp (-1 / 2) := by
    calc
      s * Real.exp (-s ^ 2 / 2) ≤ Real.exp ((s ^ 2 - 1) / 2) * Real.exp (-s ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hs_exp (Real.exp_nonneg _)
      _ = Real.exp ((s ^ 2 - 1) / 2 + (-s ^ 2 / 2)) := (Real.exp_add _ _).symm
      _ = Real.exp (-1 / 2) := by ring_nf
  have hconst : (1 / 2) * Real.exp (-1 / 2) = probitNoiseConstant / Real.sqrt 2 := by
    rw [probitNoiseConstant_def, div_div, Real.mul_self_sqrt zero_le_two]
    ring
  calc
    s * (1 - cdf (gaussianReal 0 1) s) ≤ s * ((1 / 2) * Real.exp (-s ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (gaussianReal_one_sub_cdf_le hs) hs
    _ = (1 / 2) * (s * Real.exp (-s ^ 2 / 2)) := by ring
    _ ≤ (1 / 2) * Real.exp (-1 / 2) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = probitNoiseConstant / Real.sqrt 2 := hconst

private lemma lemma_probit_bound_of_le {r₁ r₂ lam : ℝ} (hlam : 0 < lam) (hr : r₂ ≤ r₁) :
    cdf (gaussianReal 0 1) ((r₁ - r₂) / (Real.sqrt 2 * lam)) * r₁ +
      cdf (gaussianReal 0 1) ((r₂ - r₁) / (Real.sqrt 2 * lam)) * r₂ ≥
      max r₁ r₂ - lam * probitNoiseConstant := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hden : 0 < Real.sqrt 2 * lam := mul_pos hsqrt hlam
  set s : ℝ := (r₁ - r₂) / (Real.sqrt 2 * lam)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hr) hden.le
  have hneg_arg : (r₂ - r₁) / (Real.sqrt 2 * lam) = -s := by
    simp only [s]
    ring
  have hdiff : r₁ - r₂ = Real.sqrt 2 * lam * s := by
    simp only [s]
    field_simp [hden.ne']
  have hrewrite :
      cdf (gaussianReal 0 1) s * r₁ + cdf (gaussianReal 0 1) (-s) * r₂ =
        r₁ - Real.sqrt 2 * lam * (s * (1 - cdf (gaussianReal 0 1) s)) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    calc
      cdf (gaussianReal 0 1) s * r₁ + (1 - cdf (gaussianReal 0 1) s) * r₂
        = r₁ - (1 - cdf (gaussianReal 0 1) s) * (r₁ - r₂) := by ring
      _ = r₁ - (1 - cdf (gaussianReal 0 1) s) * (Real.sqrt 2 * lam * s) := by rw [hdiff]
      _ = r₁ - Real.sqrt 2 * lam * (s * (1 - cdf (gaussianReal 0 1) s)) := by ring
  have htail :
      Real.sqrt 2 * lam * (s * (1 - cdf (gaussianReal 0 1) s)) ≤ lam * probitNoiseConstant := by
    calc
      Real.sqrt 2 * lam * (s * (1 - cdf (gaussianReal 0 1) s))
        ≤ Real.sqrt 2 * lam * (probitNoiseConstant / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left (mul_one_sub_cdf_le hs) hden.le
      _ = lam * probitNoiseConstant := by
          field_simp [hsqrt.ne']
  rw [ge_iff_le, max_eq_left hr, hneg_arg, hrewrite]
  linarith

/-- Lemma 1: pointwise lower bound on the probit-smoothed
maximum `Φ((r₁ - r₂) / (√2 λ)) r₁ + Φ((r₂ - r₁) / (√2 λ)) r₂ ≥ max r₁ r₂ - λ C` for `λ > 0`. -/
theorem lemma_probit_bound (r₁ r₂ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    cdf (gaussianReal 0 1) ((r₁ - r₂) / (Real.sqrt 2 * lam)) * r₁ +
      cdf (gaussianReal 0 1) ((r₂ - r₁) / (Real.sqrt 2 * lam)) * r₂ ≥
      max r₁ r₂ - lam * probitNoiseConstant := by
  rcases le_total r₂ r₁ with hr | hr
  · exact lemma_probit_bound_of_le hlam hr
  · rw [add_comm, max_comm]
    exact lemma_probit_bound_of_le hlam hr

end GaussianTail

section EUBOBounds

variable {Ω Y : Type*} [MeasurableSpace Ω]

private lemma exists_measurable_probitSplit
    {P : Measure Ω} {g : Y → Ω → ℝ} {y₁ y₂ : Y}
    (hg₁ : Integrable (g y₁) P) (hg₂ : Integrable (g y₂) P) (lam : ℝ) :
    ∃ (f₁ f₂ : Ω → ℝ) (E' : Set (Ω × ℝ)),
      Measurable f₁ ∧ Measurable f₂ ∧
      ((fun ωz : Ω × ℝ ↦ g y₁ ωz.1) =ᵐ[P.prod (gaussianReal 0 1)] fun ωz ↦ f₁ ωz.1) ∧
      ((fun ωz : Ω × ℝ ↦ g y₂ ωz.1) =ᵐ[P.prod (gaussianReal 0 1)] fun ωz ↦ f₂ ωz.1) ∧
      MeasurableSet E' ∧
      ({ωz | probitResponse g lam y₁ y₂ ωz = true} =ᵐ[P.prod (gaussianReal 0 1)] E') ∧
      ({ωz | probitResponse g lam y₁ y₂ ωz = false} =ᵐ[P.prod (gaussianReal 0 1)] E'ᶜ) ∧
      (selectedUtility g lam y₁ y₂ =ᵐ[P.prod (gaussianReal 0 1)]
        fun ωz ↦ by classical exact if ωz ∈ E' then f₁ ωz.1 else f₂ ωz.1) := by
  classical
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  set f₁ : Ω → ℝ := hg₁.1.mk (g y₁)
  set f₂ : Ω → ℝ := hg₂.1.mk (g y₂)
  have hf₁_meas : Measurable f₁ := hg₁.1.stronglyMeasurable_mk.measurable
  have hf₂_meas : Measurable f₂ := hg₂.1.stronglyMeasurable_mk.measurable
  have hae₁ : (fun ωz : Ω × ℝ ↦ g y₁ ωz.1) =ᵐ[P'] (fun ωz ↦ f₁ ωz.1) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hg₁.1.ae_eq_mk
  have hae₂ : (fun ωz : Ω × ℝ ↦ g y₂ ωz.1) =ᵐ[P'] (fun ωz ↦ f₂ ωz.1) :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hg₂.1.ae_eq_mk
  set E' : Set (Ω × ℝ) := {ωz | Real.sqrt 2 * lam * ωz.2 ≤ f₁ ωz.1 - f₂ ωz.1}
  have hE'_meas : MeasurableSet E' :=
    measurableSet_le (measurable_const.mul measurable_snd)
      ((hf₁_meas.comp measurable_fst).sub (hf₂_meas.comp measurable_fst))
  refine ⟨f₁, f₂, E', hf₁_meas, hf₂_meas, hae₁, hae₂, hE'_meas, ?_, ?_, ?_⟩
  · filter_upwards [hae₁, hae₂] with ωz h₁ h₂
    simp only [mem_ofPred_eq, probitResponse_eq_true_iff, h₁, h₂, E']
  · filter_upwards [hae₁, hae₂] with ωz h₁ h₂
    simp only [mem_ofPred_eq, mem_compl_iff, probitResponse_eq_false_iff, not_le, h₁, h₂, E']
  · filter_upwards [hae₁, hae₂] with ωz h₁ h₂
    simp only [selectedUtility_def, probitResponse_def, decide_eq_true_eq, mem_ofPred_eq,
      h₁, h₂, E']

private lemma integrable_selectedUtility
    {P : Measure Ω} {g : Y → Ω → ℝ} {y₁ y₂ : Y}
    (hg₁ : Integrable (g y₁) P) (hg₂ : Integrable (g y₂) P) (lam : ℝ) :
    Integrable (selectedUtility g lam y₁ y₂) (P.prod (gaussianReal 0 1)) := by
  classical
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  rcases exists_measurable_probitSplit hg₁ hg₂ lam with
    ⟨f₁, f₂, E', hf₁, hf₂, _, _, hE', _, _, hae_sel⟩
  have hmeas_sel' : Measurable (fun ωz : Ω × ℝ ↦ if ωz ∈ E' then f₁ ωz.1 else f₂ ωz.1) :=
    Measurable.ite hE' (hf₁.comp measurable_fst) (hf₂.comp measurable_fst)
  have haesm : AEStronglyMeasurable (selectedUtility g lam y₁ y₂) P' :=
    hmeas_sel'.aestronglyMeasurable.congr hae_sel.symm
  have hdom : Integrable (fun ωz : Ω × ℝ ↦ ‖g y₁ ωz.1‖ + ‖g y₂ ωz.1‖) P' :=
    (measurePreserving_fst.integrable_comp_of_integrable hg₁).norm.add
      (measurePreserving_fst.integrable_comp_of_integrable hg₂).norm
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun ωz ↦ ?_)
  simp only [selectedUtility_def]
  split_ifs
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

omit [MeasurableSpace Ω] in
private lemma inner_integral_selectedUtility (g : Y → Ω → ℝ) (y₁ y₂ : Y)
    {lam : ℝ} (hlam : 0 < lam) (ω : Ω) :
    ∫ z, selectedUtility g lam y₁ y₂ (ω, z) ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) ((g y₁ ω - g y₂ ω) / (Real.sqrt 2 * lam)) * g y₁ ω +
        cdf (gaussianReal 0 1) ((g y₂ ω - g y₁ ω) / (Real.sqrt 2 * lam)) * g y₂ ω := by
  have hden : 0 < Real.sqrt 2 * lam := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hlam
  set t : ℝ := (g y₁ ω - g y₂ ω) / (Real.sqrt 2 * lam)
  have hpoint : ∀ z : ℝ, selectedUtility g lam y₁ y₂ (ω, z) =
      (Iic t).indicator (fun _ ↦ g y₁ ω) z + (Iic t)ᶜ.indicator (fun _ ↦ g y₂ ω) z := by
    intro z
    simp only [selectedUtility_def, probitResponse_def, decide_eq_true_eq, indicator_apply,
      mem_Iic, mem_compl_iff]
    by_cases hz : z ≤ t
    · have hle : Real.sqrt 2 * lam * z ≤ g y₁ ω - g y₂ ω := (le_div_iff₀' hden).mp hz
      simp [hz, hle]
    · have hgt : ¬(Real.sqrt 2 * lam * z ≤ g y₁ ω - g y₂ ω) :=
        fun h ↦ hz ((le_div_iff₀' hden).mpr h)
      simp [hz, hgt]
  simp_rw [hpoint]
  rw [integral_add ((integrable_const (g y₁ ω)).indicator measurableSet_Iic)
    ((integrable_const (g y₂ ω)).indicator measurableSet_Iic.compl),
    integral_indicator_const _ measurableSet_Iic,
    integral_indicator_const _ measurableSet_Iic.compl,
    compl_Iic, smul_eq_mul, smul_eq_mul, cdf_eq_real,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero,
    NNReal.coe_one, Real.sqrt_one]
  have hneg : (0 - t) / 1 = (g y₂ ω - g y₁ ω) / (Real.sqrt 2 * lam) := by
    simp only [t]
    ring
  rw [hneg]

/-- For `λ > 0`, `EUBO_λ(y₁, y₂)` equals the expectation under `P` of the probit-weighted
utility `Φ((g(y₁) - g(y₂)) / (√2 λ)) g(y₁) + Φ((g(y₂) - g(y₁)) / (√2 λ)) g(y₂)`. -/
theorem eubo_pos_eq_integral {P : Measure Ω} [IsProbabilityMeasure P] {g : Y → Ω → ℝ} {y₁ y₂ : Y}
    (hg₁ : Integrable (g y₁) P) (hg₂ : Integrable (g y₂) P)
    {lam : ℝ} (hlam : 0 < lam) :
    eubo P g lam y₁ y₂ =
      ∫ ω, (cdf (gaussianReal 0 1) ((g y₁ ω - g y₂ ω) / (Real.sqrt 2 * lam)) * g y₁ ω +
        cdf (gaussianReal 0 1) ((g y₂ ω - g y₁ ω) / (Real.sqrt 2 * lam)) * g y₂ ω) ∂P := by
  rw [eubo_def, integral_prod _ (integrable_selectedUtility hg₁ hg₂ lam)]
  exact integral_congr_ae
    (Filter.Eventually.of_forall (inner_integral_selectedUtility g y₁ y₂ hlam))

/-- Lemma 2: for `λ > 0`,
`EUBO_0(y₁, y₂) - λ C ≤ EUBO_λ(y₁, y₂)`. -/
theorem lemma_eubo_probit_bound {P : Measure Ω} [IsProbabilityMeasure P] {g : Y → Ω → ℝ} {y₁ y₂ : Y}
    (hg₁ : Integrable (g y₁) P) (hg₂ : Integrable (g y₂) P)
    {lam : ℝ} (hlam : 0 < lam) :
    eubo P g 0 y₁ y₂ - lam * probitNoiseConstant ≤ eubo P g lam y₁ y₂ := by
  rw [eubo_zero_eq P hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable,
    eubo_pos_eq_integral hg₁ hg₂ hlam]
  have hmax : Integrable (fun ω ↦ max (g y₁ ω) (g y₂ ω)) P := hg₁.sup hg₂
  have hint_lhs : Integrable (fun ω ↦ max (g y₁ ω) (g y₂ ω) - lam * probitNoiseConstant) P :=
    hmax.sub (integrable_const _)
  have hint_rhs : Integrable (fun ω ↦
      cdf (gaussianReal 0 1) ((g y₁ ω - g y₂ ω) / (Real.sqrt 2 * lam)) * g y₁ ω +
        cdf (gaussianReal 0 1) ((g y₂ ω - g y₁ ω) / (Real.sqrt 2 * lam)) * g y₂ ω) P := by
    have hcdf_meas : Measurable (cdf (gaussianReal 0 1)) :=
      (cdf (gaussianReal 0 1)).mono.measurable
    have haesm₁ : AEStronglyMeasurable
        (fun ω ↦ cdf (gaussianReal 0 1) ((g y₁ ω - g y₂ ω) / (Real.sqrt 2 * lam)) * g y₁ ω) P :=
      (hcdf_meas.comp_aemeasurable
        ((hg₁.aemeasurable.sub hg₂.aemeasurable).div_const _)).aestronglyMeasurable.mul
        hg₁.aestronglyMeasurable
    have haesm₂ : AEStronglyMeasurable
        (fun ω ↦ cdf (gaussianReal 0 1) ((g y₂ ω - g y₁ ω) / (Real.sqrt 2 * lam)) * g y₂ ω) P :=
      (hcdf_meas.comp_aemeasurable
        ((hg₂.aemeasurable.sub hg₁.aemeasurable).div_const _)).aestronglyMeasurable.mul
        hg₂.aestronglyMeasurable
    refine (hg₁.norm.add hg₂.norm).mono' (haesm₁.add haesm₂)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hb₁ : ‖cdf (gaussianReal 0 1) ((g y₁ ω - g y₂ ω) / (Real.sqrt 2 * lam)) * g y₁ ω‖ ≤
        ‖g y₁ ω‖ := by
      rw [norm_mul, Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cdf_le_one _ _)
    have hb₂ : ‖cdf (gaussianReal 0 1) ((g y₂ ω - g y₁ ω) / (Real.sqrt 2 * lam)) * g y₂ ω‖ ≤
        ‖g y₂ ω‖ := by
      rw [norm_mul, Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cdf_le_one _ _)
    exact (norm_add_le _ _).trans (add_le_add hb₁ hb₂)
  have hmono :
      ∫ ω, (max (g y₁ ω) (g y₂ ω) - lam * probitNoiseConstant) ∂P ≤
        ∫ ω, (cdf (gaussianReal 0 1) ((g y₁ ω - g y₂ ω) / (Real.sqrt 2 * lam)) * g y₁ ω +
          cdf (gaussianReal 0 1) ((g y₂ ω - g y₁ ω) / (Real.sqrt 2 * lam)) * g y₂ ω) ∂P :=
    integral_mono hint_lhs hint_rhs fun ω ↦ lemma_probit_bound (g y₁ ω) (g y₂ ω) hlam
  rw [integral_sub hmax (integrable_const _), integral_const, probReal_univ, one_smul] at hmono
  exact hmono

private lemma measureReal_mul_condExpectedUtility {P : Measure Ω} [IsProbabilityMeasure P]
    (g : Y → Ω → ℝ) (lam : ℝ) (y₁ y₂ : Y) (b : Bool) (y : Y) :
    (P.prod (gaussianReal 0 1)).real {ωz | probitResponse g lam y₁ y₂ ωz = b} *
        condExpectedUtility P g lam y₁ y₂ b y =
      ∫ ωz in {ωz | probitResponse g lam y₁ y₂ ωz = b},
        g y ωz.1 ∂(P.prod (gaussianReal 0 1)) := by
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  set E : Set (Ω × ℝ) := {ωz | probitResponse g lam y₁ y₂ ωz = b}
  rw [condExpectedUtility_def]
  by_cases hE : P'.real E = 0
  · have hE0 : P' E = 0 :=
      ((ENNReal.toReal_eq_zero_iff (x := P' E)).mp hE).resolve_right (measure_ne_top P' E)
    rw [hE, zero_mul, setIntegral_measure_zero _ hE0]
  · exact mul_inv_cancel_left₀ hE _

private lemma setIntegral_true_add_false_eq_eubo {P : Measure Ω}
    {g : Y → Ω → ℝ} {y₁ y₂ : Y} (hg₁ : Integrable (g y₁) P) (hg₂ : Integrable (g y₂) P)
    (lam : ℝ) :
    (∫ ωz in {ωz | probitResponse g lam y₁ y₂ ωz = true},
        g y₁ ωz.1 ∂(P.prod (gaussianReal 0 1))) +
      (∫ ωz in {ωz | probitResponse g lam y₁ y₂ ωz = false},
        g y₂ ωz.1 ∂(P.prod (gaussianReal 0 1))) =
      eubo P g lam y₁ y₂ := by
  classical
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  rcases exists_measurable_probitSplit hg₁ hg₂ lam with
    ⟨f₁, f₂, E', _, _, hae₁, hae₂, hE', hE_true, hE_false, hae_sel⟩
  set sel' : Ω × ℝ → ℝ := fun ωz ↦ if ωz ∈ E' then f₁ ωz.1 else f₂ ωz.1
  have hsel'_int : Integrable sel' P' := (integrable_selectedUtility hg₁ hg₂ lam).congr hae_sel
  have hint₁ :
      ∫ ωz in {ωz | probitResponse g lam y₁ y₂ ωz = true}, g y₁ ωz.1 ∂P' =
        ∫ ωz in E', sel' ωz ∂P' := by
    rw [setIntegral_congr_set hE_true, setIntegral_congr_ae hE' (hae₁.mono fun ωz h₁ _ ↦ h₁)]
    exact setIntegral_congr_fun hE' fun ωz hωz ↦ by simp [sel', hωz]
  have hint₂ :
      ∫ ωz in {ωz | probitResponse g lam y₁ y₂ ωz = false}, g y₂ ωz.1 ∂P' =
        ∫ ωz in E'ᶜ, sel' ωz ∂P' := by
    rw [setIntegral_congr_set hE_false, setIntegral_congr_ae hE'.compl
      (hae₂.mono fun ωz h₂ _ ↦ h₂)]
    refine setIntegral_congr_fun hE'.compl fun ωz hωz ↦ ?_
    rw [mem_compl_iff] at hωz
    simp [sel', hωz]
  rw [hint₁, hint₂, integral_add_compl hE' hsel'_int, eubo_def, integral_congr_ae hae_sel]

/-- Lemma 3 ( and `\eqref{eq:lemma2}`): for any `λ : ℝ` and `y₁, y₂ ∈ 𝒮`,
`EUBO_λ(y₁, y₂) ≤ W_λ(y₁, y₂)`. -/
theorem eubo_le_lookaheadValue {P : Measure Ω} [IsProbabilityMeasure P] {g : Y → Ω → ℝ} {lam : ℝ}
    {𝒮 : Set Y} {y₁ y₂ : Y} (hy₁ : y₁ ∈ 𝒮) (hy₂ : y₂ ∈ 𝒮)
    (hg₁ : Integrable (g y₁) P) (hg₂ : Integrable (g y₂) P)
    (hbdd_true : BddAbove ((condExpectedUtility P g lam y₁ y₂ true) '' 𝒮))
    (hbdd_false : BddAbove ((condExpectedUtility P g lam y₁ y₂ false) '' 𝒮)) :
    eubo P g lam y₁ y₂ ≤ lookaheadValue P g lam 𝒮 y₁ y₂ := by
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  have htrue :
      ∫ ωz in {ωz | probitResponse g lam y₁ y₂ ωz = true}, g y₁ ωz.1 ∂P' ≤
        P'.real {ωz | probitResponse g lam y₁ y₂ ωz = true} *
          sSup ((condExpectedUtility P g lam y₁ y₂ true) '' 𝒮) := by
    rw [← measureReal_mul_condExpectedUtility g lam y₁ y₂ true y₁]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd_true (mem_image_of_mem _ hy₁))
      measureReal_nonneg
  have hfalse :
      ∫ ωz in {ωz | probitResponse g lam y₁ y₂ ωz = false}, g y₂ ωz.1 ∂P' ≤
        P'.real {ωz | probitResponse g lam y₁ y₂ ωz = false} *
          sSup ((condExpectedUtility P g lam y₁ y₂ false) '' 𝒮) := by
    rw [← measureReal_mul_condExpectedUtility g lam y₁ y₂ false y₂]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd_false (mem_image_of_mem _ hy₂))
      measureReal_nonneg
  rw [lookaheadValue_def, Fintype.sum_bool, ← setIntegral_true_add_false_eq_eubo hg₁ hg₂ lam]
  exact add_le_add htrue hfalse

private lemma setIntegral_true_add_false_max_eq_eubo_zero
    {P : Measure Ω} {g : Y → Ω → ℝ}
    {y₁ y₂ z₁ z₂ : Y}
    (hg₁ : Integrable (g y₁) P) (hg₂ : Integrable (g y₂) P)
    (hz₁ : Integrable (g z₁) P) (hz₂ : Integrable (g z₂) P) :
    (∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = true},
        max (g z₁ ωz.1) (g z₂ ωz.1) ∂(P.prod (gaussianReal 0 1))) +
      (∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = false},
        max (g z₁ ωz.1) (g z₂ ωz.1) ∂(P.prod (gaussianReal 0 1))) =
      eubo P g 0 z₁ z₂ := by
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  rcases exists_measurable_probitSplit hg₁ hg₂ 0 with
    ⟨_, _, E', _, _, _, _, hE', hE_true, hE_false, _⟩
  have hmax : Integrable (fun ω ↦ max (g z₁ ω) (g z₂ ω)) P := hz₁.sup hz₂
  have hmax_int : Integrable (fun ωz : Ω × ℝ ↦ max (g z₁ ωz.1) (g z₂ ωz.1)) P' :=
    measurePreserving_fst.integrable_comp_of_integrable hmax
  have hmap : P'.map Prod.fst = P := by
    rw [← Measure.fst, Measure.fst_prod]
  have hmeas_max : AEStronglyMeasurable (fun ω ↦ max (g z₁ ω) (g z₂ ω)) (P'.map Prod.fst) := by
    rw [hmap]
    exact hmax.aestronglyMeasurable
  have hint_fst : ∫ ωz, max (g z₁ ωz.1) (g z₂ ωz.1) ∂P' = ∫ ω, max (g z₁ ω) (g z₂ ω) ∂P := by
    have h1 : ∫ ωz, max (g z₁ ωz.1) (g z₂ ωz.1) ∂P' =
        ∫ ω, max (g z₁ ω) (g z₂ ω) ∂(P'.map Prod.fst) :=
      (integral_map measurable_fst.aemeasurable hmeas_max).symm
    rwa [hmap] at h1
  rw [setIntegral_congr_set hE_true, setIntegral_congr_set hE_false,
    integral_add_compl hE' hmax_int, hint_fst,
    eubo_zero_eq P hz₁.aestronglyMeasurable hz₂.aestronglyMeasurable]

end EUBOBounds

section Theorem2

variable {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]

private lemma lookaheadValue_zero_le_eubo_zero_of_isMaxOn
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Y → Ω → ℝ}
    {𝒮 : Set Y} (h𝒮 : IsCompact 𝒮)
    {y₁_star y₂_star : Y}
    (hstar_max : IsMaxOn (fun p : Y × Y ↦ eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮) (y₁_star, y₂_star))
    (hg_int : ∀ y ∈ 𝒮, Integrable (g y) P)
    (hcond_zero_cont : ∀ y₁ ∈ 𝒮, ∀ y₂ ∈ 𝒮, ∀ b : Bool,
      ContinuousOn (condExpectedUtility P g 0 y₁ y₂ b) 𝒮)
    {y₁ y₂ : Y} (hy₁ : y₁ ∈ 𝒮) (hy₂ : y₂ ∈ 𝒮) :
    lookaheadValue P g 0 𝒮 y₁ y₂ ≤ eubo P g 0 y₁_star y₂_star := by
  set P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  have hne : 𝒮.Nonempty := ⟨y₁, hy₁⟩
  choose y_opt hy_opt_mem hy_opt_max using fun b : Bool ↦
    h𝒮.exists_isMaxOn hne (hcond_zero_cont y₁ hy₁ y₂ hy₂ b)
  have hsup_eq : ∀ b : Bool,
      sSup ((condExpectedUtility P g 0 y₁ y₂ b) '' 𝒮) =
        condExpectedUtility P g 0 y₁ y₂ b (y_opt b) := by
    intro b
    refine le_antisymm ?_
      (le_csSup (h𝒮.bddAbove_image (hcond_zero_cont y₁ hy₁ y₂ hy₂ b))
        (mem_image_of_mem _ (hy_opt_mem b)))
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy_opt_max b hy
  have hmax : Integrable (fun ω ↦ max (g (y_opt true) ω) (g (y_opt false) ω)) P :=
    (hg_int _ (hy_opt_mem true)).sup (hg_int _ (hy_opt_mem false))
  have hmax_int :
      Integrable (fun ωz : Ω × ℝ ↦ max (g (y_opt true) ωz.1) (g (y_opt false) ωz.1)) P' :=
    measurePreserving_fst.integrable_comp_of_integrable hmax
  have hle_true :
      ∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = true}, g (y_opt true) ωz.1 ∂P' ≤
        ∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = true},
          max (g (y_opt true) ωz.1) (g (y_opt false) ωz.1) ∂P' := by
    refine setIntegral_mono_ae
      (measurePreserving_fst.integrable_comp_of_integrable
        (hg_int _ (hy_opt_mem true))).integrableOn
      hmax_int.integrableOn
      (Filter.Eventually.of_forall fun ωz ↦ le_max_left _ _)
  have hle_false :
      ∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = false}, g (y_opt false) ωz.1 ∂P' ≤
        ∫ ωz in {ωz | probitResponse g 0 y₁ y₂ ωz = false},
          max (g (y_opt true) ωz.1) (g (y_opt false) ωz.1) ∂P' := by
    refine setIntegral_mono_ae
      (measurePreserving_fst.integrable_comp_of_integrable
        (hg_int _ (hy_opt_mem false))).integrableOn
      hmax_int.integrableOn
      (Filter.Eventually.of_forall fun ωz ↦ le_max_right _ _)
  have hlook : lookaheadValue P g 0 𝒮 y₁ y₂ ≤ eubo P g 0 (y_opt true) (y_opt false) := by
    rw [lookaheadValue_def, Fintype.sum_bool, hsup_eq true, hsup_eq false,
      measureReal_mul_condExpectedUtility, measureReal_mul_condExpectedUtility,
      ← setIntegral_true_add_false_max_eq_eubo_zero (hg_int y₁ hy₁) (hg_int y₂ hy₂)
        (hg_int _ (hy_opt_mem true)) (hg_int _ (hy_opt_mem false))]
    exact add_le_add hle_true hle_false
  exact hlook.trans (hstar_max (mk_mem_prod (hy_opt_mem true) (hy_opt_mem false)))

/-- Theorem 2 (, `paper.tex` Section 4.1, `sm.tex` Section 2.2): any maximizer
`(y₁^*, y₂^*)` of noiseless `EUBO_0` over compact `𝒮 ×ˢ 𝒮` achieves one-step value of information
`V_λ(y₁^*, y₂^*)` within `λ C` of the noiseless optimum `sup_{(y₁, y₂) ∈ 𝒮 ×ˢ 𝒮} V_0(y₁, y₂)`. -/
theorem theorem_2 {P : Measure Ω} [IsProbabilityMeasure P] {g : Y → Ω → ℝ}
    {𝒮 : Set Y} (h𝒮 : IsCompact 𝒮)
    {lam : ℝ} (hlam : 0 < lam)
    {y₁_star y₂_star : Y}
    (hstar : (y₁_star, y₂_star) ∈ argmaxSet (fun p : Y × Y ↦ eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮))
    (hg_int : ∀ y ∈ 𝒮, Integrable (g y) P)
    (hmean_cont : ContinuousOn (fun y ↦ ∫ ω, g y ω ∂P) 𝒮)
    (hcond_lam_cont : ∀ y₁ ∈ 𝒮, ∀ y₂ ∈ 𝒮, ∀ b : Bool,
      ContinuousOn (condExpectedUtility P g lam y₁ y₂ b) 𝒮)
    (hcond_zero_cont : ∀ y₁ ∈ 𝒮, ∀ y₂ ∈ 𝒮, ∀ b : Bool,
      ContinuousOn (condExpectedUtility P g 0 y₁ y₂ b) 𝒮) :
    (∀ y₁ ∈ 𝒮, ∀ y₂ ∈ 𝒮,
      valueOfInfo P g 0 𝒮 y₁ y₂ - lam * probitNoiseConstant ≤
        valueOfInfo P g lam 𝒮 y₁_star y₂_star) ∧
    ((𝒮 ×ˢ 𝒮).Nonempty →
      sSup ((fun p : Y × Y ↦ valueOfInfo P g 0 𝒮 p.1 p.2) '' (𝒮 ×ˢ 𝒮)) -
        lam * probitNoiseConstant ≤ valueOfInfo P g lam 𝒮 y₁_star y₂_star) := by
  rw [mem_argmaxSet_iff, mem_prod] at hstar
  rcases hstar with ⟨⟨hy₁_star, hy₂_star⟩, hstar_max⟩
  have hmean_bdd : BddAbove ((fun y ↦ ∫ ω, g y ω ∂P) '' 𝒮) := h𝒮.bddAbove_image hmean_cont
  have hstar_bound :
      eubo P g 0 y₁_star y₂_star - lam * probitNoiseConstant ≤
        lookaheadValue P g lam 𝒮 y₁_star y₂_star := by
    have h1 := lemma_eubo_probit_bound (hg_int y₁_star hy₁_star) (hg_int y₂_star hy₂_star) hlam
    have h2 := eubo_le_lookaheadValue hy₁_star hy₂_star
      (hg_int y₁_star hy₁_star) (hg_int y₂_star hy₂_star)
      (h𝒮.bddAbove_image (hcond_lam_cont y₁_star hy₁_star y₂_star hy₂_star true))
      (h𝒮.bddAbove_image (hcond_lam_cont y₁_star hy₁_star y₂_star hy₂_star false))
    linarith
  have hpointwise : ∀ y₁ ∈ 𝒮, ∀ y₂ ∈ 𝒮,
      valueOfInfo P g 0 𝒮 y₁ y₂ - lam * probitNoiseConstant ≤
        valueOfInfo P g lam 𝒮 y₁_star y₂_star := by
    intro y₁ hy₁ y₂ hy₂
    have hlook0 : lookaheadValue P g 0 𝒮 y₁ y₂ ≤ eubo P g 0 y₁_star y₂_star :=
      lookaheadValue_zero_le_eubo_zero_of_isMaxOn h𝒮 hstar_max hg_int hcond_zero_cont hy₁ hy₂
    have hprior_le : ∫ ω, g y₁ ω ∂P ≤ sSup ((fun y ↦ ∫ ω, g y ω ∂P) '' 𝒮) :=
      le_csSup hmean_bdd (mem_image_of_mem _ hy₁)
    rw [valueOfInfo_def, valueOfInfo_def]
    linarith [hprior_le]
  refine ⟨hpointwise, fun hne ↦ ?_⟩
  rw [sub_le_iff_le_add]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨⟨y₁, y₂⟩, hp, rfl⟩
  rw [mem_prod] at hp
  exact sub_le_iff_le_add.mp (hpointwise y₁ hp.1 y₂ hp.2)

/-- Specialization of Theorem 2 to compact outcome sets `𝒮 ⊆ ℝ^k`. -/
theorem theorem_2_euclidean {k : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {g : EuclideanSpace ℝ (Fin k) → Ω → ℝ}
    {𝒮 : Set (EuclideanSpace ℝ (Fin k))} (h𝒮 : IsCompact 𝒮)
    {lam : ℝ} (hlam : 0 < lam)
    {y₁_star y₂_star : EuclideanSpace ℝ (Fin k)}
    (hstar : (y₁_star, y₂_star) ∈ argmaxSet (fun p : EuclideanSpace ℝ (Fin k) ×
      EuclideanSpace ℝ (Fin k) ↦ eubo P g 0 p.1 p.2) (𝒮 ×ˢ 𝒮))
    (hg_int : ∀ y ∈ 𝒮, Integrable (g y) P)
    (hmean_cont : ContinuousOn (fun y ↦ ∫ ω, g y ω ∂P) 𝒮)
    (hcond_lam_cont : ∀ y₁ ∈ 𝒮, ∀ y₂ ∈ 𝒮, ∀ b : Bool,
      ContinuousOn (condExpectedUtility P g lam y₁ y₂ b) 𝒮)
    (hcond_zero_cont : ∀ y₁ ∈ 𝒮, ∀ y₂ ∈ 𝒮, ∀ b : Bool,
      ContinuousOn (condExpectedUtility P g 0 y₁ y₂ b) 𝒮) :
    (∀ y₁ ∈ 𝒮, ∀ y₂ ∈ 𝒮,
      valueOfInfo P g 0 𝒮 y₁ y₂ - lam * probitNoiseConstant ≤
        valueOfInfo P g lam 𝒮 y₁_star y₂_star) ∧
    ((𝒮 ×ˢ 𝒮).Nonempty →
      sSup ((fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
        valueOfInfo P g 0 𝒮 p.1 p.2) '' (𝒮 ×ˢ 𝒮)) -
        lam * probitNoiseConstant ≤ valueOfInfo P g lam 𝒮 y₁_star y₂_star) :=
  theorem_2 h𝒮 hlam hstar hg_int hmean_cont hcond_lam_cont hcond_zero_cont

end Theorem2

end Papers.arxiv_2203_11382
