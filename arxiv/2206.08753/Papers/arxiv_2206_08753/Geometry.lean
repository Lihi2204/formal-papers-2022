module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei N. Soklakov, "Information Geometry
   of Risks and Returns", arXiv:2206.08753 (v1), https://arxiv.org/abs/2206.08753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Papers.arxiv_2206_08753.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Information Geometry of Risks, Dual Geodesics, and Iso-Risk Foliations

Formalization in Lean 4 under standard Lean axioms of the information-geometric structures in
Andrei N. Soklakov, *Information Geometry of Risks and Returns* (`arXiv:2206.08753v1`): the
three-divergence Pythagorean risk identity and risk trigonometry, dual mixture (`m`) and
exponential (`e`) geodesics with their financial interpretations (proportional portfolio
liquidation and risk-aversion scaling), dual tangent vectors and scalar product, integrated
variance along the risk geodesic, and the `m`-flat iso-risk foliation orthogonal to the
`e`-geodesic with unique Kullback–Leibler (`e`) projection.

## Main declarations

- Pythagorean risk identity and risk trigonometry: `specificRisk_eq_klDiv_pythagorean`,
  `klDiv_eq_add_of_specificRisk_eq_zero`, `riskTrigonometry_pos_iff`,
  `riskTrigonometry_zero_iff`, `riskTrigonometry_neg_iff`.
- Dual geodesics and financial interpretations: `mGeodesic`, `mGeodesic_def`, `mGeodesic_apply`,
  `mGeodesic_zero`, `mGeodesic_one`, `isProbabilityMeasure_mGeodesic`,
  `mGeodesic_absolutelyContinuous`, `integral_mGeodesic`, `liquidatePortfolio`,
  `liquidatePortfolio_def`, `liquidatePortfolio_apply`, `price_liquidatePortfolio`,
  `impliedMeasure_liquidatePortfolio_eq_mGeodesic`, `portfolioRisk_liquidatePortfolio`,
  `specificRisk_liquidatePortfolio`, `eGeodesic`, `eGeodesicPotential`,
  `eGeodesic_def`, `eGeodesicPotential_def`, `eGeodesicPotential_eq_log_integral`,
  `eGeodesic_zero`, `eGeodesic_one`, `isProbabilityMeasure_eGeodesic`,
  `eGeodesic_absolutelyContinuous`, `llr_eGeodesic_eq_sub_eGeodesicPotential`,
  `eGeodesic_eq_withDensity_rpow`, `eGeodesicProduct`, `eGeodesicProduct_def`,
  `eGeodesicProduct_apply`, `price_eGeodesicProduct`, `impliedMeasure_eGeodesicProduct`,
  `relativePayoffElasticity_eGeodesicProduct`.
- Dual tangent vectors, tangent derivatives, and scalar product: `mTangent`, `mTangent_def`,
  `mTangent_apply`, `mTangent_apply_measurable`, `hasDerivAt_mGeodesic_real`,
  `deriv_mGeodesic_real`, `eTangent`, `eTangent_def`, `eTangent_apply`,
  `eGeodesic_eq_tilted_eTangent`, `llr_eGeodesic_eq_eTangent_sub_eGeodesicPotential`,
  `llr_eGeodesic_add_potential_ae`,
  `hasDerivAt_log_eGeodesicProduct_add_potential`,
  `hasDerivAt_log_eGeodesicProduct_add_potential_ae`,
  `deriv_log_eGeodesicProduct_add_potential_ae`, `dualInner`, `dualInner_def`, `dualInner_apply`,
  `dualInner_eq_integral_mTangent`, `dualInner_eq_specificRisk`.
- Exposure along the risk geodesic: `hasDerivAt_distRisk_eGeodesic`,
  `distRisk_eGeodesic_eq_intervalIntegral_variance`, `monotoneOn_distRisk_eGeodesic`,
  `strictMonoOn_distRisk_eGeodesic`, `distRisk_eGeodesic_pos_of_pos`,
  `distRisk_eGeodesic_neg_of_neg`, `existsUnique_eGeodesic_distRisk_eq`.
- Iso-risk foliation, `m`-flatness, orthogonality, and KL/`e`-projection: `isoRiskSurface`,
  `isoRiskSurface_def`, `mem_isoRiskSurface_iff`, `jointIsoRiskSurface`,
  `jointIsoRiskSurface_def`, `mem_jointIsoRiskSurface_iff`, `jointIsoRiskSurface_eq_iInter`,
  `eGeodesic_mem_isoRiskSurface`, `mGeodesic_mem_isoRiskSurface`,
  `mGeodesic_mem_jointIsoRiskSurface`, `dualInner_eGeodesic_isoRisk_eq`,
  `dualInner_eGeodesic_isoRisk_eq_zero`, `klDiv_pythagorean_isoRisk`,
  `klDiv_eGeodesic_le_of_mem_isoRiskSurface`, `eq_eGeodesic_of_klDiv_eq_of_mem_isoRiskSurface`,
  `klDiv_impliedMeasure_eGeodesicProduct_le`, `klDiv_midpoint_add_jensenShannonDiv`,
  `eq_of_isMinOn_klDiv_mConvex`, `eq_of_isMinOn_klDiv_jointIsoRiskSurface`.

## Source correspondence

- `QS_Risk_and_Return_v18_SSRN.tex`:
  - Section 4 (Figure 1 A–C) and Appendix A.4:
    `specificRisk_eq_klDiv_pythagorean`, `klDiv_eq_add_of_specificRisk_eq_zero`,
    `riskTrigonometry_pos_iff`, `riskTrigonometry_zero_iff`, `riskTrigonometry_neg_iff`.
  - Section 4 and Appendix A.5: `mGeodesic`, `liquidatePortfolio`,
    `impliedMeasure_liquidatePortfolio_eq_mGeodesic`, `portfolioRisk_liquidatePortfolio`,
    `specificRisk_liquidatePortfolio`, `eGeodesic`, `eGeodesicPotential`,
    `llr_eGeodesic_eq_sub_eGeodesicPotential`, `eGeodesicProduct`,
    `relativePayoffElasticity_eGeodesicProduct`.
  - Section 4:
    `mTangent`, `hasDerivAt_mGeodesic_real`, `deriv_mGeodesic_real`, `eTangent`,
    `eGeodesic_eq_tilted_eTangent`, `llr_eGeodesic_eq_eTangent_sub_eGeodesicPotential`,
    `llr_eGeodesic_add_potential_ae`,
    `hasDerivAt_log_eGeodesicProduct_add_potential`,
    `hasDerivAt_log_eGeodesicProduct_add_potential_ae`,
    `deriv_log_eGeodesicProduct_add_potential_ae`, `dualInner`, `dualInner_eq_integral_mTangent`,
    `dualInner_eq_specificRisk`.
  - Section 5 and Appendix A.6:
    `hasDerivAt_distRisk_eGeodesic`, `distRisk_eGeodesic_eq_intervalIntegral_variance`,
    `monotoneOn_distRisk_eGeodesic`, `strictMonoOn_distRisk_eGeodesic`,
    `distRisk_eGeodesic_pos_of_pos`, `distRisk_eGeodesic_neg_of_neg`,
    `existsUnique_eGeodesic_distRisk_eq`.
  - Section 5.2, Figure 2, and Appendix A.7: `isoRiskSurface`, `jointIsoRiskSurface`,
    `jointIsoRiskSurface_eq_iInter`, `eGeodesic_mem_isoRiskSurface`,
    `mGeodesic_mem_isoRiskSurface`, `mGeodesic_mem_jointIsoRiskSurface`,
    `dualInner_eGeodesic_isoRisk_eq`, `dualInner_eGeodesic_isoRisk_eq_zero`,
    `klDiv_pythagorean_isoRisk`, `klDiv_eGeodesic_le_of_mem_isoRiskSurface`,
    `eq_eGeodesic_of_klDiv_eq_of_mem_isoRiskSurface`, `klDiv_impliedMeasure_eGeodesicProduct_le`,
    `klDiv_midpoint_add_jensenShannonDiv`, `eq_of_isMinOn_klDiv_mConvex`,
    `eq_of_isMinOn_klDiv_jointIsoRiskSurface`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory InformationTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2206_08753

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_ac_impliedMeasure_of_pos {m : Measure Ω} {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m) (hS_price : price m S = 1) :
    m ≪ impliedMeasure m S := by
  have h_pos : 0 < price m S := by rw [hS_price]; exact zero_lt_one
  rw [impliedMeasure_def]
  refine withDensity_absolutelyContinuous' ((hS_int.aemeasurable.div_const _).ennreal_ofReal) ?_
  filter_upwards [hS_pos] with x hx
  exact ENNReal.ofReal_ne_zero_iff.mpr (div_pos hx h_pos)

private lemma llr_impliedMeasure_ae {m : Measure Ω} [SigmaFinite m] {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m) (hS_price : price m S = 1) :
    llr (impliedMeasure m S) m =ᵐ[m] fun x ↦ Real.log (S x) := by
  filter_upwards [rnDeriv_impliedMeasure m hS_int.aemeasurable, hS_pos] with x hx hx_pos
  simp only [llr_def, hx, hS_price, div_one, ENNReal.toReal_ofReal hx_pos.le]

private lemma integral_affine_sub_eq_zero {p q : Measure Ω}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {X : Ω → ℝ}
    (hp : Integrable X p) (hq : Integrable X q) (h_eq : ∫ x, X x ∂p = ∫ x, X x ∂q)
    (c ψ : ℝ) :
    ∫ x, (c * X x + ψ) ∂p - ∫ x, (c * X x + ψ) ∂q = 0 := by
  rw [integral_add (hp.const_mul c) (integrable_const ψ),
    integral_add (hq.const_mul c) (integrable_const ψ),
    integral_const_mul, integral_const_mul, integral_const, integral_const,
    probReal_univ, probReal_univ, smul_eq_mul]
  rw [show (∫ a, X a ∂p) = ∫ a, X a ∂q from h_eq]
  ring

end Helpers

/-! ### 1. Pythagorean Risk Identity and Risk Trigonometry -/

section RiskPythagoras

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma klDiv_pythagorean_aux (m : Measure Ω) [IsProbabilityMeasure m]
    {F S : Ω → ℝ} (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) (hF_int : Integrable F m)
    (hF_pos : 0 < price m F) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1)
    (h_llr : Integrable (llr (impliedMeasure m F) m) (impliedMeasure m F))
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_F : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m F)) :
    specificRisk m S F =
      (klDiv (impliedMeasure m F) m).toReal + (klDiv m (impliedMeasure m S)).toReal -
        (klDiv (impliedMeasure m F) (impliedMeasure m S)).toReal ∧
      klDiv (impliedMeasure m F) m ≠ ⊤ ∧
      klDiv m (impliedMeasure m S) ≠ ⊤ ∧
      klDiv (impliedMeasure m F) (impliedMeasure m S) ≠ ⊤ := by
  set β_F := impliedMeasure m F
  set β_S := impliedMeasure m S
  have hβ_F_prob : IsProbabilityMeasure β_F := by
    refine ⟨?_⟩
    change impliedMeasure m F Set.univ = 1
    rw [impliedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hF_int.div_const _)
        (hF_nonneg.mono fun _ hx ↦ div_nonneg hx hF_pos.le),
      integral_div, ← price_def, div_self hF_pos.ne', ENNReal.ofReal_one]
  have hβ_S_prob : IsProbabilityMeasure β_S :=
    isProbabilityMeasure_impliedMeasure m (hS_pos.mono fun _ hx ↦ hx.le)
      (by rw [hS_price]; exact zero_lt_one)
  have hβ_Fm : β_F ≪ m := impliedMeasure_absolutelyContinuous m F
  have hmβ_S : m ≪ β_S := ae_ac_impliedMeasure_of_pos hS_pos hS_int hS_price
  have hβ_Fβ_S : β_F ≪ β_S := hβ_Fm.trans hmβ_S
  have h_llr_S : llr β_S m =ᵐ[m] fun x ↦ Real.log (S x) :=
    llr_impliedMeasure_ae hS_pos hS_int hS_price
  have h_llr_mS_ae : llr m β_S =ᵐ[m] fun x ↦ -Real.log (S x) := by
    filter_upwards [neg_llr hmβ_S, h_llr_S] with x hx1 hx2
    rw [Pi.neg_apply] at hx1
    linarith
  have h_llr_mS_int : Integrable (llr m β_S) m := h_log_m.neg.congr h_llr_mS_ae.symm
  have h_llr_FS_ae : llr β_F β_S =ᵐ[β_F] fun x ↦ llr β_F m x - Real.log (S x) := by
    filter_upwards [TauCeti.llr_add_llr hβ_Fβ_S hβ_Fm, hβ_Fm h_llr_S] with x hx1 hx2
    rw [Pi.add_apply] at hx1
    linarith
  have h_llr_FS_int : Integrable (llr β_F β_S) β_F := (h_llr.sub h_log_F).congr h_llr_FS_ae.symm
  have h1 : (klDiv β_F m).toReal = ∫ x, llr β_F m x ∂β_F :=
    toReal_klDiv_of_measure_eq hβ_Fm (by simp)
  have h2 : (klDiv m β_S).toReal = - ∫ x, Real.log (S x) ∂m := by
    rw [toReal_klDiv_of_measure_eq hmβ_S (by simp), integral_congr_ae h_llr_mS_ae, integral_neg]
  have h3 : (klDiv β_F β_S).toReal =
      (∫ x, llr β_F m x ∂β_F) - ∫ x, Real.log (S x) ∂β_F := by
    rw [toReal_klDiv_of_measure_eq hβ_Fβ_S (by simp), integral_congr_ae h_llr_FS_ae,
      integral_sub h_llr h_log_F]
  refine ⟨?_, klDiv_ne_top hβ_Fm h_llr, klDiv_ne_top hmβ_S h_llr_mS_int,
    klDiv_ne_top hβ_Fβ_S h_llr_FS_int⟩
  rw [specificRisk_def, distRisk_def, h1, h2, h3]
  ring

/-- Three-divergence Pythagorean identity expressing specific risk as
`D(β_F || m) + D(m || β_S) - D(β_F || β_S)`. -/
theorem specificRisk_eq_klDiv_pythagorean (m : Measure Ω) [IsProbabilityMeasure m]
    {F S : Ω → ℝ} (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) (hF_int : Integrable F m)
    (hF_pos : 0 < price m F) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1)
    (h_llr : Integrable (llr (impliedMeasure m F) m) (impliedMeasure m F))
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_F : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m F)) :
    specificRisk m S F =
      (klDiv (impliedMeasure m F) m).toReal + (klDiv m (impliedMeasure m S)).toReal -
        (klDiv (impliedMeasure m F) (impliedMeasure m S)).toReal :=
  (klDiv_pythagorean_aux m hF_nonneg hF_int hF_pos hS_pos hS_int hS_price h_llr h_log_m
    h_log_F).1

/-- Pythagorean divergence additivity `D(β_F || β_S) = D(β_F || m) + D(m || β_S)` at zero specific
risk, both in `ℝ` and in `ℝ≥0∞`. -/
theorem klDiv_eq_add_of_specificRisk_eq_zero (m : Measure Ω) [IsProbabilityMeasure m]
    {F S : Ω → ℝ} (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) (hF_int : Integrable F m)
    (hF_pos : 0 < price m F) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1)
    (h_llr : Integrable (llr (impliedMeasure m F) m) (impliedMeasure m F))
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_F : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m F))
    (h_zero : specificRisk m S F = 0) :
    (klDiv (impliedMeasure m F) (impliedMeasure m S)).toReal =
        (klDiv (impliedMeasure m F) m).toReal + (klDiv m (impliedMeasure m S)).toReal ∧
      klDiv (impliedMeasure m F) (impliedMeasure m S) =
        klDiv (impliedMeasure m F) m + klDiv m (impliedMeasure m S) := by
  obtain ⟨h_pyth, h1, h2, h3⟩ := klDiv_pythagorean_aux m hF_nonneg hF_int hF_pos hS_pos hS_int
    hS_price h_llr h_log_m h_log_F
  have h_real : (klDiv (impliedMeasure m F) (impliedMeasure m S)).toReal =
      (klDiv (impliedMeasure m F) m).toReal + (klDiv m (impliedMeasure m S)).toReal := by
    linarith
  refine ⟨h_real, ?_⟩
  rw [← ENNReal.ofReal_toReal h3, h_real,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal h1, ENNReal.ofReal_toReal h2]

/-- Risk trigonometry (acute angle): positive specific risk iff
`D(β_F || β_S) < D(β_F || m) + D(m || β_S)`. -/
theorem riskTrigonometry_pos_iff (m : Measure Ω) [IsProbabilityMeasure m]
    {F S : Ω → ℝ} (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) (hF_int : Integrable F m)
    (hF_pos : 0 < price m F) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1)
    (h_llr : Integrable (llr (impliedMeasure m F) m) (impliedMeasure m F))
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_F : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m F)) :
    0 < specificRisk m S F ↔
      (klDiv (impliedMeasure m F) (impliedMeasure m S)).toReal <
        (klDiv (impliedMeasure m F) m).toReal + (klDiv m (impliedMeasure m S)).toReal := by
  rw [specificRisk_eq_klDiv_pythagorean m hF_nonneg hF_int hF_pos hS_pos hS_int hS_price h_llr
    h_log_m h_log_F]
  exact sub_pos

/-- Risk trigonometry (right angle): zero specific risk iff
`D(β_F || β_S) = D(β_F || m) + D(m || β_S)`. -/
theorem riskTrigonometry_zero_iff (m : Measure Ω) [IsProbabilityMeasure m]
    {F S : Ω → ℝ} (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) (hF_int : Integrable F m)
    (hF_pos : 0 < price m F) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1)
    (h_llr : Integrable (llr (impliedMeasure m F) m) (impliedMeasure m F))
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_F : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m F)) :
    specificRisk m S F = 0 ↔
      (klDiv (impliedMeasure m F) (impliedMeasure m S)).toReal =
        (klDiv (impliedMeasure m F) m).toReal + (klDiv m (impliedMeasure m S)).toReal := by
  rw [specificRisk_eq_klDiv_pythagorean m hF_nonneg hF_int hF_pos hS_pos hS_int hS_price h_llr
    h_log_m h_log_F, sub_eq_zero, eq_comm]

/-- Risk trigonometry (obtuse angle): negative specific risk iff
`D(β_F || m) + D(m || β_S) < D(β_F || β_S)`. -/
theorem riskTrigonometry_neg_iff (m : Measure Ω) [IsProbabilityMeasure m]
    {F S : Ω → ℝ} (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) (hF_int : Integrable F m)
    (hF_pos : 0 < price m F) (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1)
    (h_llr : Integrable (llr (impliedMeasure m F) m) (impliedMeasure m F))
    (h_log_m : Integrable (fun x ↦ Real.log (S x)) m)
    (h_log_F : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m F)) :
    specificRisk m S F < 0 ↔
      (klDiv (impliedMeasure m F) m).toReal + (klDiv m (impliedMeasure m S)).toReal <
        (klDiv (impliedMeasure m F) (impliedMeasure m S)).toReal := by
  rw [specificRisk_eq_klDiv_pythagorean m hF_nonneg hF_int hF_pos hS_pos hS_int hS_price h_llr
    h_log_m h_log_F]
  exact sub_neg

end RiskPythagoras

/-! ### 2. Dual Geodesics and Financial Interpretations -/

section DualGeodesics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mixture geodesic (`m`-geodesic) `(1 - t) p + t q` interpolating between measures `p` and `q`. -/
noncomputable def mGeodesic (p q : Measure Ω) (t : ℝ) : Measure Ω :=
  ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • q

/-- Definitional unfolding of `mGeodesic`. -/
theorem mGeodesic_def (p q : Measure Ω) (t : ℝ) :
    mGeodesic p q t = ENNReal.ofReal (1 - t) • p + ENNReal.ofReal t • q := rfl

/-- Evaluation of `mGeodesic p q t` on any set `s`. -/
@[simp, grind =]
theorem mGeodesic_apply (p q : Measure Ω) (t : ℝ) (s : Set Ω) :
    mGeodesic p q t s = ENNReal.ofReal (1 - t) * p s + ENNReal.ofReal t * q s := by
  simp [mGeodesic]

/-- At parameter `0`, `mGeodesic p q 0` equals `p`. -/
@[simp]
theorem mGeodesic_zero (p q : Measure Ω) :
    mGeodesic p q 0 = p := by
  simp [mGeodesic]

/-- At parameter `1`, `mGeodesic p q 1` equals `q`. -/
@[simp]
theorem mGeodesic_one (p q : Measure Ω) :
    mGeodesic p q 1 = q := by
  simp [mGeodesic]

/-- For probability measures `p` and `q` and `t ∈ [0, 1]`, `mGeodesic p q t` is a probability
measure. -/
theorem isProbabilityMeasure_mGeodesic (p q : Measure Ω)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsProbabilityMeasure (mGeodesic p q t) := by
  refine ⟨?_⟩
  rw [mGeodesic_apply, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]

/-- Absolute continuity of `p` and `q` with respect to `r` is preserved along `mGeodesic p q t`. -/
theorem mGeodesic_absolutelyContinuous {p q r : Measure Ω}
    (hp : p ≪ r) (hq : q ≪ r) (t : ℝ) :
    mGeodesic p q t ≪ r := by
  intro s hs
  simp [mGeodesic_apply, hp hs, hq hs]

/-- Convex combination formula for the Bochner integral with respect to `mGeodesic p q t` when
`t ∈ [0, 1]`. -/
theorem integral_mGeodesic (p q : Measure Ω) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {f : Ω → ℝ} (hp : Integrable f p) (hq : Integrable f q) :
    ∫ x, f x ∂(mGeodesic p q t) = (1 - t) * ∫ x, f x ∂p + t * ∫ x, f x ∂q := by
  rw [mGeodesic_def, integral_add_measure (hp.smul_measure (by simp))
    (hq.smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
    smul_eq_mul, smul_eq_mul]

/-- Proportionally liquidated portfolio `(1 - t) * Price[F] + t * F`. -/
noncomputable def liquidatePortfolio (m : Measure Ω) (F : Ω → ℝ) (t : ℝ) (x : Ω) : ℝ :=
  (1 - t) * price m F + t * F x

/-- Definitional unfolding of `liquidatePortfolio`. -/
theorem liquidatePortfolio_def (m : Measure Ω) (F : Ω → ℝ) (t : ℝ) :
    liquidatePortfolio m F t = fun x ↦ (1 - t) * price m F + t * F x := rfl

/-- Pointwise evaluation formula for `liquidatePortfolio`. -/
@[simp, grind =]
theorem liquidatePortfolio_apply (m : Measure Ω) (F : Ω → ℝ) (t : ℝ) (x : Ω) :
    liquidatePortfolio m F t x = (1 - t) * price m F + t * F x := rfl

/-- Proportional liquidation preserves the market price of an integrable portfolio `F` under a
probability measure `m`. -/
theorem price_liquidatePortfolio (m : Measure Ω) [IsProbabilityMeasure m]
    {F : Ω → ℝ} (hF : Integrable F m) (t : ℝ) :
    price m (liquidatePortfolio m F t) = price m F := by
  simp only [price_apply, liquidatePortfolio_apply]
  rw [integral_add (integrable_const _) (hF.const_mul t), integral_const,
    integral_const_mul, probReal_univ, smul_eq_mul, one_mul, ← price_def]
  ring

/-- Proportional liquidation of `F` moves its implied view along the `m`-geodesic from `m` to
`impliedMeasure m F`. -/
theorem impliedMeasure_liquidatePortfolio_eq_mGeodesic (m : Measure Ω) [IsProbabilityMeasure m]
    {F : Ω → ℝ} (hF_nonneg : ∀ᵐ x ∂m, 0 ≤ F x) (hF_int : Integrable F m)
    (hF_pos : 0 < price m F) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    impliedMeasure m (liquidatePortfolio m F t) = mGeodesic m (impliedMeasure m F) t := by
  simp_rw [impliedMeasure_def]
  rw [price_liquidatePortfolio m hF_int t, mGeodesic_def]
  ext1 s hs
  rw [withDensity_apply _ hs, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, withDensity_apply _ hs,
    ← setLIntegral_const (μ := m) s (ENNReal.ofReal (1 - t)),
    ← lintegral_const_mul' (ENNReal.ofReal t) _ ENNReal.ofReal_lt_top.ne,
    ← lintegral_add_left measurable_const]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hF_nonneg] with x hx
  rw [← ENNReal.ofReal_mul ht0,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) (mul_nonneg ht0 (div_nonneg hx hF_pos.le)),
    liquidatePortfolio_apply, add_div, mul_div_cancel_right₀ _ hF_pos.ne', mul_div_assoc]

/-- Proportional liquidation scales total portfolio risk linearly by `t ∈ [0, 1]`. -/
theorem portfolioRisk_liquidatePortfolio (m : Measure Ω) [IsProbabilityMeasure m]
    (S : Ω → ℝ) {F : Ω → ℝ} (hF_nn : ∀ᵐ x ∂m, 0 ≤ F x) (hF_int : Integrable F m)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hFS_int : Integrable (fun x ↦ F x * Real.log (S x)) m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    portfolioRisk m S (liquidatePortfolio m F t) = t * portfolioRisk m S F := by
  have hc : 0 ≤ (1 - t) * price m F :=
    mul_nonneg (sub_nonneg.mpr ht1) (integral_nonneg_of_ae hF_nn)
  have h_eq : liquidatePortfolio m F t = fun x ↦ ((1 - t) * price m F) * 1 + t * F x := by
    ext x
    simp [liquidatePortfolio_apply]
  rw [h_eq, portfolioRisk_add m S (integrable_const _) (hF_int.const_mul t)
    (Eventually.of_forall fun _ ↦ mul_nonneg hc zero_le_one)
    (hF_nn.mono fun _ hx ↦ mul_nonneg ht0 hx)
    (by simpa using hS_int.const_mul ((1 - t) * price m F))
    (by simpa only [mul_assoc] using hFS_int.const_mul t),
    portfolioRisk_smul m S hc (fun _ ↦ 1), portfolioRisk_one, mul_zero, zero_add,
    portfolioRisk_smul m S ht0 F]

/-- Proportional liquidation scales specific risk linearly by `t ∈ [0, 1]`. -/
theorem specificRisk_liquidatePortfolio (m : Measure Ω) [IsProbabilityMeasure m]
    (S : Ω → ℝ) {F : Ω → ℝ} (hF_nn : ∀ᵐ x ∂m, 0 ≤ F x) (hF_int : Integrable F m)
    (hF_pos : 0 < price m F)
    (hS_int : Integrable (fun x ↦ Real.log (S x)) m)
    (hFS_int : Integrable (fun x ↦ F x * Real.log (S x)) m)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    specificRisk m S (liquidatePortfolio m F t) = t * specificRisk m S F := by
  have h_port := portfolioRisk_liquidatePortfolio m S hF_nn hF_int hS_int hFS_int ht0 ht1
  rw [portfolioRisk_def, portfolioRisk_def, price_liquidatePortfolio m hF_int t, mul_left_comm]
    at h_port
  exact mul_left_cancel₀ hF_pos.ne' h_port

/-- Exponential geodesic (`e`-geodesic) anchored at `m` in the direction of log-payoff `ln S`. -/
noncomputable def eGeodesic (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) : Measure Ω :=
  m.tilted (fun x ↦ t * Real.log (S x))

/-- Cumulant-generating potential `ψ(t) = ln ∫ exp(t ln S) dm` normalizing the `e`-geodesic. -/
noncomputable def eGeodesicPotential (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) : ℝ :=
  ProbabilityTheory.cgf (fun x ↦ Real.log (S x)) m t

/-- Definitional unfolding of `eGeodesic`. -/
theorem eGeodesic_def (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) :
    eGeodesic m S t = m.tilted (fun x ↦ t * Real.log (S x)) := rfl

/-- Definitional unfolding of `eGeodesicPotential`. -/
theorem eGeodesicPotential_def (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) :
    eGeodesicPotential m S t = ProbabilityTheory.cgf (fun x ↦ Real.log (S x)) m t := rfl

/-- Log-partition representation `eGeodesicPotential m S t = ln ∫ exp(t ln S) dm`. -/
theorem eGeodesicPotential_eq_log_integral (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) :
    eGeodesicPotential m S t = Real.log (∫ x, Real.exp (t * Real.log (S x)) ∂m) := rfl

/-- At parameter `0`, `eGeodesic m S 0` equals the reference probability measure `m`. -/
@[simp]
theorem eGeodesic_zero (m : Measure Ω) [IsProbabilityMeasure m] (S : Ω → ℝ) :
    eGeodesic m S 0 = m := by
  simp [eGeodesic]

/-- Power-density representation of `eGeodesic m S t` when `0 < S x` `m`-a.e. -/
theorem eGeodesic_eq_withDensity_rpow (m : Measure Ω) {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (t : ℝ) :
    eGeodesic m S t =
      m.withDensity (fun x ↦ ENNReal.ofReal ((S x) ^ t / price m (fun y ↦ (S y) ^ t))) := by
  have h_ae : ∀ᵐ x ∂m, Real.exp (t * Real.log (S x)) = (S x) ^ t := by
    filter_upwards [hS_pos] with x hx
    rw [mul_comm, ← Real.rpow_def_of_pos hx t]
  have h_int : ∫ y, Real.exp (t * Real.log (S y)) ∂m = price m (fun y ↦ (S y) ^ t) :=
    integral_congr_ae h_ae
  rw [eGeodesic_def, Measure.tilted, h_int]
  refine withDensity_congr_ae (h_ae.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]

/-- At parameter `1`, `eGeodesic m S 1` equals `impliedMeasure m S` when `0 < S x` `m`-a.e. -/
theorem eGeodesic_one (m : Measure Ω) {S : Ω → ℝ} (hS_pos : ∀ᵐ x ∂m, 0 < S x) :
    eGeodesic m S 1 = impliedMeasure m S := by
  rw [eGeodesic_eq_withDensity_rpow m hS_pos 1, impliedMeasure_def]
  simp only [Real.rpow_one]

/-- When `exp(t * ln S)` is integrable under a nonzero measure `m`, `eGeodesic m S t` is a
probability measure. -/
theorem isProbabilityMeasure_eGeodesic (m : Measure Ω) [NeZero m] {S : Ω → ℝ} {t : ℝ}
    (ht : Integrable (fun x ↦ Real.exp (t * Real.log (S x))) m) :
    IsProbabilityMeasure (eGeodesic m S t) :=
  isProbabilityMeasure_tilted ht

/-- Every measure along the `e`-geodesic is absolutely continuous with respect to `m`. -/
theorem eGeodesic_absolutelyContinuous (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) :
    eGeodesic m S t ≪ m :=
  tilted_absolutelyContinuous m _

/-- Log-likelihood ratio of `eGeodesic m S t` relative to `m` equals
`t * ln(S x) - eGeodesicPotential m S t` `m`-a.e. -/
theorem llr_eGeodesic_eq_sub_eGeodesicPotential (m : Measure Ω) [SigmaFinite m] {S : Ω → ℝ}
    {t : ℝ} (ht : Integrable (fun x ↦ Real.exp (t * Real.log (S x))) m) :
    llr (eGeodesic m S t) m =ᵐ[m] fun x ↦ t * Real.log (S x) - eGeodesicPotential m S t :=
  log_rnDeriv_tilted_left_self ht

/-- Normalized power-payoff product `S_t(x) = S(x)^t / Price[S^t]` along the `e`-geodesic. -/
noncomputable def eGeodesicProduct (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) (x : Ω) : ℝ :=
  (S x) ^ t / price m (fun y ↦ (S y) ^ t)

/-- Definitional unfolding of `eGeodesicProduct`. -/
theorem eGeodesicProduct_def (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) :
    eGeodesicProduct m S t = fun x ↦ (S x) ^ t / price m (fun y ↦ (S y) ^ t) := rfl

/-- Pointwise evaluation formula for `eGeodesicProduct`. -/
@[simp, grind =]
theorem eGeodesicProduct_apply (m : Measure Ω) (S : Ω → ℝ) (t : ℝ) (x : Ω) :
    eGeodesicProduct m S t x = (S x) ^ t / price m (fun y ↦ (S y) ^ t) := rfl

/-- Normalized power-payoff product `eGeodesicProduct m S t` has unit price under `m`. -/
theorem price_eGeodesicProduct (m : Measure Ω) [NeZero m] {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) {t : ℝ} (h_int : Integrable (fun y ↦ (S y) ^ t) m) :
    price m (eGeodesicProduct m S t) = 1 := by
  have h_pos : 0 < price m (fun y ↦ (S y) ^ t) :=
    price_pos m h_int (hS_pos.mono fun _ hy ↦ Real.rpow_pos_of_pos hy t)
  simp only [price_apply, eGeodesicProduct_apply, integral_div]
  exact div_self h_pos.ne'

/-- The investor-implied view of `eGeodesicProduct m S t` equals `eGeodesic m S t`. -/
theorem impliedMeasure_eGeodesicProduct (m : Measure Ω) [NeZero m] {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) {t : ℝ} (h_int : Integrable (fun y ↦ (S y) ^ t) m) :
    impliedMeasure m (eGeodesicProduct m S t) = eGeodesic m S t := by
  rw [impliedMeasure_def, price_eGeodesicProduct m hS_pos h_int,
    eGeodesic_eq_withDensity_rpow m hS_pos t]
  simp only [eGeodesicProduct_apply, div_one]

/-- Moving along the `e`-geodesic scales relative payoff elasticity `d ln S_t / d ln S = t`. -/
theorem relativePayoffElasticity_eGeodesicProduct (m : Measure Ω) [NeZero m] {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) {t : ℝ} (h_int : Integrable (fun y ↦ (S y) ^ t) m)
    {x : Ω} (hx : 0 < S x) :
    deriv (fun s : ℝ ↦ Real.log (s ^ t / price m (fun y ↦ (S y) ^ t))) (S x) /
      deriv Real.log (S x) = t := by
  set Z := price m (fun y ↦ (S y) ^ t)
  have hZ_pos : 0 < Z := price_pos m h_int (hS_pos.mono fun _ hy ↦ Real.rpow_pos_of_pos hy t)
  have h_ev : (fun s : ℝ ↦ Real.log (s ^ t / Z)) =ᶠ[𝓝 (S x)]
      fun s ↦ t * Real.log s - Real.log Z := by
    filter_upwards [eventually_gt_nhds hx] with s hs
    rw [Real.log_div (Real.rpow_pos_of_pos hs t).ne' hZ_pos.ne', Real.log_rpow hs t]
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ t / Z)) (t * (S x)⁻¹) (S x) := by
    rw [EventuallyEq.hasDerivAt_iff h_ev]
    simpa using ((Real.hasDerivAt_log hx.ne').const_mul t).sub_const (Real.log Z)
  have hd2 : HasDerivAt Real.log (S x)⁻¹ (S x) := Real.hasDerivAt_log hx.ne'
  rw [hd1.deriv, hd2.deriv, mul_div_cancel_right₀ _ (inv_ne_zero hx.ne')]

end DualGeodesics

/-! ### 3. Dual Tangent Vectors, Dual Inner Product, and Risk as Scalar Product -/

section DualTangents

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mixture tangent vector (`m`-tangent) `q - p` represented as a signed measure. -/
noncomputable def mTangent (p q : Measure Ω) [IsFiniteMeasure p] [IsFiniteMeasure q] :
    SignedMeasure Ω :=
  q.toSignedMeasure - p.toSignedMeasure

/-- Definitional unfolding of `mTangent`. -/
theorem mTangent_def (p q : Measure Ω) [IsFiniteMeasure p] [IsFiniteMeasure q] :
    mTangent p q = q.toSignedMeasure - p.toSignedMeasure := rfl

/-- Evaluation of `mTangent p q` on a set `s`. -/
@[simp, grind =]
theorem mTangent_apply (p q : Measure Ω) [IsFiniteMeasure p] [IsFiniteMeasure q] (s : Set Ω) :
    mTangent p q s = q.toSignedMeasure s - p.toSignedMeasure s := rfl

/-- On any measurable set `s`, `mTangent p q s` equals `q.real s - p.real s`. -/
theorem mTangent_apply_measurable (p q : Measure Ω) [IsFiniteMeasure p] [IsFiniteMeasure q]
    {s : Set Ω} (hs : MeasurableSet s) :
    mTangent p q s = q.real s - p.real s :=
  Measure.toSignedMeasure_sub_apply hs

/-- Parameter derivative of `(mGeodesic p q τ).real s` for `t ∈ (0, 1)` equals the `m`-tangent
vector `mTangent p q s`. -/
theorem hasDerivAt_mGeodesic_real (p q : Measure Ω) [IsFiniteMeasure p] [IsFiniteMeasure q]
    {s : Set Ω} (hs : MeasurableSet s) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun τ ↦ (mGeodesic p q τ).real s) (mTangent p q s) t := by
  have h1 : HasDerivAt (fun τ ↦ (1 - τ) * p.real s) (-p.real s) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).mul_const (p.real s)
  have h2 : HasDerivAt (fun τ ↦ τ * q.real s) (q.real s) t := by
    simpa using (hasDerivAt_id t).mul_const (q.real s)
  have hd := h1.add h2
  rw [Pi.add_def, neg_add_eq_sub, ← mTangent_apply_measurable p q hs] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
  rw [measureReal_def, mGeodesic_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (measure_ne_top p s))
      (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (measure_ne_top q s)),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.2.le), ENNReal.toReal_ofReal hτ.1.le,
    ← measureReal_def, ← measureReal_def]

/-- Explicit derivative formula `d/dt (mGeodesic p q t).real s = mTangent p q s` on `(0, 1)`. -/
theorem deriv_mGeodesic_real (p q : Measure Ω) [IsFiniteMeasure p] [IsFiniteMeasure q]
    {s : Set Ω} (hs : MeasurableSet s) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    deriv (fun τ ↦ (mGeodesic p q τ).real s) t = mTangent p q s :=
  (hasDerivAt_mGeodesic_real p q hs ht).deriv

/-- Exponential tangent vector (`e`-tangent) `ln(dr / dp)` from `p` to `r`. -/
noncomputable def eTangent (p r : Measure Ω) (x : Ω) : ℝ :=
  MeasureTheory.llr r p x

/-- Definitional unfolding of `eTangent`. -/
theorem eTangent_def (p r : Measure Ω) :
    eTangent p r = MeasureTheory.llr r p := rfl

/-- Pointwise evaluation of `eTangent`. -/
@[simp, grind =]
theorem eTangent_apply (p r : Measure Ω) (x : Ω) :
    eTangent p r x = MeasureTheory.llr r p x := rfl

/-- Representation of the `e`-geodesic `eGeodesic m S t` as exponential tilting by `t` times the
`e`-tangent vector `eTangent m (impliedMeasure m S)`. -/
theorem eGeodesic_eq_tilted_eTangent (m : Measure Ω) [SigmaFinite m] {S : Ω → ℝ}
    (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1) (t : ℝ) :
    eGeodesic m S t = m.tilted (fun x ↦ t * eTangent m (impliedMeasure m S) x) := by
  rw [eGeodesic_def]
  refine tilted_congr ?_
  filter_upwards [llr_impliedMeasure_ae hS_pos hS_int hS_price] with x hx
  rw [eTangent_apply, hx]

/-- Log-likelihood ratio of `eGeodesic m S t` relative to `m` expressed via the `e`-tangent
`eTangent m (impliedMeasure m S)` and cumulant-generating potential `eGeodesicPotential`. -/
theorem llr_eGeodesic_eq_eTangent_sub_eGeodesicPotential (m : Measure Ω) [SigmaFinite m]
    {S : Ω → ℝ} (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1) {t : ℝ}
    (ht : Integrable (fun x ↦ Real.exp (t * Real.log (S x))) m) :
    llr (eGeodesic m S t) m =ᵐ[m]
      fun x ↦ t * eTangent m (impliedMeasure m S) x - eGeodesicPotential m S t := by
  filter_upwards [llr_eGeodesic_eq_sub_eGeodesicPotential m ht,
    llr_impliedMeasure_ae hS_pos hS_int hS_price] with x hx1 hx2
  rw [hx1, eTangent_apply, hx2]

/-- Affine linearity in `τ` of `llr (eGeodesic m S τ) m + eGeodesicPotential m S τ` in the
direction of `eTangent m (impliedMeasure m S)` `m`-a.e. -/
theorem llr_eGeodesic_add_potential_ae (m : Measure Ω) [SigmaFinite m]
    {S : Ω → ℝ} (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1) {τ : ℝ}
    (hτ : Integrable (fun x ↦ Real.exp (τ * Real.log (S x))) m) :
    ∀ᵐ x ∂m, llr (eGeodesic m S τ) m x + eGeodesicPotential m S τ =
      τ * eTangent m (impliedMeasure m S) x := by
  filter_upwards [llr_eGeodesic_eq_eTangent_sub_eGeodesicPotential m hS_pos hS_int hS_price hτ]
    with x hx
  linarith

/-- Pointwise parameter derivative of `ln(eGeodesicProduct m S τ x) + eGeodesicPotential m S τ`
equals `ln(S x)` when `0 < S x`. -/
theorem hasDerivAt_log_eGeodesicProduct_add_potential (m : Measure Ω) [NeZero m]
    {S : Ω → ℝ} (hS_pos : ∀ᵐ y ∂m, 0 < S y) {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet (fun y ↦ Real.log (S y)) m))
    {x : Ω} (hx : 0 < S x) :
    HasDerivAt (fun τ ↦ Real.log (eGeodesicProduct m S τ x) + eGeodesicPotential m S τ)
      (Real.log (S x)) t := by
  have hd : HasDerivAt (fun τ ↦ τ * Real.log (S x)) (Real.log (S x)) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.log (S x))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.eventually_mem ht] with τ hτ
  have h_exp : Integrable (fun y ↦ Real.exp (τ * Real.log (S y))) m := interior_subset hτ
  have h_ae : ∀ᵐ y ∂m, Real.exp (τ * Real.log (S y)) = (S y) ^ τ := by
    filter_upwards [hS_pos] with y hy
    rw [mul_comm, ← Real.rpow_def_of_pos hy τ]
  have h_eq_Z : ∫ y, Real.exp (τ * Real.log (S y)) ∂m = price m (fun y ↦ (S y) ^ τ) :=
    integral_congr_ae h_ae
  have hZ_pos : 0 < price m (fun y ↦ (S y) ^ τ) := h_eq_Z ▸ integral_exp_pos h_exp
  rw [eGeodesicProduct_apply, eGeodesicPotential_eq_log_integral, h_eq_Z,
    Real.log_div (Real.rpow_pos_of_pos hx τ).ne' hZ_pos.ne', Real.log_rpow hx τ, sub_add_cancel]

/-- Along the `e`-geodesic density `eGeodesicProduct`, the parameter derivative of
`ln(eGeodesicProduct m S τ x) + eGeodesicPotential m S τ` equals
`eTangent m (impliedMeasure m S) x` `m`-a.e. -/
theorem hasDerivAt_log_eGeodesicProduct_add_potential_ae (m : Measure Ω) [SigmaFinite m]
    {S : Ω → ℝ} (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1) {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m)) :
    ∀ᵐ x ∂m, HasDerivAt
      (fun τ ↦ Real.log (eGeodesicProduct m S τ x) + eGeodesicPotential m S τ)
      (eTangent m (impliedMeasure m S) x) t := by
  have : NeZero m := ⟨fun hm ↦ by simp [hm] at hS_price⟩
  filter_upwards [hS_pos, llr_impliedMeasure_ae hS_pos hS_int hS_price] with x hx h_llr
  rw [eTangent_apply, h_llr]
  exact hasDerivAt_log_eGeodesicProduct_add_potential m hS_pos ht hx

/-- Almost-everywhere derivative identity
`d/dτ (ln(eGeodesicProduct m S τ x) + eGeodesicPotential m S τ) = eTangent m (impliedMeasure m S) x`
characterizing the `e`-geodesic tangent vector. -/
theorem deriv_log_eGeodesicProduct_add_potential_ae (m : Measure Ω) [SigmaFinite m]
    {S : Ω → ℝ} (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1) {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m)) :
    ∀ᵐ x ∂m, deriv (fun τ ↦ Real.log (eGeodesicProduct m S τ x) + eGeodesicPotential m S τ) t =
      eTangent m (impliedMeasure m S) x :=
  (hasDerivAt_log_eGeodesicProduct_add_potential_ae m hS_pos hS_int hS_price ht).mono
    fun _ hx ↦ hx.deriv

/-- Dual inner product `⟨p, q | p, r⟩` between `m`-tangent `q - p` and `e`-tangent `ln(r / p)`. -/
noncomputable def dualInner (p q r : Measure Ω) : ℝ :=
  ∫ x, eTangent p r x ∂q - ∫ x, eTangent p r x ∂p

/-- Definitional unfolding of `dualInner`. -/
theorem dualInner_def (p q r : Measure Ω) :
    dualInner p q r = ∫ x, eTangent p r x ∂q - ∫ x, eTangent p r x ∂p := rfl

/-- Integral-difference evaluation formula for `dualInner`. -/
@[simp, grind =]
theorem dualInner_apply (p q r : Measure Ω) :
    dualInner p q r = ∫ x, MeasureTheory.llr r p x ∂q - ∫ x, MeasureTheory.llr r p x ∂p :=
  rfl

/-- Vector-measure integral representation of `dualInner p q r` against the signed measure
`mTangent p q`. -/
theorem dualInner_eq_integral_mTangent (p q r : Measure Ω)
    [IsFiniteMeasure p] [IsFiniteMeasure q]
    (hp : Integrable (eTangent p r) p) (hq : Integrable (eTangent p r) q) :
    dualInner p q r = ∫ᵛ x, eTangent p r x ∂•(mTangent p q) := by
  have h_flip : (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip =
      ContinuousLinearMap.lsmul ℝ ℝ :=
    ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a
  have hq' : q.toSignedMeasure.Integrable (eTangent p r) := by
    simpa [VectorMeasure.Integrable] using hq
  have hp' : p.toSignedMeasure.Integrable (eTangent p r) := by
    simpa [VectorMeasure.Integrable] using hp
  rw [← h_flip, mTangent_def, VectorMeasure.integral_sub_vectorMeasure hq' hp',
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure, dualInner_def]

/-- Specific risk equals the dual inner product `⟨m, β_F | m, β_S⟩`. -/
theorem dualInner_eq_specificRisk (m : Measure Ω) [SigmaFinite m] (F : Ω → ℝ)
    {S : Ω → ℝ} (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1) :
    dualInner m (impliedMeasure m F) (impliedMeasure m S) = specificRisk m S F := by
  have h_llr : llr (impliedMeasure m S) m =ᵐ[m] fun x ↦ Real.log (S x) :=
    llr_impliedMeasure_ae hS_pos hS_int hS_price
  have h_llr_F : llr (impliedMeasure m S) m =ᵐ[impliedMeasure m F] fun x ↦ Real.log (S x) :=
    impliedMeasure_absolutelyContinuous m F h_llr
  rw [dualInner_def, specificRisk_def, distRisk_def]
  simp_rw [eTangent_apply]
  rw [integral_congr_ae h_llr_F, integral_congr_ae h_llr]

end DualTangents

/-! ### 4. Exposure Along the Risk Geodesic -/

section ExposureAlongGeodesic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Along the `e`-geodesic, the derivative of risk exposure equals the tilted variance of `ln S`. -/
theorem hasDerivAt_distRisk_eGeodesic (m : Measure Ω) (S : Ω → ℝ) {t : ℝ}
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m)) :
    HasDerivAt (fun τ ↦ distRisk m S (eGeodesic m S τ))
      (ProbabilityTheory.variance (fun x ↦ Real.log (S x)) (eGeodesic m S t)) t := by
  set X : Ω → ℝ := fun x ↦ Real.log (S x)
  have hd_cgf : HasDerivAt (deriv (ProbabilityTheory.cgf X m))
      (iteratedDeriv 2 (ProbabilityTheory.cgf X m) t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (ProbabilityTheory.analyticAt_cgf ht).deriv.differentiableAt.hasDerivAt
  have hd_sub : HasDerivAt (fun τ ↦ deriv (ProbabilityTheory.cgf X m) τ - ∫ x, X x ∂m)
      (ProbabilityTheory.variance X (eGeodesic m S t)) t := by
    rw [eGeodesic_def, ProbabilityTheory.variance_tilted_mul ht]
    exact hd_cgf.sub_const (∫ x, X x ∂m)
  refine hd_sub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.eventually_mem ht] with τ hτ
  rw [distRisk_apply, eGeodesic_def, ProbabilityTheory.integral_tilted_mul_self hτ]

/-- Risk exposure along the `e`-geodesic equals the interval integral of the tilted variance. -/
theorem distRisk_eGeodesic_eq_intervalIntegral_variance (m : Measure Ω) [IsProbabilityMeasure m]
    (S : Ω → ℝ) {t : ℝ}
    (ht : Set.uIcc 0 t ⊆
      interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m)) :
    distRisk m S (eGeodesic m S t) =
      ∫ τ in (0 : ℝ)..t,
        ProbabilityTheory.variance (fun x ↦ Real.log (S x)) (eGeodesic m S τ) := by
  set X : Ω → ℝ := fun x ↦ Real.log (S x)
  have h_deriv : ∀ τ ∈ Set.uIcc 0 t,
      HasDerivAt (fun u ↦ distRisk m S (eGeodesic m S u))
        (ProbabilityTheory.variance X (eGeodesic m S τ)) τ :=
    fun τ hτ ↦ hasDerivAt_distRisk_eGeodesic m S (ht hτ)
  have h_cont : ContinuousOn (fun τ ↦ ProbabilityTheory.variance X (eGeodesic m S τ))
      (Set.uIcc 0 t) := by
    have h_an : ContinuousOn (iteratedDeriv 2 (ProbabilityTheory.cgf X m))
        (interior (ProbabilityTheory.integrableExpSet X m)) := by
      rw [iteratedDeriv_eq_iterate]
      exact (ProbabilityTheory.analyticOnNhd_cgf.iterated_deriv 2).continuousOn
    exact (h_an.mono ht).congr fun τ hτ ↦ ProbabilityTheory.variance_tilted_mul (ht hτ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_cont.intervalIntegrable,
    eGeodesic_zero, distRisk_self, sub_zero]

/-- Monotonicity of distributional risk along `eGeodesic m S` on the interior of the exponential
integrability domain of `ln S`. -/
theorem monotoneOn_distRisk_eGeodesic (m : Measure Ω) (S : Ω → ℝ) :
    MonotoneOn (fun τ ↦ distRisk m S (eGeodesic m S τ))
      (interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m)) := by
  have h_conv : Convex ℝ (interior (ProbabilityTheory.integrableExpSet
      (fun x ↦ Real.log (S x)) m)) :=
    (ProbabilityTheory.convex_integrableExpSet :
      Convex ℝ (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m)).interior
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun τ ↦ ProbabilityTheory.variance (fun x ↦ Real.log (S x)) (eGeodesic m S τ))
    h_conv ?_ ?_ ?_
  · exact fun τ hτ ↦ (hasDerivAt_distRisk_eGeodesic m S hτ).continuousAt.continuousWithinAt
  · exact fun τ hτ ↦ (hasDerivAt_distRisk_eGeodesic m S (interior_subset hτ)).hasDerivWithinAt
  · exact fun τ _ ↦ ProbabilityTheory.variance_nonneg _ _

/-- Strict monotonicity of distributional risk along `eGeodesic m S` when `ln S` is not `m`-a.e.
constant. -/
theorem strictMonoOn_distRisk_eGeodesic (m : Measure Ω) [NeZero m] {S : Ω → ℝ}
    (h_not_const : ¬ ∃ c : ℝ, (fun x ↦ Real.log (S x)) =ᵐ[m] fun _ ↦ c) :
    StrictMonoOn (fun τ ↦ distRisk m S (eGeodesic m S τ))
      (interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m)) := by
  set X : Ω → ℝ := fun x ↦ Real.log (S x)
  set I := interior (ProbabilityTheory.integrableExpSet X m)
  have h_conv : Convex ℝ I :=
    (ProbabilityTheory.convex_integrableExpSet :
      Convex ℝ (ProbabilityTheory.integrableExpSet X m)).interior
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun τ ↦ ProbabilityTheory.variance X (eGeodesic m S τ)) h_conv ?_ ?_ ?_
  · exact fun τ hτ ↦ (hasDerivAt_distRisk_eGeodesic m S hτ).continuousAt.continuousWithinAt
  · exact fun τ hτ ↦ (hasDerivAt_distRisk_eGeodesic m S (interior_subset hτ)).hasDerivWithinAt
  · intro τ hτ
    have hτ' : τ ∈ I := interior_subset hτ
    have h_exp : Integrable (fun x ↦ Real.exp (τ * X x)) m := interior_subset hτ'
    have h_prob : IsProbabilityMeasure (eGeodesic m S τ) := isProbabilityMeasure_eGeodesic m h_exp
    have h_memLp : MemLp X 2 (eGeodesic m S τ) := ProbabilityTheory.memLp_tilted_mul hτ' 2
    refine lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) fun h_zero ↦ h_not_const ?_
    have h_ae_tilted : ∀ᵐ x ∂(eGeodesic m S τ), X x = ∫ y, X y ∂(eGeodesic m S τ) :=
      ProbabilityTheory.ae_eq_integral_of_variance_eq_zero h_memLp h_zero.symm
    exact ⟨∫ y, X y ∂(eGeodesic m S τ), absolutelyContinuous_tilted h_exp h_ae_tilted⟩

/-- For `t > 0` and non-constant `ln S`, `eGeodesic m S t` carries strictly positive distributional
risk relative to `m`. -/
theorem distRisk_eGeodesic_pos_of_pos (m : Measure Ω) [IsProbabilityMeasure m] {S : Ω → ℝ}
    (h_not_const : ¬ ∃ c : ℝ, (fun x ↦ Real.log (S x)) =ᵐ[m] fun _ ↦ c) {t : ℝ}
    (h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (ht_pos : 0 < t) :
    0 < distRisk m S (eGeodesic m S t) := by
  simpa [eGeodesic_zero] using
    strictMonoOn_distRisk_eGeodesic m h_not_const h0 ht ht_pos

/-- For `t < 0` and non-constant `ln S`, `eGeodesic m S t` carries strictly negative distributional
risk relative to `m`. -/
theorem distRisk_eGeodesic_neg_of_neg (m : Measure Ω) [IsProbabilityMeasure m] {S : Ω → ℝ}
    (h_not_const : ¬ ∃ c : ℝ, (fun x ↦ Real.log (S x)) =ᵐ[m] fun _ ↦ c) {t : ℝ}
    (h0 : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (ht : t ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (ht_neg : t < 0) :
    distRisk m S (eGeodesic m S t) < 0 := by
  simpa [eGeodesic_zero] using
    strictMonoOn_distRisk_eGeodesic m h_not_const ht h0 ht_neg

/-- Existence and uniqueness of the `e`-geodesic parameter `t` achieving any target risk `r`
bracketed on `[a, b]`. -/
theorem existsUnique_eGeodesic_distRisk_eq (m : Measure Ω) [NeZero m] {S : Ω → ℝ}
    (h_not_const : ¬ ∃ c : ℝ, (fun x ↦ Real.log (S x)) =ᵐ[m] fun _ ↦ c)
    {a b r : ℝ} (hab : a ≤ b)
    (h_sub : Set.Icc a b ⊆
      interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (ha : distRisk m S (eGeodesic m S a) ≤ r)
    (hb : r ≤ distRisk m S (eGeodesic m S b)) :
    ∃! t ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m),
      distRisk m S (eGeodesic m S t) = r := by
  have h_cont : ContinuousOn (fun t ↦ distRisk m S (eGeodesic m S t)) (Set.Icc a b) :=
    fun t ht ↦ (hasDerivAt_distRisk_eGeodesic m S (h_sub ht)).continuousAt.continuousWithinAt
  obtain ⟨t, ht_icc, ht_eq⟩ := intermediate_value_Icc hab h_cont ⟨ha, hb⟩
  refine ⟨t, ⟨h_sub ht_icc, ht_eq⟩, fun t' ⟨ht', ht'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_distRisk_eGeodesic m h_not_const).injOn ht' (h_sub ht_icc)
    (ht'_eq.trans ht_eq.symm)

end ExposureAlongGeodesic

/-! ### 5. Iso-Risk Foliation, `m`-Flatness, Orthogonality, and Unique KL/`e`-Projection -/

section IsoRiskFoliation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Iso-risk surface `Ω_r` of probability measures `β ≪ m` with `distRisk m S β = r`. -/
def isoRiskSurface (m : Measure Ω) (S : Ω → ℝ) (r : ℝ) : Set (Measure Ω) :=
  {β : Measure Ω | IsProbabilityMeasure β ∧ β ≪ m ∧
    Integrable (fun x ↦ Real.log (S x)) β ∧ distRisk m S β = r}

/-- Definitional unfolding of `isoRiskSurface`. -/
theorem isoRiskSurface_def (m : Measure Ω) (S : Ω → ℝ) (r : ℝ) :
    isoRiskSurface m S r =
      {β : Measure Ω | IsProbabilityMeasure β ∧ β ≪ m ∧
        Integrable (fun x ↦ Real.log (S x)) β ∧ distRisk m S β = r} := rfl

/-- Membership characterization for `isoRiskSurface`. -/
@[simp, grind =]
theorem mem_isoRiskSurface_iff (m : Measure Ω) (S : Ω → ℝ) (r : ℝ) (β : Measure Ω) :
    β ∈ isoRiskSurface m S r ↔
      IsProbabilityMeasure β ∧ β ≪ m ∧
        Integrable (fun x ↦ Real.log (S x)) β ∧ distRisk m S β = r := Iff.rfl

/-- Joint iso-risk surface defined by multiple risk constraints `distRisk m (S i) β = r i`. -/
def jointIsoRiskSurface {ι : Type*} (m : Measure Ω) (S : ι → Ω → ℝ) (r : ι → ℝ) :
    Set (Measure Ω) :=
  {β : Measure Ω | IsProbabilityMeasure β ∧ β ≪ m ∧
    (∀ i, Integrable (fun x ↦ Real.log (S i x)) β) ∧ ∀ i, distRisk m (S i) β = r i}

/-- Definitional unfolding of `jointIsoRiskSurface`. -/
theorem jointIsoRiskSurface_def {ι : Type*} (m : Measure Ω) (S : ι → Ω → ℝ) (r : ι → ℝ) :
    jointIsoRiskSurface m S r =
      {β : Measure Ω | IsProbabilityMeasure β ∧ β ≪ m ∧
        (∀ i, Integrable (fun x ↦ Real.log (S i x)) β) ∧
          ∀ i, distRisk m (S i) β = r i} := rfl

/-- Membership characterization for `jointIsoRiskSurface`. -/
@[simp, grind =]
theorem mem_jointIsoRiskSurface_iff {ι : Type*} (m : Measure Ω) (S : ι → Ω → ℝ)
    (r : ι → ℝ) (β : Measure Ω) :
    β ∈ jointIsoRiskSurface m S r ↔
      IsProbabilityMeasure β ∧ β ≪ m ∧
        (∀ i, Integrable (fun x ↦ Real.log (S i x)) β) ∧
          ∀ i, distRisk m (S i) β = r i := Iff.rfl

private lemma distRisk_mGeodesic_eq (m : Measure Ω) (S : Ω → ℝ) {p q : Measure Ω}
    {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp_int : Integrable (fun x ↦ Real.log (S x)) p)
    (hq_int : Integrable (fun x ↦ Real.log (S x)) q)
    (hp_risk : distRisk m S p = r) (hq_risk : distRisk m S q = r) :
    Integrable (fun x ↦ Real.log (S x)) (mGeodesic p q t) ∧
      distRisk m S (mGeodesic p q t) = r := by
  have h_int : Integrable (fun x ↦ Real.log (S x)) (mGeodesic p q t) :=
    (hp_int.smul_measure (by simp)).add_measure (hq_int.smul_measure (by simp))
  refine ⟨h_int, ?_⟩
  rw [distRisk_apply, integral_mGeodesic p q ht0 ht1 hp_int hq_int]
  rw [distRisk_apply] at hp_risk hq_risk
  have hp' : ∫ x, Real.log (S x) ∂p = r + ∫ x, Real.log (S x) ∂m := eq_add_of_sub_eq hp_risk
  have hq' : ∫ x, Real.log (S x) ∂q = r + ∫ x, Real.log (S x) ∂m := eq_add_of_sub_eq hq_risk
  rw [hp', hq']
  ring

/-- Iso-risk surfaces are `m`-flat: any `m`-geodesic segment joining two points of
`isoRiskSurface m S r` lies entirely in `isoRiskSurface m S r`. -/
theorem mGeodesic_mem_isoRiskSurface (m : Measure Ω) (S : Ω → ℝ) (r : ℝ)
    {p q : Measure Ω} (hp : p ∈ isoRiskSurface m S r) (hq : q ∈ isoRiskSurface m S r)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mGeodesic p q t ∈ isoRiskSurface m S r := by
  rcases hp with ⟨hp_prob, hp_ac, hp_int, hp_risk⟩
  rcases hq with ⟨hq_prob, hq_ac, hq_int, hq_risk⟩
  obtain ⟨h_int, h_risk⟩ := distRisk_mGeodesic_eq m S ht0 ht1 hp_int hq_int hp_risk hq_risk
  exact ⟨isProbabilityMeasure_mGeodesic p q ht0 ht1,
    mGeodesic_absolutelyContinuous hp_ac hq_ac t, h_int, h_risk⟩

/-- Joint iso-risk surfaces are `m`-flat. -/
theorem mGeodesic_mem_jointIsoRiskSurface {ι : Type*} (m : Measure Ω) (S : ι → Ω → ℝ)
    (r : ι → ℝ) {p q : Measure Ω} (hp : p ∈ jointIsoRiskSurface m S r)
    (hq : q ∈ jointIsoRiskSurface m S r) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mGeodesic p q t ∈ jointIsoRiskSurface m S r := by
  rcases hp with ⟨hp_prob, hp_ac, hp_int, hp_risk⟩
  rcases hq with ⟨hq_prob, hq_ac, hq_int, hq_risk⟩
  exact ⟨isProbabilityMeasure_mGeodesic p q ht0 ht1,
    mGeodesic_absolutelyContinuous hp_ac hq_ac t,
    fun i ↦ (distRisk_mGeodesic_eq m (S i) ht0 ht1 (hp_int i) (hq_int i)
      (hp_risk i) (hq_risk i)).1,
    fun i ↦ (distRisk_mGeodesic_eq m (S i) ht0 ht1 (hp_int i) (hq_int i)
      (hp_risk i) (hq_risk i)).2⟩

/-- Right-angle intersection of the `e`-geodesic and an iso-risk surface: both dual inner
products `⟨β_{t_r}, β_F | β_{t_r}, β_S⟩` and `⟨β_{t_r}, β_F | β_{t_r}, m⟩` vanish. -/
theorem dualInner_eGeodesic_isoRisk_eq_zero (m : Measure Ω) [IsProbabilityMeasure m]
    {S : Ω → ℝ} (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1) {t_r r : ℝ}
    (ht_r : t_r ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (hr : distRisk m S (eGeodesic m S t_r) = r)
    {β_F : Measure Ω} (hβ_F : β_F ∈ isoRiskSurface m S r) :
    dualInner (eGeodesic m S t_r) β_F (impliedMeasure m S) = 0 ∧
      dualInner (eGeodesic m S t_r) β_F m = 0 := by
  set X : Ω → ℝ := fun x ↦ Real.log (S x)
  set π := eGeodesic m S t_r
  set β_S := impliedMeasure m S
  set ψ := Real.log (∫ z, Real.exp (t_r * X z) ∂m)
  have h_exp : Integrable (fun x ↦ Real.exp (t_r * X x)) m := interior_subset ht_r
  rcases hβ_F with ⟨hβ_F_prob, hβ_F_ac, hβ_F_int, hβ_F_risk⟩
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_eGeodesic m h_exp
  have hβ_S_prob : IsProbabilityMeasure β_S :=
    isProbabilityMeasure_impliedMeasure m (hS_pos.mono fun _ hx ↦ hx.le)
      (by rw [hS_price]; exact zero_lt_one)
  have hπ_ac : π ≪ m := eGeodesic_absolutelyContinuous m S t_r
  have hmπ_ac : m ≪ π := absolutelyContinuous_tilted h_exp
  have hπ_int : Integrable X π := (ProbabilityTheory.memLp_tilted_mul ht_r 1).integrable le_rfl
  have h_int_eq : ∫ x, X x ∂β_F = ∫ x, X x ∂π := by
    have h := hβ_F_risk.trans hr.symm
    rw [distRisk_apply, distRisk_apply, sub_left_inj] at h
    exact h
  have h_llr_mπ_m : llr m π =ᵐ[m] fun x ↦ -t_r * X x + ψ := by
    have h_neg : -llr π m =ᵐ[m] llr m π := hmπ_ac (neg_llr hπ_ac)
    have h_log : llr π m =ᵐ[m] fun x ↦ t_r * X x - ψ := log_rnDeriv_tilted_left_self h_exp
    filter_upwards [h_neg, h_log] with x hx1 hx2
    rw [Pi.neg_apply] at hx1
    linarith
  have hmβ_S : m ≪ β_S := ae_ac_impliedMeasure_of_pos hS_pos hS_int hS_price
  have h_llr_Sπ_m : llr β_S π =ᵐ[m] fun x ↦ (1 - t_r) * X x + ψ := by
    have h_tilt : llr β_S π =ᵐ[β_S] fun x ↦ -(t_r * X x) + ψ + llr β_S m x :=
      llr_tilted_right (impliedMeasure_absolutelyContinuous m S) h_exp
    have h1 := hmβ_S h_tilt
    have h2 := llr_impliedMeasure_ae hS_pos hS_int hS_price
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
    ring
  refine ⟨?_, ?_⟩
  · rw [dualInner_def]
    simp_rw [eTangent_apply]
    rw [integral_congr_ae (hβ_F_ac h_llr_Sπ_m), integral_congr_ae (hπ_ac h_llr_Sπ_m)]
    exact integral_affine_sub_eq_zero hβ_F_int hπ_int h_int_eq (1 - t_r) ψ
  · rw [dualInner_def]
    simp_rw [eTangent_apply]
    rw [integral_congr_ae (hβ_F_ac h_llr_mπ_m), integral_congr_ae (hπ_ac h_llr_mπ_m)]
    exact integral_affine_sub_eq_zero hβ_F_int hπ_int h_int_eq (-t_r) ψ

/-- Dual inner-product equality `⟨β_{t_r}, β_F | β_{t_r}, β_S⟩ = ⟨β_{t_r}, β_F | β_{t_r}, m⟩`
along the iso-risk surface. -/
theorem dualInner_eGeodesic_isoRisk_eq (m : Measure Ω) [IsProbabilityMeasure m]
    {S : Ω → ℝ} (hS_pos : ∀ᵐ x ∂m, 0 < S x) (hS_int : Integrable S m)
    (hS_price : price m S = 1) {t_r r : ℝ}
    (ht_r : t_r ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (hr : distRisk m S (eGeodesic m S t_r) = r)
    {β_F : Measure Ω} (hβ_F : β_F ∈ isoRiskSurface m S r) :
    dualInner (eGeodesic m S t_r) β_F (impliedMeasure m S) =
      dualInner (eGeodesic m S t_r) β_F m := by
  obtain ⟨h1, h2⟩ := dualInner_eGeodesic_isoRisk_eq_zero m hS_pos hS_int hS_price ht_r hr hβ_F
  exact h1.trans h2.symm

/-- Csiszár's Pythagorean identity for the `e`-projection onto an iso-risk surface:
`D(β || m) = D(β || β_{t_r}) + D(β_{t_r} || m)`. -/
theorem klDiv_pythagorean_isoRisk (m : Measure Ω) [IsProbabilityMeasure m] (S : Ω → ℝ)
    {t_r r : ℝ}
    (ht_r : t_r ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (hr : distRisk m S (eGeodesic m S t_r) = r)
    {β : Measure Ω} (hβ : β ∈ isoRiskSurface m S r) :
    klDiv β m = klDiv β (eGeodesic m S t_r) + klDiv (eGeodesic m S t_r) m := by
  rcases hβ with ⟨hβ_prob, hβ_ac, hβ_int, hβ_risk⟩
  have h_exp : Integrable (fun x ↦ Real.exp (t_r * Real.log (S x))) m := interior_subset ht_r
  have hπ_int : Integrable (fun x ↦ Real.log (S x)) (eGeodesic m S t_r) :=
    (ProbabilityTheory.memLp_tilted_mul ht_r 1).integrable le_rfl
  have h_eq : ∫ x, Real.log (S x) ∂β = ∫ x, Real.log (S x) ∂(eGeodesic m S t_r) := by
    have h := hβ_risk.trans hr.symm
    rw [distRisk_apply, distRisk_apply, sub_left_inj] at h
    exact h
  exact (klDiv_tilted_le_of_integral_eq m β hβ_ac hβ_int hπ_int h_exp h_eq).1

/-- Minimum Kullback–Leibler divergence characterization of the `e`-projection onto an iso-risk
surface: `D(β_{t_r} || m) ≤ D(β || m)` for all `β ∈ isoRiskSurface m S r`. -/
theorem klDiv_eGeodesic_le_of_mem_isoRiskSurface (m : Measure Ω) [IsProbabilityMeasure m]
    (S : Ω → ℝ) {t_r r : ℝ}
    (ht_r : t_r ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (hr : distRisk m S (eGeodesic m S t_r) = r)
    {β : Measure Ω} (hβ : β ∈ isoRiskSurface m S r) :
    klDiv (eGeodesic m S t_r) m ≤ klDiv β m := by
  rw [klDiv_pythagorean_isoRisk m S ht_r hr hβ]
  exact le_add_self

/-- Uniqueness of the `e`-projection onto an iso-risk surface: any `β ∈ isoRiskSurface m S r`
achieving `D(β || m) = D(β_{t_r} || m)` equals `eGeodesic m S t_r`. -/
theorem eq_eGeodesic_of_klDiv_eq_of_mem_isoRiskSurface (m : Measure Ω) [IsProbabilityMeasure m]
    (S : Ω → ℝ) {t_r r : ℝ}
    (ht_r : t_r ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (hr : distRisk m S (eGeodesic m S t_r) = r)
    {β : Measure Ω} (hβ : β ∈ isoRiskSurface m S r)
    (h_eq : klDiv β m = klDiv (eGeodesic m S t_r) m) :
    β = eGeodesic m S t_r := by
  set π := eGeodesic m S t_r
  have h_exp : Integrable (fun x ↦ Real.exp (t_r * Real.log (S x))) m := interior_subset ht_r
  have hβ_prob : IsProbabilityMeasure β := hβ.1
  have hπ_prob : IsProbabilityMeasure π := isProbabilityMeasure_eGeodesic m h_exp
  have hπ_ac : π ≪ m := eGeodesic_absolutelyContinuous m S t_r
  have hπ_int : Integrable (fun x ↦ Real.log (S x)) π :=
    (ProbabilityTheory.memLp_tilted_mul ht_r 1).integrable le_rfl
  have h_llr_ae : llr π m =ᵐ[m]
      fun x ↦ t_r * Real.log (S x) - Real.log (∫ z, Real.exp (t_r * Real.log (S z)) ∂m) :=
    log_rnDeriv_tilted_left_self h_exp
  have h_llr_π : Integrable (llr π m) π := by
    rw [integrable_congr (hπ_ac.ae_eq h_llr_ae)]
    exact (hπ_int.const_mul t_r).sub (integrable_const _)
  have h_ne_top : klDiv π m ≠ ⊤ := klDiv_ne_top hπ_ac h_llr_π
  have h_pyth : klDiv π m = klDiv β π + klDiv π m := by
    simpa only [π, h_eq] using klDiv_pythagorean_isoRisk m S ht_r hr hβ
  have h_kl_zero : klDiv β π = 0 :=
    (ENNReal.add_left_inj h_ne_top).mp (h_pyth.symm.trans (zero_add (klDiv π m)).symm)
  exact klDiv_eq_zero_iff.mp h_kl_zero

/-- KL optimality in payoff form: among nonnegative unit-price payoffs `H` with specific risk `r`,
the `e`-geodesic power payoff `eGeodesicProduct m S t_r` minimizes `D(β_H || m)`. -/
theorem klDiv_impliedMeasure_eGeodesicProduct_le (m : Measure Ω) [IsProbabilityMeasure m]
    {S H : Ω → ℝ} (hS_pos : ∀ᵐ x ∂m, 0 < S x) {t_r r : ℝ}
    (ht_r : t_r ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (hr : distRisk m S (eGeodesic m S t_r) = r)
    (hH_nn : ∀ᵐ x ∂m, 0 ≤ H x) (hH_int : Integrable H m) (hH_price : price m H = 1)
    (hH_risk : specificRisk m S H = r)
    (hH_log : Integrable (fun x ↦ Real.log (S x)) (impliedMeasure m H)) :
    klDiv (impliedMeasure m (eGeodesicProduct m S t_r)) m ≤ klDiv (impliedMeasure m H) m := by
  have h_exp : Integrable (fun y ↦ Real.exp (t_r * Real.log (S y))) m := interior_subset ht_r
  have h_ae : (fun y ↦ Real.exp (t_r * Real.log (S y))) =ᵐ[m] fun y ↦ (S y) ^ t_r := by
    filter_upwards [hS_pos] with y hy
    rw [mul_comm, ← Real.rpow_def_of_pos hy t_r]
  have h_int : Integrable (fun y ↦ (S y) ^ t_r) m := h_exp.congr h_ae
  have hH_prob : IsProbabilityMeasure (impliedMeasure m H) := by
    refine ⟨?_⟩
    rw [impliedMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hH_int.div_const _)
        (hH_nn.mono fun _ hx ↦ div_nonneg hx (hH_price ▸ zero_le_one)),
      integral_div, ← price_def, hH_price, div_one, ENNReal.ofReal_one]
  rw [impliedMeasure_eGeodesicProduct m hS_pos h_int]
  refine klDiv_eGeodesic_le_of_mem_isoRiskSurface m S ht_r hr ?_
  exact ⟨hH_prob, impliedMeasure_absolutelyContinuous m H, hH_log, hH_risk⟩

/-- Any `e`-geodesic point `eGeodesic m S t_r` with `t_r` in the interior of the exponential
integrability set and `distRisk m S (eGeodesic m S t_r) = r` lies on `isoRiskSurface m S r`. -/
theorem eGeodesic_mem_isoRiskSurface (m : Measure Ω) [IsProbabilityMeasure m] (S : Ω → ℝ)
    {t_r r : ℝ}
    (ht_r : t_r ∈ interior (ProbabilityTheory.integrableExpSet (fun x ↦ Real.log (S x)) m))
    (hr : distRisk m S (eGeodesic m S t_r) = r) :
    eGeodesic m S t_r ∈ isoRiskSurface m S r := by
  have h_exp : Integrable (fun x ↦ Real.exp (t_r * Real.log (S x))) m := interior_subset ht_r
  exact ⟨isProbabilityMeasure_eGeodesic m h_exp, eGeodesic_absolutelyContinuous m S t_r,
    (ProbabilityTheory.memLp_tilted_mul ht_r 1).integrable le_rfl, hr⟩

/-- For a nonempty index family, the joint iso-risk surface equals the intersection of the
individual iso-risk surfaces. -/
theorem jointIsoRiskSurface_eq_iInter {ι : Type*} [Nonempty ι] (m : Measure Ω)
    (S : ι → Ω → ℝ) (r : ι → ℝ) :
    jointIsoRiskSurface m S r = ⋂ i, isoRiskSurface m (S i) (r i) := by
  ext β
  simp only [mem_jointIsoRiskSurface_iff, Set.mem_iInter, mem_isoRiskSurface_iff]
  constructor
  · rintro ⟨h_prob, h_ac, h_int, h_risk⟩ i
    exact ⟨h_prob, h_ac, h_int i, h_risk i⟩
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨(h i₀).1, (h i₀).2.1, fun i ↦ (h i).2.2.1, fun i ↦ (h i).2.2.2⟩

/-- Midpoint parallelogram identity for Kullback–Leibler and Jensen–Shannon divergences:
`2⁻¹ D(β₁ || m) + 2⁻¹ D(β₂ || m) = D(mGeodesic β₁ β₂ (1 / 2) || m) + JS(β₁, β₂)`. -/
theorem klDiv_midpoint_add_jensenShannonDiv (β₁ β₂ m : Measure Ω)
    [IsProbabilityMeasure β₁] [IsProbabilityMeasure β₂] [IsProbabilityMeasure m]
    (h₁ : klDiv β₁ m ≠ ⊤) (h₂ : klDiv β₂ m ≠ ⊤) :
    ((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₁ m + ((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₂ m =
      klDiv (mGeodesic β₁ β₂ (1 / 2)) m + InformationTheory.jensenShannonDiv β₁ β₂ := by
  set β_mid : Measure Ω := mGeodesic β₁ β₂ (1 / 2)
  have h_half : ENNReal.ofReal (1 / 2 : ℝ) = ((2⁻¹ : NNReal) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num
  have h_one_sub : ENNReal.ofReal (1 - (1 / 2 : ℝ)) = ((2⁻¹ : NNReal) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    norm_num
  have h_mid_eq' : β_mid = ((2⁻¹ : NNReal) : ℝ≥0∞) • β₁ + ((2⁻¹ : NNReal) : ℝ≥0∞) • β₂ := by
    rw [show β_mid = mGeodesic β₁ β₂ (1 / 2) from rfl, mGeodesic_def, h_one_sub, h_half]
  have h_mid_eq : β_mid = (2⁻¹ : NNReal) • β₁ + (2⁻¹ : NNReal) • β₂ := by
    rw [h_mid_eq', Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  have hβ_mid_prob : IsProbabilityMeasure β_mid :=
    isProbabilityMeasure_mGeodesic β₁ β₂ (by norm_num) (by norm_num)
  obtain ⟨h₁_ac, h₁_llr⟩ := klDiv_ne_top_iff.mp h₁
  obtain ⟨h₂_ac, h₂_llr⟩ := klDiv_ne_top_iff.mp h₂
  have h_mid_ac : β_mid ≪ m := mGeodesic_absolutelyContinuous h₁_ac h₂_ac (1 / 2)
  have h2inv_ne : ((2⁻¹ : NNReal) : ℝ≥0∞) ≠ 0 := by norm_num
  have h₁_mid_ac : β₁ ≪ β_mid := by
    intro s hs
    rw [h_mid_eq, add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
      add_eq_zero] at hs
    exact (mul_eq_zero.mp hs.1).resolve_left h2inv_ne
  have h₂_mid_ac : β₂ ≪ β_mid := by
    intro s hs
    rw [h_mid_eq, add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply,
      add_eq_zero] at hs
    exact (mul_eq_zero.mp hs.2).resolve_left h2inv_ne
  have h_js_ne_top : InformationTheory.jensenShannonDiv β₁ β₂ ≠ ⊤ :=
    InformationTheory.jensenShannonDiv_ne_top
  rw [InformationTheory.jensenShannonDiv_def, ← h_mid_eq] at h_js_ne_top
  obtain ⟨h_js₁, h_js₂⟩ := ENNReal.add_ne_top.mp h_js_ne_top
  have h₁_mid_fin : klDiv β₁ β_mid ≠ ⊤ := fun htop ↦ by simp [htop] at h_js₁
  have h₂_mid_fin : klDiv β₂ β_mid ≠ ⊤ := fun htop ↦ by simp [htop] at h_js₂
  have h₁_mid_llr : Integrable (llr β₁ β_mid) β₁ := (klDiv_ne_top_iff.mp h₁_mid_fin).2
  have h₂_mid_llr : Integrable (llr β₂ β_mid) β₂ := (klDiv_ne_top_iff.mp h₂_mid_fin).2
  have h_chain₁ : llr β₁ β_mid + llr β_mid m =ᵐ[β₁] llr β₁ m :=
    TauCeti.llr_add_llr h₁_mid_ac h₁_ac
  have h_chain₂ : llr β₂ β_mid + llr β_mid m =ᵐ[β₂] llr β₂ m :=
    TauCeti.llr_add_llr h₂_mid_ac h₂_ac
  have h_mid_int₁ : Integrable (llr β_mid m) β₁ := by
    refine (h₁_llr.sub h₁_mid_llr).congr ?_
    filter_upwards [h_chain₁] with x hx
    rw [Pi.sub_apply, ← hx, Pi.add_apply]
    ring
  have h_mid_int₂ : Integrable (llr β_mid m) β₂ := by
    refine (h₂_llr.sub h₂_mid_llr).congr ?_
    filter_upwards [h_chain₂] with x hx
    rw [Pi.sub_apply, ← hx, Pi.add_apply]
    ring
  have h_mid_int : Integrable (llr β_mid m) β_mid := by
    have h_sum : Integrable (llr β_mid m)
        (((2⁻¹ : NNReal) : ℝ≥0∞) • β₁ + ((2⁻¹ : NNReal) : ℝ≥0∞) • β₂) :=
      (h_mid_int₁.smul_measure ENNReal.coe_ne_top).add_measure
        (h_mid_int₂.smul_measure ENNReal.coe_ne_top)
    rwa [← h_mid_eq'] at h_sum
  have h_mid_fin : klDiv β_mid m ≠ ⊤ := klDiv_ne_top h_mid_ac h_mid_int
  have h_toReal_eq :
      (((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₁ m + ((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₂ m).toReal =
        (klDiv β_mid m + InformationTheory.jensenShannonDiv β₁ β₂).toReal := by
    have h_mul₁ : ((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₁ m ≠ ⊤ := ENNReal.mul_ne_top (by simp) h₁
    have h_mul₂ : ((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₂ m ≠ ⊤ := ENNReal.mul_ne_top (by simp) h₂
    have h_js_ne : InformationTheory.jensenShannonDiv β₁ β₂ ≠ ⊤ :=
      InformationTheory.jensenShannonDiv_ne_top
    rw [ENNReal.toReal_add h_mul₁ h_mul₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_add h_mid_fin h_js_ne, InformationTheory.jensenShannonDiv_def, ← h_mid_eq,
      ENNReal.toReal_add h_js₁ h_js₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal]
    rw [toReal_klDiv_of_measure_eq h₁_ac (by simp),
      toReal_klDiv_of_measure_eq h₂_ac (by simp),
      toReal_klDiv_of_measure_eq h_mid_ac (by simp),
      toReal_klDiv_of_measure_eq h₁_mid_ac (by simp),
      toReal_klDiv_of_measure_eq h₂_mid_ac (by simp),
      integral_mGeodesic β₁ β₂ (by norm_num) (by norm_num) h_mid_int₁ h_mid_int₂]
    have hi₁ : ∫ x, llr β₁ m x ∂β₁ =
        ∫ x, llr β₁ β_mid x ∂β₁ + ∫ x, llr β_mid m x ∂β₁ := by
      rw [← integral_add h₁_mid_llr h_mid_int₁]
      exact integral_congr_ae h_chain₁.symm
    have hi₂ : ∫ x, llr β₂ m x ∂β₂ =
        ∫ x, llr β₂ β_mid x ∂β₂ + ∫ x, llr β_mid m x ∂β₂ := by
      rw [← integral_add h₂_mid_llr h_mid_int₂]
      exact integral_congr_ae h_chain₂.symm
    rw [hi₁, hi₂]
    norm_num
    ring
  have h_lhs_ne : ((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₁ m +
      ((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₂ m ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) h₁, ENNReal.mul_ne_top (by simp) h₂⟩
  have h_rhs_ne : klDiv β_mid m + InformationTheory.jensenShannonDiv β₁ β₂ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨h_mid_fin, InformationTheory.jensenShannonDiv_ne_top⟩
  rw [← ENNReal.ofReal_toReal h_lhs_ne, ← ENNReal.ofReal_toReal h_rhs_ne, h_toReal_eq]

/-- Uniqueness of the Kullback–Leibler (`e`) projection onto any midpoint `m`-convex set `K` of
probability measures. -/
theorem eq_of_isMinOn_klDiv_mConvex (m : Measure Ω) [IsProbabilityMeasure m]
    {K : Set (Measure Ω)} (h_prob : ∀ β ∈ K, IsProbabilityMeasure β)
    (h_mid : ∀ p ∈ K, ∀ q ∈ K, mGeodesic p q (1 / 2) ∈ K)
    {β₁ β₂ : Measure Ω} (h₁_mem : β₁ ∈ K) (h₂_mem : β₂ ∈ K)
    (h₁_min : ∀ β ∈ K, klDiv β₁ m ≤ klDiv β m)
    (h₂_min : ∀ β ∈ K, klDiv β₂ m ≤ klDiv β m)
    (h₁_fin : klDiv β₁ m ≠ ⊤) :
    β₁ = β₂ := by
  have : IsProbabilityMeasure β₁ := h_prob β₁ h₁_mem
  have : IsProbabilityMeasure β₂ := h_prob β₂ h₂_mem
  have h_eq : klDiv β₁ m = klDiv β₂ m :=
    le_antisymm (h₁_min β₂ h₂_mem) (h₂_min β₁ h₁_mem)
  have h₂_fin : klDiv β₂ m ≠ ⊤ := h_eq ▸ h₁_fin
  have h_mid_id := klDiv_midpoint_add_jensenShannonDiv β₁ β₂ m h₁_fin h₂_fin
  have h_half_sum : ((2⁻¹ : NNReal) : ℝ≥0∞) + ((2⁻¹ : NNReal) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add]
    norm_num
  have h_lhs : ((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₁ m + ((2⁻¹ : NNReal) : ℝ≥0∞) * klDiv β₂ m =
      klDiv β₁ m := by
    rw [← h_eq, ← add_mul, h_half_sum, one_mul]
  have h_le_mid : klDiv β₁ m ≤ klDiv (mGeodesic β₁ β₂ (1 / 2)) m :=
    h₁_min (mGeodesic β₁ β₂ (1 / 2)) (h_mid β₁ h₁_mem β₂ h₂_mem)
  have h_mid_le : klDiv (mGeodesic β₁ β₂ (1 / 2)) m ≤ klDiv β₁ m := by
    rw [← h_lhs, h_mid_id]
    exact le_self_add
  have h_mid_eq : klDiv (mGeodesic β₁ β₂ (1 / 2)) m = klDiv β₁ m :=
    le_antisymm h_mid_le h_le_mid
  rw [h_lhs, h_mid_eq] at h_mid_id
  have h_js_zero : InformationTheory.jensenShannonDiv β₁ β₂ = 0 :=
    (ENNReal.add_right_inj h₁_fin).mp (h_mid_id.symm.trans (add_zero (klDiv β₁ m)).symm)
  exact InformationTheory.jensenShannonDiv_eq_zero_iff.mp h_js_zero

/-- Uniqueness of the Kullback–Leibler (`e`) projection onto a joint iso-risk surface defined by
any family of risk constraints `S : ι → Ω → ℝ`, `r : ι → ℝ`. -/
theorem eq_of_isMinOn_klDiv_jointIsoRiskSurface {ι : Type*} (m : Measure Ω)
    [IsProbabilityMeasure m] (S : ι → Ω → ℝ) (r : ι → ℝ) {β₁ β₂ : Measure Ω}
    (h₁_mem : β₁ ∈ jointIsoRiskSurface m S r) (h₂_mem : β₂ ∈ jointIsoRiskSurface m S r)
    (h₁_min : ∀ β ∈ jointIsoRiskSurface m S r, klDiv β₁ m ≤ klDiv β m)
    (h₂_min : ∀ β ∈ jointIsoRiskSurface m S r, klDiv β₂ m ≤ klDiv β m)
    (h₁_fin : klDiv β₁ m ≠ ⊤) :
    β₁ = β₂ :=
  eq_of_isMinOn_klDiv_mConvex m (K := jointIsoRiskSurface m S r) (fun _ hβ ↦ hβ.1)
    (fun _ hp _ hq ↦ mGeodesic_mem_jointIsoRiskSurface m S r hp hq (by norm_num) (by norm_num))
    h₁_mem h₂_mem h₁_min h₂_min h₁_fin

end IsoRiskFoliation

end Papers.arxiv_2206_08753
