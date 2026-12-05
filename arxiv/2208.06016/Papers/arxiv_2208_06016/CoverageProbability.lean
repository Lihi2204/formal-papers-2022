module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Prodromos Vasileios
   Mekikis, Sotiris A Tegos, Panagiotis D Diamantoulakis, Christos K Liaskos, George K
   Karagiannidis, "Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection",
   arXiv:2208.06016 (v1), https://arxiv.org/abs/2208.06016. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2208_06016.ChannelModel

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# Single-Round and Code-Combining Coverage Probabilities

This module formalizes the closed-form coverage probability derivations and analytic properties
from Sections III-A and III-B of Tyrovolas et al., *"Energy-Aware Design of UAV-mounted RIS
Networks for IoT Data Collection"* (`arXiv:2208.06016v1`).

## Main declarations

Under `namespace Papers.arxiv_2208_06016`:

* **Core Gamma-disk coverage integration**: `cdf_invSqMulGamma_eq_integral` and
  `gammaDiskCoverage_eq`.
* **Moment-matching and multi-round Code Combining**: `momentMatchShape_eq`,
  `momentMatchScale_eq`, `hasLaw_ccChannelSum_real`, `hasLaw_ccChannelSum`,
  `integral_ccChannelSum_eq`, `variance_ccChannelSum_eq`, `ccCoverageProb_eq`, and
  `one_sub_ccOutageProb_eq`.
* **Single-round coverage probability**: `coverageProb_eq`,
  `one_sub_outageProb_eq_coverageProb`, and `coverageProb_eq_unitGain`.
* **Analytic bounds, monotonicity, and asymptotics**: `coverageProbFormula_zero`,
  `ccCoverageProbFormula_zero`, `ccCoverageProbFormula_one`, `coverageProbFormula_nonneg`,
  `coverageProbFormula_le_one`, `ccCoverageProbFormula_nonneg`,
  `ccCoverageProbFormula_le_one`, `coverageProbFormula_mono_shape`,
  `ccCoverageProbFormula_mono_round`, `coverageProbFormula_anti_threshold`,
  `ccCoverageProbFormula_anti_threshold`, and `tendsto_coverageProbFormula_atTop_threshold`.

## Source correspondence

* Section III-A, Eq. (15) (`\label{11}`): `coverageProb_eq` and `coverageProb_eq_unitGain`.
* Section III-A, Eqs. (16)–(19) (`\label{17}`, `\label{19}`): `cdf_invSqMulGamma_eq_integral`
  and `gammaDiskCoverage_eq`.
* Section III-A, Eq. (20) (`\label{21}`): `one_sub_outageProb_eq_coverageProb`.
* Section III-B, Eqs. (21)–(25): `momentMatchShape_eq`, `momentMatchScale_eq`,
  `integral_ccChannelSum_eq`, `variance_ccChannelSum_eq`, and `one_sub_ccOutageProb_eq`.
* Section III-B, Eq. (22) (`\label{prop2}`): `hasLaw_ccChannelSum` and `ccCoverageProb_eq`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2208_06016

/-! ### 1. Core Gamma-Disk Coverage Integration -/

private lemma integral_inv_pow_mul_exp_neg_mul_inv {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 < c) (i : ℕ) :
    ∫ y in a..b, y⁻¹ ^ (i + 2) * Real.exp (-(c * y⁻¹)) =
      (c ^ (i + 1))⁻¹ *
        (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (c * a⁻¹) -
          TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (c * b⁻¹)) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ y⁻¹ ^ (i + 2) * Real.exp (-(c * y⁻¹)))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hinv : ContinuousOn Inv.inv (Set.Icc a b) :=
      continuousOn_inv₀.mono fun y hy ↦ (ha.trans_le hy.1).ne'
    exact (hinv.pow (i + 2)).mul (ContinuousOn.rexp (continuousOn_const.mul hinv).neg)
  let F : ℝ → ℝ := fun y ↦
    -(c ^ (i + 1))⁻¹ * TauCeti.lowerIncompleteGamma ((i + 1 : ℕ) : ℝ) (c * y⁻¹)
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt F (y⁻¹ ^ (i + 2) * Real.exp (-(c * y⁻¹))) y := by
    rw [Set.uIcc_of_le hab]
    intro y hy
    have hy0 : 0 < y := ha.trans_le hy.1
    have hcy : 0 < c * y⁻¹ := mul_pos hc (inv_pos.mpr hy0)
    have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    have hG := TauCeti.hasDerivAt_lowerIncompleteGamma hi1 hcy
    have harg : HasDerivAt (fun u : ℝ ↦ c * u⁻¹) (-(c * y⁻¹ ^ 2)) y := by
      simpa [neg_mul, inv_pow] using (hasDerivAt_inv hy0.ne').const_mul c
    have hcomp := (hG.comp y harg).const_mul (-(c ^ (i + 1))⁻¹)
    refine hcomp.congr_deriv ?_
    have hexp : ((i + 1 : ℕ) : ℝ) - 1 = (i : ℝ) := by push_cast; ring
    have hy0' : y ≠ 0 := hy0.ne'
    have hc0 : c ≠ 0 := hc.ne'
    rw [hexp, Real.rpow_natCast, mul_pow, pow_succ]
    simp only [inv_pow]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [neg_mul, neg_mul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← mul_sub]

/-- General-real-shape outage cumulative distribution function for `d₁⁻² S`: when the sensor is
uniformly distributed on a disk of radius `R` at UAV height `h` and the fading power gain `S`
follows a Gamma law with positive real shape `k` and scale `θ`, `ℙ(d₁⁻² S ≤ x)` equals the
integral of `(γ(k, x / (θ y)) / Γ(k)) * (1 / (y R)²)` over `[(h² + R²)⁻¹, (h²)⁻¹]` for `0 ≤ x`. -/
theorem cdf_invSqMulGamma_eq_integral {R h k θ x : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hk : 0 < k) (hθ : 0 < θ) (hx : 0 ≤ x) :
    ((TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R).prod
      (ProbabilityTheory.gammaMeasure k θ⁻¹)).real
      {ω | (sensorUavDist h ω.1)⁻¹ ^ 2 * ω.2 ≤ x} =
      ∫ y in (h ^ 2 + R ^ 2)⁻¹..(h ^ 2)⁻¹,
        (TauCeti.lowerIncompleteGamma k (x / (θ * y)) / Real.Gamma k) * (1 / (y * R) ^ 2) := by
  let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
  let Q := ProbabilityTheory.gammaMeasure k θ⁻¹
  have hprobP : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hprobQ : IsProbabilityMeasure Q :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk hθinv
  let E : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {ω | (sensorUavDist h ω.1)⁻¹ ^ 2 * ω.2 ≤ x}
  have hE_meas : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hintE : Integrable (E.indicator fun _ ↦ (1 : ℝ)) (P.prod Q) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  let g : ℝ → ℝ := fun y ↦ TauCeti.lowerIncompleteGamma k (x / (θ * y)) / Real.Gamma k
  have hinner : ∀ p : EuclideanSpace ℝ (Fin 2),
      (∫ z, E.indicator (fun _ ↦ (1 : ℝ)) (p, z) ∂Q) = g ((sensorUavDist h p)⁻¹ ^ 2) := by
    intro p
    have hpre_meas : MeasurableSet (Prod.mk p ⁻¹' E) := measurable_prodMk_left hE_meas
    have hind : (fun z ↦ E.indicator (fun _ ↦ (1 : ℝ)) (p, z)) =
        (Prod.mk p ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      by_cases hz : (p, z) ∈ E
      · have hz' : z ∈ Prod.mk p ⁻¹' E := hz
        simp [hz, hz']
      · have hz' : z ∉ Prod.mk p ⁻¹' E := hz
        simp [hz, hz']
    rw [hind, integral_indicator_const (1 : ℝ) hpre_meas, smul_eq_mul, mul_one]
    let y : ℝ := (sensorUavDist h p)⁻¹ ^ 2
    have hd : 0 < sensorUavDist h p := hh.trans_le (le_sensorUavDist hh.le p)
    have hy : 0 < y := by positivity
    have hxy : 0 ≤ x / y := div_nonneg hx hy.le
    have hpre_eq : Prod.mk p ⁻¹' E = Set.Iic 0 ∪ Set.Ioc 0 (x / y) := by
      rw [Set.Iic_union_Ioc_eq_Iic hxy]
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic, E, y]
      exact (le_div_iff₀' hy).symm
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 (x / y)) :=
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hz1 hz2.1
    have hQ_union : Q.real (Set.Iic 0 ∪ Set.Ioc 0 (x / y)) =
        Q.real (Set.Iic 0) + Q.real (Set.Ioc 0 (x / y)) := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        measure_union hdisj measurableSet_Ioc,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [hpre_eq, hQ_union]
    change (gammaMeasure k θ⁻¹).real (Set.Iic 0) +
      (gammaMeasure k θ⁻¹).real (Set.Ioc 0 (x / y)) = g y
    rw [TauCeti.Probability.measureReal_Iic_gammaMeasure hk hθinv 0,
      TauCeti.Probability.measureReal_Ioc_gammaMeasure hk hθinv hxy,
      mul_zero, TauCeti.regularizedGamma_eq_zero_of_nonpos_right k le_rfl,
      zero_add, sub_zero, TauCeti.regularizedGamma_eq_div,
      inv_mul_eq_div, div_div, mul_comm y θ]
  have hfubini : (P.prod Q).real E = ∫ p, g ((sensorUavDist h p)⁻¹ ^ 2) ∂P := by
    have h1 : (P.prod Q).real E = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P.prod Q) := by
      rw [integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one]
    rw [h1, integral_prod _ hintE]
    exact integral_congr_ae (ae_of_all P hinner)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (sensorUavDist h p)⁻¹ ^ 2
  have hf_meas : Measurable f := by fun_prop
  have hg_meas : Measurable g :=
    ((TauCeti.continuous_lowerIncompleteGamma k).measurable.comp (by fun_prop)).div_const _
  have hpush : ∫ p, g (f p) ∂P = ∫ y, invSqDistPDF R h y * g y := by
    rw [← integral_map hf_meas.aemeasurable hg_meas.aestronglyMeasurable,
      map_invSq_sensorUavDist hR hh,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (invSqDistPDF_nonneg R h y), smul_eq_mul]
  let a : ℝ := (h ^ 2 + R ^ 2)⁻¹
  let b : ℝ := (h ^ 2)⁻¹
  have hab : a ≤ b := inv_anti₀ (by positivity) (by linarith [sq_nonneg R])
  have hsupp : ∫ y, invSqDistPDF R h y * g y = ∫ y in a..b, g y * (1 / (y * R) ^ 2) := by
    have hcompl : ∀ y ∉ Set.Icc a b, invSqDistPDF R h y * g y = 0 := fun y hy ↦ by
      rw [invSqDistPDF_of_not_mem hy, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hcongr : ∫ y in Set.Icc a b, invSqDistPDF R h y * g y =
        ∫ y in Set.Icc a b, g y * (1 / (y * R) ^ 2) :=
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        rw [invSqDistPDF_of_mem hy.1 hy.2, mul_comm]
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  rw [hfubini, hpush, hsupp]

/-- Exact coverage probability `ℙ(d₁⁻² S ≥ w)` when the sensor is uniformly distributed on a
disk of radius `R` at UAV height `h` and the fading power gain `S` follows a Gamma law with
integer shape `K ≥ 1` and scale `θ`. -/
theorem gammaDiskCoverage_eq {R h θ w : ℝ} {K : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw : 0 < w) (hK : 1 ≤ K) :
    ((TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R).prod
      (ProbabilityTheory.gammaMeasure (K : ℝ) θ⁻¹)).real
      {ω | w ≤ (sensorUavDist h ω.1)⁻¹ ^ 2 * ω.2} = coverageProbFormula R h θ w K := by
  let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
  let Q := ProbabilityTheory.gammaMeasure (K : ℝ) θ⁻¹
  have hprobP : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hprobQ : IsProbabilityMeasure Q :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hKpos hθinv
  let E : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {ω | w ≤ (sensorUavDist h ω.1)⁻¹ ^ 2 * ω.2}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  have hintE : Integrable (E.indicator fun _ ↦ (1 : ℝ)) (P.prod Q) :=
    (integrable_const (1 : ℝ)).indicator hE_meas
  let c : ℝ := w / θ
  have hc : 0 < c := div_pos hw hθ
  let g : ℝ → ℝ := fun y ↦
    Real.exp (-(c * y⁻¹)) * ∑ i ∈ Finset.range K, (c * y⁻¹) ^ i / (i.factorial : ℝ)
  have hinner : ∀ p : EuclideanSpace ℝ (Fin 2),
      (∫ z, E.indicator (fun _ ↦ (1 : ℝ)) (p, z) ∂Q) = g ((sensorUavDist h p)⁻¹ ^ 2) := by
    intro p
    have hpre_meas : MeasurableSet (Prod.mk p ⁻¹' E) := measurable_prodMk_left hE_meas
    have hind : (fun z ↦ E.indicator (fun _ ↦ (1 : ℝ)) (p, z)) =
        (Prod.mk p ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z
      by_cases hz : (p, z) ∈ E
      · have hz' : z ∈ Prod.mk p ⁻¹' E := hz
        simp [hz, hz']
      · have hz' : z ∉ Prod.mk p ⁻¹' E := hz
        simp [hz, hz']
    rw [hind, integral_indicator_const (1 : ℝ) hpre_meas, smul_eq_mul, mul_one]
    let y : ℝ := (sensorUavDist h p)⁻¹ ^ 2
    have hd : 0 < sensorUavDist h p := hh.trans_le (le_sensorUavDist hh.le p)
    have hy : 0 < y := by positivity
    have hpre_eq : Prod.mk p ⁻¹' E = Set.Ici (w * y⁻¹) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici, E, y]
      rw [← div_le_iff₀' hy, div_eq_mul_inv]
    have hIci_eq : Set.Ici (w * y⁻¹) = Set.Ioi (w * y⁻¹) ∪ {w * y⁻¹} := by
      ext z
      simp [le_iff_lt_or_eq, or_comm]
    have hQ_Ici : Q.real (Set.Ici (w * y⁻¹)) = Q.real (Set.Ioi (w * y⁻¹)) := by
      rw [measureReal_def, measureReal_def, hIci_eq,
        measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl _))
          (measurableSet_singleton _),
        measure_singleton, add_zero]
    rw [hpre_eq, hQ_Ici]
    change (gammaMeasure (K : ℝ) θ⁻¹).real (Set.Ioi (w * y⁻¹)) = g y
    rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure hKpos hθinv (w * y⁻¹),
      ← Real.regularizedUpperGamma_eq_one_sub hKpos,
      Real.regularizedUpperGamma_natCast (Nat.pos_iff_ne_zero.mp hK) (by positivity)]
    have harg_eq : θ⁻¹ * (w * y⁻¹) = c * y⁻¹ := by simp only [c]; ring
    rw [harg_eq]
  have hfubini : (P.prod Q).real E = ∫ p, g ((sensorUavDist h p)⁻¹ ^ 2) ∂P := by
    have h1 : (P.prod Q).real E = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P.prod Q) := by
      rw [integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one]
    rw [h1, integral_prod _ hintE]
    exact integral_congr_ae (ae_of_all P hinner)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (sensorUavDist h p)⁻¹ ^ 2
  have hf_meas : Measurable f := by fun_prop
  have hg_meas : Measurable g := by fun_prop
  have hpush : ∫ p, g (f p) ∂P = ∫ y, invSqDistPDF R h y * g y := by
    rw [← integral_map hf_meas.aemeasurable hg_meas.aestronglyMeasurable,
      map_invSq_sensorUavDist hR hh,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all volume fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (invSqDistPDF_nonneg R h y), smul_eq_mul]
  let a : ℝ := (h ^ 2 + R ^ 2)⁻¹
  let b : ℝ := (h ^ 2)⁻¹
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := inv_anti₀ (by positivity) (by linarith [sq_nonneg R])
  have hsupp : ∫ y, invSqDistPDF R h y * g y = ∫ y in a..b, (1 / (y * R) ^ 2) * g y := by
    have hcompl : ∀ y ∉ Set.Icc a b, invSqDistPDF R h y * g y = 0 := fun y hy ↦ by
      rw [invSqDistPDF_of_not_mem hy, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hcongr : ∫ y in Set.Icc a b, invSqDistPDF R h y * g y =
        ∫ y in Set.Icc a b, (1 / (y * R) ^ 2) * g y :=
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        rw [invSqDistPDF_of_mem hy.1 hy.2]
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let term : ℕ → ℝ → ℝ := fun i y ↦
    (1 / R ^ 2 * (c ^ i / (i.factorial : ℝ))) * (y⁻¹ ^ (i + 2) * Real.exp (-(c * y⁻¹)))
  have hsum_eq : ∀ y ∈ Set.uIcc a b,
      (1 / (y * R) ^ 2) * g y = ∑ i ∈ Finset.range K, term i y := by
    rw [Set.uIcc_of_le hab]
    intro y _
    simp only [g, term, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, pow_add]
    simp only [one_div, mul_inv, mul_pow]
    ring
  have hterm_int : ∀ i ∈ Finset.range K, IntervalIntegrable (term i) volume a b := by
    intro i _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hinv : ContinuousOn Inv.inv (Set.Icc a b) :=
      continuousOn_inv₀.mono fun y hy ↦ (ha0.trans_le hy.1).ne'
    exact continuousOn_const.mul
      ((hinv.pow (i + 2)).mul (ContinuousOn.rexp (continuousOn_const.mul hinv).neg))
  rw [hfubini, hpush, hsupp, intervalIntegral.integral_congr hsum_eq,
    intervalIntegral.integral_finsetSum hterm_int, coverageProbFormula_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [term]
  rw [intervalIntegral.integral_const_mul, integral_inv_pow_mul_exp_neg_mul_inv ha0 hab hc i]
  have hca : c * a⁻¹ = (h ^ 2 + R ^ 2) / θ * w := by
    simp only [c, a, inv_inv]; ring
  have hcb : c * b⁻¹ = h ^ 2 / θ * w := by
    simp only [c, b, inv_inv]; ring
  rw [hca, hcb]
  have hR0 : R ≠ 0 := hR.ne'
  have hw0 : w ≠ 0 := hw.ne'
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hc0 : c ≠ 0 := hc.ne'
  have hfac0 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hcoeff : (1 / R ^ 2 * (c ^ i / (i.factorial : ℝ))) * (c ^ (i + 1))⁻¹ =
      (θ / (R ^ 2 * w)) / (i.factorial : ℝ) := by
    calc (1 / R ^ 2 * (c ^ i / (i.factorial : ℝ))) * (c ^ (i + 1))⁻¹
        = (1 / R ^ 2 * (c ^ i / (i.factorial : ℝ))) * (c ^ i * c)⁻¹ := by rw [pow_succ c i]
      _ = (R ^ 2 * (i.factorial : ℝ) * c)⁻¹ := by field_simp
      _ = (R ^ 2 * (i.factorial : ℝ) * (w / θ))⁻¹ := rfl
      _ = (θ / (R ^ 2 * w)) / (i.factorial : ℝ) := by field_simp
  rw [← mul_assoc, hcoeff]
  ring

/-! ### 2. Moment Matching and Multi-Round Code Combining Coverage Probability -/

/-- Law of the `l`-round Code Combining channel sum for arbitrary positive real shape `mTilde`
and rate `rate`. -/
theorem hasLaw_ccChannelSum_real {L l : ℕ} {mTilde rate : ℝ}
    (hl : 1 ≤ l) (hlL : l ≤ L) (hm : 0 < mTilde) (hr : 0 < rate) :
    HasLaw (fun v : Fin L → ℝ ↦ ∑ i ∈ Finset.Iio l, if hi : i < L then v ⟨i, hi⟩ else 0)
      (ProbabilityTheory.gammaMeasure ((l : ℝ) * mTilde) rate)
      (Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure mTilde rate) := by
  let P : Measure (Fin L → ℝ) :=
    Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure mTilde rate
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure mTilde rate) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hm hr
  have hindep : iIndepFun (fun (j : Fin L) (v : Fin L → ℝ) ↦ v j) P :=
    iIndepFun_pi (X := fun _ : Fin L ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  let s : Finset (Fin L) := Finset.univ.filter (fun j : Fin L ↦ (j : ℕ) < l)
  have hs_ne : s.Nonempty :=
    ⟨⟨0, lt_of_lt_of_le hl hlL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  have hlaw : ∀ j ∈ s, HasLaw (fun v : Fin L → ℝ ↦ v j)
      (ProbabilityTheory.gammaMeasure mTilde rate) P := fun j _ ↦
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hsum := hindep.hasLaw_sum_gammaMeasure hr hs_ne (fun _ _ ↦ hm) hlaw
  have hfun_eq : (fun v : Fin L → ℝ ↦ ∑ j ∈ s, v j) =
      fun v : Fin L → ℝ ↦ ∑ i ∈ Finset.Iio l, if hi : i < L then v ⟨i, hi⟩ else 0 := by
    ext v
    refine Finset.sum_bij (fun (j : Fin L) _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h12
      exact Fin.ext h12
    · intro i hi
      have hiL : i < L := lt_of_lt_of_le (Finset.mem_Iio.mp hi) hlL
      exact ⟨⟨i, hiL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mp hi⟩, rfl⟩
    · intro j _
      rw [dite_eq_left j.isLt, Fin.eta]
  have hcard : s.card = l := by
    refine (Finset.card_bij (fun (j : Fin L) _ ↦ (j : ℕ)) ?_ ?_ ?_).trans (Nat.card_Iio l)
    · intro j hj
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h12
      exact Fin.ext h12
    · intro i hi
      have hiL : i < L := lt_of_lt_of_le (Finset.mem_Iio.mp hi) hlL
      exact ⟨⟨i, hiL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iio.mp hi⟩, rfl⟩
  have hshape : (∑ _ ∈ s, mTilde) = (l : ℝ) * mTilde := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rwa [hfun_eq, hshape] at hsum

/-- Law of the `l`-round Code Combining channel sum on the i.i.d. Gamma product space: for
`1 ≤ l ≤ L`, the sum of the first `l` channel power gains follows a Gamma law with integer
shape `l * kHat` and rate `θ⁻¹`. -/
theorem hasLaw_ccChannelSum {L l kHat : ℕ} {θ : ℝ}
    (hl : 1 ≤ l) (hlL : l ≤ L) (hk : 1 ≤ kHat) (hθ : 0 < θ) :
    HasLaw (fun v : Fin L → ℝ ↦ ∑ i ∈ Finset.Iio l, if hi : i < L then v ⟨i, hi⟩ else 0)
      (ProbabilityTheory.gammaMeasure ((l * kHat : ℕ) : ℝ) θ⁻¹)
      (Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹) := by
  have h := hasLaw_ccChannelSum_real hl hlL (Nat.cast_pos.mpr hk) (inv_pos.mpr hθ)
  rwa [← Nat.cast_mul] at h

/-- First moment `𝔼[S₂] = l Ω̃` of the `l`-round Code Combining channel sum under i.i.d.
Gamma fading power gains with shape `m̃` and spread `Ω̃`. -/
theorem integral_ccChannelSum_eq {L l : ℕ} {mTilde OmTilde : ℝ}
    (hl : 1 ≤ l) (hlL : l ≤ L) (hm : 0 < mTilde) (hOm : 0 < OmTilde) :
    ∫ v : Fin L → ℝ, (∑ i ∈ Finset.Iio l, if hi : i < L then v ⟨i, hi⟩ else 0)
      ∂(Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure mTilde (mTilde / OmTilde)) =
      (l : ℝ) * OmTilde := by
  have hr : 0 < mTilde / OmTilde := div_pos hm hOm
  have hlaw := hasLaw_ccChannelSum_real hl hlL hm hr
  rw [hlaw.integral_eq,
    TauCeti.Probability.integral_id_gammaMeasure (mul_pos (Nat.cast_pos.mpr hl) hm) hr]
  have hm0 : mTilde ≠ 0 := hm.ne'
  field_simp

/-- Variance `Var[S₂] = l Ω̃² / m̃` of the `l`-round Code Combining channel sum under i.i.d.
Gamma fading power gains with shape `m̃` and spread `Ω̃`. -/
theorem variance_ccChannelSum_eq {L l : ℕ} {mTilde OmTilde : ℝ}
    (hl : 1 ≤ l) (hlL : l ≤ L) (hm : 0 < mTilde) (hOm : 0 < OmTilde) :
    ProbabilityTheory.variance
      (fun v : Fin L → ℝ ↦ ∑ i ∈ Finset.Iio l, if hi : i < L then v ⟨i, hi⟩ else 0)
      (Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure mTilde (mTilde / OmTilde)) =
      (l : ℝ) * OmTilde ^ 2 / mTilde := by
  have hr : 0 < mTilde / OmTilde := div_pos hm hOm
  have hlaw := hasLaw_ccChannelSum_real hl hlL hm hr
  rw [hlaw.variance_eq,
    TauCeti.Probability.variance_id_gammaMeasure (mul_pos (Nat.cast_pos.mpr hl) hm) hr]
  have hm0 : mTilde ≠ 0 := hm.ne'
  field_simp

/-- Moment-matching shape parameter identity `k̂_m = (𝔼[S₂])² / Var[S₂] = l m̃` on the `L`-round
i.i.d. Gamma product space (Section III-B, Proof of Proposition 2, Eqs. (24)–(25)). -/
theorem momentMatchShape_eq {L l : ℕ} {mTilde OmTilde : ℝ}
    (hl : 1 ≤ l) (hlL : l ≤ L) (hm : 0 < mTilde) (hOm : 0 < OmTilde) :
    let P := Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure mTilde (mTilde / OmTilde)
    let S₂ : (Fin L → ℝ) → ℝ := fun v ↦ ∑ i ∈ Finset.Iio l, if hi : i < L then v ⟨i, hi⟩ else 0
    (∫ v, S₂ v ∂P) ^ 2 / ProbabilityTheory.variance S₂ P = (l : ℝ) * mTilde := by
  dsimp only
  rw [integral_ccChannelSum_eq hl hlL hm hOm, variance_ccChannelSum_eq hl hlL hm hOm]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hl)
  have hm0 : mTilde ≠ 0 := hm.ne'
  have hOm0 : OmTilde ≠ 0 := hOm.ne'
  field_simp

/-- Moment-matching scale parameter identity `θ_m = Var[S₂] / 𝔼[S₂] = Ω̃ / m̃` on the `L`-round
i.i.d. Gamma product space (Section III-B, Proof of Proposition 2, Eqs. (24)–(25)). -/
theorem momentMatchScale_eq {L l : ℕ} {mTilde OmTilde : ℝ}
    (hl : 1 ≤ l) (hlL : l ≤ L) (hm : 0 < mTilde) (hOm : 0 < OmTilde) :
    let P := Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure mTilde (mTilde / OmTilde)
    let S₂ : (Fin L → ℝ) → ℝ := fun v ↦ ∑ i ∈ Finset.Iio l, if hi : i < L then v ⟨i, hi⟩ else 0
    ProbabilityTheory.variance S₂ P / (∫ v, S₂ v ∂P) = OmTilde / mTilde := by
  dsimp only
  rw [integral_ccChannelSum_eq hl hlL hm hOm, variance_ccChannelSum_eq hl hlL hm hOm]
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hl)
  have hm0 : mTilde ≠ 0 := hm.ne'
  have hOm0 : OmTilde ≠ 0 := hOm.ne'
  field_simp

/-- Multi-round Code Combining coverage probability after `l` transmission rounds (`1 ≤ l ≤ L`):
the probability that `ccInstSNR` meets or exceeds `γthr` equals `ccCoverageProbFormula` evaluated
at the normalized SNR threshold `snrThresholdParam`. -/
theorem ccCoverageProb_eq {R h θ γthr γt C0 G d0 d2 : ℝ} {L l kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hl : 1 ≤ l) (hlL : l ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (risChannelMeasure R L kHat θ).real {ω | γthr ≤ ccInstSNR γt C0 G N d0 d2 h l ω} =
      ccCoverageProbFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) l kHat := by
  let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
  let Qpi : Measure (Fin L → ℝ) :=
    Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹
  let Qsum := ProbabilityTheory.gammaMeasure ((l * kHat : ℕ) : ℝ) θ⁻¹
  let _ : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  let _ (i : Fin L) : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) (inv_pos.mpr hθ)
  let S : (Fin L → ℝ) → ℝ := fun v ↦ ∑ i ∈ Finset.Iio l, if hi : i < L then v ⟨i, hi⟩ else 0
  have hS_law : HasLaw S Qsum Qpi := hasLaw_ccChannelSum hl hlL hk hθ
  have hS_meas : Measurable S := by fun_prop
  let T : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ) → EuclideanSpace ℝ (Fin 2) × ℝ :=
    Prod.map id S
  have hT_meas : Measurable T := measurable_id.prodMap hS_meas
  have hmap : (risChannelMeasure R L kHat θ).map T = P.prod Qsum := by
    rw [risChannelMeasure_def]
    change (P.prod Qpi).map (Prod.map id S) = P.prod Qsum
    rw [← Measure.map_prod_map P Qpi measurable_id hS_meas, Measure.map_id, hS_law.map_eq]
  let w : ℝ := snrThresholdParam γthr d2 γt d0 C0 G N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hw : 0 < w := by
    dsimp only [w]
    rw [snrThresholdParam_def]
    positivity
  let E' : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    {ω' | w ≤ (sensorUavDist h ω'.1)⁻¹ ^ 2 * ω'.2}
  have hE'_meas : MeasurableSet E' := measurableSet_le measurable_const (by fun_prop)
  have hpre : {ω | γthr ≤ ccInstSNR γt C0 G N d0 d2 h l ω} = T ⁻¹' E' := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E', T]
    rw [ccInstSNR_def]
    exact snrThreshold_le_iff hγt hC0 hG hd0 hd2 (hh.trans_le (le_sensorUavDist hh.le ω.1)) hN
  rw [hpre, measureReal_def, ← Measure.map_apply hT_meas hE'_meas, ← measureReal_def, hmap,
    gammaDiskCoverage_eq hR hh hθ hw (Nat.mul_pos hl hk)]
  dsimp only [w]
  rw [ccCoverageProbFormula_def]

/-- Complementary-outage representation of the `l`-round Code Combining coverage probability
(`1 ≤ l ≤ L`): `1 - ℙ(γ_r^l ≤ γ_thr)` equals `ccCoverageProbFormula` evaluated at the normalized
SNR threshold `snrThresholdParam`. -/
theorem one_sub_ccOutageProb_eq {R h θ γthr γt C0 G d0 d2 : ℝ} {L l kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hl : 1 ≤ l) (hlL : l ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    1 - (risChannelMeasure R L kHat θ).real
        {ω | ccInstSNR γt C0 G N d0 d2 h l ω ≤ γthr} =
      ccCoverageProbFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) l kHat := by
  let μ := risChannelMeasure R L kHat θ
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_risChannelMeasure hR hk hθ
  let E_le : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :=
    {ω | ccInstSNR γt C0 G N d0 d2 h l ω ≤ γthr}
  let E_eq : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :=
    {ω | ccInstSNR γt C0 G N d0 d2 h l ω = γthr}
  let E_ge : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :=
    {ω | γthr ≤ ccInstSNR γt C0 G N d0 d2 h l ω}
  have hE_le : MeasurableSet E_le :=
    measurableSet_le (measurable_ccInstSNR γt C0 G N d0 d2 h l L) measurable_const
  have hE_eq : MeasurableSet E_eq :=
    (measurableSet_singleton γthr).preimage (measurable_ccInstSNR γt C0 G N d0 d2 h l L)
  have hzero_eq : μ E_eq = 0 := by
    let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
    let Qpi : Measure (Fin L → ℝ) :=
      Measure.pi fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹
    let _ : IsProbabilityMeasure P :=
      TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
    let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) (inv_pos.mpr hθ)
    let S : (Fin L → ℝ) → ℝ := fun v ↦ ∑ i ∈ Finset.Iio l, if hi : i < L then v ⟨i, hi⟩ else 0
    have hS_law := hasLaw_ccChannelSum hl hlL hk hθ
    change (risChannelMeasure R L kHat θ) E_eq = 0
    rw [risChannelMeasure_def, Measure.prod_apply hE_eq]
    have hzero : ∀ p : EuclideanSpace ℝ (Fin 2), Qpi (Prod.mk p ⁻¹' E_eq) = 0 := by
      intro p
      let cp : ℝ := γt * C0 * G * (N : ℝ) ^ 2 * (d0 / (sensorUavDist h p * d2)) ^ 2
      have hd1 : 0 < sensorUavDist h p := hh.trans_le (le_sensorUavDist hh.le p)
      have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hcp : cp ≠ 0 := by positivity
      have hpre : Prod.mk p ⁻¹' E_eq = S ⁻¹' {γthr / cp} := by
        ext v
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, E_eq,
          ccInstSNR_def, instSNR_def]
        change cp * S v = γthr ↔ S v = γthr / cp
        rw [mul_comm, eq_div_iff hcp]
      rw [hpre, ← Measure.map_apply (by fun_prop : Measurable S) (measurableSet_singleton _),
        hS_law.map_eq, measure_singleton]
    rw [lintegral_congr hzero, lintegral_zero]
  have hcompl : μ.real E_le + μ.real E_leᶜ = 1 := by
    rw [measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← measure_union disjoint_compl_right hE_le.compl,
      Set.union_compl_self, measure_univ, ENNReal.toReal_one]
  have hunion : E_ge = E_leᶜ ∪ E_eq := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, E_ge, E_le, E_eq, not_le]
    exact ⟨fun h ↦ (lt_or_eq_of_le h).imp_right Eq.symm,
      fun h ↦ h.elim le_of_lt fun he ↦ he.symm.le⟩
  have hdisj : Disjoint E_leᶜ E_eq := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2.le
  have hge_eq : μ.real E_ge = μ.real E_leᶜ := by
    rw [measureReal_def, measureReal_def, hunion, measure_union hdisj hE_eq, hzero_eq, add_zero]
  have hsub : 1 - μ.real E_le = μ.real E_ge := by linarith
  change 1 - μ.real E_le = _
  rw [hsub]
  exact ccCoverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hl hlL hk hN

/-! ### 3. Single-Round Coverage Probability -/

/-- Single-round coverage probability of a uniformly distributed sensor on a disk of radius `R`
under general antenna gain `G`. -/
theorem coverageProb_eq {R h θ γthr γt C0 G d0 d2 : ℝ} {L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (risChannelMeasure R L kHat θ).real {ω | γthr ≤ ccInstSNR γt C0 G N d0 d2 h 1 ω} =
      coverageProbFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) kHat := by
  rw [ccCoverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 le_rfl hL hk hN,
    ccCoverageProbFormula_def, one_mul]

/-- Complementary-outage representation of the single-round coverage probability:
`1 - ℙ(γ_r ≤ γ_thr)` equals `coverageProbFormula` evaluated at `snrThresholdParam`. -/
theorem one_sub_outageProb_eq_coverageProb {R h θ γthr γt C0 G d0 d2 : ℝ} {L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    1 - (risChannelMeasure R L kHat θ).real
        {ω | ccInstSNR γt C0 G N d0 d2 h 1 ω ≤ γthr} =
      coverageProbFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) kHat := by
  rw [one_sub_ccOutageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 le_rfl hL hk hN,
    ccCoverageProbFormula_def, one_mul]

/-- Single-round coverage probability of a uniformly distributed sensor on a disk of radius `R`
at unit antenna gain `G = 1`. -/
theorem coverageProb_eq_unitGain {R h θ γthr γt C0 d0 d2 : ℝ} {L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (risChannelMeasure R L kHat θ).real {ω | γthr ≤ ccInstSNR γt C0 1 N d0 d2 h 1 ω} =
      coverageProbFormula R h θ (snrThresholdParamUnit γthr d2 γt d0 C0 N) kHat := by
  simpa only [snrThresholdParam_one] using
    coverageProb_eq hR hh hθ hγthr hγt hC0 zero_lt_one hd0 hd2 hL hk hN

/-! ### 4. Range, Monotonicity, and Asymptotic Properties -/

/-- At zero shape parameter `kHat = 0`, `coverageProbFormula` vanishes. -/
@[simp, grind =]
theorem coverageProbFormula_zero (R h θ w : ℝ) :
    coverageProbFormula R h θ w 0 = 0 := by
  simp [coverageProbFormula_def]

/-- At zero transmission rounds `l = 0`, `ccCoverageProbFormula` vanishes. -/
@[simp, grind =]
theorem ccCoverageProbFormula_zero (R h θ w : ℝ) (kHat : ℕ) :
    ccCoverageProbFormula R h θ w 0 kHat = 0 := by
  simp [ccCoverageProbFormula_def]

/-- For a single transmission round `l = 1`, `ccCoverageProbFormula` reduces to
`coverageProbFormula`. -/
@[simp, grind =]
theorem ccCoverageProbFormula_one (R h θ w : ℝ) (kHat : ℕ) :
    ccCoverageProbFormula R h θ w 1 kHat = coverageProbFormula R h θ w kHat := by
  simp [ccCoverageProbFormula_def]

private lemma coverageProbTerm_nonneg {R h θ w : ℝ} (hθ : 0 < θ) (hw : 0 < w) (i : ℕ) :
    0 ≤ (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
      TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) / (i.factorial : ℝ) := by
  have hle : h ^ 2 / θ * w ≤ (h ^ 2 + R ^ 2) / θ * w := by
    have hnum : h ^ 2 ≤ h ^ 2 + R ^ 2 := le_add_of_nonneg_right (sq_nonneg R)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hθ.le) hw.le
  have hmono : TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w) ≤
      TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) :=
    TauCeti.lowerIncompleteGamma_monotone _ hle
  exact div_nonneg (sub_nonneg.mpr hmono) (Nat.cast_nonneg _)

/-- Nonnegativity of `coverageProbFormula` for positive system parameters. -/
theorem coverageProbFormula_nonneg {R h θ w : ℝ} {kHat : ℕ}
    (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) :
    0 ≤ coverageProbFormula R h θ w kHat := by
  rw [coverageProbFormula_def]
  have hpref : 0 ≤ θ / (R ^ 2 * w) := by positivity
  exact mul_nonneg hpref (Finset.sum_nonneg fun i _ ↦ coverageProbTerm_nonneg hθ hw i)

/-- Upper bound `coverageProbFormula ≤ 1` for positive system parameters. -/
theorem coverageProbFormula_le_one {R h θ w : ℝ} {kHat : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw : 0 < w) :
    coverageProbFormula R h θ w kHat ≤ 1 := by
  rcases Nat.eq_zero_or_pos kHat with rfl | hk
  · simp
  · have hprobP : IsProbabilityMeasure
        (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R) :=
      TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
    have hprobQ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
      (Nat.cast_pos.mpr hk) (inv_pos.mpr hθ)
    rw [← gammaDiskCoverage_eq hR hh hθ hw hk]
    exact measureReal_le_one

/-- Nonnegativity of `ccCoverageProbFormula` for positive system parameters. -/
theorem ccCoverageProbFormula_nonneg {R h θ w : ℝ} {l kHat : ℕ}
    (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) :
    0 ≤ ccCoverageProbFormula R h θ w l kHat := by
  rw [ccCoverageProbFormula_def]
  exact coverageProbFormula_nonneg hR hθ hw

/-- Upper bound `ccCoverageProbFormula ≤ 1` for positive system parameters. -/
theorem ccCoverageProbFormula_le_one {R h θ w : ℝ} {l kHat : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw : 0 < w) :
    ccCoverageProbFormula R h θ w l kHat ≤ 1 := by
  rw [ccCoverageProbFormula_def]
  exact coverageProbFormula_le_one hR hh hθ hw

/-- Monotonicity of `coverageProbFormula` with respect to the integer Gamma shape parameter. -/
theorem coverageProbFormula_mono_shape {R h θ w : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) {K1 K2 : ℕ} (hK : K1 ≤ K2) :
    coverageProbFormula R h θ w K1 ≤ coverageProbFormula R h θ w K2 := by
  rw [coverageProbFormula_def, coverageProbFormula_def]
  have hpref : 0 ≤ θ / (R ^ 2 * w) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpref
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
    fun i _ _ ↦ coverageProbTerm_nonneg hθ hw i

/-- Monotonicity of `ccCoverageProbFormula` with respect to the number of Code Combining
transmission rounds. -/
theorem ccCoverageProbFormula_mono_round {R h θ w : ℝ} {kHat : ℕ}
    (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) {l1 l2 : ℕ} (hl : l1 ≤ l2) :
    ccCoverageProbFormula R h θ w l1 kHat ≤ ccCoverageProbFormula R h θ w l2 kHat := by
  rw [ccCoverageProbFormula_def, ccCoverageProbFormula_def]
  exact coverageProbFormula_mono_shape hR hθ hw (Nat.mul_le_mul_right kHat hl)

/-- Antitonicity of `coverageProbFormula` with respect to the normalized SNR threshold `w`. -/
theorem coverageProbFormula_anti_threshold {R h θ w1 w2 : ℝ} {kHat : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw1 : 0 < w1) (hw12 : w1 ≤ w2) :
    coverageProbFormula R h θ w2 kHat ≤ coverageProbFormula R h θ w1 kHat := by
  rcases Nat.eq_zero_or_pos kHat with rfl | hk
  · simp
  · have hw2 : 0 < w2 := hw1.trans_le hw12
    have hprobP : IsProbabilityMeasure
        (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R) :=
      TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
    have hprobQ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure
      (Nat.cast_pos.mpr hk) (inv_pos.mpr hθ)
    rw [← gammaDiskCoverage_eq hR hh hθ hw2 hk, ← gammaDiskCoverage_eq hR hh hθ hw1 hk]
    exact measureReal_mono fun _ hω ↦ hw12.trans hω

/-- Antitonicity of `ccCoverageProbFormula` with respect to the normalized SNR threshold `w`. -/
theorem ccCoverageProbFormula_anti_threshold {R h θ w1 w2 : ℝ} {l kHat : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw1 : 0 < w1) (hw12 : w1 ≤ w2) :
    ccCoverageProbFormula R h θ w2 l kHat ≤ ccCoverageProbFormula R h θ w1 l kHat := by
  rw [ccCoverageProbFormula_def, ccCoverageProbFormula_def]
  exact coverageProbFormula_anti_threshold hR hh hθ hw1 hw12

/-- High-threshold limit: as the normalized SNR threshold `w → ∞`, `coverageProbFormula`
converges to `0`. -/
theorem tendsto_coverageProbFormula_atTop_threshold {R h θ : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (kHat : ℕ) :
    Tendsto (fun w ↦ coverageProbFormula R h θ w kHat) atTop (𝓝 0) := by
  let B : ℝ := ∑ i ∈ Finset.range kHat, Real.Gamma (i + 1 : ℕ) / (i.factorial : ℝ)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦
    div_nonneg (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos i))).le
      (Nat.cast_nonneg _)
  have hbound : ∀ᶠ w in atTop,
      ‖coverageProbFormula R h θ w kHat‖ ≤ θ / R ^ 2 * B * w⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    have hnn := coverageProbFormula_nonneg hR hθ hw (h := h) (kHat := kHat)
    rw [Real.norm_of_nonneg hnn, coverageProbFormula_def]
    have hsum : (∑ i ∈ Finset.range kHat,
        (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
          TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) /
          (i.factorial : ℝ)) ≤ B := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hi1 : (0 : ℝ) < (i + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos i)
      linarith [TauCeti.lowerIncompleteGamma_le_Gamma hi1 ((h ^ 2 + R ^ 2) / θ * w),
        TauCeti.lowerIncompleteGamma_nonneg (i + 1 : ℕ) (h ^ 2 / θ * w)]
    calc (θ / (R ^ 2 * w)) * (∑ i ∈ Finset.range kHat,
          (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
            TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) /
            (i.factorial : ℝ))
        ≤ (θ / (R ^ 2 * w)) * B := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = θ / R ^ 2 * B * w⁻¹ := by ring
  have htend : Tendsto (fun w : ℝ ↦ θ / R ^ 2 * B * w⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (θ / R ^ 2 * B)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htend (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound)

end Papers.arxiv_2208_06016
