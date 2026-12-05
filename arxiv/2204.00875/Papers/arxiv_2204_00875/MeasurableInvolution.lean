module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Lower bound for
   entropy production rate in stochastic systems far from equilibrium", arXiv:2204.00875 (v1),
   https://arxiv.org/abs/2204.00875v1, DOI: https://doi.org/10.1103/PhysRevE.106.L032101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2204_00875.BoundFunction
public import Papers.arxiv_2204_00875.DiscreteTotalVariation

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# General Measurable-Space Involution KL–TV Inequality

This module formalizes the continuous/general pushforward argument of the Appendix (Eqs. (32)–(38))
of Domingos S. P. Salazar, *Lower bound for entropy production rate in stochastic systems far from
equilibrium* (`arXiv:2204.00875v1`):

* On any measurable space `(S, μ)` equipped with a probability measure `μ` and measurable
  involution `m : S → S`, we define the entropy-production law
  `entropyProdLaw μ m := μ.map (llr μ (μ.map m))` (Eq. (32)), prove its normalization (Eq. (33)),
  expectation identity `∫ x, x ∂(entropyProdLaw μ m) = (klDiv μ (μ.map m)).toReal` (Eq. (34)),
  strong detailed fluctuation theorem `ν = (ν.map Neg.neg).withDensity (ENNReal.ofReal ∘ exp)`
  (Eqs. (35)–(36)), total-variation preservation `Δ(ν, ν.map Neg.neg) = Δ(μ, μ.map m)` (Eq. (37)),
  two-point DFT kernel `twoPointDFTMeasure a` and saturation (Eq. (38)), and the general
  involution KL–TV lower bound `B(Δ(μ, μ.map m)) ≤ D(μ ‖ μ.map m)`.

## Main declarations

* `Papers.arxiv_2204_00875.involutiveMeasurableEquiv`: measurable equivalence induced by a
  measurable involution.
* `Papers.arxiv_2204_00875.entropyProdLaw`: pushforward law `μ.map (llr μ (μ.map m))` (Eq. (32)).
* `Papers.arxiv_2204_00875.entropyProdLaw_eq_withDensity_exp`: strong detailed fluctuation
  theorem on `ℝ` (Eqs. (35)–(36)).
* `Papers.arxiv_2204_00875.tvDistHalf_entropyProdLaw_neg_eq`: preservation of normalized total
  variation under the entropy-production pushforward (Eq. (37)).
* `Papers.arxiv_2204_00875.twoPointDFTMeasure`,
  `Papers.arxiv_2204_00875.integral_id_twoPointDFTMeasure_eq_bound`: two-point symmetric DFT
  kernel and saturation identity (Eq. (38)).
* `Papers.arxiv_2204_00875.involutionKLBound_tvDistHalf_le_toReal_klDiv_of_involutive`,
  `Papers.arxiv_2204_00875.eInvolutionKLBound_tvDistHalf_le_klDiv_of_involutive`: general
  measurable-space involution KL–TV inequality.

## Source correspondence

`paper.tex` (`arXiv:2204.00875v1`, Appendix):
* Eqs. (32)–(38), lines 295–328.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2204_00875

open InformationTheory MeasureTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Measurable involutions and the entropy-production pushforward law -/

section MeasurableInvolution

/-- Measurable equivalence `S ≃ᵐ S` induced by a measurable involution `m : S → S`. -/
def involutiveMeasurableEquiv {S : Type*} [MeasurableSpace S] {m : S → S}
    (hm_inv : Function.Involutive m) (hm_meas : Measurable m) : S ≃ᵐ S where
  toFun := m
  invFun := m
  left_inv := hm_inv
  right_inv := hm_inv
  measurable_toFun := hm_meas
  measurable_invFun := hm_meas

/-- Definitional unfolding of `involutiveMeasurableEquiv`. -/
theorem involutiveMeasurableEquiv_def {S : Type*} [MeasurableSpace S] {m : S → S}
    (hm_inv : Function.Involutive m) (hm_meas : Measurable m) :
    involutiveMeasurableEquiv hm_inv hm_meas =
      { toFun := m, invFun := m, left_inv := hm_inv, right_inv := hm_inv,
        measurable_toFun := hm_meas, measurable_invFun := hm_meas } := by rfl

/-- Forward application of `involutiveMeasurableEquiv`. -/
@[simp]
theorem involutiveMeasurableEquiv_apply {S : Type*} [MeasurableSpace S] {m : S → S}
    (hm_inv : Function.Involutive m) (hm_meas : Measurable m) (s : S) :
    involutiveMeasurableEquiv hm_inv hm_meas s = m s := by rfl

/-- Inverse application of `involutiveMeasurableEquiv`. -/
@[simp]
theorem involutiveMeasurableEquiv_symm_apply {S : Type*} [MeasurableSpace S] {m : S → S}
    (hm_inv : Function.Involutive m) (hm_meas : Measurable m) (s : S) :
    (involutiveMeasurableEquiv hm_inv hm_meas).symm s = m s := by rfl

private lemma map_map_involutive {S : Type*} [MeasurableSpace S] (μ : Measure S) {m : S → S}
    (hm_inv : Function.Involutive m) (hm_meas : Measurable m) :
    (μ.map m).map m = μ := by
  rw [Measure.map_map hm_meas hm_meas, hm_inv.comp_self, Measure.map_id]

private lemma ac_map_involutive_symm {S : Type*} [MeasurableSpace S] {μ : Measure S} {m : S → S}
    (hm_inv : Function.Involutive m) (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    μ.map m ≪ μ := by
  have hmap := h_ac.map hm_meas
  rwa [map_map_involutive μ hm_inv hm_meas] at hmap

private lemma llr_map_involutive_ae {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    (fun s ↦ llr μ (μ.map m) (m s)) =ᵐ[μ] fun s ↦ -llr μ (μ.map m) s := by
  have _ : IsProbabilityMeasure (μ.map m) :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr ‹_›
  have h_emb := (involutiveMeasurableEquiv hm_inv hm_meas).measurableEmbedding
  have hrn := h_emb.rnDeriv_map (μ.map m) μ
  have hneg := neg_llr (μ := μ) (ν := μ.map m) h_ac
  filter_upwards [hrn, hneg] with s hs_rn hs_neg
  have hcoe : (involutiveMeasurableEquiv hm_inv hm_meas : S → S) = m := rfl
  rw [hcoe, map_map_involutive μ hm_inv hm_meas] at hs_rn
  simp only [llr, hs_rn]
  simpa [llr] using hs_neg.symm

/-- Pushforward law of the log-likelihood ratio $\pi(s) = \ln(d\mu / d(\mu \circ m^{-1}))(s)$
(Eq. (32)). -/
noncomputable def entropyProdLaw {S : Type*} [MeasurableSpace S] (μ : Measure S) (m : S → S) :
    Measure ℝ :=
  μ.map (llr μ (μ.map m))

/-- Definitional unfolding of `entropyProdLaw`. -/
theorem entropyProdLaw_def {S : Type*} [MeasurableSpace S] (μ : Measure S) (m : S → S) :
    entropyProdLaw μ m = μ.map (llr μ (μ.map m)) := by rfl

/-- Normalization of `entropyProdLaw` (Eq. (33)): `entropyProdLaw μ m` is a probability measure
whenever `μ` is a probability measure. -/
theorem isProbabilityMeasure_entropyProdLaw {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] (m : S → S) :
    IsProbabilityMeasure (entropyProdLaw μ m) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_llr μ (μ.map m)).aemeasurable).mpr ‹_›

/-- Expectation identity (Eq. (34)): when `klDiv μ (μ.map m) ≠ ∞`,
`∫ x, x ∂(entropyProdLaw μ m) = (klDiv μ (μ.map m)).toReal`. -/
theorem toReal_klDiv_eq_integral_id_entropyProdLaw {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_meas : Measurable m)
    (hfin : klDiv μ (μ.map m) ≠ ∞) :
    ∫ x, x ∂(entropyProdLaw μ m) = (klDiv μ (μ.map m)).toReal := by
  have _ : IsProbabilityMeasure (μ.map m) :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr ‹_›
  obtain ⟨h_ac, _⟩ := klDiv_ne_top_iff.mp hfin
  have hint : ∫ x, x ∂(entropyProdLaw μ m) = ∫ s, llr μ (μ.map m) s ∂μ := by
    rw [entropyProdLaw_def]
    exact integral_map (measurable_llr μ (μ.map m)).aemeasurable measurable_id.aestronglyMeasurable
  rw [hint, toReal_klDiv_of_measure_eq h_ac (by simp)]

private lemma map_llr_map_eq_map_neg {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    (μ.map m).map (llr μ (μ.map m)) = (entropyProdLaw μ m).map Neg.neg := by
  have h_meas_llr : Measurable (llr μ (μ.map m)) := measurable_llr μ (μ.map m)
  rw [entropyProdLaw_def, Measure.map_map h_meas_llr hm_meas,
    Measure.map_map measurable_neg h_meas_llr]
  exact Measure.map_congr (llr_map_involutive_ae μ hm_inv hm_meas h_ac)

/-- **Strong Detailed Fluctuation Theorem (Eqs. (35)–(36))**: under absolute continuity
`μ ≪ μ.map m`, the entropy-production law satisfies
`ν = (ν.map Neg.neg).withDensity (fun x ↦ ENNReal.ofReal (Real.exp x))`. -/
theorem entropyProdLaw_eq_withDensity_exp {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    entropyProdLaw μ m =
      ((entropyProdLaw μ m).map Neg.neg).withDensity (fun x ↦ ENNReal.ofReal (Real.exp x)) := by
  have _ : IsProbabilityMeasure (μ.map m) :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr ‹_›
  have h_ac' : μ.map m ≪ μ := ac_map_involutive_symm hm_inv hm_meas h_ac
  have h_meas_llr : Measurable (llr μ (μ.map m)) := measurable_llr μ (μ.map m)
  have h_meas_exp : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp x)) :=
    ENNReal.measurable_ofReal.comp Real.measurable_exp
  ext A hA
  rw [← map_llr_map_eq_map_neg μ hm_inv hm_meas h_ac,
    entropyProdLaw_def, Measure.map_apply h_meas_llr hA, withDensity_apply _ hA,
    setLIntegral_map hA h_meas_exp h_meas_llr]
  conv_lhs => arg 1; rw [← μ.withDensity_rnDeriv_eq (μ.map m) h_ac]
  rw [withDensity_apply _ (h_meas_llr hA)]
  refine setLIntegral_congr_fun_ae (h_meas_llr hA) ?_
  filter_upwards [exp_llr_of_ac' μ (μ.map m) h_ac', Measure.rnDeriv_lt_top μ (μ.map m)] with
    s hs_exp hs_top _
  rw [hs_exp, ENNReal.ofReal_toReal hs_top.ne]

private lemma integrable_ofReal_exp_neg_entropyProdLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    Integrable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp x)) ((entropyProdLaw μ m).map Neg.neg) := by
  have _ : IsProbabilityMeasure (entropyProdLaw μ m) := isProbabilityMeasure_entropyProdLaw μ m
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp x)) :=
    ENNReal.measurable_ofReal.comp Real.measurable_exp
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have huniv := congrArg (fun ν : Measure ℝ ↦ ν Set.univ)
    (entropyProdLaw_eq_withDensity_exp μ hm_inv hm_meas h_ac)
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, measure_univ] at huniv
  simp [HasFiniteIntegral, ← huniv]

/-- **Total-variation preservation (Eq. (37))**: under absolute continuity `μ ≪ μ.map m`,
`Δ(ν, ν.map Neg.neg) = Δ(μ, μ.map m)`. -/
theorem tvDistHalf_entropyProdLaw_neg_eq {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    tvDistHalf (entropyProdLaw μ m) ((entropyProdLaw μ m).map Neg.neg) =
      tvDistHalf μ (μ.map m) := by
  have _ : IsProbabilityMeasure (μ.map m) :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr ‹_›
  have _ : IsProbabilityMeasure (entropyProdLaw μ m) := isProbabilityMeasure_entropyProdLaw μ m
  have _ : IsProbabilityMeasure ((entropyProdLaw μ m).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
  have h_ac' : μ.map m ≪ μ := ac_map_involutive_symm hm_inv hm_meas h_ac
  have h_meas_llr : Measurable (llr μ (μ.map m)) := measurable_llr μ (μ.map m)
  have hint := integrable_ofReal_exp_neg_entropyProdLaw μ hm_inv hm_meas h_ac
  have hdft := entropyProdLaw_eq_withDensity_exp μ hm_inv hm_meas h_ac
  rw [tvDistHalf_def, tvDistHalf_def]
  congr 1
  calc tvDist (entropyProdLaw μ m) ((entropyProdLaw μ m).map Neg.neg)
      = tvDist (((entropyProdLaw μ m).map Neg.neg).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp x))) ((entropyProdLaw μ m).map Neg.neg) := by
        conv_lhs => arg 1; rw [hdft]
    _ = ∫ x, |1 - (ENNReal.ofReal (Real.exp x)).toReal| ∂((entropyProdLaw μ m).map Neg.neg) :=
        MeasureTheory.tvDist_withDensity_self_eq_integral hint
    _ = ∫ s, |1 - Real.exp (llr μ (μ.map m) s)| ∂(μ.map m) := by
        rw [← map_llr_map_eq_map_neg μ hm_inv hm_meas h_ac,
          integral_map h_meas_llr.aemeasurable (by fun_prop : Measurable fun x : ℝ ↦
            |1 - (ENNReal.ofReal (Real.exp x)).toReal|).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    _ = tvDist μ (μ.map m) := by
        rw [MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac h_ac]
        refine integral_congr_ae ?_
        filter_upwards [exp_llr_of_ac' μ (μ.map m) h_ac'] with s hs
        rw [hs]

end MeasurableInvolution

/-! ### Two-point DFT kernel and expectation identities (Eq. (38)) -/

section TwoPointDFTKernel

/-- Two-point symmetric DFT measure $f_a(x)\,dx = \frac{e^{a/2}\delta_a + e^{-a/2}\delta_{-a}}
{2\cosh(a/2)}$ on `ℝ` (`paper.tex`, line 319, Eq. (38)). -/
noncomputable def twoPointDFTMeasure (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (logisticHalf a) • Measure.dirac a +
    ENNReal.ofReal (logisticHalf (-a)) • Measure.dirac (-a)

/-- Definitional unfolding of `twoPointDFTMeasure`. -/
theorem twoPointDFTMeasure_def (a : ℝ) :
    twoPointDFTMeasure a =
      ENNReal.ofReal (logisticHalf a) • Measure.dirac a +
        ENNReal.ofReal (logisticHalf (-a)) • Measure.dirac (-a) := by rfl

/-- Normalization of `twoPointDFTMeasure a` as a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_twoPointDFTMeasure (a : ℝ) :
    IsProbabilityMeasure (twoPointDFTMeasure a) where
  measure_univ := by
    have h1 : 0 ≤ logisticHalf a := (logisticHalf_mem_Ioo a).1.le
    have h2 : 0 ≤ logisticHalf (-a) := (logisticHalf_mem_Ioo (-a)).1.le
    rw [twoPointDFTMeasure_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add h1 h2, ← one_sub_logisticHalf a, add_sub_cancel, ENNReal.ofReal_one]

private lemma twoPointDFTMeasure_map_neg (a : ℝ) :
    (twoPointDFTMeasure a).map Neg.neg =
      ENNReal.ofReal (logisticHalf (-a)) • Measure.dirac a +
        ENNReal.ofReal (logisticHalf a) • Measure.dirac (-a) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, twoPointDFTMeasure_def a,
    add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurable_neg hs), Measure.dirac_apply' _ (measurable_neg hs),
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  by_cases h1 : -a ∈ s <;> by_cases h2 : a ∈ s <;>
    simp [Set.indicator, h1, h2, neg_neg, add_comm]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- Normalized total variation of `twoPointDFTMeasure a` under reflection `x ↦ -x` equals
`tanh(|a| / 2)`. -/
theorem tvDistHalf_twoPointDFTMeasure (a : ℝ) :
    tvDistHalf (twoPointDFTMeasure a) ((twoPointDFTMeasure a).map Neg.neg) =
      Real.tanh (|a| / 2) := by
  have _ : IsProbabilityMeasure (twoPointDFTMeasure a) := isProbabilityMeasure_twoPointDFTMeasure a
  have _ : IsProbabilityMeasure ((twoPointDFTMeasure a).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
  set ν := twoPointDFTMeasure a
  set ν_hat := ν.map Neg.neg
  have hν : ν =
      ENNReal.ofReal (logisticHalf a) • Measure.dirac a +
        ENNReal.ofReal (logisticHalf (-a)) • Measure.dirac (-a) :=
    twoPointDFTMeasure_def a
  have hν_hat : ν_hat =
      ENNReal.ofReal (logisticHalf (-a)) • Measure.dirac a +
        ENNReal.ofReal (logisticHalf a) • Measure.dirac (-a) :=
    twoPointDFTMeasure_map_neg a
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hpos : 0 < -a := neg_pos.mpr ha
    have hp_le : logisticHalf a ≤ logisticHalf (-a) := by
      have h1 : logisticHalf a < 1 / 2 := by
        have hsub := logisticHalf_sub_one_sub a
        have ht : Real.tanh (a / 2) < 0 := by
          have := tanh_pos_of_pos (show 0 < -a / 2 by linarith)
          rw [neg_div, Real.tanh_neg] at this
          linarith
        linarith
      rw [← one_sub_logisticHalf a]
      linarith
    have hge_pos : ν_hat.restrict (Ioi 0) ≤ ν.restrict (Ioi 0) := by
      rw [Measure.le_iff]
      intro t ht
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        hν, hν_hat,
        add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (ht.inter measurableSet_Ioi),
        Measure.dirac_apply' _ (ht.inter measurableSet_Ioi)]
      by_cases htna : -a ∈ t
      · suffices ENNReal.ofReal (logisticHalf a) ≤ ENNReal.ofReal (logisticHalf (-a)) by
          simpa [Set.indicator, not_lt.mpr ha.le, hpos, htna]
        exact ENNReal.ofReal_le_ofReal hp_le
      · simp [Set.indicator, not_lt.mpr ha.le, hpos, htna]
    have hle_nonpos : ν.restrict (Ioi 0)ᶜ ≤ ν_hat.restrict (Ioi 0)ᶜ := by
      rw [Measure.le_iff]
      intro t ht
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        hν, hν_hat,
        add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (ht.inter measurableSet_Ioi.compl),
        Measure.dirac_apply' _ (ht.inter measurableSet_Ioi.compl)]
      by_cases hta : a ∈ t
      · suffices ENNReal.ofReal (logisticHalf a) ≤ ENNReal.ofReal (logisticHalf (-a)) by
          simpa [Set.indicator, ha.le, not_le.mpr hpos, hta]
        exact ENNReal.ofReal_le_ofReal hp_le
      · simp [Set.indicator, ha.le, not_le.mpr hpos, hta]
    have hsplit := MeasureTheory.tvDist_restrict_add_compl
      (μ := ν) (ν := ν_hat) (s := Ioi (0 : ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
    rw [MeasureTheory.tvDist_of_ge hge_pos, MeasureTheory.tvDist_of_le hle_nonpos] at hsplit
    have h1 : (ν.restrict (Ioi 0)).real Set.univ = logisticHalf (-a) := by
      rw [measureReal_def, Measure.restrict_apply .univ, Set.univ_inter, hν]
      simp [Measure.dirac_apply' _ measurableSet_Ioi, hpos, not_lt.mpr ha.le,
        ENNReal.toReal_ofReal (logisticHalf_mem_Ioo (-a)).1.le]
    have h2 : (ν_hat.restrict (Ioi 0)).real Set.univ = logisticHalf a := by
      rw [measureReal_def, Measure.restrict_apply .univ, Set.univ_inter, hν_hat]
      simp [Measure.dirac_apply' _ measurableSet_Ioi, hpos, not_lt.mpr ha.le,
        ENNReal.toReal_ofReal (logisticHalf_mem_Ioo a).1.le]
    have h3 : (ν_hat.restrict (Ioi 0)ᶜ).real Set.univ = logisticHalf (-a) := by
      rw [measureReal_def, Measure.restrict_apply .univ, Set.univ_inter, hν_hat]
      simp [ha.le, not_le.mpr hpos,
        ENNReal.toReal_ofReal (logisticHalf_mem_Ioo (-a)).1.le]
    have h4 : (ν.restrict (Ioi 0)ᶜ).real Set.univ = logisticHalf a := by
      rw [measureReal_def, Measure.restrict_apply .univ, Set.univ_inter, hν]
      simp [ha.le, not_le.mpr hpos,
        ENNReal.toReal_ofReal (logisticHalf_mem_Ioo a).1.le]
    rw [h1, h2, h3, h4] at hsplit
    rw [tvDistHalf_def, ← hsplit, abs_of_neg ha, ← one_sub_logisticHalf a]
    have hsub := logisticHalf_sub_one_sub a
    rw [neg_div, Real.tanh_neg]
    linarith
  · have h0 : ν_hat = ν := by rw [hν_hat, hν]; simp
    simp [h0, tvDistHalf_self]
  · have hp_le : logisticHalf (-a) ≤ logisticHalf a := by
      have h1 : 1 / 2 < logisticHalf a := by
        have hsub := logisticHalf_sub_one_sub a
        have ht : 0 < Real.tanh (a / 2) := tanh_pos_of_pos (by linarith)
        linarith
      rw [← one_sub_logisticHalf a]
      linarith
    have hge_pos : ν_hat.restrict (Ioi 0) ≤ ν.restrict (Ioi 0) := by
      rw [Measure.le_iff]
      intro t ht
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        hν, hν_hat,
        add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (ht.inter measurableSet_Ioi),
        Measure.dirac_apply' _ (ht.inter measurableSet_Ioi)]
      by_cases hta : a ∈ t
      · suffices ENNReal.ofReal (logisticHalf (-a)) ≤ ENNReal.ofReal (logisticHalf a) by
          simpa [Set.indicator, ha, not_lt.mpr (neg_nonpos.mpr ha.le), hta]
        exact ENNReal.ofReal_le_ofReal hp_le
      · simp [Set.indicator, ha, not_lt.mpr (neg_nonpos.mpr ha.le), hta]
    have hle_nonpos : ν.restrict (Ioi 0)ᶜ ≤ ν_hat.restrict (Ioi 0)ᶜ := by
      rw [Measure.le_iff]
      intro t ht
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        hν, hν_hat,
        add_apply, smul_apply, smul_apply, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (ht.inter measurableSet_Ioi.compl),
        Measure.dirac_apply' _ (ht.inter measurableSet_Ioi.compl)]
      by_cases htna : -a ∈ t
      · suffices ENNReal.ofReal (logisticHalf (-a)) ≤ ENNReal.ofReal (logisticHalf a) by
          simpa [Set.indicator, not_le.mpr ha, neg_nonpos.mpr ha.le, htna]
        exact ENNReal.ofReal_le_ofReal hp_le
      · simp [Set.indicator, not_le.mpr ha, neg_nonpos.mpr ha.le, htna]
    have hsplit := MeasureTheory.tvDist_restrict_add_compl
      (μ := ν) (ν := ν_hat) (s := Ioi (0 : ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
    rw [MeasureTheory.tvDist_of_ge hge_pos, MeasureTheory.tvDist_of_le hle_nonpos] at hsplit
    have h1 : (ν.restrict (Ioi 0)).real Set.univ = logisticHalf a := by
      rw [measureReal_def, Measure.restrict_apply .univ, Set.univ_inter, hν]
      simp [Measure.dirac_apply' _ measurableSet_Ioi, ha, not_lt.mpr (neg_nonpos.mpr ha.le),
        ENNReal.toReal_ofReal (logisticHalf_mem_Ioo a).1.le]
    have h2 : (ν_hat.restrict (Ioi 0)).real Set.univ = logisticHalf (-a) := by
      rw [measureReal_def, Measure.restrict_apply .univ, Set.univ_inter, hν_hat]
      simp [Measure.dirac_apply' _ measurableSet_Ioi, ha, not_lt.mpr (neg_nonpos.mpr ha.le),
        ENNReal.toReal_ofReal (logisticHalf_mem_Ioo (-a)).1.le]
    have h3 : (ν_hat.restrict (Ioi 0)ᶜ).real Set.univ = logisticHalf a := by
      rw [measureReal_def, Measure.restrict_apply .univ, Set.univ_inter, hν_hat]
      simp [not_le.mpr ha, neg_nonpos.mpr ha.le,
        ENNReal.toReal_ofReal (logisticHalf_mem_Ioo a).1.le]
    have h4 : (ν.restrict (Ioi 0)ᶜ).real Set.univ = logisticHalf (-a) := by
      rw [measureReal_def, Measure.restrict_apply .univ, Set.univ_inter, hν]
      simp [not_le.mpr ha, neg_nonpos.mpr ha.le,
        ENNReal.toReal_ofReal (logisticHalf_mem_Ioo (-a)).1.le]
    rw [h1, h2, h3, h4] at hsplit
    rw [tvDistHalf_def, ← hsplit, abs_of_pos ha, ← one_sub_logisticHalf a]
    have hsub := logisticHalf_sub_one_sub a
    linarith

/-- Mean of `twoPointDFTMeasure a`: `∫ x, x ∂(twoPointDFTMeasure a) = |a| * tanh(|a| / 2)`. -/
theorem integral_id_twoPointDFTMeasure (a : ℝ) :
    ∫ x, x ∂(twoPointDFTMeasure a) = |a| * Real.tanh (|a| / 2) := by
  have hint1 : Integrable (fun x : ℝ ↦ x)
      (ENNReal.ofReal (logisticHalf a) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun x : ℝ ↦ x)
      (ENNReal.ofReal (logisticHalf (-a)) • Measure.dirac (-a)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointDFTMeasure_def, integral_add_measure hint1 hint2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (logisticHalf_mem_Ioo a).1.le,
    ENNReal.toReal_ofReal (logisticHalf_mem_Ioo (-a)).1.le,
    smul_eq_mul, smul_eq_mul, ← one_sub_logisticHalf a]
  have hdiff : logisticHalf a * a + (1 - logisticHalf a) * -a =
      (logisticHalf a - (1 - logisticHalf a)) * a := by ring
  rw [hdiff, logisticHalf_sub_one_sub]
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, mul_comm]
  · rw [abs_of_nonpos ha, neg_div, Real.tanh_neg]
    ring

/-- Exact saturation identity for the two-point DFT kernel (Eq. (38)):
`⟨x⟩_{f_a} = B(Δ(f_a, \hat{f}_a))`. -/
theorem integral_id_twoPointDFTMeasure_eq_bound (a : ℝ) :
    ∫ x, x ∂(twoPointDFTMeasure a) =
      involutionKLBound
        (tvDistHalf (twoPointDFTMeasure a) ((twoPointDFTMeasure a).map Neg.neg)) := by
  rw [integral_id_twoPointDFTMeasure, tvDistHalf_twoPointDFTMeasure, involutionKLBound_tanh_half]

private lemma measurable_tanh_half : Measurable (fun x : ℝ ↦ Real.tanh (x / 2)) :=
  (Real.continuous_tanh.comp (continuous_id.div_const 2)).measurable

private lemma measurable_tanh_abs_half : Measurable (fun x : ℝ ↦ Real.tanh (|x| / 2)) :=
  (Real.continuous_tanh.comp (continuous_abs.div_const 2)).measurable

private lemma tanh_abs_half_nonneg (x : ℝ) : 0 ≤ Real.tanh (|x| / 2) :=
  Real.tanh_nonneg (by positivity)

private lemma abs_mul_tanh_half_eq_self_mul_tanh_half (x : ℝ) :
    |x| * Real.tanh (|x| / 2) = x * Real.tanh (x / 2) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, neg_div, Real.tanh_neg]
    ring

private lemma exp_add_one_mul_tanh_half (x : ℝ) :
    (Real.exp x + 1) * Real.tanh (x / 2) = Real.exp x - 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hhalf : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add, add_halves]
  have hinv : Real.exp (-(x / 2)) = (Real.exp (x / 2))⁻¹ := Real.exp_neg (x / 2)
  have he_pos : 0 < Real.exp (x / 2) := Real.exp_pos (x / 2)
  have hden : (Real.exp (x / 2) + (Real.exp (x / 2))⁻¹) / 2 ≠ 0 := by positivity
  rw [hinv]
  field_simp [hden, he_pos.ne']
  nlinarith [hhalf]

private lemma exp_add_one_mul_tanh_abs_half (x : ℝ) :
    (Real.exp x + 1) * Real.tanh (|x| / 2) = |Real.exp x - 1| := by
  rcases le_total 0 x with hx | hx
  · have hexp : 1 ≤ Real.exp x := Real.one_le_exp hx
    rw [abs_of_nonneg hx, exp_add_one_mul_tanh_half, abs_of_nonneg (sub_nonneg.mpr hexp)]
  · have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    rw [abs_of_nonpos hx, neg_div, Real.tanh_neg, mul_neg, exp_add_one_mul_tanh_half,
      abs_of_nonpos (sub_nonpos.mpr hexp), neg_sub]

private lemma integrable_id_entropyProdLaw {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_meas : Measurable m)
    (hfin : klDiv μ (μ.map m) ≠ ∞) :
    Integrable (fun x : ℝ ↦ x) (entropyProdLaw μ m) := by
  have _ : IsProbabilityMeasure (μ.map m) :=
    (Measure.isProbabilityMeasure_map_iff hm_meas.aemeasurable).mpr ‹_›
  obtain ⟨_, hint⟩ := klDiv_ne_top_iff.mp hfin
  rw [entropyProdLaw_def]
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_llr μ (μ.map m)).aemeasurable).mpr hint

private lemma integrable_abs_mul_tanh_half_entropyProdLaw {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {m : S → S} (hm_meas : Measurable m)
    (hfin : klDiv μ (μ.map m) ≠ ∞) :
    Integrable (fun x : ℝ ↦ |x| * Real.tanh (|x| / 2)) (entropyProdLaw μ m) := by
  refine (integrable_id_entropyProdLaw μ hm_meas hfin).norm.mono'
    (continuous_abs.measurable.mul measurable_tanh_abs_half).aestronglyMeasurable ?_
  filter_upwards with x
  have hle : Real.tanh (|x| / 2) ≤ 1 := (Real.tanh_lt_one _).le
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg x) (tanh_abs_half_nonneg x)), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg x) hle

private lemma integrable_tanh_half_of_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (fun x : ℝ ↦ Real.tanh (|x| / 2)) ν := by
  refine (integrable_const (1 : ℝ)).mono' measurable_tanh_abs_half.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (tanh_abs_half_nonneg x)]
  exact (Real.tanh_lt_one _).le

private lemma isProbabilityMeasure_entropyProdLaw_neg {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] (m : S → S) :
    IsProbabilityMeasure ((entropyProdLaw μ m).map Neg.neg) :=
  have _ : IsProbabilityMeasure (entropyProdLaw μ m) := isProbabilityMeasure_entropyProdLaw μ m
  (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›

private lemma ac_entropyProdLaw_neg {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    entropyProdLaw μ m ≪ (entropyProdLaw μ m).map Neg.neg := by
  conv_lhs => rw [entropyProdLaw_eq_withDensity_exp μ hm_inv hm_meas h_ac]
  exact withDensity_absolutelyContinuous _ _

private lemma rnDeriv_entropyProdLaw_neg_ae {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    ∀ᵐ x ∂((entropyProdLaw μ m).map Neg.neg),
      ((entropyProdLaw μ m).rnDeriv ((entropyProdLaw μ m).map Neg.neg) x).toReal = Real.exp x := by
  have _ : IsProbabilityMeasure ((entropyProdLaw μ m).map Neg.neg) :=
    isProbabilityMeasure_entropyProdLaw_neg μ m
  have hdft := entropyProdLaw_eq_withDensity_exp μ hm_inv hm_meas h_ac
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp x)) :=
    ENNReal.measurable_ofReal.comp Real.measurable_exp
  have hrn := Measure.rnDeriv_withDensity ((entropyProdLaw μ m).map Neg.neg) hmeas
  filter_upwards [hrn] with x hx
  have h1 : (entropyProdLaw μ m).rnDeriv ((entropyProdLaw μ m).map Neg.neg) x =
      ENNReal.ofReal (Real.exp x) := by
    conv_lhs => arg 1; rw [hdft]
    exact hx
  rw [h1, ENNReal.toReal_ofReal (Real.exp_nonneg x)]

/-- First Appendix expectation identity (`paper.tex`, line 319):
`∫ x, |x| * tanh(|x| / 2) ∂ν = ∫ x, x ∂ν` for `ν = entropyProdLaw μ m`. -/
theorem integral_abs_mul_tanh_half_entropyProdLaw {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (hfin : klDiv μ (μ.map m) ≠ ∞) :
    ∫ x, |x| * Real.tanh (|x| / 2) ∂(entropyProdLaw μ m) = ∫ x, x ∂(entropyProdLaw μ m) := by
  have _ : IsProbabilityMeasure (entropyProdLaw μ m) := isProbabilityMeasure_entropyProdLaw μ m
  have _ : IsProbabilityMeasure ((entropyProdLaw μ m).map Neg.neg) :=
    isProbabilityMeasure_entropyProdLaw_neg μ m
  obtain ⟨h_ac, _⟩ := klDiv_ne_top_iff.mp hfin
  set ν := entropyProdLaw μ m
  set ν_hat := ν.map Neg.neg
  have hrn := rnDeriv_entropyProdLaw_neg_ae μ hm_inv hm_meas h_ac
  have h_ac_ν : ν ≪ ν_hat := ac_entropyProdLaw_neg μ hm_inv hm_meas h_ac
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := integrable_id_entropyProdLaw μ hm_meas hfin
  have hint_id_hat : Integrable (fun x : ℝ ↦ x) ν_hat :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_neg.aemeasurable).mpr hint_id.neg
  have hint_exp_id : Integrable (fun x : ℝ ↦ Real.exp x * x) ν_hat :=
    ((integrable_toReal_rnDeriv_mul_iff h_ac_ν).mpr hint_id).congr
      (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have hint_tan : Integrable (fun x : ℝ ↦ x * Real.tanh (x / 2)) ν := by
    simpa only [abs_mul_tanh_half_eq_self_mul_tanh_half] using
      integrable_abs_mul_tanh_half_entropyProdLaw μ hm_meas hfin
  have hint_exp_tan : Integrable (fun x : ℝ ↦ Real.exp x * (x * Real.tanh (x / 2))) ν_hat :=
    ((integrable_toReal_rnDeriv_mul_iff h_ac_ν).mpr hint_tan).congr
      (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have h_meas_xtan : Measurable (fun x : ℝ ↦ x * Real.tanh (x / 2)) :=
    measurable_id.mul measurable_tanh_half
  have hint_tan_hat : Integrable (fun x : ℝ ↦ x * Real.tanh (x / 2)) ν_hat := by
    have hcongr : Integrable (fun x : ℝ ↦ (-x) * Real.tanh ((-x) / 2)) ν := by
      refine hint_tan.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [neg_div, Real.tanh_neg]; ring
    exact (integrable_map_measure h_meas_xtan.aestronglyMeasurable
      measurable_neg.aemeasurable).mpr hcongr
  have h1 : ∫ x, x * Real.tanh (x / 2) ∂ν = ∫ x, Real.exp x * (x * Real.tanh (x / 2)) ∂ν_hat := by
    rw [← MeasureTheory.integral_toReal_rnDeriv_mul h_ac_ν]
    exact integral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have h2 : ∫ x, x * Real.tanh (x / 2) ∂ν = ∫ x, x * Real.tanh (x / 2) ∂ν_hat := by
    rw [integral_map measurable_neg.aemeasurable h_meas_xtan.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [neg_div, Real.tanh_neg]; ring
  have h3 : ∫ x, x ∂ν = ∫ x, Real.exp x * x ∂ν_hat := by
    rw [← MeasureTheory.integral_toReal_rnDeriv_mul h_ac_ν]
    exact integral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have h4 : ∫ x, x ∂ν = -∫ x, x ∂ν_hat := by
    have hmap_id : ∫ x, x ∂ν_hat = ∫ x, -x ∂ν :=
      integral_map measurable_neg.aemeasurable measurable_id.aestronglyMeasurable
    rw [hmap_id, integral_neg, neg_neg]
  have hsum : 2 * ∫ x, x * Real.tanh (x / 2) ∂ν = 2 * ∫ x, x ∂ν := by
    calc 2 * ∫ x, x * Real.tanh (x / 2) ∂ν
        = (∫ x, Real.exp x * (x * Real.tanh (x / 2)) ∂ν_hat) +
            ∫ x, x * Real.tanh (x / 2) ∂ν_hat := by linarith [h1, h2]
      _ = ∫ x, (Real.exp x * (x * Real.tanh (x / 2)) + x * Real.tanh (x / 2)) ∂ν_hat :=
          (integral_add hint_exp_tan hint_tan_hat).symm
      _ = ∫ x, (Real.exp x * x - x) ∂ν_hat := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          have halg : Real.exp x * (x * Real.tanh (x / 2)) + x * Real.tanh (x / 2) =
              ((Real.exp x + 1) * Real.tanh (x / 2)) * x := by ring
          rw [halg, exp_add_one_mul_tanh_half]
          ring
      _ = (∫ x, Real.exp x * x ∂ν_hat) - ∫ x, x ∂ν_hat :=
          integral_sub hint_exp_id hint_id_hat
      _ = 2 * ∫ x, x ∂ν := by linarith [h3, h4]
  simp only [abs_mul_tanh_half_eq_self_mul_tanh_half]
  linarith

/-- Second Appendix expectation identity (`paper.tex`, line 319):
`∫ x, tanh(|x| / 2) ∂ν = Δ(ν, ν.map Neg.neg)` for `ν = entropyProdLaw μ m`. -/
theorem integral_tanh_half_entropyProdLaw {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    ∫ x, Real.tanh (|x| / 2) ∂(entropyProdLaw μ m) =
      tvDistHalf (entropyProdLaw μ m) ((entropyProdLaw μ m).map Neg.neg) := by
  have _ : IsProbabilityMeasure (entropyProdLaw μ m) := isProbabilityMeasure_entropyProdLaw μ m
  have _ : IsProbabilityMeasure ((entropyProdLaw μ m).map Neg.neg) :=
    isProbabilityMeasure_entropyProdLaw_neg μ m
  set ν := entropyProdLaw μ m
  set ν_hat := ν.map Neg.neg
  have hrn := rnDeriv_entropyProdLaw_neg_ae μ hm_inv hm_meas h_ac
  have h_ac_ν : ν ≪ ν_hat := ac_entropyProdLaw_neg μ hm_inv hm_meas h_ac
  have hint_t : Integrable (fun x : ℝ ↦ Real.tanh (|x| / 2)) ν := integrable_tanh_half_of_prob ν
  have hint_t_hat : Integrable (fun x : ℝ ↦ Real.tanh (|x| / 2)) ν_hat :=
    integrable_tanh_half_of_prob ν_hat
  have hint_exp_t : Integrable (fun x : ℝ ↦ Real.exp x * Real.tanh (|x| / 2)) ν_hat :=
    ((integrable_toReal_rnDeriv_mul_iff h_ac_ν).mpr hint_t).congr
      (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have h1 : ∫ x, Real.tanh (|x| / 2) ∂ν = ∫ x, Real.exp x * Real.tanh (|x| / 2) ∂ν_hat := by
    rw [← MeasureTheory.integral_toReal_rnDeriv_mul h_ac_ν]
    exact integral_congr_ae (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  have h2 : ∫ x, Real.tanh (|x| / 2) ∂ν = ∫ x, Real.tanh (|x| / 2) ∂ν_hat := by
    rw [integral_map measurable_neg.aemeasurable measurable_tanh_abs_half.aestronglyMeasurable]
    simp only [abs_neg]
  have htv : tvDist ν ν_hat = ∫ x, |Real.exp x - 1| ∂ν_hat := by
    rw [MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac h_ac_ν]
    refine integral_congr_ae (hrn.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, abs_sub_comm]
  rw [tvDistHalf_def, htv]
  have hsum : 2 * ∫ x, Real.tanh (|x| / 2) ∂ν = ∫ x, |Real.exp x - 1| ∂ν_hat := by
    calc 2 * ∫ x, Real.tanh (|x| / 2) ∂ν
        = (∫ x, Real.exp x * Real.tanh (|x| / 2) ∂ν_hat) +
            ∫ x, Real.tanh (|x| / 2) ∂ν_hat := by linarith [h1, h2]
      _ = ∫ x, (Real.exp x * Real.tanh (|x| / 2) + Real.tanh (|x| / 2)) ∂ν_hat :=
          (integral_add hint_exp_t hint_t_hat).symm
      _ = ∫ x, |Real.exp x - 1| ∂ν_hat := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [← add_one_mul, exp_add_one_mul_tanh_abs_half]
  linarith

end TwoPointDFTKernel

/-! ### General measurable-space involution KL–TV inequality (Eq. (38)) -/

section GeneralMeasurableBound

private lemma tvDistHalf_lt_one_of_ac_involutive {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (h_ac : μ ≪ μ.map m) :
    tvDistHalf μ (μ.map m) < 1 := by
  have _ : IsProbabilityMeasure (entropyProdLaw μ m) := isProbabilityMeasure_entropyProdLaw μ m
  rw [← tvDistHalf_entropyProdLaw_neg_eq μ hm_inv hm_meas h_ac,
    ← integral_tanh_half_entropyProdLaw μ hm_inv hm_meas h_ac]
  have hpos : 0 < ∫ x, (1 - Real.tanh (|x| / 2)) ∂(entropyProdLaw μ m) := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ sub_nonneg.mpr (Real.tanh_lt_one _).le)
      ((integrable_const (1 : ℝ)).sub (integrable_tanh_half_of_prob _))).mpr ?_
    have hsupp : Function.support (fun x : ℝ ↦ 1 - Real.tanh (|x| / 2)) = Set.univ := by
      ext x; simp [sub_ne_zero, (Real.tanh_lt_one _).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_tanh_half_of_prob _),
    integral_const, probReal_univ, smul_eq_mul, mul_one] at hpos
  linarith

/-- **General Measurable-Space Involution KL–TV Inequality — real finite-divergence form
(Appendix, Eq. (38))**: for any probability space `(S, μ)` and measurable involution `m : S → S`
with `klDiv μ (μ.map m) ≠ ∞`, `B(Δ(μ, μ.map m)) ≤ (klDiv μ (μ.map m)).toReal`. -/
theorem involutionKLBound_tvDistHalf_le_toReal_klDiv_of_involutive {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) (hfin : klDiv μ (μ.map m) ≠ ∞) :
    involutionKLBound (tvDistHalf μ (μ.map m)) ≤ (klDiv μ (μ.map m)).toReal := by
  have _ : IsProbabilityMeasure (entropyProdLaw μ m) := isProbabilityMeasure_entropyProdLaw μ m
  obtain ⟨h_ac, _⟩ := klDiv_ne_top_iff.mp hfin
  set ν := entropyProdLaw μ m
  set g : ℝ → ℝ := fun x ↦ Real.tanh (|x| / 2)
  have hg_mem : ∀ᵐ x ∂ν, g x ∈ Ico (0 : ℝ) 1 := ae_of_all _ fun x ↦
    ⟨tanh_abs_half_nonneg x, Real.tanh_lt_one _⟩
  have hg_int : Integrable g ν := integrable_tanh_half_of_prob ν
  have hBg_eq : (fun x ↦ involutionKLBound (g x)) = fun x ↦ |x| * Real.tanh (|x| / 2) := by
    ext x; exact involutionKLBound_tanh_half x
  have hBg_int : Integrable (fun x ↦ involutionKLBound (g x)) ν := by
    rw [hBg_eq]; exact integrable_abs_mul_tanh_half_entropyProdLaw μ hm_meas hfin
  have hjensen := PaperLib.ConvexOn.map_integral_le_real
    convexOn_involutionKLBound_Ico hg_mem hg_int hBg_int
  have hL : ∫ x, g x ∂ν = tvDistHalf μ (μ.map m) := by
    rw [integral_tanh_half_entropyProdLaw μ hm_inv hm_meas h_ac,
      tvDistHalf_entropyProdLaw_neg_eq μ hm_inv hm_meas h_ac]
  have hR : ∫ x, involutionKLBound (g x) ∂ν = (klDiv μ (μ.map m)).toReal := by
    rw [hBg_eq, integral_abs_mul_tanh_half_entropyProdLaw μ hm_inv hm_meas hfin,
      toReal_klDiv_eq_integral_id_entropyProdLaw μ hm_meas hfin]
  rwa [hL, hR] at hjensen

/-- **General Measurable-Space Involution KL–TV Inequality — unconditional `ℝ≥0∞` form
(Appendix, Eq. (38))**: for any probability space `(S, μ)` and measurable involution `m : S → S`,
`eInvolutionKLBound (Δ(μ, μ.map m)) ≤ klDiv μ (μ.map m)`. -/
theorem eInvolutionKLBound_tvDistHalf_le_klDiv_of_involutive {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {m : S → S} (hm_inv : Function.Involutive m)
    (hm_meas : Measurable m) :
    eInvolutionKLBound (tvDistHalf μ (μ.map m)) ≤ klDiv μ (μ.map m) := by
  by_cases hfin : klDiv μ (μ.map m) = ∞
  · rw [hfin]; exact le_top
  · obtain ⟨h_ac, _⟩ := klDiv_ne_top_iff.mp hfin
    rw [eInvolutionKLBound_of_lt_one (tvDistHalf_lt_one_of_ac_involutive μ hm_inv hm_meas h_ac)]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mpr
      (involutionKLBound_tvDistHalf_le_toReal_klDiv_of_involutive μ hm_inv hm_meas hfin)

end GeneralMeasurableBound

end Papers.arxiv_2204_00875
