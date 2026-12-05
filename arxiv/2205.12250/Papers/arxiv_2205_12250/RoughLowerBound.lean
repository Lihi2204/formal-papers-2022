module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12250.FourierOverlap
public import Papers.arxiv_2205_12250.WeightConcentration

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Roughness Hierarchy, Gaussian Overlap Concentration, and Quadrant Bounds

Formalizes the implication from rough to generalized rough activations (`sec:generalrough`),
Gaussian overlap-line diagonal concentration (`\eqref{D_e_det}`, `\eqref{depends_on_product}`,
`\eqref{diagonalconcentration}`), and the diagonal and off-diagonal frequency quadrant bounds for
un-antisymmetrized high-pass single neurons (`\eqref{h_iint}`–`\eqref{offdiag}`). Cross-term
estimates, `lem:lowerlemma`, and Theorem 2 (`thm:roughthm`) are in `RoughLowerBoundMain`.

## Main declarations

* Roughness hierarchy: `IsRoughActivation.isGeneralizedRoughActivation`,
  `exists_freqTail_doubling_of_isRough`.
* Gaussian diagonal concentration: `overlapLine_gaussEnv_eq_det_expInner`,
  `overlapLine_gaussEnv_gm`, `norm_overlapLine_gaussEnv_le`.
* Quadrant bounds: `rhoNormSq_singleNeuron_highPass_gaussEnv_eq`,
  `rhoNormSq_singleNeuron_highPass_gaussEnv_ge`.

## Source correspondence

* Section 3 (Definition 2, item 2) and Appendix C (`sec:generalrough`, `def:generalrough`):
  `IsRoughActivation.isGeneralizedRoughActivation`.
* Section 7 (`\eqref{D_e_det}`, `\eqref{depends_on_product}`, `\eqref{diagonalconcentration}`):
  `overlapLine_gaussEnv_eq_det_expInner`, `overlapLine_gaussEnv_gm`,
  `norm_overlapLine_gaussEnv_le`.
* Section 8 (`\eqref{h_iint}`–`\eqref{offdiag}`):
  `rhoNormSq_singleNeuron_highPass_gaussEnv_eq`, `rhoNormSq_singleNeuron_highPass_gaussEnv_ge`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped ComplexConjugate InnerProductSpace Matrix NNReal ENNReal Topology BigOperators

/-! ### 1. Integration Helpers on Half-Lines and Products -/
section IntegralHelpers

private lemma ae_set_le_abs_eq_Iio_union_Ioi (t : ℝ) :
    {θ : ℝ | t ≤ |θ|} =ᵐ[volume] Set.Iio (-t) ∪ Set.Ioi t := by
  have hsub : ({θ : ℝ | t ≤ |θ|} \ (Set.Iio (-t) ∪ Set.Ioi t)) ⊆ {-t, t} := by
    intro θ hθ
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_or, not_lt, Set.mem_insert_iff, Set.mem_singleton_iff] at hθ ⊢
    rcases le_abs.mp hθ.1 with h1 | h2
    · exact Or.inr (le_antisymm hθ.2.2 h1)
    · exact Or.inl (by linarith [hθ.2.1])
  have hsub2 : ((Set.Iio (-t) ∪ Set.Ioi t) \ {θ : ℝ | t ≤ |θ|}) = ∅ := by
    ext θ; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]
    rintro (h1 | h2)
    · exact le_abs.mpr (Or.inr (by linarith))
    · exact le_abs.mpr (Or.inl h2.le)
  refine ae_iff.mpr (measure_mono_null ?_ ((Set.toFinite {-t, t}).measure_zero volume))
  intro θ hθ
  by_cases hm : θ ∈ {θ : ℝ | t ≤ |θ|}
  · have hnm : θ ∉ Set.Iio (-t) ∪ Set.Ioi t := fun h ↦ hθ ⟨fun _ ↦ h, fun _ ↦ hm⟩
    exact hsub ⟨hm, hnm⟩
  · have hm2 : θ ∈ Set.Iio (-t) ∪ Set.Ioi t := by
      by_contra hnm; exact hθ ⟨fun h ↦ absurd h hm, fun h ↦ absurd h hnm⟩
    have hempty : θ ∈ ((Set.Iio (-t) ∪ Set.Ioi t) \ {θ : ℝ | t ≤ |θ|}) := ⟨hm2, hm⟩
    rw [hsub2] at hempty; exact False.elim hempty

private lemma ae_set_lt_abs_eq_Iio_union_Ioi (t : ℝ) :
    {θ : ℝ | t < |θ|} =ᵐ[volume] Set.Iio (-t) ∪ Set.Ioi t := by
  have heq : {θ : ℝ | t < |θ|} = Set.Iio (-t) ∪ Set.Ioi t := by
    ext θ; simp [lt_abs, lt_neg, or_comm]
  rw [heq]

private lemma integrableOn_Iio_neg_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (t : ℝ) :
    IntegrableOn f (Set.Iio (-t)) ↔ IntegrableOn (fun θ : ℝ ↦ f (-θ)) (Set.Ioi t) := by
  have hpre : Neg.neg ⁻¹' Set.Iio (-t) = Set.Ioi t := by ext x; simp
  have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Set.Iio (-t))
  rw [hpre] at hmp
  exact hmp.symm

private lemma setIntegral_Iio_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) :
    (∫ θ in Set.Iio (-t), f θ) = ∫ θ in Set.Ioi t, f (-θ) := by
  have hpre : Neg.neg ⁻¹' Set.Iio (-t) = Set.Ioi t := by ext x; simp
  have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Iio (-t))
  rw [hpre] at h
  exact h.symm

private lemma integral_Ioi_mul_exp_neg_mul_sq {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, t * Real.exp (-c * t ^ 2) = Real.exp (-c * a ^ 2) / (2 * c) := by
  let g : ℝ → ℝ := fun t ↦ -(Real.exp (-c * t ^ 2) / (2 * c))
  have hderiv : ∀ t ∈ Set.Ioi a, HasDerivAt g (t * Real.exp (-c * t ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -c * s ^ 2) (-c * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-c))
    convert (h1.exp.div_const (2 * c)).neg using 1
    field_simp [hc.ne']
  have hnonneg : ∀ t ∈ Set.Ioi a, 0 ≤ t * Real.exp (-c * t ^ 2) := fun t ht ↦
    mul_nonneg (le_trans ha (le_of_lt ht)) (Real.exp_pos _).le
  have htend_exp : Tendsto (fun t : ℝ ↦ -c * t ^ 2) atTop atBot := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hmul : Tendsto (fun t : ℝ ↦ c * t ^ 2) atTop atTop := hsq.const_mul_atTop hc
    exact (tendsto_neg_atTop_atBot.comp hmul).congr fun t ↦ by simp [neg_mul]
  have htend : Tendsto g atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ ↦ -(Real.exp (-c * t ^ 2) / (2 * c))) atTop (𝓝 0)
    have h0 : Tendsto (fun t : ℝ ↦ -(Real.exp (-c * t ^ 2) / (2 * c))) atTop
        (𝓝 (-(0 / (2 * c)))) :=
      ((Real.tendsto_exp_atBot.comp htend_exp).div_const (2 * c)).neg
    simpa using h0
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop) hderiv hnonneg htend]
  simp [g]

private lemma integrableOn_Ioi_mul_exp_neg_mul_sq {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2)) (Set.Ioi a) := by
  let g : ℝ → ℝ := fun t ↦ -(Real.exp (-c * t ^ 2) / (2 * c))
  have hderiv : ∀ t ∈ Set.Ioi a, HasDerivAt g (t * Real.exp (-c * t ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -c * s ^ 2) (-c * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (-c))
    convert (h1.exp.div_const (2 * c)).neg using 1
    field_simp [hc.ne']
  have hnonneg : ∀ t ∈ Set.Ioi a, 0 ≤ t * Real.exp (-c * t ^ 2) := fun t ht ↦
    mul_nonneg (le_trans ha (le_of_lt ht)) (Real.exp_pos _).le
  have htend_exp : Tendsto (fun t : ℝ ↦ -c * t ^ 2) atTop atBot := by
    have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    exact (tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop hc)).congr fun t ↦ by simp [neg_mul]
  have htend : Tendsto g atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ ↦ -(Real.exp (-c * t ^ 2) / (2 * c))) atTop (𝓝 0)
    simpa using ((Real.tendsto_exp_atBot.comp htend_exp).div_const (2 * c)).neg
  exact integrableOn_Ioi_deriv_of_nonneg (by fun_prop) hderiv hnonneg htend

private lemma integral_Ioi_exp_mul_eq_gaussianReal {σ : ℝ} (hσ : 0 < σ) (g : ℝ → ℝ)
    (hg_int : Integrable (fun z : ℝ ↦ g |z|) (gaussianReal 0 (Real.toNNReal (σ ^ 2)))) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / (2 * σ ^ 2)) * g u =
      (Real.sqrt (2 * Real.pi) * σ / 2) *
        ∫ z : ℝ, g |z| ∂(gaussianReal 0 (Real.toNNReal (σ ^ 2))) := by
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
  have hv_ne : v ≠ 0 := by intro h; rw [h, NNReal.coe_zero] at hv_coe; linarith [sq_pos_of_pos hσ]
  have hsqrt_v : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt (2 * Real.pi) * σ := by
    rw [hv_coe, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hpdf : ∀ z : ℝ, gaussianPDFReal 0 v z =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-z ^ 2 / (2 * σ ^ 2)) := fun z ↦ by
    rw [gaussianPDFReal_def, hsqrt_v, hv_coe]; simp [sub_zero]
  have hg_pdf : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 v z * g |z|) := by
    have hwd : gaussianReal 0 v = volume.withDensity (gaussianPDF 0 v) :=
      gaussianReal_of_var_ne_zero 0 hv_ne
    rw [hwd] at hg_int
    have h1 := (integrable_withDensity_iff (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).mp hg_int
    refine h1.congr (ae_of_all _ fun z ↦ ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v z), mul_comm]
  have hsplit : (∫ z : ℝ, gaussianPDFReal 0 v z * g |z|) =
      (∫ z in Set.Iio (0 : ℝ), gaussianPDFReal 0 v z * g |z|) +
        ∫ z in Set.Ioi (0 : ℝ), gaussianPDFReal 0 v z * g |z| := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hg_pdf.integrableOn hg_pdf.integrableOn,
      setIntegral_congr_set Iio_ae_eq_Iic.symm]
  have hneg_eq : (∫ z in Set.Iio (0 : ℝ), gaussianPDFReal 0 v z * g |z|) =
      ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 v u * g u := by
    rw [← neg_zero, setIntegral_Iio_neg, neg_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [abs_neg, abs_of_pos (Set.mem_Ioi.mp hu), hpdf (-u), hpdf u, neg_sq]
  have hpos_eq : (∫ z in Set.Ioi (0 : ℝ), gaussianPDFReal 0 v z * g |z|) =
      ∫ u in Set.Ioi (0 : ℝ), gaussianPDFReal 0 v u * g u :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [abs_of_pos (Set.mem_Ioi.mp hu)]
  have hfull : ∫ z : ℝ, g |z| ∂(gaussianReal 0 v) =
      2 * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / (2 * σ ^ 2)) * g u) := by
    rw [integral_gaussianReal_eq_integral_smul hv_ne]
    simp_rw [smul_eq_mul]
    rw [hsplit, hneg_eq, hpos_eq, ← two_mul]
    congr 1
    simp_rw [hpdf, mul_assoc]
    rw [integral_const_mul]
  rw [hfull]
  have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hne2 : σ ≠ 0 := hσ.ne'
  field_simp [hne1, hne2]

end IntegralHelpers

/-! ### 2. Roughness Implies Generalized Roughness (`sec:generalrough`, `def:generalrough`) -/
section RoughToGeneralized

/-- Any rough activation function (`1 < k`) satisfies the generalized roughness condition with
tail decay exponent `K = 2 * k - 1`. -/
theorem IsRoughActivation.isGeneralizedRoughActivation {τhat : ℝ → ℂ} {k : ℝ}
    (hrough : IsRoughActivation τhat k) (hmeas : Measurable τhat)
    (hint : ∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|}) :
    IsGeneralizedRoughActivation τhat (2 * k - 1) := by
  rcases hrough with ⟨hk, zPos, zNeg, hzPos, hzNeg, c, C, t₀, hc, hcC, ht₀, hpos_asymp, hneg_asymp⟩
  have hC_pos : 0 < C := lt_of_lt_of_le hc hcC
  have hK_pos : 0 < 2 * k - 1 := by linarith
  let C_up : ℝ := C ^ 2 * max (‖zPos‖ ^ 2) (‖zNeg‖ ^ 2)
  let c_lo : ℝ := c ^ 2 * min (‖zPos‖ ^ 2) (‖zNeg‖ ^ 2)
  have hC_up_pos : 0 < C_up := by
    have : 0 < ‖zPos‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzPos)
    exact mul_pos (sq_pos_of_pos hC_pos) (lt_of_lt_of_le this (le_max_left _ _))
  have hc_lo_pos : 0 < c_lo := by
    have h1 : 0 < ‖zPos‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzPos)
    have h2 : 0 < ‖zNeg‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzNeg)
    exact mul_pos (sq_pos_of_pos hc) (lt_min h1 h2)
  have hpoint_pos : ∀ θ : ℝ, t₀ ≤ θ →
      c_lo * θ ^ (-(2 * k)) ≤ ‖τhat θ‖ ^ 2 ∧ ‖τhat θ‖ ^ 2 ≤ C_up * θ ^ (-(2 * k)) := by
    intro θ hθ
    obtain ⟨r, hr_lo, hr_hi, hτ⟩ := hpos_asymp θ hθ
    have hθ_pos : 0 < θ := lt_of_lt_of_le ht₀ hθ
    have hr_nn : 0 ≤ r := le_trans (by positivity) hr_lo
    have hnorm : ‖τhat θ‖ ^ 2 = r ^ 2 * ‖zPos‖ ^ 2 := by
      rw [hτ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn, mul_pow]
    have hpow_eq : (θ ^ (-k)) ^ 2 = θ ^ (-(2 * k)) := by
      rw [← Real.rpow_natCast (θ ^ (-k)) 2, ← Real.rpow_mul hθ_pos.le]; congr 1; push_cast; ring
    refine ⟨?_, ?_⟩
    · calc c_lo * θ ^ (-(2 * k))
          = (c * θ ^ (-k)) ^ 2 * min (‖zPos‖ ^ 2) (‖zNeg‖ ^ 2) := by
            rw [mul_pow, hpow_eq]; dsimp [c_lo]; ring
        _ ≤ r ^ 2 * ‖zPos‖ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hr_lo 2) (min_le_left _ _)
              (by positivity) (by positivity)
        _ = ‖τhat θ‖ ^ 2 := hnorm.symm
    · calc ‖τhat θ‖ ^ 2 = r ^ 2 * ‖zPos‖ ^ 2 := hnorm
        _ ≤ (C * θ ^ (-k)) ^ 2 * max (‖zPos‖ ^ 2) (‖zNeg‖ ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ hr_nn hr_hi 2) (le_max_left _ _)
              (by positivity) (by positivity)
        _ = C_up * θ ^ (-(2 * k)) := by rw [mul_pow, hpow_eq]; dsimp [C_up]; ring
  have hpoint_neg : ∀ θ : ℝ, θ ≤ -t₀ →
      c_lo * (-θ) ^ (-(2 * k)) ≤ ‖τhat θ‖ ^ 2 ∧
        ‖τhat θ‖ ^ 2 ≤ C_up * (-θ) ^ (-(2 * k)) := by
    intro θ hθ
    obtain ⟨r, hr_lo, hr_hi, hτ⟩ := hneg_asymp θ hθ
    have hθ_pos : 0 < -θ := by linarith
    have hr_nn : 0 ≤ r := le_trans (by positivity) hr_lo
    have hnorm : ‖τhat θ‖ ^ 2 = r ^ 2 * ‖zNeg‖ ^ 2 := by
      rw [hτ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn, mul_pow]
    have hpow_eq : ((-θ) ^ (-k)) ^ 2 = (-θ) ^ (-(2 * k)) := by
      rw [← Real.rpow_natCast ((-θ) ^ (-k)) 2, ← Real.rpow_mul hθ_pos.le]; congr 1; push_cast; ring
    refine ⟨?_, ?_⟩
    · calc c_lo * (-θ) ^ (-(2 * k))
          = (c * (-θ) ^ (-k)) ^ 2 * min (‖zPos‖ ^ 2) (‖zNeg‖ ^ 2) := by
            rw [mul_pow, hpow_eq]; dsimp [c_lo]; ring
        _ ≤ r ^ 2 * ‖zNeg‖ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hr_lo 2) (min_le_right _ _)
              (by positivity) (by positivity)
        _ = ‖τhat θ‖ ^ 2 := hnorm.symm
    · calc ‖τhat θ‖ ^ 2 = r ^ 2 * ‖zNeg‖ ^ 2 := hnorm
        _ ≤ (C * (-θ) ^ (-k)) ^ 2 * max (‖zPos‖ ^ 2) (‖zNeg‖ ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ hr_nn hr_hi 2) (le_max_right _ _)
              (by positivity) (by positivity)
        _ = C_up * (-θ) ^ (-(2 * k)) := by rw [mul_pow, hpow_eq]; dsimp [C_up]; ring
  have hIoi_bounds : ∀ t : ℝ, t₀ ≤ t →
      (c_lo / (2 * k - 1)) * t ^ (-(2 * k - 1)) ≤ ∫ θ in Set.Ioi t, ‖τhat θ‖ ^ 2 ∧
        (∫ θ in Set.Ioi t, ‖τhat θ‖ ^ 2) ≤ (C_up / (2 * k - 1)) * t ^ (-(2 * k - 1)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hint_rpow : IntegrableOn (fun θ : ℝ ↦ θ ^ (-(2 * k))) (Set.Ioi t) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) ht_pos
    have hint_Ioi : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (Set.Ioi t) :=
      (hint t ht_pos).mono_set fun θ hθ ↦ le_abs.mpr (Or.inl (le_of_lt hθ))
    have hval : (∫ θ in Set.Ioi t, θ ^ (-(2 * k))) = t ^ (-(2 * k - 1)) / (2 * k - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) ht_pos]
      have h1 : -(2 * k) + 1 = -(2 * k - 1) := by ring
      rw [h1, div_neg, neg_div, neg_neg]
    refine ⟨?_, ?_⟩
    · calc (c_lo / (2 * k - 1)) * t ^ (-(2 * k - 1))
          = ∫ θ in Set.Ioi t, c_lo * θ ^ (-(2 * k)) := by
            rw [integral_const_mul, hval]; ring
        _ ≤ ∫ θ in Set.Ioi t, ‖τhat θ‖ ^ 2 :=
            setIntegral_mono_on (hint_rpow.const_mul c_lo) hint_Ioi measurableSet_Ioi
              fun θ hθ ↦ (hpoint_pos θ (le_trans ht (le_of_lt hθ))).1
    · calc (∫ θ in Set.Ioi t, ‖τhat θ‖ ^ 2)
          ≤ ∫ θ in Set.Ioi t, C_up * θ ^ (-(2 * k)) :=
            setIntegral_mono_on hint_Ioi (hint_rpow.const_mul C_up) measurableSet_Ioi
              fun θ hθ ↦ (hpoint_pos θ (le_trans ht (le_of_lt hθ))).2
        _ = (C_up / (2 * k - 1)) * t ^ (-(2 * k - 1)) := by
            rw [integral_const_mul, hval]; ring
  have hfreqTail_bounds : ∀ t : ℝ, t₀ ≤ t →
      (c_lo / (2 * k - 1)) * t ^ (-(2 * k - 1)) ≤ freqTail τhat t ∧
        freqTail τhat t ≤ (2 * C_up / (2 * k - 1)) * t ^ (-(2 * k - 1)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hint_t := hint t ht_pos
    have hdisj : Disjoint (Set.Iio (-t)) (Set.Ioi t) :=
      Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
    have hint_Iio : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (Set.Iio (-t)) :=
      hint_t.mono_set fun θ hθ ↦ le_abs.mpr (Or.inr (le_of_lt (lt_neg.mp hθ)))
    have hint_Ioi : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (Set.Ioi t) :=
      hint_t.mono_set fun θ hθ ↦ le_abs.mpr (Or.inl (le_of_lt hθ))
    have hfreq_eq : freqTail τhat t =
        (∫ θ in Set.Iio (-t), ‖τhat θ‖ ^ 2) + ∫ θ in Set.Ioi t, ‖τhat θ‖ ^ 2 := by
      rw [freqTail_def, setIntegral_congr_set (ae_set_le_abs_eq_Iio_union_Ioi t),
        setIntegral_union hdisj measurableSet_Ioi hint_Iio hint_Ioi]
    have hIio_le : (∫ θ in Set.Iio (-t), ‖τhat θ‖ ^ 2) ≤
        (C_up / (2 * k - 1)) * t ^ (-(2 * k - 1)) := by
      have hint_rpow : IntegrableOn (fun θ : ℝ ↦ C_up * θ ^ (-(2 * k))) (Set.Ioi t) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) ht_pos).const_mul C_up
      have hval : (∫ θ in Set.Ioi t, C_up * θ ^ (-(2 * k))) =
          (C_up / (2 * k - 1)) * t ^ (-(2 * k - 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht_pos]
        have h1 : -(2 * k) + 1 = -(2 * k - 1) := by ring
        rw [h1, div_neg, neg_div, neg_neg]; ring
      rw [setIntegral_Iio_neg, ← hval]
      refine setIntegral_mono_on ((integrableOn_Iio_neg_iff _ t).mp hint_Iio) hint_rpow
        measurableSet_Ioi fun θ hθ ↦ ?_
      simpa using (hpoint_neg (-θ) (by linarith [Set.mem_Ioi.mp hθ])).2
    refine ⟨?_, ?_⟩
    · rw [hfreq_eq]
      linarith [(hIoi_bounds t ht).1,
        (setIntegral_nonneg measurableSet_Iio fun _ _ ↦ sq_nonneg _ :
          0 ≤ ∫ θ in Set.Iio (-t), ‖τhat θ‖ ^ 2)]
    · rw [hfreq_eq, show 2 * C_up / (2 * k - 1) * t ^ (-(2 * k - 1)) =
        C_up / (2 * k - 1) * t ^ (-(2 * k - 1)) + C_up / (2 * k - 1) * t ^ (-(2 * k - 1)) by ring]
      linarith [(hIoi_bounds t ht).2, hIio_le]
  refine ⟨hK_pos, ⟨hint, 2 * C_up / (2 * k - 1), by positivity, t₀, ht₀,
      fun t ht ↦ (hfreqTail_bounds t ht).2⟩, ?_, ?_, ?_⟩
  · refine ⟨c_lo / (2 * k - 1), by positivity, 0, max t₀ 2,
      lt_of_lt_of_le one_lt_two (le_max_right _ _), fun t ht ↦ ?_⟩
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    exact (hfreqTail_bounds t (le_trans (le_max_left _ _) ht)).1
  · have hlim : Tendsto (fun θ : ℝ ↦ (C_up * (2 * k - 1) / c_lo) * |θ|⁻¹)
        (Filter.cocompact ℝ) (𝓝 0) := by
      have h1 : Tendsto (fun θ : ℝ ↦ (C_up * (2 * k - 1) / c_lo) * ‖θ‖⁻¹)
          (Filter.cocompact ℝ) (𝓝 ((C_up * (2 * k - 1) / c_lo) * 0)) :=
        (tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℝ))).const_mul _
      rw [mul_zero] at h1
      simpa only [Real.norm_eq_abs] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun θ ↦ div_nonneg (sq_nonneg _) (freqTail_nonneg τhat |θ|)) ?_
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually
      (eventually_ge_atTop (max t₀ 1))] with θ hθ
    rw [Real.norm_eq_abs] at hθ
    have ht₀_le : t₀ ≤ |θ| := le_trans (le_max_left _ _) hθ
    have hθ_pos : 0 < |θ| := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hθ)
    have hnum : ‖τhat θ‖ ^ 2 ≤ C_up * |θ| ^ (-(2 * k)) := by
      rcases le_total 0 θ with h0 | h0
      · rw [abs_of_nonneg h0] at ht₀_le ⊢; exact (hpoint_pos θ ht₀_le).2
      · rw [abs_of_nonpos h0] at ht₀_le ⊢; exact (hpoint_neg θ (by linarith)).2
    have hden_pos : 0 < (c_lo / (2 * k - 1)) * |θ| ^ (-(2 * k - 1)) :=
      mul_pos (div_pos hc_lo_pos hK_pos) (Real.rpow_pos_of_pos hθ_pos _)
    calc ‖τhat θ‖ ^ 2 / freqTail τhat |θ|
        ≤ (C_up * |θ| ^ (-(2 * k))) / ((c_lo / (2 * k - 1)) * |θ| ^ (-(2 * k - 1))) :=
          div_le_div₀ (by positivity) hnum hden_pos (hfreqTail_bounds |θ| ht₀_le).1
      _ = (C_up * (2 * k - 1) / c_lo) * |θ|⁻¹ := by
          have hpow : |θ| ^ (-(2 * k)) = |θ| ^ (-(2 * k - 1)) * |θ|⁻¹ := by
            rw [← Real.rpow_neg_one |θ|, ← Real.rpow_add hθ_pos]; congr 1; ring
          have hne1 : |θ| ^ (-(2 * k - 1)) ≠ 0 := (Real.rpow_pos_of_pos hθ_pos _).ne'
          have hne2 : c_lo ≠ 0 := hc_lo_pos.ne'
          have hne3 : 2 * k - 1 ≠ 0 := hK_pos.ne'
          rw [hpow]; field_simp [hne1, hne2, hne3]
  · let θ₀ : ℝ := max t₀ 1
    let γ : ℝ := (3 / 4 : ℝ) * ((c / C) * (1 / 5 : ℝ) ^ k)
    refine ⟨γ, by positivity, θ₀, le_max_right _ _, fun σ hσ θ hθ _ ↦ ?_⟩
    set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
    set μ : Measure ℝ := gaussianReal 0 v
    have hσ_pos : 0 < σ := by linarith [hσ.1]
    have hv_coe : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (sq_nonneg σ)
    have hθ_pos : 0 < |θ| := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hθ)
    have ht₀_le : t₀ ≤ |θ| := le_trans (le_max_left _ _) hθ
    have hratio : ∀ z : ℝ, ∃ q : ℝ, 0 ≤ q ∧ q ≤ C / c ∧
        (∀ _ : |z| ≤ 4, (c / C) * (1 / 5 : ℝ) ^ k ≤ q) ∧
        τhat (if 0 ≤ θ then θ + |z| else θ - |z|) / τhat θ = (q : ℂ) := fun z ↦ by
      have hz_nn : 0 ≤ |z| := abs_nonneg z
      have hpow_le : (|θ| + |z|) ^ (-k) ≤ |θ| ^ (-k) :=
        Real.rpow_le_rpow_of_nonpos hθ_pos (by linarith) (by linarith)
      have hA_bound : |z| ≤ 4 → (1 / 5 : ℝ) ^ k * |θ| ^ (-k) ≤ (|θ| + |z|) ^ (-k) := fun hz4 ↦ by
        have h1 : (1 : ℝ) ≤ |θ| := le_trans (le_max_right _ _) hθ
        have h5 : |θ| + |z| ≤ 5 * |θ| := by linarith
        have h5_rpow : (5 * |θ|) ^ (-k) ≤ (|θ| + |z|) ^ (-k) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith)
        rw [Real.mul_rpow (by norm_num) hθ_pos.le,
          show (5 : ℝ) ^ (-k) = (1 / 5 : ℝ) ^ k by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]] at h5_rpow
        exact h5_rpow
      by_cases h0 : 0 ≤ θ
      · rw [ite_eq_left h0]
        have habs : |θ| = θ := abs_of_nonneg h0
        obtain ⟨r₀, hr₀_lo, hr₀_hi, hτ₀⟩ := hpos_asymp θ (habs ▸ ht₀_le)
        obtain ⟨rz, hrz_lo, hrz_hi, hτz⟩ := hpos_asymp (θ + |z|) (by linarith [habs ▸ ht₀_le])
        rw [← habs] at hr₀_lo hr₀_hi hrz_lo hrz_hi
        have hr₀_pos : 0 < r₀ :=
          lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hθ_pos _)) hr₀_lo
        have hrz_nn : 0 ≤ rz :=
          le_trans (mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)) hrz_lo
        refine ⟨rz / r₀, div_nonneg hrz_nn hr₀_pos.le, ?_, fun hz4 ↦ ?_, ?_⟩
        · rw [div_le_div_iff₀ hr₀_pos hc]
          have h1 : rz ≤ C * |θ| ^ (-k) :=
            le_trans hrz_hi (mul_le_mul_of_nonneg_left hpow_le hC_pos.le)
          nlinarith
        · rw [div_mul_eq_mul_div, div_le_div_iff₀ hC_pos hr₀_pos]
          have h1 : c * ((1 / 5 : ℝ) ^ k * |θ| ^ (-k)) ≤ rz :=
            le_trans (mul_le_mul_of_nonneg_left (hA_bound hz4) hc.le) hrz_lo
          calc c * (1 / 5 : ℝ) ^ k * r₀
              ≤ c * (1 / 5 : ℝ) ^ k * (C * |θ| ^ (-k)) :=
                mul_le_mul_of_nonneg_left hr₀_hi (by positivity)
            _ = (c * ((1 / 5 : ℝ) ^ k * |θ| ^ (-k))) * C := by ring
            _ ≤ rz * C := mul_le_mul_of_nonneg_right h1 hC_pos.le
        · rw [hτz, hτ₀, mul_div_mul_right _ _ hzPos, Complex.ofReal_div]
      · push Not at h0
        rw [ite_eq_right (not_le.mpr h0)]
        have habs : |θ| = -θ := abs_of_neg h0
        obtain ⟨r₀, hr₀_lo, hr₀_hi, hτ₀⟩ := hneg_asymp θ (by linarith [habs ▸ ht₀_le])
        obtain ⟨rz, hrz_lo, hrz_hi, hτz⟩ := hneg_asymp (θ - |z|) (by linarith [habs ▸ ht₀_le])
        have hneg_eq : -(θ - |z|) = |θ| + |z| := by linarith
        rw [hneg_eq] at hrz_lo hrz_hi
        rw [← habs] at hr₀_lo hr₀_hi
        have hr₀_pos : 0 < r₀ :=
          lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hθ_pos _)) hr₀_lo
        have hrz_nn : 0 ≤ rz :=
          le_trans (mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)) hrz_lo
        refine ⟨rz / r₀, div_nonneg hrz_nn hr₀_pos.le, ?_, fun hz4 ↦ ?_, ?_⟩
        · rw [div_le_div_iff₀ hr₀_pos hc]
          have h1 : rz ≤ C * |θ| ^ (-k) :=
            le_trans hrz_hi (mul_le_mul_of_nonneg_left hpow_le hC_pos.le)
          nlinarith
        · rw [div_mul_eq_mul_div, div_le_div_iff₀ hC_pos hr₀_pos]
          have h1 : c * ((1 / 5 : ℝ) ^ k * |θ| ^ (-k)) ≤ rz :=
            le_trans (mul_le_mul_of_nonneg_left (hA_bound hz4) hc.le) hrz_lo
          calc c * (1 / 5 : ℝ) ^ k * r₀
              ≤ c * (1 / 5 : ℝ) ^ k * (C * |θ| ^ (-k)) :=
                mul_le_mul_of_nonneg_left hr₀_hi (by positivity)
            _ = (c * ((1 / 5 : ℝ) ^ k * |θ| ^ (-k))) * C := by ring
            _ ≤ rz * C := mul_le_mul_of_nonneg_right h1 hC_pos.le
        · rw [hτz, hτ₀, mul_div_mul_right _ _ hzNeg, Complex.ofReal_div]
    let f : ℝ → ℝ := fun z ↦ (τhat (if 0 ≤ θ then θ + |z| else θ - |z|) / τhat θ).re
    have hf_props : ∀ z : ℝ, 0 ≤ f z ∧ f z ≤ C / c ∧
        (∀ _ : |z| ≤ 4, (c / C) * (1 / 5 : ℝ) ^ k ≤ f z) ∧
        τhat (if 0 ≤ θ then θ + |z| else θ - |z|) / τhat θ = (f z : ℂ) := fun z ↦ by
      obtain ⟨q, hq0, hqhi, hqA, hqeq⟩ := hratio z
      have hfq : f z = q := by simp [f, hqeq]
      rw [hfq]; exact ⟨hq0, hqhi, hqA, hqeq⟩
    have hf_meas : Measurable f := by
      have harg : Measurable fun z : ℝ ↦ if 0 ≤ θ then θ + |z| else θ - |z| := by
        split_ifs <;> fun_prop
      exact Complex.measurable_re.comp ((hmeas.comp harg).div_const _)
    have hf_int : Integrable f μ :=
      Integrable.of_bound hf_meas.aestronglyMeasurable (C / c) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_props z).1]; exact (hf_props z).2.1)
    have hint_c_int :
        Integrable (fun z : ℝ ↦ τhat (if 0 ≤ θ then θ + |z| else θ - |z|) / τhat θ) μ := by
      have heq : (fun z : ℝ ↦ τhat (if 0 ≤ θ then θ + |z| else θ - |z|) / τhat θ) =
          fun z ↦ (f z : ℂ) := funext fun z ↦ (hf_props z).2.2.2
      rw [heq]; exact hf_int.ofReal
    have hre_pull : ((∫ z : ℝ, τhat (if 0 ≤ θ then θ + |z| else θ - |z|) ∂μ) / τhat θ).re =
        ∫ z : ℝ, f z ∂μ := by
      rw [div_eq_mul_inv, ← integral_mul_const]
      simp_rw [← div_eq_mul_inv]
      exact (Complex.reCLM.integral_comp_comm hint_c_int).symm
    rw [hre_pull]
    let A : Set ℝ := {z : ℝ | |z| ≤ 4}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_norm measurable_const
    have hint_sq : Integrable (fun z : ℝ ↦ z ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_id_gaussianReal' 2 (by simp) (μ := 0) (v := v)).integrable_norm_rpow
          (by simp) (by simp)
    have hcompl_le : μ.real Aᶜ ≤ 1 / 4 := by
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq 16
      have hsub : Aᶜ ⊆ {z : ℝ | (16 : ℝ) ≤ z ^ 2} := by
        intro z hz; simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
        have hsq : (4 : ℝ) ^ 2 ≤ |z| ^ 2 := pow_le_pow_left₀ (by norm_num) hz.le 2
        rw [sq_abs] at hsq; simp only [Set.mem_ofPred_eq]; linarith
      have hsq_val : ∫ z : ℝ, z ^ 2 ∂μ = σ ^ 2 := by
        rw [TauCeti.Probability.integral_sq_gaussianReal, hv_coe]; ring
      have hσ_sq : σ ^ 2 ≤ 4 := by nlinarith [hσ.1, hσ.2]
      linarith [measureReal_mono (μ := μ) hsub]
    have hA_prob : (3 / 4 : ℝ) ≤ μ.real A := by
      have huniv : μ.real A + μ.real Aᶜ = μ.real Set.univ := by
        rw [← measureReal_union disjoint_compl_right hA_meas.compl, Set.union_compl_self]
      rw [probReal_univ] at huniv; linarith
    have hcC_nn : 0 ≤ (c / C) * (1 / 5 : ℝ) ^ k :=
      mul_nonneg (div_nonneg hc.le hC_pos.le) (by positivity)
    calc γ = (3 / 4 : ℝ) * ((c / C) * (1 / 5 : ℝ) ^ k) := rfl
      _ ≤ μ.real A * ((c / C) * (1 / 5 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hA_prob hcC_nn
      _ = ∫ _z in A, (c / C) * (1 / 5 : ℝ) ^ k ∂μ := by simp [Measure.real, mul_comm]
      _ ≤ ∫ z in A, f z ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ A))
            hf_int.integrableOn hA_meas fun z hz ↦ (hf_props z).2.2.1 hz
      _ ≤ ∫ z : ℝ, f z ∂μ := setIntegral_le_integral hf_int (ae_of_all _ fun z ↦ (hf_props z).1)

/-- For any rough activation `IsRoughActivation τhat k`,
`freqTail τhat (T / 2) ≤ C_dbl * freqTail τhat T` for sufficiently large `T`. -/
theorem exists_freqTail_doubling_of_isRough {τhat : ℝ → ℂ} {k : ℝ}
    (hrough : IsRoughActivation τhat k) (hmeas : Measurable τhat)
    (hint : ∀ t > 0, IntegrableOn (fun θ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|}) :
    ∃ C_dbl > 0, ∃ T₁ > 0, ∀ T ≥ T₁, freqTail τhat (T / 2) ≤ C_dbl * freqTail τhat T := by
  have hgen := hrough.isGeneralizedRoughActivation hmeas hint
  rcases hgen with ⟨hK, ⟨_, C_up, hC_up, t₀, ht₀, hup⟩, _, _, _⟩
  rcases hrough with ⟨hk, zPos, _, hzPos, _, c, _, t₂, hc, _, ht₂, hpos_asymp, _⟩
  let c_lo : ℝ := c ^ 2 * ‖zPos‖ ^ 2
  have hc_lo_pos : 0 < c_lo := mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos (norm_pos_iff.mpr hzPos))
  let C_dbl : ℝ := C_up * 2 ^ (2 * k - 1) * (2 * k - 1) / c_lo
  refine ⟨C_dbl, by positivity, max (2 * t₀) t₂, by positivity, fun T hT ↦ ?_⟩
  have hT_half : t₀ ≤ T / 2 := by linarith [le_max_left (2 * t₀) t₂]
  have hT_t₂ : t₂ ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := lt_of_lt_of_le ht₂ hT_t₂
  have hlo_T : (c_lo / (2 * k - 1)) * T ^ (-(2 * k - 1)) ≤ freqTail τhat T := by
    have hint_rpow : IntegrableOn (fun θ : ℝ ↦ θ ^ (-(2 * k))) (Set.Ioi T) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hT_pos
    have hint_Ioi : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (Set.Ioi T) :=
      (hint T hT_pos).mono_set fun θ hθ ↦ le_abs.mpr (Or.inl (le_of_lt hθ))
    have hval : (∫ θ in Set.Ioi T, θ ^ (-(2 * k))) = T ^ (-(2 * k - 1)) / (2 * k - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hT_pos]
      have h1 : -(2 * k) + 1 = -(2 * k - 1) := by ring
      rw [h1, div_neg, neg_div, neg_neg]
    calc (c_lo / (2 * k - 1)) * T ^ (-(2 * k - 1))
        = ∫ θ in Set.Ioi T, c_lo * θ ^ (-(2 * k)) := by rw [integral_const_mul, hval]; ring
      _ ≤ ∫ θ in Set.Ioi T, ‖τhat θ‖ ^ 2 :=
          setIntegral_mono_on (hint_rpow.const_mul c_lo) hint_Ioi measurableSet_Ioi fun θ hθ ↦ by
            obtain ⟨r, hr_lo, _, hτ⟩ := hpos_asymp θ (le_trans hT_t₂ (le_of_lt hθ))
            have hθ_pos : 0 < θ := lt_trans hT_pos hθ
            have hr_nn : 0 ≤ r := le_trans (by positivity) hr_lo
            have hpow_eq : (θ ^ (-k)) ^ 2 = θ ^ (-(2 * k)) := by
              rw [← Real.rpow_natCast (θ ^ (-k)) 2, ← Real.rpow_mul hθ_pos.le]; congr 1
              push_cast; ring
            calc c_lo * θ ^ (-(2 * k)) = (c * θ ^ (-k)) ^ 2 * ‖zPos‖ ^ 2 := by
                  rw [mul_pow, hpow_eq]; dsimp [c_lo]; ring
              _ ≤ r ^ 2 * ‖zPos‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr_lo 2)
                    (sq_nonneg _)
              _ = ‖τhat θ‖ ^ 2 := by
                  rw [hτ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr_nn,
                    mul_pow]
      _ ≤ freqTail τhat T := by
          rw [freqTail_def]
          exact setIntegral_mono_set (hint T hT_pos) (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun θ hθ ↦ le_abs.mpr (Or.inl (le_of_lt hθ)))
  have hup_half : freqTail τhat (T / 2) ≤ C_up * 2 ^ (2 * k - 1) * T ^ (-(2 * k - 1)) := by
    refine (hup (T / 2) hT_half).trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow hT_pos.le (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg]
    ring
  calc freqTail τhat (T / 2)
      ≤ C_up * 2 ^ (2 * k - 1) * T ^ (-(2 * k - 1)) := hup_half
    _ = C_dbl * ((c_lo / (2 * k - 1)) * T ^ (-(2 * k - 1))) := by
        dsimp [C_dbl]; field_simp [hc_lo_pos.ne', hK.ne']
    _ ≤ C_dbl * freqTail τhat T := mul_le_mul_of_nonneg_left hlo_T (by positivity)

end RoughToGeneralized

/-! ### 3. Gaussian Overlap-Line Diagonal Concentration (`\eqref{diagonalconcentration}`) -/
section GaussianDiagonalConcentration

/-- Factorization of the Gaussian overlap line `D_𝒩^{(w)}(θ, θ')` into Gaussian norm factors and
the determinant of `(exp(θ θ' ⟪w_i, w_j⟫))_{ij}` (`\eqref{D_e_det}`). -/
theorem overlapLine_gaussEnv_eq_det_expInner {n d : ℕ} (w : Config n d) (θ θ' : ℝ) :
    overlapLine (gaussEnv d) w θ θ' =
      Complex.exp (-(((θ ^ 2 + θ' ^ 2) / 2 * configNormSq w : ℝ) : ℂ)) *
        (Matrix.of fun i j : Fin n ↦
          Complex.exp ((θ * θ' * ⟪w i, w j⟫_ℝ : ℝ) : ℂ)).det := by
  let u : Fin n → ℂ := fun i ↦ Complex.exp (-((θ ^ 2 * ‖w i‖ ^ 2 / 2 : ℝ) : ℂ))
  let v : Fin n → ℂ := fun j ↦ Complex.exp (-((θ' ^ 2 * ‖w j‖ ^ 2 / 2 : ℝ) : ℂ))
  let M : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j : Fin n ↦ Complex.exp ((θ * θ' * ⟪w i, w j⟫_ℝ : ℝ) : ℂ)
  have hmat : overlapMatrix (gaussEnv d) (θ • w) (θ' • w) =
      Matrix.diagonal u * M * Matrix.diagonal v := by
    ext i j
    simp only [overlapMatrix_apply, singleFourier_gaussEnv, Pi.smul_apply, u, v, M,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, ← Complex.exp_add]
    congr 1
    have hn : ‖θ • w i - θ' • w j‖ ^ 2 =
        θ ^ 2 * ‖w i‖ ^ 2 - 2 * θ * θ' * ⟪w i, w j⟫_ℝ + θ' ^ 2 * ‖w j‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [← Complex.ofReal_pow, hn]
    push_cast
    ring
  rw [overlapLine_def, overlapKernel_def, hmat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  have hu_prod : (∏ i : Fin n, u i) =
      Complex.exp (-(((θ ^ 2 / 2 * configNormSq w : ℝ) : ℂ))) := by
    simp only [u, ← Complex.exp_sum, ← Complex.ofReal_neg, ← Complex.ofReal_sum]
    congr 2
    rw [configNormSq_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hv_prod : (∏ j : Fin n, v j) =
      Complex.exp (-(((θ' ^ 2 / 2 * configNormSq w : ℝ) : ℂ))) := by
    simp only [v, ← Complex.exp_sum, ← Complex.ofReal_neg, ← Complex.ofReal_sum]
    congr 2
    rw [configNormSq_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hu_prod, hv_prod, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Geometric-mean scaling identity `\eqref{depends_on_product}` for `overlapLine (gaussEnv d)`. -/
theorem overlapLine_gaussEnv_gm {n d : ℕ} (w : Config n d) (θ θ' : ℝ) :
    overlapLine (gaussEnv d) w θ θ' =
      Complex.exp ((-(configNormSq w / 2) * (|θ| - |θ'|) ^ 2 : ℝ) : ℂ) *
        overlapLine (gaussEnv d) w (Real.sqrt (|θ| * |θ'|))
          ((if 0 ≤ θ * θ' then (1 : ℝ) else -1) * Real.sqrt (|θ| * |θ'|)) := by
  let θgm : ℝ := Real.sqrt (|θ| * |θ'|)
  let s : ℝ := if 0 ≤ θ * θ' then 1 else -1
  have hgm_sq : θgm ^ 2 = |θ * θ'| := by
    rw [Real.sq_sqrt (by positivity), abs_mul]
  have hs_sq : s ^ 2 = 1 := by
    dsimp [s]; split_ifs <;> norm_num
  have hprod_eq : θgm * (s * θgm) = θ * θ' := by
    calc θgm * (s * θgm) = s * θgm ^ 2 := by ring
      _ = s * |θ * θ'| := by rw [hgm_sq]
      _ = θ * θ' := by
          dsimp [s]; split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · push Not at h; rw [abs_of_neg h]; ring
  have hsum_sq : θgm ^ 2 + (s * θgm) ^ 2 = 2 * |θ| * |θ'| := by
    rw [mul_pow, hs_sq, one_mul, ← two_mul, Real.sq_sqrt (by positivity), mul_assoc]
  have hexp_real :
      -((θ ^ 2 + θ' ^ 2) / 2 * configNormSq w) =
        -(configNormSq w / 2) * (|θ| - |θ'|) ^ 2 +
          -((θgm ^ 2 + (s * θgm) ^ 2) / 2 * configNormSq w) := by
    rw [hsum_sq, ← sq_abs θ, ← sq_abs θ']
    ring
  rw [overlapLine_gaussEnv_eq_det_expInner w θ θ',
    overlapLine_gaussEnv_eq_det_expInner w θgm (s * θgm),
    hprod_eq, ← mul_assoc, ← Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_add, ← hexp_real, Complex.ofReal_neg]

/-- Gaussian overlap-line diagonal concentration bound
`‖D_𝒩^{(w)}(θ, θ')‖ ≤ exp(-(‖w‖^2 / 2) (|θ| - |θ'|)^2)` (`\eqref{diagonalconcentration}`). -/
theorem norm_overlapLine_gaussEnv_le {n d : ℕ} (w : Config n d) (θ θ' : ℝ) :
    ‖overlapLine (gaussEnv d) w θ θ'‖ ≤
      Real.exp (-(configNormSq w / 2) * (|θ| - |θ'|) ^ 2) := by
  rw [overlapLine_gaussEnv_gm w θ θ', norm_mul, Complex.norm_exp_ofReal]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_overlapLine_le_one (gaussEnv d) w _ _)

end GaussianDiagonalConcentration

/-! ### 4. Frequency Quadrant Bounds for High-Pass Single Neurons
(`\eqref{h_iint}`–`\eqref{offdiag}`) -/
section QuadrantBounds

/-- Double-integral formula `\eqref{h_iint}` for the un-antisymmetrized Gaussian high-pass norm
`‖(τ^{HP(T)})_w‖_𝒩^2` at zero bias `b = 0`. -/
theorem rhoNormSq_singleNeuron_highPass_gaussEnv_eq {n d : ℕ}
    (τhat : ℝ → ℂ) (w : Config n d) (T : ℝ)
    (hint : IntegrableOn τhat {θ : ℝ | T < |θ|}) :
    rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat T) w 0) =
      (1 / (2 * Real.pi)) *
        ∫ p : ℝ × ℝ in {θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|},
          (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
            Real.exp (-((p.1 - p.2) ^ 2 * configNormSq w / 2)) := by
  have hbase := rhoNormSq_singleNeuron_highPass_eq_double_integral (gaussEnv d) τhat w 0 T hint
  have hsc : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by push_cast; rfl
  rw [hbase, ← hsc, Complex.re_ofReal_mul]
  congr 1
  have hS : MeasurableSet ({θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|}) :=
    (measurableSet_lt measurable_const continuous_abs.measurable).prod
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (τhat p.1) * τhat p.2 *
        ((Real.exp (-((p.1 - p.2) ^ 2 * configNormSq w / 2)) : ℝ) : ℂ))
      ({θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|}) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    refine (hint.norm.mul_prod hint.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hc : Continuous (fun p : ℝ × ℝ ↦
          ((Real.exp (-((p.1 - p.2) ^ 2 * configNormSq w / 2)) : ℝ) : ℂ)) := by fun_prop
      exact ((hint.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).star.mul
        (hint.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mul hc.aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.exp_le_one_iff.mpr (by
          have := configNormSq_nonneg w
          nlinarith [sq_nonneg (p.1 - p.2)]))
  have hcongr :
      (∫ p : ℝ × ℝ in {θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|},
        starRingEnd ℂ (shiftedHat τhat 0 p.1) * shiftedHat τhat 0 p.2 *
          multiFourier (gaussEnv d) ((p.1 - p.2) • w)) =
      ∫ p : ℝ × ℝ in {θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|},
        starRingEnd ℂ (τhat p.1) * τhat p.2 *
          ((Real.exp (-((p.1 - p.2) ^ 2 * configNormSq w / 2)) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun hS fun p _ ↦ ?_
    simp only [shiftedHat_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      multiFourier_gaussEnv, configNormSq_smul, ← Complex.ofReal_neg, Complex.ofReal_exp]
    congr 3; push_cast; ring
  rw [hcongr]
  have hre_comm := Complex.reCLM.integral_comp_comm hint_prod
  simp only [Complex.reCLM_apply, Complex.re_mul_ofReal] at hre_comm
  exact hre_comm.symm

private lemma integrableOn_quadrant_kernel {τhat : ℝ → ℂ} {S₁ S₂ : Set ℝ}
    (hint₁ : IntegrableOn τhat S₁) (hint₂ : IntegrableOn τhat S₂) (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (fun p : ℝ × ℝ ↦
      (starRingEnd ℂ (τhat p.1) * τhat p.2).re * Real.exp (-((p.1 - p.2) ^ 2 * c / 2)))
      (S₁ ×ˢ S₂) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  refine (hint₁.norm.mul_prod hint₂.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
  · have hm_c : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ starRingEnd ℂ (τhat p.1) * τhat p.2)
        ((volume.restrict S₁).prod (volume.restrict S₂)) :=
      (hint₁.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).star.mul
        (hint₂.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
    exact (Complex.continuous_re.comp_aestronglyMeasurable hm_c).mul (by fun_prop)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hre : |(starRingEnd ℂ (τhat p.1) * τhat p.2).re| ≤ ‖τhat p.1‖ * ‖τhat p.2‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    have hexp : Real.exp (-((p.1 - p.2) ^ 2 * c / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (p.1 - p.2)])
    exact (mul_le_mul hre hexp (Real.exp_pos _).le
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (mul_one _)

private lemma diagonal_quadrant_Ioi_ge {τhat : ℝ → ℂ} {T σ γ M : ℝ}
    (hm : Measurable τhat) (hσ : 0 < σ)
    (hint1 : IntegrableOn τhat (Set.Ioi T))
    (hint2 : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (Set.Ioi T))
    (hbd : ∀ θ : ℝ, T ≤ θ → ‖τhat θ‖ ≤ M)
    (hcorr : ∀ θ : ℝ, T ≤ θ → τhat θ ≠ 0 →
      γ ≤ ((∫ z : ℝ, τhat (θ + |z|)
        ∂(gaussianReal 0 (Real.toNNReal (σ ^ 2)))) / τhat θ).re) :
    Real.sqrt (2 * Real.pi) * σ * γ * ∫ θ in Set.Ioi T, ‖τhat θ‖ ^ 2 ≤
      ∫ p : ℝ × ℝ in Set.Ioi T ×ˢ Set.Ioi T,
        (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
          Real.exp (-((p.1 - p.2) ^ 2 * (σ ^ 2)⁻¹ / 2)) := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
      Real.exp (-((p.1 - p.2) ^ 2 * (σ ^ 2)⁻¹ / 2))
  have hF_int : IntegrableOn F (Set.Ioi T ×ˢ Set.Ioi T) :=
    integrableOn_quadrant_kernel hint1 hint1 (σ ^ 2)⁻¹ (by positivity)
  have hF_symm : ∀ a b : ℝ, F (a, b) = F (b, a) := fun a b ↦ by
    dsimp [F]
    have hre : (starRingEnd ℂ (τhat a) * τhat b).re =
        (starRingEnd ℂ (τhat b) * τhat a).re := by
      have hconj : starRingEnd ℂ (starRingEnd ℂ (τhat a) * τhat b) =
          starRingEnd ℂ (τhat b) * τhat a := by simp [mul_comm]
      rw [← hconj, Complex.conj_re]
    rw [hre, show (a - b) ^ 2 = (b - a) ^ 2 by ring]
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let L : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_fst measurable_snd
  have hL_meas : MeasurableSet L := measurableSet_lt measurable_snd measurable_fst
  have hae_part : (Set.Ioi T ×ˢ Set.Ioi T) =ᵐ[volume]
      ((Set.Ioi T ×ˢ Set.Ioi T) ∩ U) ∪ ((Set.Ioi T ×ˢ Set.Ioi T) ∩ L) := by
    have hdiag : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.volume_eq_prod ℝ ℝ,
        Measure.measure_prod_null (measurableSet_eq_fun measurable_fst measurable_snd)]
      refine ae_of_all _ fun x ↦ ?_
      change volume {y : ℝ | x = y} = 0
      rw [show {y : ℝ | x = y} = {x} from by ext y; simp [eq_comm], measure_singleton]
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr hdiag) fun p hp ↦ ?_
    have hne : p.1 ≠ p.2 := hp
    simp only [Set.mem_union, Set.mem_inter_iff, U, L, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact absurd heq hne
      · exact Or.inr ⟨h, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_UL : Disjoint ((Set.Ioi T ×ˢ Set.Ioi T) ∩ U) ((Set.Ioi T ×ˢ Set.Ioi T) ∩ L) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦
      lt_asymm (show p.1 < p.2 from h1.2) (show p.2 < p.1 from h2.2)
  have hL_eq_U : (∫ p in (Set.Ioi T ×ˢ Set.Ioi T) ∩ L, F p) =
      ∫ p in (Set.Ioi T ×ˢ Set.Ioi T) ∩ U, F p := by
    have hswap := Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod ℝ ℝ] at hswap
    have hpre : Prod.swap ⁻¹' ((Set.Ioi T ×ˢ Set.Ioi T) ∩ U) =
        (Set.Ioi T ×ˢ Set.Ioi T) ∩ L := by
      ext p
      simp only [Set.mem_preimage, Prod.fst_swap, Prod.snd_swap, Set.mem_inter_iff,
        Set.mem_prod, U, L, Set.mem_ofPred_eq]
      tauto
    have hF_swap : (∫ p in (Set.Ioi T ×ˢ Set.Ioi T) ∩ L, F p) =
        ∫ p in Prod.swap ⁻¹' ((Set.Ioi T ×ˢ Set.Ioi T) ∩ U), F p.swap := by
      rw [hpre]
      exact setIntegral_congr_fun ((measurableSet_Ioi.prod measurableSet_Ioi).inter hL_meas)
        fun p _ ↦ hF_symm p.1 p.2
    rw [hF_swap]
    exact hswap.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding F _
  have hsplit_F : (∫ p in Set.Ioi T ×ˢ Set.Ioi T, F p) =
      2 * ∫ p in (Set.Ioi T ×ˢ Set.Ioi T) ∩ U, F p := by
    rw [setIntegral_congr_set hae_part,
      setIntegral_union hdisj_UL ((measurableSet_Ioi.prod measurableSet_Ioi).inter hL_meas)
        (hF_int.mono_set Set.inter_subset_left) (hF_int.mono_set Set.inter_subset_left),
      hL_eq_U, ← two_mul]
  have hF_ind_int : Integrable (((Set.Ioi T ×ˢ Set.Ioi T) ∩ U).indicator F) :=
    (integrable_indicator_iff ((measurableSet_Ioi.prod measurableSet_Ioi).inter hU_meas)).mpr
      (hF_int.mono_set Set.inter_subset_left)
  have hiter : (∫ p in (Set.Ioi T ×ˢ Set.Ioi T) ∩ U, F p) =
      ∫ θ in Set.Ioi T, ∫ θ' in Set.Ioi θ, F (θ, θ') := by
    rw [← integral_indicator ((measurableSet_Ioi.prod measurableSet_Ioi).inter hU_meas),
      Measure.volume_eq_prod ℝ ℝ, integral_prod _ hF_ind_int]
    have hinner_eq : ∀ θ : ℝ,
        (∫ θ' : ℝ, ((Set.Ioi T ×ˢ Set.Ioi T) ∩ U).indicator F (θ, θ')) =
          (Set.Ioi T).indicator (fun t ↦ ∫ θ' in Set.Ioi t, F (t, θ')) θ := fun θ ↦ by
      by_cases hθ : T < θ
      · have hslice : (fun θ' : ℝ ↦ ((Set.Ioi T ×ˢ Set.Ioi T) ∩ U).indicator F (θ, θ')) =
            (Set.Ioi θ).indicator (fun θ' ↦ F (θ, θ')) := by
          ext θ'
          by_cases hθ' : θ < θ'
          · have hmem : (θ, θ') ∈ (Set.Ioi T ×ˢ Set.Ioi T) ∩ U :=
              ⟨⟨hθ, lt_trans hθ hθ'⟩, hθ'⟩
            simp [hmem, hθ']
          · have hnot : (θ, θ') ∉ (Set.Ioi T ×ˢ Set.Ioi T) ∩ U := fun h ↦ hθ' h.2
            simp [hnot, hθ']
        rw [hslice, integral_indicator measurableSet_Ioi,
          Set.indicator_of_mem (Set.mem_Ioi.mpr hθ)]
      · have hslice : (fun θ' : ℝ ↦ ((Set.Ioi T ×ˢ Set.Ioi T) ∩ U).indicator F (θ, θ')) = 0 := by
          ext θ'
          have hnot : (θ, θ') ∉ (Set.Ioi T ×ˢ Set.Ioi T) ∩ U := fun h ↦ hθ h.1.1
          simp [hnot]
        rw [hslice, Pi.zero_def]
        simp only [integral_zero]
        exact (Set.indicator_of_notMem (show θ ∉ Set.Ioi T from hθ) _).symm
    simp_rw [hinner_eq]
    exact integral_indicator measurableSet_Ioi
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hinner_lb : ∀ θ ∈ Set.Ioi T,
      (Real.sqrt (2 * Real.pi) * σ / 2) * γ * ‖τhat θ‖ ^ 2 ≤
        ∫ θ' in Set.Ioi θ, F (θ, θ') := fun θ hθ ↦ by
    have hθ_gt : T < θ := Set.mem_Ioi.mp hθ
    have hpre : (fun u : ℝ ↦ θ + u) ⁻¹' Set.Ioi θ = Set.Ioi (0 : ℝ) := by
      ext u; simp
    have hshift : (∫ θ' in Set.Ioi θ, F (θ, θ')) =
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-u ^ 2 / (2 * σ ^ 2)) *
            (starRingEnd ℂ (τhat θ) * τhat (θ + u)).re := by
      rw [← (measurePreserving_add_left volume θ).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft θ).measurableEmbedding (fun θ' ↦ F (θ, θ')) (Set.Ioi θ), hpre]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp [F]; rw [mul_comm]; congr 2; ring
    have hm_shift : Measurable (fun z : ℝ ↦ τhat (θ + |z|)) :=
      hm.comp (measurable_const.add continuous_abs.measurable)
    have hint_z_c : Integrable (fun z : ℝ ↦ τhat (θ + |z|)) (gaussianReal 0 v) := by
      refine Integrable.of_bound hm_shift.aestronglyMeasurable M (ae_of_all _ fun z ↦ ?_)
      exact hbd (θ + |z|) (by linarith [abs_nonneg z])
    have hint_z_r : Integrable
        (fun z : ℝ ↦ (starRingEnd ℂ (τhat θ) * τhat (θ + |z|)).re) (gaussianReal 0 v) :=
      (Complex.reCLM.integrable_comp (hint_z_c.const_mul (starRingEnd ℂ (τhat θ))))
    have hgauss := integral_Ioi_exp_mul_eq_gaussianReal hσ
      (fun u : ℝ ↦ (starRingEnd ℂ (τhat θ) * τhat (θ + u)).re) hint_z_r
    rw [hshift, hgauss]
    have hre_comm : (∫ z : ℝ, (starRingEnd ℂ (τhat θ) * τhat (θ + |z|)).re ∂(gaussianReal 0 v)) =
        (starRingEnd ℂ (τhat θ) * ∫ z : ℝ, τhat (θ + |z|) ∂(gaussianReal 0 v)).re := by
      have h1 := Complex.reCLM.integral_comp_comm
        (hint_z_c.const_mul (starRingEnd ℂ (τhat θ)))
      simp only [Complex.reCLM_apply] at h1
      rw [h1, integral_const_mul]
    rw [hre_comm]
    have hstep : γ * ‖τhat θ‖ ^ 2 ≤
        (starRingEnd ℂ (τhat θ) * ∫ z : ℝ, τhat (θ + |z|) ∂(gaussianReal 0 v)).re := by
      by_cases hzero : τhat θ = 0
      · simp [hzero]
      · set E : ℂ := ∫ z : ℝ, τhat (θ + |z|) ∂(gaussianReal 0 v)
        have hdiv : starRingEnd ℂ (τhat θ) * E = ((‖τhat θ‖ ^ 2 : ℝ) : ℂ) * (E / τhat θ) := by
          have hcm : starRingEnd ℂ (τhat θ) * τhat θ = ((‖τhat θ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.conj_mul', Complex.ofReal_pow]
          calc starRingEnd ℂ (τhat θ) * E
              = (starRingEnd ℂ (τhat θ) * τhat θ) * (E / τhat θ) := by
                  rw [mul_assoc, mul_div_cancel₀ _ hzero]
            _ = ((‖τhat θ‖ ^ 2 : ℝ) : ℂ) * (E / τhat θ) := by rw [hcm]
        rw [hdiv, Complex.re_ofReal_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hcorr θ hθ_gt.le hzero) (sq_nonneg _)
    have hc_nn : 0 ≤ Real.sqrt (2 * Real.pi) * σ / 2 := by positivity
    calc (Real.sqrt (2 * Real.pi) * σ / 2) * γ * ‖τhat θ‖ ^ 2
        = (Real.sqrt (2 * Real.pi) * σ / 2) * (γ * ‖τhat θ‖ ^ 2) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi) * σ / 2) *
            (starRingEnd ℂ (τhat θ) * ∫ z : ℝ, τhat (θ + |z|) ∂(gaussianReal 0 v)).re :=
          mul_le_mul_of_nonneg_left hstep hc_nn
  have houter_int : IntegrableOn (fun θ : ℝ ↦ ∫ θ' in Set.Ioi θ, F (θ, θ')) (Set.Ioi T) := by
    have h1 := hF_ind_int.integral_prod_left
    have heq : (fun θ : ℝ ↦ ∫ θ' : ℝ, ((Set.Ioi T ×ˢ Set.Ioi T) ∩ U).indicator F (θ, θ')) =ᵐ[
        volume.restrict (Set.Ioi T)] fun θ : ℝ ↦ ∫ θ' in Set.Ioi θ, F (θ, θ') := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun θ hθ ↦ ?_
      have hθ_gt : T < θ := Set.mem_Ioi.mp hθ
      have hslice : (fun θ' : ℝ ↦ ((Set.Ioi T ×ˢ Set.Ioi T) ∩ U).indicator F (θ, θ')) =
          (Set.Ioi θ).indicator (fun θ' ↦ F (θ, θ')) := by
        ext θ'
        by_cases hθ' : θ < θ'
        · have hmem : (θ, θ') ∈ (Set.Ioi T ×ˢ Set.Ioi T) ∩ U :=
            ⟨⟨hθ_gt, lt_trans hθ_gt hθ'⟩, hθ'⟩
          simp [hmem, hθ']
        · have hnot : (θ, θ') ∉ (Set.Ioi T ×ˢ Set.Ioi T) ∩ U := fun h ↦ hθ' h.2
          simp [hnot, hθ']
      dsimp only
      rw [hslice, integral_indicator measurableSet_Ioi]
    exact (h1.integrableOn).congr_fun_ae heq
  rw [hsplit_F, hiter]
  calc Real.sqrt (2 * Real.pi) * σ * γ * ∫ θ in Set.Ioi T, ‖τhat θ‖ ^ 2
      = 2 * ((Real.sqrt (2 * Real.pi) * σ / 2) * γ * ∫ θ in Set.Ioi T, ‖τhat θ‖ ^ 2) := by ring
    _ = 2 * ∫ θ in Set.Ioi T, (Real.sqrt (2 * Real.pi) * σ / 2) * γ * ‖τhat θ‖ ^ 2 := by
          rw [integral_const_mul]
    _ ≤ 2 * ∫ θ in Set.Ioi T, ∫ θ' in Set.Ioi θ, F (θ, θ') :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (hint2.const_mul _) houter_int measurableSet_Ioi hinner_lb)
            zero_le_two

private lemma diagonal_quadrant_Iio_ge {τhat : ℝ → ℂ} {T σ M : ℝ} {γ : ℝ}
    (hm : Measurable τhat) (hσ : 0 < σ)
    (hint1 : IntegrableOn τhat (Set.Iio (-T)))
    (hint2 : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (Set.Iio (-T)))
    (hbd : ∀ θ : ℝ, θ ≤ -T → ‖τhat θ‖ ≤ M)
    (hcorr : ∀ θ : ℝ, θ ≤ -T → τhat θ ≠ 0 →
      γ ≤ ((∫ z : ℝ, τhat (θ - |z|)
        ∂(gaussianReal 0 (Real.toNNReal (σ ^ 2)))) / τhat θ).re) :
    Real.sqrt (2 * Real.pi) * σ * γ * ∫ θ in Set.Iio (-T), ‖τhat θ‖ ^ 2 ≤
      ∫ p : ℝ × ℝ in Set.Iio (-T) ×ˢ Set.Iio (-T),
        (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
          Real.exp (-((p.1 - p.2) ^ 2 * (σ ^ 2)⁻¹ / 2)) := by
  let ψ : ℝ → ℂ := fun θ ↦ τhat (-θ)
  have hint1' : IntegrableOn ψ (Set.Ioi T) := by
    rw [integrableOn_Iio_neg_iff] at hint1
    simpa [ψ] using hint1
  have hint2' : IntegrableOn (fun θ : ℝ ↦ ‖ψ θ‖ ^ 2) (Set.Ioi T) := by
    rw [integrableOn_Iio_neg_iff] at hint2
    simpa [ψ] using hint2
  have hmain := diagonal_quadrant_Ioi_ge (τhat := ψ) (hm.comp measurable_neg) hσ
    hint1' hint2' (fun θ hθ ↦ hbd (-θ) (by linarith))
    (fun θ hθ hne ↦ by
      have h1 := hcorr (-θ) (by linarith) hne
      simpa [ψ, sub_eq_add_neg, neg_add, add_comm] using h1)
  have hsq_eq : (∫ θ in Set.Iio (-T), ‖τhat θ‖ ^ 2) = ∫ θ in Set.Ioi T, ‖ψ θ‖ ^ 2 := by
    rw [setIntegral_Iio_neg]
  have hprod_eq :
      (∫ p : ℝ × ℝ in Set.Iio (-T) ×ˢ Set.Iio (-T),
        (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
          Real.exp (-((p.1 - p.2) ^ 2 * (σ ^ 2)⁻¹ / 2))) =
      ∫ p : ℝ × ℝ in Set.Ioi T ×ˢ Set.Ioi T,
        (starRingEnd ℂ (ψ p.1) * ψ p.2).re *
          Real.exp (-((p.1 - p.2) ^ 2 * (σ ^ 2)⁻¹ / 2)) := by
    let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, -p.2)
    have hφ_mp : MeasurePreserving φ volume volume := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
    have hφ_emb : MeasurableEmbedding φ :=
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.neg ℝ)).isClosedEmbedding.measurableEmbedding
    have hpre : φ ⁻¹' (Set.Iio (-T) ×ˢ Set.Iio (-T)) = Set.Ioi T ×ˢ Set.Ioi T := by
      ext p; simp [φ]
    rw [← hpre, ← hφ_mp.setIntegral_preimage_emb hφ_emb
      (fun p : ℝ × ℝ ↦ (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
        Real.exp (-((p.1 - p.2) ^ 2 * (σ ^ 2)⁻¹ / 2))) (Set.Iio (-T) ×ˢ Set.Iio (-T))]
    refine setIntegral_congr_fun
      (MeasurableSet.preimage (measurableSet_Iio.prod measurableSet_Iio) hφ_emb.measurable)
      fun p _ ↦ ?_
    dsimp [φ, ψ]; congr 2; ring
  rw [hsq_eq, hprod_eq]
  exact hmain

private lemma offdiagonal_quadrant_le {τhat : ℝ → ℂ} {T c : ℝ}
    (hT : 0 < T) (hc : 0 ≤ c)
    (hint_neg : IntegrableOn τhat (Set.Iio (-T)))
    (hint_pos : IntegrableOn τhat (Set.Ioi T)) :
    |∫ p : ℝ × ℝ in Set.Iio (-T) ×ˢ Set.Ioi T,
        (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
          Real.exp (-((p.1 - p.2) ^ 2 * c / 2))| ≤
      (∫ θ in Set.Iio (-T), ‖τhat θ‖) * (∫ θ' in Set.Ioi T, ‖τhat θ'‖) *
        Real.exp (-2 * c * T ^ 2) ∧
    |∫ p : ℝ × ℝ in Set.Ioi T ×ˢ Set.Iio (-T),
        (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
          Real.exp (-((p.1 - p.2) ^ 2 * c / 2))| ≤
      (∫ θ in Set.Ioi T, ‖τhat θ‖) * (∫ θ' in Set.Iio (-T), ‖τhat θ'‖) *
        Real.exp (-2 * c * T ^ 2) := by
  have hbound : ∀ {S₁ S₂ : Set ℝ}, MeasurableSet S₁ → MeasurableSet S₂ →
      IntegrableOn τhat S₁ → IntegrableOn τhat S₂ →
      (∀ p ∈ S₁ ×ˢ S₂, 2 * T ≤ |p.1 - p.2|) →
      |∫ p : ℝ × ℝ in S₁ ×ˢ S₂,
          (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
            Real.exp (-((p.1 - p.2) ^ 2 * c / 2))| ≤
        (∫ θ in S₁, ‖τhat θ‖) * (∫ θ' in S₂, ‖τhat θ'‖) *
          Real.exp (-2 * c * T ^ 2) := by
    intro S₁ S₂ hS₁ hS₂ hi₁ hi₂ hsep
    have hint_lhs := integrableOn_quadrant_kernel hi₁ hi₂ c hc
    have hint_rhs : IntegrableOn
        (fun p : ℝ × ℝ ↦ (‖τhat p.1‖ * ‖τhat p.2‖) * Real.exp (-2 * c * T ^ 2)) (S₁ ×ˢ S₂) := by
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact (hi₁.norm.mul_prod hi₂.norm).mul_const _
    calc |∫ p : ℝ × ℝ in S₁ ×ˢ S₂,
            (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
              Real.exp (-((p.1 - p.2) ^ 2 * c / 2))|
        ≤ ∫ p : ℝ × ℝ in S₁ ×ˢ S₂,
            |(starRingEnd ℂ (τhat p.1) * τhat p.2).re *
              Real.exp (-((p.1 - p.2) ^ 2 * c / 2))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p : ℝ × ℝ in S₁ ×ˢ S₂,
            (‖τhat p.1‖ * ‖τhat p.2‖) * Real.exp (-2 * c * T ^ 2) := by
          refine setIntegral_mono_on hint_lhs.abs hint_rhs (hS₁.prod hS₂) fun p hp ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hre : |(starRingEnd ℂ (τhat p.1) * τhat p.2).re| ≤ ‖τhat p.1‖ * ‖τhat p.2‖ :=
            (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
          have hsq : 4 * T ^ 2 ≤ (p.1 - p.2) ^ 2 := by
            have h1 := pow_le_pow_left₀ (by positivity) (hsep p hp) 2
            rw [sq_abs] at h1
            linarith
          have hexp : Real.exp (-((p.1 - p.2) ^ 2 * c / 2)) ≤ Real.exp (-2 * c * T ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul (a := |(starRingEnd ℂ (τhat p.1) * τhat p.2).re|)
            (b := ‖τhat p.1‖ * ‖τhat p.2‖)
            (c := Real.exp (-((p.1 - p.2) ^ 2 * c / 2))) (d := Real.exp (-2 * c * T ^ 2))
            hre hexp (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (∫ p : ℝ × ℝ in S₁ ×ˢ S₂, ‖τhat p.1‖ * ‖τhat p.2‖) * Real.exp (-2 * c * T ^ 2) :=
          integral_mul_const _ _
      _ = (∫ θ in S₁, ‖τhat θ‖) * (∫ θ' in S₂, ‖τhat θ'‖) * Real.exp (-2 * c * T ^ 2) := by
          rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
            integral_prod_mul (fun θ ↦ ‖τhat θ‖) (fun θ' ↦ ‖τhat θ'‖)]
  refine ⟨hbound measurableSet_Iio measurableSet_Ioi hint_neg hint_pos fun p hp ↦ ?_,
    hbound measurableSet_Ioi measurableSet_Iio hint_pos hint_neg fun p hp ↦ ?_⟩
  · have h1 : p.1 < -T := Set.mem_Iio.mp hp.1
    have h2 : T < p.2 := Set.mem_Ioi.mp hp.2
    rw [abs_of_neg (by linarith)]; linarith
  · have h1 : T < p.1 := Set.mem_Ioi.mp hp.1
    have h2 : p.2 < -T := Set.mem_Iio.mp hp.2
    rw [abs_of_pos (by linarith)]; linarith

/-- Quadrant lower bound on `‖(τ^{HP(T)})_w‖_𝒩^2` (`\eqref{h_iint}`–`\eqref{offdiag}`):
for `ctilde ∈ [1/2, 2]`, `ctilde / 2 ≤ ‖w‖^2 ≤ 2 ctilde`, and `IsGeneralizedRoughActivation τhat K`,
there exist `c_diag > 0` and `T₁ ≥ 1` such that `c_diag * freqTail τhat T ≤ rhoNormSq (gaussEnv d)
(singleNeuron (highPass τhat T) w 0)` for all `T ≥ T₁`. -/
theorem rhoNormSq_singleNeuron_highPass_gaussEnv_ge {d : ℕ}
    {τhat : ℝ → ℂ} {K : ℝ} (hm : Measurable τhat)
    (hint1 : ∀ t > 0, IntegrableOn τhat {θ : ℝ | t < |θ|})
    (hrough : IsGeneralizedRoughActivation τhat K) :
    ∃ c_diag > (0 : ℝ), ∃ T₁ ≥ (1 : ℝ),
      ∀ {n : ℕ} (w : Config n d), 1 / 4 ≤ configNormSq w → configNormSq w ≤ 4 →
        ∀ T ≥ T₁, c_diag * freqTail τhat T ≤
          rhoNormSq (gaussEnv d) (singleNeuron (highPass τhat T) w 0) := by
  rcases (isGeneralizedRoughActivation_def τhat K).mp hrough with
    ⟨hK, ⟨hint2, C_up, hC_up, t_up, ht_up, htail_up⟩, ⟨c_lb, hc_lb, p_log, t₀, ht₀, htail_lb⟩,
      htend0, γ, hγ, θ₀, hθ₀, hcorr⟩
  have hpoint_cocompact : Tendsto (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (cocompact ℝ) (𝓝 0) := by
    have htail_cc : Tendsto (fun θ : ℝ ↦ freqTail τhat |θ|) (cocompact ℝ) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M_up, hM_up⟩ := eventually_atTop.mp
        (((tendsto_rpow_neg_atTop hK).const_mul C_up).eventually
          (gt_mem_nhds (show C_up * 0 < ε by simpa only [mul_zero] using hε)))
      let R : ℝ := max (max t_up M_up) 0
      rw [Filter.eventually_iff, Filter.mem_cocompact]
      refine ⟨Set.Icc (-R) R, isCompact_Icc, fun θ hθ ↦ ?_⟩
      have hgt : R < |θ| := by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hθ
        rcases hθ with hlt | hgt
        · rw [abs_of_nonpos (by linarith [le_max_right (max t_up M_up) 0])]; linarith
        · rw [abs_of_nonneg (by linarith [le_max_right (max t_up M_up) 0])]; exact hgt
      rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (freqTail_nonneg τhat |θ|)]
      exact (htail_up |θ| (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hgt.le)).trans_lt
        (hM_up |θ| (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hgt.le))
    have hzero := htend0.mul htail_cc
    rw [mul_zero] at hzero
    refine hzero.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_iff, Filter.mem_cocompact]
    let R : ℝ := max t₀ 2
    refine ⟨Set.Icc (-R) R, isCompact_Icc, fun θ hθ ↦ ?_⟩
    have hgt : R < |θ| := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hθ
      rcases hθ with hlt | hgt
      · rw [abs_of_nonpos (by linarith [le_max_right t₀ 2])]; linarith
      · rw [abs_of_nonneg (by linarith [le_max_right t₀ 2])]; exact hgt
    have habs_t₀ : t₀ ≤ |θ| := le_trans (le_max_left _ _) hgt.le
    have habs_gt1 : 1 < |θ| := lt_of_lt_of_le one_lt_two (le_trans (le_max_right _ _) hgt.le)
    have hlog_pos : 0 < Real.log |θ| := Real.log_pos habs_gt1
    have hpos_tail : 0 < freqTail τhat |θ| :=
      lt_of_lt_of_le (by positivity) (htail_lb |θ| habs_t₀)
    exact div_mul_cancel₀ _ hpos_tail.ne'
  obtain ⟨K_bd, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp
    (hpoint_cocompact.eventually (gt_mem_nhds zero_lt_one))
  let R₁ : ℝ := sSup ((fun θ : ℝ ↦ |θ|) '' K_bd) + 1
  have hR₁ : ∀ θ : ℝ, R₁ ≤ |θ| → ‖τhat θ‖ ≤ 1 := fun θ hθ ↦ by
    have hnot : θ ∉ K_bd := by
      intro hmem
      have hle : |θ| ≤ sSup ((fun θ : ℝ ↦ |θ|) '' K_bd) :=
        le_csSup (hK_comp.image continuous_abs).bddAbove ⟨θ, hmem, rfl⟩
      linarith
    have hsq : ‖τhat θ‖ ^ 2 < 1 := hK_sub hnot
    nlinarith [norm_nonneg (τhat θ)]
  let C₁ : ℝ := (∫ θ in {θ : ℝ | 1 < |θ|}, ‖τhat θ‖) ^ 2
  have hC₁_nn : 0 ≤ C₁ := sq_nonneg _
  let c_diag : ℝ := (1 / 2) * ((1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) * (1 / 2) * γ)
  have hc_diag : 0 < c_diag := by positivity
  have hlittle : Tendsto (fun T : ℝ ↦
      ((1 / Real.pi) * C₁ * Real.exp (-T ^ 2 / 2)) /
        (c_lb * T ^ (-K) * (Real.log T) ^ (-(p_log : ℤ)))) atTop (𝓝 0) := by
    have hlog_le : ∀ᶠ T : ℝ in atTop,
        |((1 / Real.pi) * C₁ * Real.exp (-T ^ 2 / 2)) /
          (c_lb * T ^ (-K) * (Real.log T) ^ (-(p_log : ℤ)))| ≤
          ((1 / Real.pi) * C₁ / c_lb) *
            (T ^ (K + (p_log : ℝ)) * Real.exp (-(1 / 2 : ℝ) * T ^ 2)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
      have hlog1 : 0 ≤ Real.log T := Real.log_nonneg hT1
      have hlogT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h1 : (T ^ (-K))⁻¹ = T ^ K := by rw [Real.rpow_neg (by linarith), inv_inv]
      have h2 : ((Real.log T) ^ (-(p_log : ℤ)))⁻¹ = (Real.log T) ^ (p_log : ℝ) := by
        rw [zpow_neg, inv_inv, zpow_natCast, Real.rpow_natCast]
      have hrew : ((1 / Real.pi) * C₁ * Real.exp (-T ^ 2 / 2)) /
            (c_lb * T ^ (-K) * (Real.log T) ^ (-(p_log : ℤ))) =
          ((1 / Real.pi) * C₁ / c_lb) *
            ((T ^ K * (Real.log T) ^ (p_log : ℝ)) * Real.exp (-(1 / 2 : ℝ) * T ^ 2)) := by
        calc ((1 / Real.pi) * C₁ * Real.exp (-T ^ 2 / 2)) /
                (c_lb * T ^ (-K) * (Real.log T) ^ (-(p_log : ℤ)))
            = ((1 / Real.pi) * C₁ / c_lb) *
                ((T ^ (-K))⁻¹ * ((Real.log T) ^ (-(p_log : ℤ)))⁻¹ * Real.exp (-T ^ 2 / 2)) := by
              ring
          _ = ((1 / Real.pi) * C₁ / c_lb) *
                ((T ^ K * (Real.log T) ^ (p_log : ℝ)) * Real.exp (-(1 / 2 : ℝ) * T ^ 2)) := by
              rw [h1, h2]
              congr 2
              ring
      rw [hrew, abs_of_nonneg (by positivity), Real.rpow_add (by linarith)]
      gcongr
    have hdom : Tendsto (fun T : ℝ ↦
        ((1 / Real.pi) * C₁ / c_lb) *
          (T ^ (K + (p_log : ℝ)) * Real.exp (-(1 / 2 : ℝ) * T ^ 2))) atTop (𝓝 0) := by
      have hsub := ((isLittleO_rpow_exp_pos_mul_atTop
        (s := (K + (p_log : ℝ)) / 2) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have hsub' : Tendsto (fun T : ℝ ↦
          T ^ (K + (p_log : ℝ)) * Real.exp (-(1 / 2 : ℝ) * T ^ 2)) atTop (𝓝 0) := by
        refine hsub.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT0
        simp only [Function.comp_apply, div_eq_mul_inv, ← Real.exp_neg]
        rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT0.le]
        congr 2 <;> push_cast <;> ring
      simpa [mul_zero] using hsub'.const_mul ((1 / Real.pi) * C₁ / c_lb)
    have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hlog_le
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h0
  obtain ⟨T_exp, hT_exp⟩ := eventually_atTop.mp
    (hlittle.eventually (gt_mem_nhds hc_diag))
  let T₁ : ℝ := max (max (max t₀ θ₀) (max R₁ 1)) T_exp
  refine ⟨c_diag, hc_diag, T₁,
    le_trans (le_max_right R₁ 1)
      (le_trans (le_max_right (max t₀ θ₀) (max R₁ 1)) (le_max_left _ T_exp)),
    ?_⟩
  intro n w hw_lo hw_hi T hT
  have hT_t₀ : t₀ ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT))
  have hT_θ₀ : θ₀ ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT))
  have hT_R₁ : R₁ ≤ T :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT))
  have hT1 : (1 : ℝ) ≤ T :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT))
  have hT_exp' : T_exp ≤ T := le_trans (le_max_right _ _) hT
  have hw_pos : 0 < configNorm w := Real.sqrt_pos.mpr (by linarith)
  let σ : ℝ := (configNorm w)⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr hw_pos
  have hσ_lo : 1 / 2 ≤ σ := by
    have h1 : configNorm w ≤ 2 := by
      rw [configNorm_def]
      calc Real.sqrt (configNormSq w) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hw_hi
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [one_div]; exact inv_anti₀ hw_pos h1
  have hσ_hi : σ ≤ 2 := by
    have h1 : 1 / 2 ≤ configNorm w := by
      rw [configNorm_def]
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ = Real.sqrt (1 / 4) := by norm_num
        _ ≤ Real.sqrt (configNormSq w) := Real.sqrt_le_sqrt hw_lo
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hσ_sq_inv : (σ ^ 2)⁻¹ = configNormSq w := by
    dsimp [σ]; rw [inv_pow, inv_inv, configNorm_sq]
  have hM_bd : ∀ θ : ℝ, T ≤ |θ| → ‖τhat θ‖ ≤ 1 := fun θ hθ ↦ hR₁ θ (le_trans hT_R₁ hθ)
  have hint_T : IntegrableOn τhat {θ : ℝ | T < |θ|} := hint1 T (by linarith)
  have hint_pos : IntegrableOn τhat (Set.Ioi T) :=
    hint_T.mono_set fun θ hθ ↦ by
      rw [Set.mem_ofPred_eq, abs_of_pos (by linarith [Set.mem_Ioi.mp hθ])]; exact hθ
  have hint_neg : IntegrableOn τhat (Set.Iio (-T)) :=
    hint_T.mono_set fun θ hθ ↦ by
      rw [Set.mem_ofPred_eq, abs_of_neg (by linarith [Set.mem_Iio.mp hθ])]
      linarith [Set.mem_Iio.mp hθ]
  have hint2_T : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | T ≤ |θ|} := hint2 T (by linarith)
  have hint2_pos : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (Set.Ioi T) :=
    hint2_T.mono_set fun θ hθ ↦ by
      rw [Set.mem_ofPred_eq, abs_of_pos (by linarith [Set.mem_Ioi.mp hθ])]
      linarith [Set.mem_Ioi.mp hθ]
  have hint2_neg : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) (Set.Iio (-T)) :=
    hint2_T.mono_set fun θ hθ ↦ by
      rw [Set.mem_ofPred_eq, abs_of_neg (by linarith [Set.mem_Iio.mp hθ])]
      linarith [Set.mem_Iio.mp hθ]
  have hQ1 := diagonal_quadrant_Ioi_ge hm hσ_pos hint_pos hint2_pos
    (fun θ hθ ↦ hM_bd θ (by rw [abs_of_nonneg (by linarith)]; exact hθ))
    (fun θ hθ hne ↦ by
      have h1 := hcorr σ ⟨hσ_lo, hσ_hi⟩ θ
        (by rw [abs_of_nonneg (by linarith)]; exact le_trans hT_θ₀ hθ) hne
      simpa [show (0 : ℝ) ≤ θ by linarith] using h1)
  have hQ2 := diagonal_quadrant_Iio_ge hm hσ_pos hint_neg hint2_neg
    (fun θ hθ ↦ hM_bd θ (by rw [abs_of_nonpos (by linarith)]; linarith))
    (fun θ hθ hne ↦ by
      have h1 := hcorr σ ⟨hσ_lo, hσ_hi⟩ θ
        (by rw [abs_of_nonpos (by linarith)]; linarith [le_trans hT_θ₀ (by linarith : T ≤ -θ)]) hne
      simp only [show ¬(0 ≤ θ) by linarith, ↓reduceIte] at h1
      exact h1)
  rw [hσ_sq_inv] at hQ1 hQ2
  obtain ⟨hQ3, hQ4⟩ := offdiagonal_quadrant_le (τhat := τhat) (T := T) (c := configNormSq w)
    (by linarith) (by linarith) hint_neg hint_pos
  let F : ℝ × ℝ → ℝ := fun p ↦
    (starRingEnd ℂ (τhat p.1) * τhat p.2).re *
      Real.exp (-((p.1 - p.2) ^ 2 * configNormSq w / 2))
  have hF_int : IntegrableOn F ({θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|}) :=
    integrableOn_quadrant_kernel hint_T hint_T (configNormSq w) (by linarith)
  have hset_eq : {θ : ℝ | T < |θ|} = Set.Iio (-T) ∪ Set.Ioi T := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    exact ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl (lt_neg.mp h')),
      fun h ↦ h.elim (fun h' ↦ Or.inr (lt_neg.mpr h')) Or.inl⟩
  have hprod_eq : {θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|} =
      ((Set.Ioi T ×ˢ Set.Ioi T) ∪ (Set.Iio (-T) ×ˢ Set.Iio (-T))) ∪
        ((Set.Iio (-T) ×ˢ Set.Ioi T) ∪ (Set.Ioi T ×ˢ Set.Iio (-T))) := by
    rw [hset_eq]; ext p; simp only [Set.mem_prod, Set.mem_union]; tauto
  have hdisj1 : Disjoint (Set.Ioi T ×ˢ Set.Ioi T) (Set.Iio (-T) ×ˢ Set.Iio (-T)) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [Set.mem_Ioi.mp h1.1, Set.mem_Iio.mp h2.1]
  have hdisj2 : Disjoint (Set.Iio (-T) ×ˢ Set.Ioi T) (Set.Ioi T ×ˢ Set.Iio (-T)) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by linarith [Set.mem_Iio.mp h1.1, Set.mem_Ioi.mp h2.1]
  have hdisj12 : Disjoint ((Set.Ioi T ×ˢ Set.Ioi T) ∪ (Set.Iio (-T) ×ˢ Set.Iio (-T)))
      ((Set.Iio (-T) ×ˢ Set.Ioi T) ∪ (Set.Ioi T ×ˢ Set.Iio (-T))) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · linarith [Set.mem_Ioi.mp h1a, Set.mem_Iio.mp h2a]
      · linarith [Set.mem_Ioi.mp h1b, Set.mem_Iio.mp h2b]
      · linarith [Set.mem_Iio.mp h1b, Set.mem_Ioi.mp h2b]
      · linarith [Set.mem_Iio.mp h1a, Set.mem_Ioi.mp h2a]
  have hF_split : (∫ p in {θ : ℝ | T < |θ|} ×ˢ {θ' : ℝ | T < |θ'|}, F p) =
      ((∫ p in Set.Ioi T ×ˢ Set.Ioi T, F p) + (∫ p in Set.Iio (-T) ×ˢ Set.Iio (-T), F p)) +
        ((∫ p in Set.Iio (-T) ×ˢ Set.Ioi T, F p) + (∫ p in Set.Ioi T ×ˢ Set.Iio (-T), F p)) := by
    have hF_all : IntegrableOn F
        (((Set.Ioi T ×ˢ Set.Ioi T) ∪ (Set.Iio (-T) ×ˢ Set.Iio (-T))) ∪
          ((Set.Iio (-T) ×ˢ Set.Ioi T) ∪ (Set.Ioi T ×ˢ Set.Iio (-T)))) :=
      hprod_eq ▸ hF_int
    rw [hprod_eq,
      setIntegral_union hdisj12
        ((measurableSet_Iio.prod measurableSet_Ioi).union
          (measurableSet_Ioi.prod measurableSet_Iio))
        (hF_all.mono_set Set.subset_union_left) (hF_all.mono_set Set.subset_union_right),
      setIntegral_union hdisj1 (measurableSet_Iio.prod measurableSet_Iio)
        ((hF_all.mono_set Set.subset_union_left).mono_set Set.subset_union_left)
        ((hF_all.mono_set Set.subset_union_left).mono_set Set.subset_union_right),
      setIntegral_union hdisj2 (measurableSet_Ioi.prod measurableSet_Iio)
        ((hF_all.mono_set Set.subset_union_right).mono_set Set.subset_union_left)
        ((hF_all.mono_set Set.subset_union_right).mono_set Set.subset_union_right)]
  have htail_split : (∫ θ in Set.Ioi T, ‖τhat θ‖ ^ 2) + (∫ θ in Set.Iio (-T), ‖τhat θ‖ ^ 2) =
      freqTail τhat T := by
    rw [freqTail_def, setIntegral_congr_set (ae_set_le_abs_eq_Iio_union_Ioi T),
      setIntegral_union (Set.disjoint_left.mpr fun θ h1 h2 ↦ by
        linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]) measurableSet_Ioi
        hint2_neg hint2_pos, add_comm]
  have hdiag_sum : Real.sqrt (2 * Real.pi) * σ * γ * freqTail τhat T ≤
      (∫ p in Set.Ioi T ×ˢ Set.Ioi T, F p) + (∫ p in Set.Iio (-T) ×ˢ Set.Iio (-T), F p) := by
    calc Real.sqrt (2 * Real.pi) * σ * γ * freqTail τhat T
        = Real.sqrt (2 * Real.pi) * σ * γ *
            ((∫ θ in Set.Ioi T, ‖τhat θ‖ ^ 2) + (∫ θ in Set.Iio (-T), ‖τhat θ‖ ^ 2)) := by
          rw [htail_split]
      _ = Real.sqrt (2 * Real.pi) * σ * γ * (∫ θ in Set.Ioi T, ‖τhat θ‖ ^ 2) +
            Real.sqrt (2 * Real.pi) * σ * γ * (∫ θ in Set.Iio (-T), ‖τhat θ‖ ^ 2) := by ring
      _ ≤ (∫ p in Set.Ioi T ×ˢ Set.Ioi T, F p) + (∫ p in Set.Iio (-T) ×ˢ Set.Iio (-T), F p) :=
          add_le_add hQ1 hQ2
  have hoff_sum : |(∫ p in Set.Iio (-T) ×ˢ Set.Ioi T, F p) +
      (∫ p in Set.Ioi T ×ˢ Set.Iio (-T), F p)| ≤ 2 * C₁ * Real.exp (-T ^ 2 / 2) := by
    have h1 : (∫ θ in Set.Iio (-T), ‖τhat θ‖) * (∫ θ' in Set.Ioi T, ‖τhat θ'‖) ≤ C₁ := by
      have hsub_neg : Set.Iio (-T) ⊆ {θ : ℝ | 1 < |θ|} := fun θ hθ ↦ by
        rw [Set.mem_ofPred_eq, abs_of_neg (by linarith [Set.mem_Iio.mp hθ])]
        linarith [Set.mem_Iio.mp hθ]
      have hsub_pos : Set.Ioi T ⊆ {θ : ℝ | 1 < |θ|} := fun θ hθ ↦ by
        rw [Set.mem_ofPred_eq, abs_of_pos (by linarith [Set.mem_Ioi.mp hθ])]
        linarith [Set.mem_Ioi.mp hθ]
      have hi1 := (hint1 1 zero_lt_one).norm
      calc (∫ θ in Set.Iio (-T), ‖τhat θ‖) * (∫ θ' in Set.Ioi T, ‖τhat θ'‖)
          ≤ (∫ θ in {θ : ℝ | 1 < |θ|}, ‖τhat θ‖) * (∫ θ' in {θ : ℝ | 1 < |θ|}, ‖τhat θ'‖) :=
            mul_le_mul (setIntegral_mono_set hi1 (ae_of_all _ fun _ ↦ norm_nonneg _)
              (Filter.Eventually.of_forall hsub_neg))
              (setIntegral_mono_set hi1 (ae_of_all _ fun _ ↦ norm_nonneg _)
              (Filter.Eventually.of_forall hsub_pos))
              (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)
        _ = C₁ := (sq _).symm
    have hexp_le : Real.exp (-2 * configNormSq w * T ^ 2) ≤ Real.exp (-T ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg T])
    calc |(∫ p in Set.Iio (-T) ×ˢ Set.Ioi T, F p) + (∫ p in Set.Ioi T ×ˢ Set.Iio (-T), F p)|
        ≤ |∫ p in Set.Iio (-T) ×ˢ Set.Ioi T, F p| + |∫ p in Set.Ioi T ×ˢ Set.Iio (-T), F p| :=
          abs_add_le _ _
      _ ≤ (∫ θ in Set.Iio (-T), ‖τhat θ‖) * (∫ θ' in Set.Ioi T, ‖τhat θ'‖) *
            Real.exp (-2 * configNormSq w * T ^ 2) +
          (∫ θ in Set.Ioi T, ‖τhat θ‖) * (∫ θ' in Set.Iio (-T), ‖τhat θ'‖) *
            Real.exp (-2 * configNormSq w * T ^ 2) := add_le_add hQ3 hQ4
      _ ≤ C₁ * Real.exp (-T ^ 2 / 2) + C₁ * Real.exp (-T ^ 2 / 2) := by
          rw [mul_comm (∫ θ in Set.Ioi T, ‖τhat θ‖) (∫ θ' in Set.Iio (-T), ‖τhat θ'‖)]
          gcongr
      _ = 2 * C₁ * Real.exp (-T ^ 2 / 2) := by ring
  have hoff_small : (1 / (2 * Real.pi)) * (2 * C₁ * Real.exp (-T ^ 2 / 2)) ≤
      c_diag * freqTail τhat T := by
    have hden_pos : 0 < c_lb * T ^ (-K) * (Real.log T) ^ (-(p_log : ℤ)) := by
      have : 0 < Real.log T := Real.log_pos (lt_of_lt_of_le ht₀ hT_t₀)
      positivity
    have h1 := (div_lt_iff₀ hden_pos).mp (hT_exp T hT_exp')
    have h2 : (1 / (2 * Real.pi)) * (2 * C₁ * Real.exp (-T ^ 2 / 2)) =
        (1 / Real.pi) * C₁ * Real.exp (-T ^ 2 / 2) := by ring
    rw [h2]
    exact h1.le.trans (mul_le_mul_of_nonneg_left (htail_lb T hT_t₀) hc_diag.le)
  have hdiag_ge : 2 * c_diag * freqTail τhat T ≤
      (1 / (2 * Real.pi)) * ((∫ p in Set.Ioi T ×ˢ Set.Ioi T, F p) +
        (∫ p in Set.Iio (-T) ×ˢ Set.Iio (-T), F p)) := by
    have hc1 : 2 * c_diag ≤ (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) * σ * γ := by
      dsimp [c_diag]
      rw [show 2 * (1 / 2 * (1 / (2 * Real.pi) * Real.sqrt (2 * Real.pi) * (1 / 2) * γ)) =
        (1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) * (1 / 2) * γ by ring]
      gcongr
    calc 2 * c_diag * freqTail τhat T
        ≤ ((1 / (2 * Real.pi)) * Real.sqrt (2 * Real.pi) * σ * γ) * freqTail τhat T :=
          mul_le_mul_of_nonneg_right hc1 (freqTail_nonneg τhat T)
      _ = (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) * σ * γ * freqTail τhat T) := by ring
      _ ≤ (1 / (2 * Real.pi)) * ((∫ p in Set.Ioi T ×ˢ Set.Ioi T, F p) +
            (∫ p in Set.Iio (-T) ×ˢ Set.Iio (-T), F p)) :=
          mul_le_mul_of_nonneg_left hdiag_sum (by positivity)
  rw [rhoNormSq_singleNeuron_highPass_gaussEnv_eq τhat w T hint_T, hF_split, mul_add]
  have hoff_neg : -(c_diag * freqTail τhat T) ≤
      (1 / (2 * Real.pi)) * ((∫ p in Set.Iio (-T) ×ˢ Set.Ioi T, F p) +
        (∫ p in Set.Ioi T ×ˢ Set.Iio (-T), F p)) := by
    have h1 := neg_abs_le ((∫ p in Set.Iio (-T) ×ˢ Set.Ioi T, F p) +
      (∫ p in Set.Ioi T ×ˢ Set.Iio (-T), F p))
    have h2 : -(2 * C₁ * Real.exp (-T ^ 2 / 2)) ≤
        (∫ p in Set.Iio (-T) ×ˢ Set.Ioi T, F p) + (∫ p in Set.Ioi T ×ˢ Set.Iio (-T), F p) := by
      linarith
    have h3 : (1 / (2 * Real.pi)) * (-(2 * C₁ * Real.exp (-T ^ 2 / 2))) ≤
        (1 / (2 * Real.pi)) * ((∫ p in Set.Iio (-T) ×ˢ Set.Ioi T, F p) +
          (∫ p in Set.Ioi T ×ˢ Set.Iio (-T), F p)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  linarith

end QuadrantBounds

end Papers.arxiv_2205_12250

end
