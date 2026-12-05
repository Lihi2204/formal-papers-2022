module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2210_06721.PlanarCoarea
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Complex.Euclidean.Space

/-!
# Planar Kac–Rice Formula, Bulinskaya's Lemma, and Complex Gaussian Conditioning

This module builds on `Papers.«arxiv-2210.06721».PlanarCoarea` to establish the probabilistic
planar Kac–Rice engine under standard Lean axioms:
1. **Standard complex Gaussian planar density**: identifies `stdComplexGaussianMeasure` as
   `volume.withDensity (fun x ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2)))`.
2. **Conditional-shift Bulinskaya's lemma**: proves almost-sure regularity, countability, and
   compact finiteness of zeros for shifted random fields
   `shiftField ψ X H T ω z = ψ z * (X ω - H (T ω) z)` with `X` independent of `T`.
3. **Conditional-shift planar Kac–Rice formula**: proves joint `AEMeasurable` regularity and
   exact expectation identities for fiber sums over zeros of `shiftField ψ X H T ω`.
4. **Proper complex Gaussian shift-conditioning**: proves equality of the shifted conditional
   law and the proper complex Gaussian slice measure via characteristic functions and Gaussian
   approximate identities, together with the combined Gaussian Kac–Rice master formulas.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2210_06721

private lemma isProbabilityMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-! ### 1. Standard Complex Gaussian Planar Density -/

private lemma properComplexGaussianPDF_fin1_one (w : Fin 1 → ℂ) :
    TauCeti.Probability.properComplexGaussianPDF 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) w =
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖w 0‖ ^ 2)) := by
  rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  dsimp only
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 w Matrix.PosDef.one]
  congr 1
  have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)
  rw [hinv1]
  simp only [sub_zero, Matrix.one_mulVec, Fintype.card_unique, pow_one, Matrix.det_one,
    Complex.one_re, mul_one, div_eq_inv_mul, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring_nf

/-- The standard complex Gaussian measure on `ℂ` has planar Lebesgue density
`x ↦ π⁻¹ * exp (-‖x‖ ^ 2)`. -/
theorem stdComplexGaussianMeasure_eq_withDensity :
    stdComplexGaussianMeasure =
      (volume : Measure ℂ).withDensity
        (fun x : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2))) := by
  rw [stdComplexGaussianMeasure_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity
      (0 : Fin 1 → ℂ) (C := 1) Matrix.PosDef.one]
  have hmp := volume_preserving_funUnique (Fin 1) ℂ
  have heq : (fun w : Fin 1 → ℂ ↦ w 0) =
      (MeasurableEquiv.funUnique (Fin 1) ℂ : (Fin 1 → ℂ) → ℂ) := rfl
  rw [heq]
  ext s hs
  rw [Measure.map_apply (MeasurableEquiv.funUnique (Fin 1) ℂ).measurable hs,
    withDensity_apply _ ((MeasurableEquiv.funUnique (Fin 1) ℂ).measurable hs),
    withDensity_apply _ hs]
  have hcongr : ∫⁻ w in MeasurableEquiv.funUnique (Fin 1) ℂ ⁻¹' s,
        TauCeti.Probability.properComplexGaussianPDF 0 (1 : Matrix (Fin 1) (Fin 1) ℂ) w ∂volume =
      ∫⁻ w in MeasurableEquiv.funUnique (Fin 1) ℂ ⁻¹' s,
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖MeasurableEquiv.funUnique (Fin 1) ℂ w‖ ^ 2))
          ∂volume :=
    setLIntegral_congr_fun ((MeasurableEquiv.funUnique (Fin 1) ℂ).measurable hs)
      (fun w _ ↦ properComplexGaussianPDF_fin1_one w)
  rw [hcongr]
  exact hmp.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding
    (fun x : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2))) s

/-- The standard complex Gaussian measure is absolutely continuous with respect to planar
Lebesgue measure. -/
theorem stdComplexGaussianMeasure_ac_volume :
    stdComplexGaussianMeasure ≪ (volume : Measure ℂ) := by
  rw [stdComplexGaussianMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-! ### 2. Shifted Random Fields and Conditional-Shift Bulinskaya's Lemma -/

/-- The conditionally shifted planar random field `z ↦ ψ z * (X ω - H (T ω) z)`. -/
def shiftField {Ω Υ : Type*} (ψ : ℂ → ℂ) (X : Ω → ℂ) (H : Υ → ℂ → ℂ) (T : Ω → Υ)
    (ω : Ω) (z : ℂ) : ℂ :=
  ψ z * (X ω - H (T ω) z)

/-- Definitional unfolding of `shiftField`. -/
theorem shiftField_def {Ω Υ : Type*} (ψ : ℂ → ℂ) (X : Ω → ℂ) (H : Υ → ℂ → ℂ) (T : Ω → Υ) :
    shiftField ψ X H T = fun ω z ↦ ψ z * (X ω - H (T ω) z) := by
  rfl

/-- Pointwise evaluation of `shiftField`. -/
@[simp, grind =]
theorem shiftField_apply {Ω Υ : Type*} (ψ : ℂ → ℂ) (X : Ω → ℂ) (H : Υ → ℂ → ℂ) (T : Ω → Υ)
    (ω : Ω) (z : ℂ) :
    shiftField ψ X H T ω z = ψ z * (X ω - H (T ω) z) := by
  rfl

/-- Where the weight `ψ` is nonvanishing on `S`, the zeros of `shiftField ψ X H T ω` in `S`
coincide with the `X ω`-level set of `H (T ω)` in `S`. -/
theorem inter_preimage_shiftField_eq {Ω Υ : Type*} {S : Set ℂ} {ψ : ℂ → ℂ}
    (hψ_ne : ∀ z ∈ S, ψ z ≠ 0) (X : Ω → ℂ) (H : Υ → ℂ → ℂ) (T : Ω → Υ) (ω : Ω) :
    S ∩ (shiftField ψ X H T ω) ⁻¹' {0} = S ∩ (H (T ω)) ⁻¹' {X ω} := by
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, shiftField_apply]
  refine and_congr_right fun hz ↦ ?_
  rw [mul_eq_zero, or_iff_right (hψ_ne z hz), sub_eq_zero, eq_comm]

/-- At a zero `H (T ω) z = X ω`, the real Fréchet determinant of `shiftField ψ X H T ω` at `z`
equals `‖ψ z‖ ^ 2 * (fderiv ℝ (H (T ω)) z).det`. -/
theorem det_fderiv_shiftField_of_eq {Ω Υ : Type*} {ψ : ℂ → ℂ} {X : Ω → ℂ} {H : Υ → ℂ → ℂ}
    {T : Ω → Υ} {ω : Ω} {z : ℂ} (hψ : DifferentiableAt ℝ ψ z)
    (hH : DifferentiableAt ℝ (H (T ω)) z) (hz : H (T ω) z = X ω) :
    (fderiv ℝ (shiftField ψ X H T ω) z).det = ‖ψ z‖ ^ 2 * (fderiv ℝ (H (T ω)) z).det := by
  rw [← complexJacobian_eq_det_fderiv]
  exact complexJacobian_mul_const_sub_of_eq hψ hH hz

/-- Conditional-shift Sard/Bulinskaya lemma: if `X` is independent of `T` and has a law
absolutely continuous with respect to planar Lebesgue measure, then `P`-almost surely `X ω` is
not a critical value of `H (T ω)` on `U`. -/
theorem ae_notMem_crit_shift {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {T : Ω → Υ}
    (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable T P) (hXT : IndepFun X T P)
    (hX_ac : P.map X ≪ (volume : Measure ℂ)) {U : Set ℂ} (hU : IsOpen U)
    {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) :
    ∀ᵐ ω ∂P, X ω ∉ H (T ω) '' (U \ regularLocus U (H (T ω))) := by
  have : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_aemeasurable hX_meas
  have : IsProbabilityMeasure (P.map T) := isProbabilityMeasure_map_of_aemeasurable hT_meas
  have hae_prod := ae_notMem_image_critSet_prod (μ := P.map T) hX_ac hU hH_meas hH_sm
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hX_meas hT_meas).mp hXT] at hae_prod
  exact ae_of_ae_map (hX_meas.prodMk hT_meas) hae_prod

/-- Conditional-shift Bulinskaya's lemma: for `P`-almost every `ω`, every zero of
`shiftField ψ X H T ω` in `U` is regular for both `H (T ω)` and `shiftField ψ X H T ω`, the
zero set in `U` is countable, and its intersection with every compact `K ⊆ U` is finite. -/
theorem ae_regular_zeros_of_shift {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {T : Ω → Υ}
    (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable T P) (hXT : IndepFun X T P)
    (hX_ac : P.map X ≪ (volume : Measure ℂ)) {U : Set ℂ} (hU : IsOpen U)
    {ψ : ℂ → ℂ} (hψ_sm : ContDiffOn ℝ 1 ψ U) (hψ_ne : ∀ z ∈ U, ψ z ≠ 0)
    {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) :
    ∀ᵐ ω ∂P,
      (∀ z ∈ U, shiftField ψ X H T ω z = 0 →
        (fderiv ℝ (H (T ω)) z).det ≠ 0 ∧ (fderiv ℝ (shiftField ψ X H T ω) z).det ≠ 0) ∧
      (U ∩ (shiftField ψ X H T ω) ⁻¹' {0}).Countable ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ U → (K ∩ (shiftField ψ X H T ω) ⁻¹' {0}).Finite) := by
  filter_upwards [ae_notMem_crit_shift hX_meas hT_meas hXT hX_ac hU hH_meas hH_sm] with ω hω
  obtain ⟨hreg, hcount, hfin⟩ :=
    regular_preimage_of_notMem_image_critSet hU (hH_sm (T ω)) hω
  refine ⟨fun z hzU hz0 ↦ ?_, ?_, fun K hK hKU ↦ ?_⟩
  · have hHz : H (T ω) z = X ω := by
      rw [shiftField_apply, mul_eq_zero, or_iff_right (hψ_ne z hzU), sub_eq_zero] at hz0
      exact hz0.symm
    have hdetH : (fderiv ℝ (H (T ω)) z).det ≠ 0 := (mem_regularLocus_iff.mp (hreg z hzU hHz)).2
    have hψd : DifferentiableAt ℝ ψ z :=
      (hψ_sm.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hzU)
    have hHd : DifferentiableAt ℝ (H (T ω)) z :=
      ((hH_sm (T ω)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hzU)
    refine ⟨hdetH, ?_⟩
    rw [det_fderiv_shiftField_of_eq hψd hHd hHz]
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hψ_ne z hzU))) hdetH
  · rw [inter_preimage_shiftField_eq hψ_ne]; exact hcount
  · rw [inter_preimage_shiftField_eq (fun z hz ↦ hψ_ne z (hKU hz))]; exact hfin K hK hKU

/-! ### 3. Conditional-Shift Planar Kac–Rice Formula -/

private lemma measurable_uncurry_indicator_of_continuousOn {Υ E : Type*} [MeasurableSpace Υ]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {U : Set ℂ} (hU : IsOpen U) {F : Υ → ℂ → E}
    (hF_meas : ∀ z ∈ U, Measurable (fun υ ↦ F υ z))
    (hF_cont : ∀ υ, ContinuousOn (F υ) U) :
    Measurable (fun q : Υ × ℂ ↦ U.indicator (F q.1) q.2) := by
  classical
  have hsub : Measurable (fun p : Υ × U ↦ F p.1 p.2) := by
    let G : U → Υ → E := fun z υ ↦ F υ z
    have hG_sm : StronglyMeasurable (Function.uncurry G) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (fun υ ↦ (continuousOn_iff_continuous_domRestrict.mp (hF_cont υ)))
        (fun z ↦ (hF_meas z.1 z.2).stronglyMeasurable)
    exact hG_sm.measurable.comp measurable_swap
  have hmeas_set : MeasurableSet (univ ×ˢ U : Set (Υ × ℂ)) :=
    MeasurableSet.univ.prod hU.measurableSet
  by_cases hne : U.Nonempty
  · let z₀ : U := ⟨hne.some, hne.some_mem⟩
    let proj : ℂ → U := fun z ↦ if hz : z ∈ U then ⟨z, hz⟩ else z₀
    have hproj : Measurable proj := by
      rw [← (MeasurableEmbedding.subtype_coe hU.measurableSet).measurable_comp_iff]
      have hcoe : ((↑) : U → ℂ) ∘ proj = fun z ↦ if z ∈ U then z else z₀.1 := by
        ext z; dsimp [proj]; split_ifs <;> rfl
      rw [hcoe]
      exact measurable_id.ite hU.measurableSet measurable_const
    have heq : (fun q : Υ × ℂ ↦ U.indicator (F q.1) q.2) =
        (univ ×ˢ U : Set (Υ × ℂ)).indicator (fun q ↦ F q.1 (proj q.2)) := by
      ext ⟨υ, z⟩
      by_cases hz : z ∈ U <;> simp [Set.indicator, proj, hz]
    rw [heq]
    exact (hsub.comp (measurable_fst.prodMk (hproj.comp measurable_snd))).indicator hmeas_set
  · have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have heq : (fun q : Υ × ℂ ↦ U.indicator (F q.1) q.2) = fun _ ↦ 0 := by
      ext ⟨υ, z⟩; simp [hUempty]
    rw [heq]; exact measurable_const

private lemma measurable_det_fderiv_at {Υ : Type*} [MeasurableSpace Υ]
    {U : Set ℂ} (hU : IsOpen U) {H : Υ → ℂ → ℂ}
    (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {z : ℂ} (hz : z ∈ U) :
    Measurable (fun υ ↦ (fderiv ℝ (H υ) z).det) := by
  have hdir : ∀ v : ℂ, Measurable (fun υ ↦ fderiv ℝ (H υ) z v) := fun v ↦ by
    have hlim : ∀ υ, Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) •
        (H υ (z + (((k : ℝ) + 1)⁻¹) • v) - H υ z)) atTop (𝓝 (fderiv ℝ (H υ) z v)) := fun υ ↦ by
      have hd := ((hH_sm υ).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
      have ht : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          (Filter.Eventually.of_forall fun k ↦ inv_ne_zero (by positivity))
      have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have hhd : HasFDerivAt (H υ) (fderiv ℝ (H υ) z) (z + (0 : ℝ) • v) := by
        simpa [zero_smul, add_zero] using hd.hasFDerivAt
      have hsl : HasDerivAt (fun t : ℝ ↦ H υ (z + t • v)) (fderiv ℝ (H υ) z v) 0 :=
        hhd.comp_hasDerivAt (0 : ℝ) hline
      simpa only [Function.comp_def, inv_inv, zero_add, zero_smul, add_zero] using
        hsl.tendsto_slope_zero.comp ht
    exact measurable_of_tendsto_metrizable
      (f := fun k : ℕ ↦ fun υ : Υ ↦
        ((k : ℝ) + 1) • (H υ (z + (((k : ℝ) + 1)⁻¹) • v) - H υ z))
      (fun k ↦ by
        have h1 := hH_meas (z + (((k : ℝ) + 1)⁻¹) • v)
        have h2 := hH_meas z
        fun_prop)
      (tendsto_pi_nhds.mpr hlim)
  have hdet_eq : (fun υ ↦ (fderiv ℝ (H υ) z).det) =
      fun υ ↦ (fderiv ℝ (H υ) z 1).re * (fderiv ℝ (H υ) z Complex.I).im -
        (fderiv ℝ (H υ) z Complex.I).re * (fderiv ℝ (H υ) z 1).im := by
    ext υ
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [hdet_eq]
  exact ((Complex.continuous_re.measurable.comp (hdir 1)).mul
      (Complex.continuous_im.measurable.comp (hdir Complex.I))).sub
    ((Complex.continuous_re.measurable.comp (hdir Complex.I)).mul
      (Complex.continuous_im.measurable.comp (hdir 1)))

private lemma measurable_uncurry_det_fderiv_indicator {Υ : Type*} [MeasurableSpace Υ]
    {U : Set ℂ} (hU : IsOpen U) {H : Υ → ℂ → ℂ}
    (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) :
    Measurable (fun q : Υ × ℂ ↦ U.indicator (fun z ↦ (fderiv ℝ (H q.1) z).det) q.2) := by
  refine measurable_uncurry_indicator_of_continuousOn hU
    (fun z hz ↦ measurable_det_fderiv_at hU hH_meas hH_sm hz) (fun υ ↦ ?_)
  have hdet_cont : Continuous (fun L : ℂ →L[ℝ] ℂ ↦ L.det) := by
    have h : (fun L : ℂ →L[ℝ] ℂ ↦ L.det) =
        fun L ↦ (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
      ext L
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    rw [h]; fun_prop
  exact hdet_cont.comp_continuousOn ((hH_sm υ).continuousOn_fderiv_of_isOpen hU le_rfl)

/-- `AEMeasurable` regularity of the random zero-sum
`ω ↦ ∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}), g (T ω) z`. -/
theorem aemeasurable_tsum_zeros_of_shift {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {T : Ω → Υ}
    (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable T P) (hXT : IndepFun X T P)
    (hX_ac : P.map X ≪ (volume : Measure ℂ)) {U S : Set ℂ} (hU : IsOpen U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) {ψ : ℂ → ℂ} (hψ_ne : ∀ z ∈ S, ψ z ≠ 0)
    {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {g : Υ → ℂ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    AEMeasurable (fun ω : Ω ↦
      ∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}), g (T ω) z) P := by
  have : IsProbabilityMeasure (P.map T) := isProbabilityMeasure_map_of_aemeasurable hT_meas
  have hF_vol := aemeasurable_tsum_preimage_param (μ := P.map T) hU hS hSU hH_meas hH_sm hg
  have hac : (P.map X).prod (P.map T) ≪ (volume : Measure ℂ).prod (P.map T) :=
    hX_ac.prod Measure.AbsolutelyContinuous.rfl
  have hF_map : AEMeasurable (fun p : ℂ × Υ ↦ ∑' z : ↑(S ∩ H p.2 ⁻¹' {p.1}), g p.2 z)
      (P.map (fun ω ↦ (X ω, T ω))) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX_meas hT_meas).mp hXT]
    exact hF_vol.mono_ac hac
  have hcomp := hF_map.comp_aemeasurable (hX_meas.prodMk hT_meas)
  have heq : (fun ω : Ω ↦ ∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}), g (T ω) z) =
      fun ω : Ω ↦ ∑' z : ↑(S ∩ H (T ω) ⁻¹' {X ω}), g (T ω) z := by
    ext ω; rw [inter_preimage_shiftField_eq hψ_ne]
  rw [heq]; exact hcomp

/-- Conditional-shift planar Kac–Rice formula for test functions `g : Υ → ℂ → ℝ≥0∞`. -/
theorem lintegral_tsum_zeros_of_shift_eq {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {T : Ω → Υ}
    (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable T P) (hXT : IndepFun X T P)
    {pX : ℂ → ℝ} (hpX_meas : Measurable pX) (hpX_nn : ∀ x, 0 ≤ pX x)
    (hX_law : P.map X = (volume : Measure ℂ).withDensity (fun x ↦ ENNReal.ofReal (pX x)))
    {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    {ψ : ℂ → ℂ} (hψ_ne : ∀ z ∈ S, ψ z ≠ 0)
    {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U) {g : Υ → ℂ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω : Ω, (∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}), g (T ω) z) ∂P =
      ∫⁻ z in S, ∫⁻ υ : Υ,
        ENNReal.ofReal (pX (H υ z) * |(fderiv ℝ (H υ) z).det|) * g υ z
          ∂(P.map T) ∂(volume : Measure ℂ) := by
  have : IsProbabilityMeasure (P.map T) := isProbabilityMeasure_map_of_aemeasurable hT_meas
  let F : ℂ × Υ → ℝ≥0∞ := fun p ↦ ∑' z : ↑(S ∩ H p.2 ⁻¹' {p.1}), g p.2 z
  have hX_ac : P.map X ≪ (volume : Measure ℂ) := by
    rw [hX_law]; exact withDensity_absolutelyContinuous _ _
  have hF_vol : AEMeasurable F ((volume : Measure ℂ).prod (P.map T)) :=
    aemeasurable_tsum_preimage_param (μ := P.map T) hU hS hSU hH_meas hH_sm hg
  have hF_map : AEMeasurable F (P.map (fun ω ↦ (X ω, T ω))) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX_meas hT_meas).mp hXT]
    exact hF_vol.mono_ac (hX_ac.prod Measure.AbsolutelyContinuous.rfl)
  have hstep1 : ∫⁻ ω : Ω, (∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}), g (T ω) z) ∂P =
      ∫⁻ p : ℂ × Υ, F p ∂(P.map (fun ω ↦ (X ω, T ω))) := by
    rw [lintegral_map' hF_map (hX_meas.prodMk hT_meas)]
    exact lintegral_congr fun ω ↦ by dsimp [F]; rw [inter_preimage_shiftField_eq hψ_ne]
  have hpX_en : Measurable (fun x : ℂ ↦ ENNReal.ofReal (pX x)) := hpX_meas.ennreal_ofReal
  have hstep2 : ∫⁻ p : ℂ × Υ, F p ∂(P.map (fun ω ↦ (X ω, T ω))) =
      ∫⁻ p : ℂ × Υ, ENNReal.ofReal (pX p.1) * F p ∂((volume : Measure ℂ).prod (P.map T)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX_meas hT_meas).mp hXT, hX_law]
    let F0 : ℂ × Υ → ℝ≥0∞ := hF_vol.mk F
    have hF0_m : Measurable F0 := hF_vol.measurable_mk
    have hF_ae : F =ᵐ[(volume : Measure ℂ).prod (P.map T)] F0 := hF_vol.ae_eq_mk
    have hac_wd : (((volume : Measure ℂ).withDensity (fun x ↦ ENNReal.ofReal (pX x))).prod
        (P.map T)) ≪ (volume : Measure ℂ).prod (P.map T) :=
      (withDensity_absolutelyContinuous _ _).prod Measure.AbsolutelyContinuous.rfl
    have hF_ae_wd : F =ᵐ[((volume : Measure ℂ).withDensity
        (fun x ↦ ENNReal.ofReal (pX x))).prod (P.map T)] F0 := hac_wd.ae_eq hF_ae
    have hprod_ae : (fun p : ℂ × Υ ↦ ENNReal.ofReal (pX p.1) * F p)
        =ᵐ[(volume : Measure ℂ).prod (P.map T)]
        (fun p : ℂ × Υ ↦ ENNReal.ofReal (pX p.1) * F0 p) :=
      hF_ae.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]
    rw [lintegral_congr_ae hF_ae_wd, lintegral_congr_ae hprod_ae]
    have hprod_m : AEMeasurable (fun p : ℂ × Υ ↦ ENNReal.ofReal (pX p.1) * F0 p)
        ((volume : Measure ℂ).prod (P.map T)) :=
      (hpX_en.comp measurable_fst).aemeasurable.mul hF0_m.aemeasurable
    rw [lintegral_prod_symm _ hF0_m.aemeasurable, lintegral_prod_symm _ hprod_m]
    exact lintegral_congr fun υ ↦ by
      have hF0_υ : Measurable (fun x : ℂ ↦ F0 (x, υ)) :=
        hF0_m.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_withDensity_eq_lintegral_mul _ hpX_en hF0_υ]
      rfl
  rw [hstep1, hstep2]
  dsimp only [F]
  rw [lintegral_mul_tsum_preimage_param_eq (μ := P.map T) hU hS hSU hH_meas hH_sm
    (w := fun p : ℂ × Υ ↦ ENNReal.ofReal (pX p.1)) (hpX_en.comp measurable_fst) hg]
  have hH_ind := measurable_uncurry_indicator_of_continuousOn hU
    (fun z _ ↦ hH_meas z) (fun υ ↦ (hH_sm υ).continuousOn)
  have hdet_ind := measurable_uncurry_det_fderiv_indicator hU hH_meas hH_sm
  let K : Υ × ℂ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (pX (U.indicator (H q.1) q.2) *
      |U.indicator (fun z ↦ (fderiv ℝ (H q.1) z).det) q.2|) * g q.1 q.2
  have hK_meas : Measurable K :=
    (((hpX_meas.comp hH_ind).mul (continuous_abs.measurable.comp hdet_ind)).ennreal_ofReal).mul hg
  have hK_ae : AEMeasurable (fun q : Υ × ℂ ↦
        ENNReal.ofReal (pX (H q.1 q.2) * |(fderiv ℝ (H q.1) q.2).det|) * g q.1 q.2)
      ((P.map T).prod ((volume : Measure ℂ).restrict S)) := by
    refine hK_meas.aemeasurable.congr ?_
    have hS_ae : ∀ᵐ z ∂((volume : Measure ℂ).restrict S), z ∈ U := by
      filter_upwards [ae_restrict_mem hS] with z hz; exact hSU hz
    have hprod_ae : ∀ᵐ q ∂((P.map T).prod ((volume : Measure ℂ).restrict S)), q.2 ∈ U :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hS_ae
    filter_upwards [hprod_ae] with q hq
    simp [K, Set.indicator_of_mem hq]
  have hrewrite :
      ∫⁻ υ : Υ, ∫⁻ z in S,
        ENNReal.ofReal |(fderiv ℝ (H υ) z).det| * (ENNReal.ofReal (pX (H υ z)) * g υ z)
          ∂(volume : Measure ℂ) ∂(P.map T) =
      ∫⁻ υ : Υ, ∫⁻ z in S,
        ENNReal.ofReal (pX (H υ z) * |(fderiv ℝ (H υ) z).det|) * g υ z
          ∂(volume : Measure ℂ) ∂(P.map T) := by
    refine lintegral_congr fun υ ↦ lintegral_congr fun z ↦ ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal |(fderiv ℝ (H υ) z).det|),
      ← ENNReal.ofReal_mul (hpX_nn _)]
  rw [hrewrite, lintegral_lintegral_swap hK_ae]

/-- Conditional-shift planar Kac–Rice formula for test functions `Φ : ℂ → Υ → ℂ → ℝ≥0∞`
depending on `(X ω, T ω, z)`. -/
theorem lintegral_tsum_zeros_of_shift_eq' {Ω Υ : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {T : Ω → Υ}
    (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable T P) (hXT : IndepFun X T P)
    {pX : ℂ → ℝ} (hpX_meas : Measurable pX) (hpX_nn : ∀ x, 0 ≤ pX x)
    (hX_law : P.map X = (volume : Measure ℂ).withDensity (fun x ↦ ENNReal.ofReal (pX x)))
    {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    {ψ : ℂ → ℂ} (hψ_ne : ∀ z ∈ S, ψ z ≠ 0)
    {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U)
    {Φ : ℂ → Υ → ℂ → ℝ≥0∞}
    (hΦ : Measurable (fun q : Υ × ℂ ↦ U.indicator (fun z ↦ Φ (H q.1 z) q.1 z) q.2)) :
    ∫⁻ ω : Ω, (∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}), Φ (X ω) (T ω) z) ∂P =
      ∫⁻ z in S, ∫⁻ υ : Υ,
        ENNReal.ofReal (pX (H υ z) * |(fderiv ℝ (H υ) z).det|) * Φ (H υ z) υ z
          ∂(P.map T) ∂(volume : Measure ℂ) := by
  let g : Υ → ℂ → ℝ≥0∞ := fun υ z ↦ U.indicator (fun w ↦ Φ (H υ w) υ w) z
  have hg : Measurable (Function.uncurry g) := hΦ
  have h1 : ∫⁻ ω : Ω, (∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}), Φ (X ω) (T ω) z) ∂P =
      ∫⁻ ω : Ω, (∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}), g (T ω) z) ∂P := by
    refine lintegral_congr fun ω ↦ tsum_congr fun z ↦ ?_
    have hzS : z.1 ∈ S := z.2.1
    have hz0 : ψ z.1 * (X ω - H (T ω) z.1) = 0 := z.2.2
    rw [mul_eq_zero, or_iff_right (hψ_ne z.1 hzS), sub_eq_zero] at hz0
    simp [g, Set.indicator_of_mem (hSU hzS), hz0]
  rw [h1, lintegral_tsum_zeros_of_shift_eq hX_meas hT_meas hXT hpX_meas hpX_nn hX_law hU hS hSU
    hψ_ne hH_meas hH_sm hg]
  refine setLIntegral_congr_fun hS fun z hz ↦ ?_
  simp [g, Set.indicator_of_mem (hSU hz)]

/-! ### 4. Proper Complex Gaussian Shift-Conditioning Identity -/

private lemma det_mulLeft_complex' (c : ℂ) : (LinearMap.mulLeft ℝ c).det = ‖c‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    LinearMap.mulLeft_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, Complex.mul_I_re, Complex.mul_I_im, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma integral_comp_mul_left_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℂ) (ha : a ≠ 0) (f : ℂ → E) :
    ∫ x : ℂ, f (a * x) ∂volume = (‖a‖ ^ 2)⁻¹ • ∫ x : ℂ, f x ∂volume := by
  let L : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ a
  have hdet : L.det = ‖a‖ ^ 2 := det_mulLeft_complex' a
  have hdet_ne : L.det ≠ 0 := by rw [hdet]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hmap : (volume : Measure ℂ).map (fun x : ℂ ↦ a * x) =
      ENNReal.ofReal (‖a‖ ^ 2)⁻¹ • (volume : Measure ℂ) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_mul a) hs, smul_apply, smul_eq_mul]
    have hpre := Measure.addHaar_preimage_linearMap (μ := (volume : Measure ℂ)) hdet_ne s
    rw [hdet, abs_of_nonneg (by positivity)] at hpre
    exact hpre
  have hsm : AEStronglyMeasurable f ((volume : Measure ℂ).map (fun x : ℂ ↦ a * x)) ↔
      AEStronglyMeasurable (fun x : ℂ ↦ f (a * x)) volume := by
    rw [hmap]
    constructor
    · intro hf
      have hf' : AEStronglyMeasurable f volume :=
        hf.mono_ac (Measure.absolutelyContinuous_smul (by positivity))
      exact hf'.comp_quasiMeasurePreserving
        ⟨(measurable_const_mul a).aemeasurable,
          by rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
    · intro hf
      refine AEStronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous ?_
      have hinv : f = (fun x ↦ f (a * x)) ∘ (fun y ↦ a⁻¹ * y) := by
        ext y; simp [mul_inv_cancel_left₀ ha]
      rw [hinv]
      refine hf.comp_quasiMeasurePreserving ⟨(measurable_const_mul a⁻¹).aemeasurable, ?_⟩
      have hdet' : (LinearMap.mulLeft ℝ a⁻¹).det ≠ 0 := by
        rw [det_mulLeft_complex']; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (inv_ne_zero ha))
      refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
      rw [Measure.map_apply (measurable_const_mul a⁻¹) hs]
      have hpre := Measure.addHaar_preimage_linearMap (μ := (volume : Measure ℂ)) hdet' s
      change (volume : Measure ℂ) (LinearMap.mulLeft ℝ a⁻¹ ⁻¹' s) = 0
      rw [hpre, hvol, mul_zero]
  by_cases hf : AEStronglyMeasurable f ((volume : Measure ℂ).map (fun x : ℂ ↦ a * x))
  · have h1 := integral_map (measurable_const_mul a).aemeasurable hf
    rw [← h1, hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  · have h1 : ∫ x : ℂ, f (a * x) ∂volume = 0 :=
      integral_undef (fun hi ↦ hf (hsm.mpr hi.aestronglyMeasurable))
    have h2 : ∫ x : ℂ, f x ∂volume = 0 := by
      refine integral_undef (fun hi ↦ hf ?_)
      rw [hmap]; exact hi.aestronglyMeasurable.mono_ac Measure.smul_absolutelyContinuous
    rw [h1, h2, smul_zero]

private lemma properComplexGaussian_slice_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hΛ : Λ.PosDef) :
    let Pmat := Λ⁻¹
    let M := Pmat.submatrix Sum.inr Sum.inr
    let b : ι → ℂ := fun i ↦ Pmat (Sum.inr i) (Sum.inl ())
    let y₀ : ℂ → ι → ℂ := fun w ↦ -(w • (M⁻¹ *ᵥ b))
    M.PosDef ∧
    (∀ w : ℂ, 0 ≤ (star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
      Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w)).re) ∧
    (∀ w : ℂ, ∀ y : ι → ℂ,
      TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
          (Sum.elim (fun _ : Unit ↦ w) (y + y₀ w)) =
        Real.exp (-(star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
          Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w)).re) *
        TauCeti.Probability.properComplexGaussianPDFReal 0 Λ (Sum.elim (fun _ : Unit ↦ 0) y)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ y : ι → ℂ,
      TauCeti.Probability.properComplexGaussianPDFReal 0 Λ (Sum.elim (fun _ : Unit ↦ 0) y) =
        C * TauCeti.Probability.properComplexGaussianPDFReal 0 M⁻¹ y) := by
  intro Pmat M b y₀
  have hP : Pmat.PosDef := hΛ.inv
  have hM : M.PosDef := hP.submatrix Sum.inr_injective
  have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne')
  have hMy₀ : ∀ w : ℂ, M *ᵥ y₀ w = -(w • b) := fun w ↦ by
    dsimp only [y₀]
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hM_inv, Matrix.one_mulVec]
  have hQ_nn : ∀ w : ℂ, 0 ≤ (star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
      Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w)).re := fun w ↦ by
    rcases eq_or_ne (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) 0 with hv | hv
    · simp [hv]
    · exact (hP.re_dotProduct_pos hv).le
  have hsplit : ∀ w : ℂ, ∀ y : ι → ℂ,
      star (Sum.elim (fun _ : Unit ↦ w) (y + y₀ w)) ⬝ᵥ
        Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y + y₀ w) =
      star (Sum.elim (fun _ : Unit ↦ 0) y) ⬝ᵥ Pmat *ᵥ Sum.elim (fun _ : Unit ↦ 0) y +
        star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
          Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w) := fun w y ↦ by
    let u : Unit ⊕ ι → ℂ := Sum.elim (fun _ : Unit ↦ 0) y
    let v : Unit ⊕ ι → ℂ := Sum.elim (fun _ : Unit ↦ w) (y₀ w)
    have huv : Sum.elim (fun _ : Unit ↦ w) (y + y₀ w) = u + v := by
      ext k; rcases k with ⟨⟩ | i <;> simp [u, v]
    have hPv : ∀ i : ι, (Pmat *ᵥ v) (Sum.inr i) = 0 := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, v]
      have hterm : ∑ j : ι, Pmat (Sum.inr i) (Sum.inr j) * y₀ w j = (M *ᵥ y₀ w) i := rfl
      rw [hterm, hMy₀ w]
      simp [b, mul_comm]
    have hcross1 : star u ⬝ᵥ Pmat *ᵥ v = 0 := by
      simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Pi.star_apply, Sum.elim_inl, Sum.elim_inr, u, star_zero, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun i _ ↦ by rw [hPv i, mul_zero]
    have hcross2 : star v ⬝ᵥ Pmat *ᵥ u = 0 := by
      have hconj : star (star v ⬝ᵥ Pmat *ᵥ u) = star u ⬝ᵥ Pmat *ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have hH : star (Pmat l k) = Pmat k l := congr_fun (congr_fun hP.isHermitian k) l
        rw [hH]
        simp only [Pi.star_apply, star_star]
        ring
      simpa [hcross1] using congrArg star hconj
    rw [huv, star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hcross1, hcross2, add_zero, zero_add]
  have hpdf_shift : ∀ w : ℂ, ∀ y : ι → ℂ,
      TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
          (Sum.elim (fun _ : Unit ↦ w) (y + y₀ w)) =
        Real.exp (-(star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
          Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w)).re) *
        TauCeti.Probability.properComplexGaussianPDFReal 0 Λ (Sum.elim (fun _ : Unit ↦ 0) y) := by
    intro w y
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 _ hΛ,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 _ hΛ]
    simp only [sub_zero]
    rw [hsplit w y, Complex.add_re, neg_add, Real.exp_add]
    ring
  have hQ0 : ∀ y : ι → ℂ,
      star (Sum.elim (fun _ : Unit ↦ 0) y) ⬝ᵥ Pmat *ᵥ Sum.elim (fun _ : Unit ↦ 0) y =
        star y ⬝ᵥ M *ᵥ y := fun y ↦ by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Pi.star_apply, Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul,
      zero_add, mul_zero, M, Matrix.submatrix_apply]
  have hMinv : M⁻¹.PosDef := hM.inv
  refine ⟨hM, hQ_nn, hpdf_shift, M⁻¹.det.re / (Real.pi * Λ.det.re), ?_, fun y ↦ ?_⟩
  · have h1 : 0 < M⁻¹.det.re := (Complex.pos_iff.mp hMinv.det_pos).1
    have h2 : 0 < Λ.det.re := (Complex.pos_iff.mp hΛ.det_pos).1
    positivity
  · rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 _ hΛ,
      TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 _ hMinv]
    simp only [sub_zero,
      Matrix.nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
      Fintype.card_sum, Fintype.card_unique, pow_add, pow_one]
    rw [show Λ⁻¹ = Pmat from rfl, hQ0 y]
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hdetM : M⁻¹.det.re ≠ 0 := (Complex.pos_iff.mp hMinv.det_pos).1.ne'
    have hdetΛ : Λ.det.re ≠ 0 := (Complex.pos_iff.mp hΛ.det_pos).1.ne'
    field_simp

private lemma volume_sumUnit_equiv_prod (ι : Type*) [Fintype ι] :
    MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ ι ↦ ℂ)).trans
        ((MeasurableEquiv.funUnique Unit ℂ).prodCongr (MeasurableEquiv.refl (ι → ℂ))))
      (volume : Measure (Unit ⊕ ι → ℂ))
      ((volume : Measure ℂ).prod (volume : Measure (ι → ℂ))) := by
  have h1 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ ι ↦ ℂ)
  have h2 := (volume_preserving_funUnique Unit ℂ).prod
    (MeasurePreserving.id (volume : Measure (ι → ℂ)))
  exact h2.comp h1

/-- Proper complex Gaussian shift-conditioning identity: if `X` is standard complex Gaussian
independent of `T`, `c ≠ 0`, `Y_fn x υ` is continuous in `x` and measurable in `υ`, and
`(c * (X - H T), Y_fn X T)` is centered proper complex Gaussian with positive definite
covariance `Λ`, then the shifted conditional measure on `ι → ℂ` equals the proper complex
Gaussian slice measure at `0`. -/
theorem properComplexGaussian_shift_cond_eq {ι Ω Υ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Υ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℂ} {T : Ω → Υ} (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable T P)
    (hXT : IndepFun X T P) (hX_law : HasLaw X stdComplexGaussianMeasure P)
    {c : ℂ} (hc : c ≠ 0) {H : Υ → ℂ} (hH : Measurable H)
    {Y_fn : ℂ → Υ → ι → ℂ} (hY_cont : ∀ υ, Continuous (fun x ↦ Y_fn x υ))
    (hY_meas : ∀ x, Measurable (fun υ ↦ Y_fn x υ))
    {Λ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hΛ : Λ.PosDef)
    (hjoint : HasLaw
      (fun ω ↦ Sum.elim (fun _ : Unit ↦ c * (X ω - H (T ω))) (Y_fn (X ω) (T ω)))
      (TauCeti.Probability.properComplexGaussianMeasure 0 Λ) P) :
    ((P.map T).withDensity
        (fun υ ↦ ENNReal.ofReal (‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ * Real.exp (-‖H υ‖ ^ 2))))).map
      (fun υ ↦ Y_fn (H υ) υ) =
    (volume : Measure (ι → ℂ)).withDensity
      (fun y ↦ TauCeti.Probability.properComplexGaussianPDF 0 Λ
        (Sum.elim (fun _ : Unit ↦ 0) y)) := by
  have : IsProbabilityMeasure (P.map T) := isProbabilityMeasure_map_of_aemeasurable hT_meas
  have hY_joint : Measurable (Function.uncurry Y_fn) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      hY_cont (fun x ↦ (hY_meas x).stronglyMeasurable)).measurable
  have hYH_meas : Measurable (fun υ ↦ Y_fn (H υ) υ) := hY_joint.comp (hH.prodMk measurable_id)
  let ρ : Υ → ℝ := fun υ ↦ ‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ * Real.exp (-‖H υ‖ ^ 2))
  have hρ_meas : Measurable ρ := by
    refine measurable_const.mul (measurable_const.mul ?_)
    exact Real.continuous_exp.measurable.comp ((continuous_norm.measurable.comp hH).pow_const 2).neg
  have hρ_nn : ∀ υ, 0 ≤ ρ υ := fun υ ↦ by dsimp [ρ]; positivity
  have hρ_le : ∀ υ, ρ υ ≤ ‖c‖⁻¹ ^ 2 * Real.pi⁻¹ := fun υ ↦ by
    dsimp [ρ]
    have hexp : Real.exp (-‖H υ‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    nlinarith [show 0 ≤ ‖c‖⁻¹ ^ 2 * Real.pi⁻¹ by positivity]
  let μ_cond : Measure (ι → ℂ) :=
    ((P.map T).withDensity (fun υ ↦ ENNReal.ofReal (ρ υ))).map (fun υ ↦ Y_fn (H υ) υ)
  let μ_slice : Measure (ι → ℂ) :=
    (volume : Measure (ι → ℂ)).withDensity
      (fun y ↦ TauCeti.Probability.properComplexGaussianPDF 0 Λ (Sum.elim (fun _ : Unit ↦ 0) y))
  have h_wd_fin : IsFiniteMeasure ((P.map T).withDensity (fun υ ↦ ENNReal.ofReal (ρ υ))) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ υ, ENNReal.ofReal (ρ υ) ∂(P.map T)
        ≤ ∫⁻ _ : Υ, ENNReal.ofReal (‖c‖⁻¹ ^ 2 * Real.pi⁻¹) ∂(P.map T) :=
          lintegral_mono fun υ ↦ ENNReal.ofReal_le_ofReal (hρ_le υ)
      _ = ENNReal.ofReal (‖c‖⁻¹ ^ 2 * Real.pi⁻¹) * (P.map T) univ := lintegral_const _
      _ < ⊤ := by rw [measure_univ, mul_one]; exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ_cond := Measure.isFiniteMeasure_map _ _
  obtain ⟨hM, hQ_nn, hpdf_shift, C_slice, hC_pos, hpdf_slice⟩ :=
    properComplexGaussian_slice_factor hΛ
  have hMinv : (Λ⁻¹.submatrix Sum.inr Sum.inr)⁻¹.PosDef := hM.inv
  have hslice_int : Integrable
      (fun y : ι → ℂ ↦ TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
        (Sum.elim (fun _ : Unit ↦ 0) y)) volume := by
    have heq : (fun y : ι → ℂ ↦ TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
        (Sum.elim (fun _ : Unit ↦ 0) y)) =
        fun y ↦ C_slice * TauCeti.Probability.properComplexGaussianPDFReal 0
          (Λ⁻¹.submatrix Sum.inr Sum.inr)⁻¹ y := funext hpdf_slice
    rw [heq]
    exact (TauCeti.Probability.integrable_properComplexGaussianPDFReal 0 _).const_mul C_slice
  have : IsFiniteMeasure μ_slice := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcongr : ∫⁻ y : ι → ℂ,
          TauCeti.Probability.properComplexGaussianPDF 0 Λ (Sum.elim (fun _ : Unit ↦ 0) y)
            ∂volume =
        ENNReal.ofReal C_slice * ∫⁻ y : ι → ℂ,
          TauCeti.Probability.properComplexGaussianPDF 0
            (Λ⁻¹.submatrix Sum.inr Sum.inr)⁻¹ y ∂volume := by
      rw [← lintegral_const_mul _ (TauCeti.Probability.measurable_properComplexGaussianPDF 0 _)]
      refine lintegral_congr fun y ↦ ?_
      rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
        TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
      dsimp only
      rw [hpdf_slice y, ENNReal.ofReal_mul hC_pos.le]
    rw [hcongr, TauCeti.Probability.lintegral_properComplexGaussianPDF_eq_one 0 hMinv, mul_one]
    exact ENNReal.ofReal_lt_top
  let e := TauCeti.complexToRealEuclidean ι
  have : IsFiniteMeasure (μ_cond.map e) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (μ_slice.map e) := Measure.isFiniteMeasure_map _ _
  have hmap_eq : μ_cond.map e = μ_slice.map e := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    let φ : (ι → ℂ) → ℂ := fun y ↦ Complex.exp ((inner ℝ (e y) t : ℂ) * Complex.I)
    have hψt_cont : Continuous (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦
        Complex.exp ((inner ℝ x t : ℂ) * Complex.I)) := by fun_prop
    have hφ_cont : Continuous φ := by
      dsimp [φ]
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((e.continuous).inner continuous_const)).mul
          continuous_const)
    have hφ_norm : ∀ y, ‖φ y‖ = 1 := fun y ↦ Complex.norm_exp_ofReal_mul_I _
    have hchar_cond : charFun (μ_cond.map e) t =
        ∫ υ : Υ, (ρ υ : ℝ) • φ (Y_fn (H υ) υ) ∂(P.map T) := by
      rw [charFun_apply, integral_map e.continuous.measurable.aemeasurable
        hψt_cont.aestronglyMeasurable]
      change ∫ y, φ y ∂μ_cond = _
      rw [integral_map hYH_meas.aemeasurable hφ_cont.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun υ ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hρ_nn υ)])
    have hchar_slice : charFun (μ_slice.map e) t =
        ∫ y : ι → ℂ, (TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
          (Sum.elim (fun _ : Unit ↦ 0) y)) • φ y ∂volume := by
      rw [charFun_apply, integral_map e.continuous.measurable.aemeasurable
        hψt_cont.aestronglyMeasurable]
      change ∫ y, φ y ∂μ_slice = _
      have hpdf_m : Measurable (fun y : ι → ℂ ↦
          TauCeti.Probability.properComplexGaussianPDF 0 Λ (Sum.elim (fun _ : Unit ↦ 0) y)) :=
        (TauCeti.Probability.measurable_properComplexGaussianPDF 0 Λ).comp
          (Measurable.of_eval fun k ↦ by
            rcases k with ⟨⟩ | i
            · exact measurable_const
            · exact measurable_pi_apply i)
      rw [integral_withDensity_eq_integral_toReal_smul hpdf_m
        (Filter.Eventually.of_forall fun y ↦
          (TauCeti.Probability.properComplexGaussianPDF_ne_top 0 Λ _).lt_top)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [TauCeti.Probability.toReal_properComplexGaussianPDF])
    let κ : ℝ → ℂ → ℝ := fun ε w ↦ (Real.pi * ε)⁻¹ * Real.exp (-‖w‖ ^ 2 / ε)
    let I : ℝ → ℂ := fun ε ↦
      ∫ ω : Ω, (κ ε (c * (X ω - H (T ω)))) • φ (Y_fn (X ω) (T ω)) ∂P
    -- Limit 1: via `(X, T)` independence and change of variables `x = H υ + c⁻¹ * √ε * u`.
    have hlim1 : Tendsto I (𝓝[>] (0 : ℝ))
        (𝓝 (∫ υ : Υ, (ρ υ : ℝ) • φ (Y_fn (H υ) υ) ∂(P.map T))) := by
      have hI_eq : ∀ ε : ℝ, 0 < ε → I ε =
          ∫ υ : Υ, ∫ u : ℂ,
            (‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ * Real.exp (-‖H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u‖ ^ 2))) •
              φ (Y_fn (H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u) υ)
            ∂stdComplexGaussianMeasure ∂(P.map T) := fun ε hε ↦ by
        let fε : ℂ × Υ → ℂ := fun p ↦ (κ ε (c * (p.1 - H p.2))) • φ (Y_fn p.1 p.2)
        have hfε_meas : Measurable fε := by
          have hκ : Measurable (fun p : ℂ × Υ ↦ κ ε (c * (p.1 - H p.2))) := by
            refine measurable_const.mul (Real.continuous_exp.measurable.comp ?_)
            exact (((continuous_norm.measurable.comp
              (measurable_const.mul (measurable_fst.sub (hH.comp measurable_snd)))).pow_const
                2).neg).div_const ε
          exact hκ.smul (hφ_cont.measurable.comp hY_joint)
        have hfε_int : Integrable fε (stdComplexGaussianMeasure.prod (P.map T)) := by
          refine Integrable.of_bound hfε_meas.aestronglyMeasurable ((Real.pi * ε)⁻¹)
            (Filter.Eventually.of_forall fun p ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (by dsimp [κ]; positivity), hφ_norm, mul_one]
          have hexp : Real.exp (-‖c * (p.1 - H p.2)‖ ^ 2 / ε) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hε.le)
          nlinarith [show 0 ≤ (Real.pi * ε)⁻¹ by positivity]
        have hXT_law : P.map (fun ω ↦ (X ω, T ω)) = stdComplexGaussianMeasure.prod (P.map T) := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map hX_meas hT_meas).mp hXT, hX_law.map_eq]
        have hstep_map : I ε = ∫ p : ℂ × Υ, fε p ∂(stdComplexGaussianMeasure.prod (P.map T)) := by
          rw [← hXT_law,
            integral_map (hX_meas.prodMk hT_meas) (hXT_law ▸ hfε_int.aestronglyMeasurable)]
        rw [hstep_map, integral_prod_symm _ hfε_int]
        have hstd_m : Measurable
            (fun x : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2))) := by fun_prop
        have htr : ∀ x : ℂ, (ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2))).toReal =
            Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2) := fun x ↦ ENNReal.toReal_ofReal (by positivity)
        refine integral_congr_ae (Filter.Eventually.of_forall fun υ ↦ ?_)
        dsimp only
        rw [stdComplexGaussianMeasure_eq_withDensity,
          integral_withDensity_eq_integral_toReal_smul hstd_m
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
          integral_withDensity_eq_integral_toReal_smul hstd_m
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        simp only [htr]
        rw [← integral_add_left_eq_self _ (H υ)]
        let a : ℂ := c⁻¹ * (Real.sqrt ε : ℂ)
        have ha : a ≠ 0 := mul_ne_zero (inv_ne_zero hc)
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne')
        have hnorm_a : ‖a‖ ^ 2 = ‖c‖⁻¹ ^ 2 * ε := by
          dsimp [a]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ε),
            mul_pow, Real.sq_sqrt hε.le]
        have hchg := integral_comp_mul_left_complex a ha
          (fun x : ℂ ↦ (Real.pi⁻¹ * Real.exp (-‖H υ + x‖ ^ 2)) •
            fε (H υ + x, υ))
        have hchg' : ∫ x : ℂ, (Real.pi⁻¹ * Real.exp (-‖H υ + x‖ ^ 2)) • fε (H υ + x, υ) ∂volume =
            (‖a‖ ^ 2) • ∫ u : ℂ, (Real.pi⁻¹ * Real.exp (-‖H υ + a * u‖ ^ 2)) •
              fε (H υ + a * u, υ) ∂volume := by
          rw [hchg, smul_smul, mul_inv_cancel₀ (by rw [hnorm_a]; positivity), one_smul]
        rw [hchg', ← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        have hcau : c * (H υ + a * u - H υ) = (Real.sqrt ε : ℂ) * u := by
          dsimp [a]; rw [add_sub_cancel_left]; field_simp
        have hnorm_cau : ‖c * (H υ + a * u - H υ)‖ ^ 2 / ε = ‖u‖ ^ 2 := by
          rw [hcau, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ε),
            mul_pow, Real.sq_sqrt hε.le, mul_div_cancel_left₀ _ hε.ne']
        dsimp only [fε, κ]
        rw [neg_div, hnorm_cau, smul_smul, smul_smul, smul_smul, hnorm_a]
        congr 1
        dsimp only [a]
        rw [mul_inv]
        have hε_cancel : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
        linear_combination (Real.pi⁻¹ * Real.pi⁻¹ * ‖c‖⁻¹ ^ 2 *
          Real.exp (-‖H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u‖ ^ 2) * Real.exp (-‖u‖ ^ 2)) * hε_cancel
      have hG_tend : ∀ υ : Υ, Tendsto
          (fun ε : ℝ ↦ ∫ u : ℂ,
            (‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ * Real.exp (-‖H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u‖ ^ 2))) •
              φ (Y_fn (H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u) υ)
            ∂stdComplexGaussianMeasure)
          (𝓝[>] (0 : ℝ)) (𝓝 ((ρ υ : ℝ) • φ (Y_fn (H υ) υ))) := fun υ ↦ by
        have hconst : (ρ υ : ℝ) • φ (Y_fn (H υ) υ) =
            ∫ _ : ℂ, (ρ υ : ℝ) • φ (Y_fn (H υ) υ) ∂stdComplexGaussianMeasure := by
          simp
        rw [hconst]
        refine tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℂ ↦ ‖c‖⁻¹ ^ 2 * Real.pi⁻¹) ?_ ?_ (integrable_const _) ?_
        · refine Filter.Eventually.of_forall fun ε ↦ ?_
          refine Continuous.aestronglyMeasurable ?_
          exact (Continuous.smul
            (continuous_const.mul (continuous_const.mul
              (Real.continuous_exp.comp
                (((continuous_const.add (continuous_const.mul continuous_id)).norm).pow 2).neg)))
            (hφ_cont.comp ((hY_cont υ).comp
              (continuous_const.add (continuous_const.mul continuous_id)))))
        · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun u ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hφ_norm, mul_one]
          have hexp : Real.exp (-‖H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u‖ ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
          nlinarith [show 0 ≤ ‖c‖⁻¹ ^ 2 * Real.pi⁻¹ by positivity]
        · refine Filter.Eventually.of_forall fun u ↦ ?_
          have harg : Tendsto (fun ε : ℝ ↦ H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u)
              (𝓝[>] (0 : ℝ)) (𝓝 (H υ)) := by
            have hsq : Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
              have h0 : ContinuousAt (fun ε : ℝ ↦ (Real.sqrt ε : ℂ)) 0 :=
                (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
              simpa [Real.sqrt_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds
            simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hsq).mul tendsto_const_nhds)
          have hsc : Tendsto (fun ε : ℝ ↦
              ‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ * Real.exp (-‖H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u‖ ^ 2)))
              (𝓝[>] (0 : ℝ)) (𝓝 (ρ υ)) :=
            tendsto_const_nhds.mul (tendsto_const_nhds.mul
              ((Real.continuous_exp.tendsto _).comp ((harg.norm.pow 2).neg)))
          exact hsc.smul ((hφ_cont.comp (hY_cont υ)).continuousAt.tendsto.comp harg)
      have houter : Tendsto
          (fun ε : ℝ ↦ ∫ υ : Υ, ∫ u : ℂ,
            (‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ * Real.exp (-‖H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u‖ ^ 2))) •
              φ (Y_fn (H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u) υ)
            ∂stdComplexGaussianMeasure ∂(P.map T))
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ υ : Υ, (ρ υ : ℝ) • φ (Y_fn (H υ) υ) ∂(P.map T))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun _ : Υ ↦ ‖c‖⁻¹ ^ 2 * Real.pi⁻¹) ?_ ?_ (integrable_const _)
          (Filter.Eventually.of_forall hG_tend)
        · refine Filter.Eventually.of_forall fun ε ↦ ?_
          have hjoint_m : Measurable (fun p : ℂ × Υ ↦
              (‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ *
                Real.exp (-‖H p.2 + c⁻¹ * (Real.sqrt ε : ℂ) * p.1‖ ^ 2))) •
                φ (Y_fn (H p.2 + c⁻¹ * (Real.sqrt ε : ℂ) * p.1) p.2)) := by
            have harg_m : Measurable (fun p : ℂ × Υ ↦ H p.2 + c⁻¹ * (Real.sqrt ε : ℂ) * p.1) :=
              (hH.comp measurable_snd).add (measurable_const.mul measurable_fst)
            exact (measurable_const.mul (measurable_const.mul
              (Real.continuous_exp.measurable.comp
                ((continuous_norm.measurable.comp harg_m).pow_const 2).neg))).smul
              (hφ_cont.measurable.comp (hY_joint.comp (harg_m.prodMk measurable_snd)))
          exact hjoint_m.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
        · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun υ ↦ ?_
          calc ‖∫ u : ℂ, _ ∂stdComplexGaussianMeasure‖
              ≤ ∫ u : ℂ, ‖(‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ *
                  Real.exp (-‖H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u‖ ^ 2))) •
                  φ (Y_fn (H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u) υ)‖ ∂stdComplexGaussianMeasure :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ : ℂ, ‖c‖⁻¹ ^ 2 * Real.pi⁻¹ ∂stdComplexGaussianMeasure := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (integrable_const _) (Filter.Eventually.of_forall fun u ↦ ?_)
                dsimp only
                rw [norm_smul, Real.norm_of_nonneg (by positivity), hφ_norm, mul_one]
                have hexp : Real.exp (-‖H υ + c⁻¹ * (Real.sqrt ε : ℂ) * u‖ ^ 2) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
                nlinarith [show 0 ≤ ‖c‖⁻¹ ^ 2 * Real.pi⁻¹ by positivity]
            _ = ‖c‖⁻¹ ^ 2 * Real.pi⁻¹ := by simp
      exact houter.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (hI_eq ε hε).symm)
    -- Limit 2: via proper complex Gaussian law of `(c * (X - H T), Y_fn X T)` and completing
    -- the square.
    let g : ℂ → ℂ := fun w ↦
      ∫ y : ι → ℂ, (TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
        (Sum.elim (fun _ : Unit ↦ w) y)) • φ y ∂volume
    let Pmat := Λ⁻¹
    let M := Pmat.submatrix Sum.inr Sum.inr
    let b : ι → ℂ := fun i ↦ Pmat (Sum.inr i) (Sum.inl ())
    let y₀ : ℂ → ι → ℂ := fun w ↦ -(w • (M⁻¹ *ᵥ b))
    have hy₀_cont : Continuous y₀ := by
      dsimp [y₀]; exact (continuous_id.smul continuous_const).neg
    have hg_eq : ∀ w : ℂ, g w =
        Real.exp (-(star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
          Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w)).re) •
        ∫ y : ι → ℂ, (TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
          (Sum.elim (fun _ : Unit ↦ 0) y)) • φ (y + y₀ w) ∂volume := fun w ↦ by
      dsimp only [g]
      rw [← integral_add_right_eq_self _ (y₀ w), ← integral_smul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [hpdf_shift w y, smul_smul])
    have hg_cont : Continuous g := by
      have hQ_cont : Continuous (fun w : ℂ ↦
          Real.exp (-(star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
            Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w)).re)) := by
        have hv_cont : Continuous (fun w : ℂ ↦ Sum.elim (fun _ : Unit ↦ w) (y₀ w)) :=
          continuous_pi fun k ↦ by
            rcases k with ⟨⟩ | i
            · exact continuous_id
            · exact (continuous_apply i).comp hy₀_cont
        have hdot_cont : Continuous (fun w : ℂ ↦
            star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
              Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          fun_prop
        exact Real.continuous_exp.comp (Complex.continuous_re.comp hdot_cont).neg
      have hint_cont : Continuous (fun w : ℂ ↦
          ∫ y : ι → ℂ, (TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
            (Sum.elim (fun _ : Unit ↦ 0) y)) • φ (y + y₀ w) ∂volume) := by
        refine continuous_of_dominated
          (bound := fun y ↦ TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
            (Sum.elim (fun _ : Unit ↦ 0) y)) ?_ ?_ hslice_int ?_
        · intro w
          exact (hslice_int.aestronglyMeasurable.smul
            (hφ_cont.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
        · intro w
          refine Filter.Eventually.of_forall fun y ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg
            (TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 Λ _), hφ_norm, mul_one]
        · refine Filter.Eventually.of_forall fun y ↦ ?_
          fun_prop
      have hfun : g = fun w ↦
          Real.exp (-(star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
            Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w)).re) •
          ∫ y : ι → ℂ, (TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
            (Sum.elim (fun _ : Unit ↦ 0) y)) • φ (y + y₀ w) ∂volume := funext hg_eq
      rw [hfun]; exact hQ_cont.smul hint_cont
    let B : ℝ := ∫ y : ι → ℂ, TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
      (Sum.elim (fun _ : Unit ↦ 0) y) ∂volume
    have hg_bound : ∀ w : ℂ, ‖g w‖ ≤ B := fun w ↦ by
      rw [hg_eq w, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-(star (Sum.elim (fun _ : Unit ↦ w) (y₀ w)) ⬝ᵥ
          Pmat *ᵥ Sum.elim (fun _ : Unit ↦ w) (y₀ w)).re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hQ_nn w))
      have hint_le : ‖∫ y : ι → ℂ, (TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
          (Sum.elim (fun _ : Unit ↦ 0) y)) • φ (y + y₀ w) ∂volume‖ ≤ B := by
        calc ‖∫ y : ι → ℂ, _ ∂volume‖
            ≤ ∫ y : ι → ℂ, ‖(TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
                (Sum.elim (fun _ : Unit ↦ 0) y)) • φ (y + y₀ w)‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ = B := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
              dsimp only
              rw [norm_smul, Real.norm_of_nonneg
                (TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 Λ _), hφ_norm, mul_one]
      have hB_nn : 0 ≤ B :=
        integral_nonneg fun y ↦ TauCeti.Probability.properComplexGaussianPDFReal_nonneg 0 Λ _
      nlinarith [norm_nonneg (∫ y : ι → ℂ, (TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
        (Sum.elim (fun _ : Unit ↦ 0) y)) • φ (y + y₀ w) ∂volume)]
    have hlim2 : Tendsto I (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := by
      have hI_eq2 : ∀ ε : ℝ, 0 < ε → I ε =
          ∫ u : ℂ, g ((Real.sqrt ε : ℝ) • u) ∂stdComplexGaussianMeasure := fun ε hε ↦ by
        let Ψε : (Unit ⊕ ι → ℂ) → ℂ := fun z ↦ (κ ε (z (Sum.inl ()))) • φ (z ∘ Sum.inr)
        have hΨε_meas : Measurable Ψε := by
          have hκ : Measurable (fun z : Unit ⊕ ι → ℂ ↦ κ ε (z (Sum.inl ()))) :=
            measurable_const.mul (Real.continuous_exp.measurable.comp
              (((continuous_norm.measurable.comp (measurable_pi_apply _)).pow_const 2).neg.div_const
                ε))
          have hinr : Measurable (fun z : Unit ⊕ ι → ℂ ↦ z ∘ Sum.inr) :=
            Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr i)
          exact hκ.smul (hφ_cont.measurable.comp hinr)
        have hΨε_int : Integrable Ψε (TauCeti.Probability.properComplexGaussianMeasure 0 Λ) := by
          refine Integrable.of_bound hΨε_meas.aestronglyMeasurable ((Real.pi * ε)⁻¹)
            (Filter.Eventually.of_forall fun z ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (by dsimp [κ]; positivity), hφ_norm, mul_one]
          have hexp : Real.exp (-‖z (Sum.inl ())‖ ^ 2 / ε) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hε.le)
          nlinarith [show 0 ≤ (Real.pi * ε)⁻¹ by positivity]
        have hmap_I : I ε =
            ∫ z : Unit ⊕ ι → ℂ, Ψε z ∂(TauCeti.Probability.properComplexGaussianMeasure 0 Λ) := by
          rw [← hjoint.map_eq, integral_map hjoint.aemeasurable
            (hjoint.map_eq ▸ hΨε_int.aestronglyMeasurable)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          rfl
        rw [hmap_I, TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hΛ,
          integral_withDensity_eq_integral_toReal_smul
            (TauCeti.Probability.measurable_properComplexGaussianPDF 0 Λ)
            (Filter.Eventually.of_forall fun z ↦
              (TauCeti.Probability.properComplexGaussianPDF_ne_top 0 Λ z).lt_top)]
        let eSum := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ ι ↦ ℂ)).trans
          ((MeasurableEquiv.funUnique Unit ℂ).prodCongr (MeasurableEquiv.refl (ι → ℂ)))
        have hmp := volume_sumUnit_equiv_prod ι
        let F2 : ℂ × (ι → ℂ) → ℂ := fun p ↦
          (TauCeti.Probability.properComplexGaussianPDFReal 0 Λ
            (Sum.elim (fun _ : Unit ↦ p.1) p.2)) • ((κ ε p.1) • φ p.2)
        have hcomp_pt : ∀ z : Unit ⊕ ι → ℂ,
            (TauCeti.Probability.properComplexGaussianPDF 0 Λ z).toReal • Ψε z = F2 (eSum z) := by
          intro z
          simp only [F2, Ψε, TauCeti.Probability.toReal_properComplexGaussianPDF]
          have hz_eq : Sum.elim (fun _ : Unit ↦ (eSum z).1) (eSum z).2 = z := by
            ext k; rcases k with ⟨⟩ | i <;> rfl
          rw [hz_eq]; rfl
        have hF2_int : Integrable F2 ((volume : Measure ℂ).prod (volume : Measure (ι → ℂ))) := by
          have h1 : Integrable (F2 ∘ eSum) volume := by
            have h1' : Integrable (fun z ↦
                (TauCeti.Probability.properComplexGaussianPDF 0 Λ z).toReal • Ψε z) volume :=
              (integrable_withDensity_iff_integrable_smul'
                (TauCeti.Probability.measurable_properComplexGaussianPDF 0 Λ)
                (Filter.Eventually.of_forall fun z ↦
                  (TauCeti.Probability.properComplexGaussianPDF_ne_top 0 Λ z).lt_top)).mp
                (TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hΛ ▸ hΨε_int)
            exact h1'.congr (Filter.Eventually.of_forall hcomp_pt)
          exact (hmp.integrable_comp_emb eSum.measurableEmbedding).mp h1
        rw [integral_congr_ae (Filter.Eventually.of_forall hcomp_pt), hmp.integral_comp' F2,
          integral_prod _ hF2_int]
        have hfub : (∫ w : ℂ, ∫ y : ι → ℂ, F2 (w, y) ∂volume ∂volume) =
            ∫ w : ℂ, (κ ε w) • g w ∂volume := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          dsimp only [F2, g]
          rw [← integral_smul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only; rw [smul_comm]
        rw [hfub]
        have hscale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂ))
          (fun w : ℂ ↦ (κ ε w) • g w) (Real.sqrt ε) (hR := Real.sqrt_nonneg ε)
        rw [Complex.finrank_real_complex, Real.sq_sqrt hε.le] at hscale
        have hscale' : ∫ w : ℂ, (κ ε w) • g w ∂volume =
            ε • ∫ u : ℂ, (κ ε ((Real.sqrt ε : ℝ) • u)) • g ((Real.sqrt ε : ℝ) • u) ∂volume := by
          rw [hscale, smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
        have hstd_m : Measurable
            (fun x : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2))) := by fun_prop
        rw [hscale', ← integral_smul, stdComplexGaussianMeasure_eq_withDensity,
          integral_withDensity_eq_integral_toReal_smul hstd_m
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (by positivity), smul_smul]
        congr 1
        dsimp only [κ]
        rw [neg_div, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg ε), mul_pow,
          Real.sq_sqrt hε.le, mul_div_cancel_left₀ _ hε.ne']
        have hε_ne : ε ≠ 0 := hε.ne'
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      have hlim_g : Tendsto
          (fun ε : ℝ ↦ ∫ u : ℂ, g ((Real.sqrt ε : ℝ) • u) ∂stdComplexGaussianMeasure)
          (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := by
        have hconst : g 0 = ∫ _ : ℂ, g 0 ∂stdComplexGaussianMeasure := by simp
        rw [hconst]
        refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℂ ↦ B)
          (Filter.Eventually.of_forall fun ε ↦ ?_)
          (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun u ↦ hg_bound _)
          (integrable_const B) (Filter.Eventually.of_forall fun u ↦ ?_)
        · have hc_g : Continuous (fun u : ℂ ↦ g ((Real.sqrt ε : ℝ) • u)) := by fun_prop
          exact hc_g.aestronglyMeasurable
        · have hsq : Tendsto (fun ε : ℝ ↦ (Real.sqrt ε : ℝ) • u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have h0 : ContinuousAt (fun ε : ℝ ↦ (Real.sqrt ε : ℝ) • u) 0 :=
              (Real.continuous_sqrt.smul continuous_const).continuousAt
            simpa [Real.sqrt_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds
          exact hg_cont.continuousAt.tendsto.comp hsq
      exact hlim_g.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (hI_eq2 ε hε).symm)
    rw [hchar_cond, hchar_slice]
    exact tendsto_nhds_unique hlim1 hlim2
  have h1 : μ_cond = (μ_cond.map e).map e.symm := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    have hcomp : (e.symm : EuclideanSpace ℝ (ι ⊕ ι) → ι → ℂ) ∘ (e : (ι → ℂ) → _) = id := by
      funext y; exact e.symm_apply_apply y
    rw [hcomp, Measure.map_id]
  have h2 : μ_slice = (μ_slice.map e).map e.symm := by
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    have hcomp : (e.symm : EuclideanSpace ℝ (ι ⊕ ι) → ι → ℂ) ∘ (e : (ι → ℂ) → _) = id := by
      funext y; exact e.symm_apply_apply y
    rw [hcomp, Measure.map_id]
  change μ_cond = μ_slice
  rw [h1, h2, hmap_eq]

/-- Lebesgue-integral form of `properComplexGaussian_shift_cond_eq` for any measurable
`Φ : (ι → ℂ) → ℝ≥0∞`. -/
theorem lintegral_shift_cond_eq_properComplexGaussianPDF {ι Ω Υ : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Υ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} {T : Ω → Υ}
    (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable T P)
    (hXT : IndepFun X T P) (hX_law : HasLaw X stdComplexGaussianMeasure P)
    {c : ℂ} (hc : c ≠ 0) {H : Υ → ℂ} (hH : Measurable H)
    {Y_fn : ℂ → Υ → ι → ℂ} (hY_cont : ∀ υ, Continuous (fun x ↦ Y_fn x υ))
    (hY_meas : ∀ x, Measurable (fun υ ↦ Y_fn x υ))
    {Λ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hΛ : Λ.PosDef)
    (hjoint : HasLaw
      (fun ω ↦ Sum.elim (fun _ : Unit ↦ c * (X ω - H (T ω))) (Y_fn (X ω) (T ω)))
      (TauCeti.Probability.properComplexGaussianMeasure 0 Λ) P)
    {Φ : (ι → ℂ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ υ : Υ, ENNReal.ofReal (‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ * Real.exp (-‖H υ‖ ^ 2))) *
        Φ (Y_fn (H υ) υ) ∂(P.map T) =
      ∫⁻ y : ι → ℂ,
        TauCeti.Probability.properComplexGaussianPDF 0 Λ (Sum.elim (fun _ : Unit ↦ 0) y) *
          Φ y ∂volume := by
  have hY_joint : Measurable (Function.uncurry Y_fn) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      hY_cont (fun x ↦ (hY_meas x).stronglyMeasurable)).measurable
  have hYH_meas : Measurable (fun υ ↦ Y_fn (H υ) υ) := hY_joint.comp (hH.prodMk measurable_id)
  have hρ_meas : Measurable
      (fun υ ↦ ENNReal.ofReal (‖c‖⁻¹ ^ 2 * (Real.pi⁻¹ * Real.exp (-‖H υ‖ ^ 2)))) :=
    (measurable_const.mul (measurable_const.mul
      (Real.continuous_exp.measurable.comp
        ((continuous_norm.measurable.comp hH).pow_const 2).neg))).ennreal_ofReal
  have hpdf_m : Measurable (fun y : ι → ℂ ↦
      TauCeti.Probability.properComplexGaussianPDF 0 Λ (Sum.elim (fun _ : Unit ↦ 0) y)) :=
    (TauCeti.Probability.measurable_properComplexGaussianPDF 0 Λ).comp
      (Measurable.of_eval fun k ↦ by
        rcases k with ⟨⟩ | i
        · exact measurable_const
        · exact measurable_pi_apply i)
  have hmeq := properComplexGaussian_shift_cond_eq hX_meas hT_meas hXT hX_law hc hH
    hY_cont hY_meas hΛ hjoint
  have hl := congrArg (fun μ : Measure (ι → ℂ) ↦ ∫⁻ y, Φ y ∂μ) hmeq
  have hcomp_m : Measurable (fun a ↦ Φ (Y_fn (H a) a)) := hΦ.comp hYH_meas
  rw [lintegral_map hΦ hYH_meas,
    lintegral_withDensity_eq_lintegral_mul _ hρ_meas hcomp_m,
    lintegral_withDensity_eq_lintegral_mul _ hpdf_m hΦ] at hl
  exact hl

/-! ### 5. Gaussian Kac–Rice Master Formula -/

/-- Scaled Gaussian Kac–Rice master formula: for a shifted planar random field
`shiftField ψ X H T ω z = ψ z * (X ω - H (T ω) z)` where
`(c z * shiftField ψ X H T ω z, Y_fn z (X ω) (T ω))` is centered proper complex Gaussian with
positive definite covariance `Λ z` at each `z ∈ S`, the expected zero-sum of
`Φ_fn z (Y_fn z (X ω) (T ω))` over `S` equals the Kac–Rice integral against the conditional proper
complex Gaussian slice density at `0`. -/
theorem lintegral_tsum_zeros_gaussian_kacRice_mul {ι Ω Υ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Υ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℂ} {T : Ω → Υ} (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable T P)
    (hXT : IndepFun X T P) (hX_law : HasLaw X stdComplexGaussianMeasure P)
    {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    {ψ c : ℂ → ℂ} (hψ_ne : ∀ z ∈ S, ψ z ≠ 0) (hc_ne : ∀ z ∈ S, c z ≠ 0)
    {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U)
    {Y_fn : ℂ → ℂ → Υ → ι → ℂ}
    (hY_cont : ∀ z ∈ S, ∀ υ, Continuous (fun x ↦ Y_fn z x υ))
    (hY_meas : ∀ z ∈ S, ∀ x, Measurable (fun υ ↦ Y_fn z x υ))
    {Λ : ℂ → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hΛ : ∀ z ∈ S, (Λ z).PosDef)
    (hjoint : ∀ z ∈ S, HasLaw
      (fun ω ↦ Sum.elim (fun _ : Unit ↦ c z * shiftField ψ X H T ω z) (Y_fn z (X ω) (T ω)))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (Λ z)) P)
    {detMap : (ι → ℂ) → ℝ} (hdet_meas : Measurable detMap)
    (hdet : ∀ z ∈ S, ∀ υ : Υ,
      ‖ψ z‖ ^ 2 * |(fderiv ℝ (H υ) z).det| = |detMap (Y_fn z (H υ z) υ)|)
    {Φ_fn : ℂ → (ι → ℂ) → ℝ≥0∞} (hΦ_slice : ∀ z ∈ S, Measurable (Φ_fn z))
    (hΦ_joint : Measurable (fun q : Υ × ℂ ↦
      U.indicator (fun z ↦ Φ_fn z (Y_fn z (H q.1 z) q.1)) q.2)) :
    ∫⁻ ω : Ω, (∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}),
        Φ_fn z (Y_fn z (X ω) (T ω))) ∂P =
      ∫⁻ z in S, ∫⁻ y : ι → ℂ,
        TauCeti.Probability.properComplexGaussianPDF 0 (Λ z) (Sum.elim (fun _ : Unit ↦ 0) y) *
          (ENNReal.ofReal (‖c z‖ ^ 2 * |detMap y|) * Φ_fn z y)
        ∂volume ∂(volume : Measure ℂ) := by
  have hpX_meas : Measurable (fun x : ℂ ↦ Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2)) :=
    measurable_const.mul (Real.continuous_exp.measurable.comp
      (continuous_norm.measurable.pow_const 2).neg)
  have hpX_nn : ∀ x : ℂ, 0 ≤ Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2) := fun _ ↦ by positivity
  have hX_wd : P.map X = (volume : Measure ℂ).withDensity
      (fun x : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2))) := by
    rw [hX_law.map_eq, stdComplexGaussianMeasure_eq_withDensity]
  rw [lintegral_tsum_zeros_of_shift_eq' hX_meas hT_meas hXT hpX_meas hpX_nn hX_wd hU hS hSU
    hψ_ne hH_meas hH_sm (Φ := fun x υ z ↦ Φ_fn z (Y_fn z x υ)) hΦ_joint]
  refine setLIntegral_congr_fun hS fun z hz ↦ ?_
  have hcψ_ne : c z * ψ z ≠ 0 := mul_ne_zero (hc_ne z hz) (hψ_ne z hz)
  have hjoint_z : HasLaw
      (fun ω ↦ Sum.elim (fun _ : Unit ↦ (c z * ψ z) * (X ω - H (T ω) z)) (Y_fn z (X ω) (T ω)))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (Λ z)) P := by
    convert hjoint z hz using 1
    ext ω k; rcases k with ⟨⟩ | i <;> simp [shiftField_apply, mul_assoc]
  have htest_m : Measurable (fun y : ι → ℂ ↦ ENNReal.ofReal (‖c z‖ ^ 2 * |detMap y|) * Φ_fn z y) :=
    ((measurable_const.mul (continuous_abs.measurable.comp hdet_meas)).ennreal_ofReal).mul
      (hΦ_slice z hz)
  rw [← lintegral_shift_cond_eq_properComplexGaussianPDF hX_meas hT_meas hXT hX_law hcψ_ne
    (hH_meas z) (hY_cont z hz) (hY_meas z hz) (hΛ z hz) hjoint_z htest_m]
  refine lintegral_congr fun υ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hψ_pos : ‖ψ z‖ ≠ 0 := norm_ne_zero_iff.mpr (hψ_ne z hz)
  have hc_pos : ‖c z‖ ≠ 0 := norm_ne_zero_iff.mpr (hc_ne z hz)
  have hdet_eq := hdet z hz υ
  rw [← hdet_eq, norm_mul, mul_inv, mul_pow]
  field_simp

/-- Gaussian Kac–Rice master formula for a shifted planar random field
`shiftField ψ X H T ω z = ψ z * (X ω - H (T ω) z)` where
`(shiftField ψ X H T ω z, Y_fn z (X ω) (T ω))` is centered proper complex Gaussian with positive
definite covariance `Λ z` at each `z ∈ S`. -/
theorem lintegral_tsum_zeros_gaussian_kacRice {ι Ω Υ : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Υ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℂ} {T : Ω → Υ} (hX_meas : AEMeasurable X P) (hT_meas : AEMeasurable T P)
    (hXT : IndepFun X T P) (hX_law : HasLaw X stdComplexGaussianMeasure P)
    {U S : Set ℂ} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    {ψ : ℂ → ℂ} (hψ_ne : ∀ z ∈ S, ψ z ≠ 0)
    {H : Υ → ℂ → ℂ} (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z))
    (hH_sm : ∀ υ, ContDiffOn ℝ 1 (H υ) U)
    {Y_fn : ℂ → ℂ → Υ → ι → ℂ}
    (hY_cont : ∀ z ∈ S, ∀ υ, Continuous (fun x ↦ Y_fn z x υ))
    (hY_meas : ∀ z ∈ S, ∀ x, Measurable (fun υ ↦ Y_fn z x υ))
    {Λ : ℂ → Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} (hΛ : ∀ z ∈ S, (Λ z).PosDef)
    (hjoint : ∀ z ∈ S, HasLaw
      (fun ω ↦ Sum.elim (fun _ : Unit ↦ shiftField ψ X H T ω z) (Y_fn z (X ω) (T ω)))
      (TauCeti.Probability.properComplexGaussianMeasure 0 (Λ z)) P)
    {detMap : (ι → ℂ) → ℝ} (hdet_meas : Measurable detMap)
    (hdet : ∀ z ∈ S, ∀ υ : Υ,
      ‖ψ z‖ ^ 2 * |(fderiv ℝ (H υ) z).det| = |detMap (Y_fn z (H υ z) υ)|)
    {Φ_fn : ℂ → (ι → ℂ) → ℝ≥0∞} (hΦ_slice : ∀ z ∈ S, Measurable (Φ_fn z))
    (hΦ_joint : Measurable (fun q : Υ × ℂ ↦
      U.indicator (fun z ↦ Φ_fn z (Y_fn z (H q.1 z) q.1)) q.2)) :
    ∫⁻ ω : Ω, (∑' z : ↑(S ∩ (shiftField ψ X H T ω) ⁻¹' {0}),
        Φ_fn z (Y_fn z (X ω) (T ω))) ∂P =
      ∫⁻ z in S, ∫⁻ y : ι → ℂ,
        TauCeti.Probability.properComplexGaussianPDF 0 (Λ z) (Sum.elim (fun _ : Unit ↦ 0) y) *
          (ENNReal.ofReal |detMap y| * Φ_fn z y)
        ∂volume ∂(volume : Measure ℂ) := by
  have h := lintegral_tsum_zeros_gaussian_kacRice_mul hX_meas hT_meas hXT hX_law hU hS hSU
    hψ_ne (c := fun _ ↦ 1) (fun _ _ ↦ one_ne_zero) hH_meas hH_sm hY_cont hY_meas hΛ
    (fun z hz ↦ by simpa only [one_mul] using hjoint z hz) hdet_meas hdet hΦ_slice hΦ_joint
  simpa only [norm_one, one_pow, one_mul] using h

end Papers.arxiv_2210_06721
