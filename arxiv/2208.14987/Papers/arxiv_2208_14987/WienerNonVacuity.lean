module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio I. López, Leandro P. R. Pimentel,
   "On the two-point function of the one-dimensional KPZ equation", arXiv:2208.14987 (v1),
   https://arxiv.org/abs/2208.14987. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14987.Defs

import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2208_14987.GaussianIsonormal
import Papers.arxiv_2208_14987.HaarBasis
import Papers.arxiv_2208_14987.HaarPaths
import Papers.arxiv_2208_14987.HaarWiener
import Papers.arxiv_2208_14987.WienerBounds
import TauCeti.Probability.Moments.Covariance

/-!
# Nontrivial Non-Vacuity Witness for `IsCameronMartinShift` and `IsSheGreenKernel`

Constructs an explicit, nontrivial infinite-dimensional probability space satisfying both
`IsCameronMartinShift` and `IsSheGreenKernel` (together with `Continuous (annealedDensity ...)`
and `Var[W y; P] = |y|`), proving the standing assumptions of `arXiv:2208.14987v1` are
non-vacuous under standard Lean axioms.

## Main declarations

* `exists_isSheGreenKernel_nontrivial`: existence of an infinite-dimensional probability space
  `(Ω, P)` with `Nontrivial Ω`, `IsCameronMartinShift I P τ`, `IsSheGreenKernel I P τ Z W σ`,
  continuous annealed density, and `Var[W y; P] = |y|`.

## Source correspondence

* `KPZEqTwoPtV2.tex` (`arXiv:2208.14987v1`):
  - Sections `1–2`: non-vacuity of the standing two-sided Brownian motion, Cameron–Martin shift,
    and stochastic heat equation Green function assumptions.
-/

namespace Papers.arxiv_2208_14987

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Coupled Dual-Path Sample Space, Cameron–Martin Shift, and Path Laws -/

section SampleSpace

private structure DualH where
  toFun : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] ℝ

private instance instMeasurableSpaceDualH : MeasurableSpace DualH :=
  MeasurableSpace.comap (fun d (k : Lp ℝ 2 (volume : Measure ℝ)) ↦ d.toFun k) inferInstance

private abbrev SampleΩ := DualH × GoodHaarDomain

private lemma measurable_dualEval (k : Lp ℝ 2 (volume : Measure ℝ)) :
    Measurable (fun d : DualH ↦ d.toFun k) :=
  (measurable_pi_apply k).comp (Measurable.of_comap_le le_rfl)

private noncomputable def dualPhi (ω : ℕ → ℝ) : DualH :=
  ⟨{ toFun := fun k ↦ piLpIsonormal haarHilbertBasis k ω
     map_add' := fun k₁ k₂ ↦ congrFun (map_add (piLpIsonormal haarHilbertBasis) k₁ k₂) ω
     map_smul' := fun c k ↦ congrFun (map_smul (piLpIsonormal haarHilbertBasis) c k) ω }⟩

private noncomputable def samplePhi (g : GoodHaarDomain) : SampleΩ :=
  (dualPhi g.1, g)

private lemma measurable_samplePhi : Measurable samplePhi := by
  refine Measurable.prodMk ?_ measurable_id
  rw [measurable_comap_iff]
  exact measurable_pi_iff.mpr fun k ↦
    (measurable_piLpIsonormal haarHilbertBasis k).comp measurable_subtype_coe

private noncomputable def sampleP : Measure SampleΩ :=
  Pgood.map samplePhi

private lemma isProbabilityMeasure_sampleP : IsProbabilityMeasure sampleP := by
  have := isProbabilityMeasure_Pgood
  refine ⟨?_⟩
  rw [sampleP, Measure.map_apply measurable_samplePhi MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

private noncomputable def sampleI : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (SampleΩ → ℝ) where
  toFun k p := p.1.toFun k
  map_add' k₁ k₂ := by ext p; exact p.1.toFun.map_add k₁ k₂
  map_smul' c k := by ext p; exact p.1.toFun.map_smul c k

private noncomputable def sampleTau (h : Lp ℝ 2 (volume : Measure ℝ)) (p : SampleΩ) : SampleΩ :=
  (⟨p.1.toFun + (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure ℝ)) h).toLinearMap⟩,
    ⟨piGaussianShift haarHilbertBasis h p.2.1, goodHaarPath_shift p.2.2 h⟩)

private lemma measurable_sampleTau (h : Lp ℝ 2 (volume : Measure ℝ)) :
    Measurable (sampleTau h) := by
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_comap_iff]
    exact measurable_pi_iff.mpr fun k ↦
      ((measurable_dualEval k).comp measurable_fst).add measurable_const
  · exact ((measurable_piGaussianShift haarHilbertBasis h).comp
      (measurable_subtype_coe.comp measurable_snd)).subtype_mk

private lemma isIsonormalProcess_sampleI : IsIsonormalProcess sampleI sampleP := by
  refine ⟨isProbabilityMeasure_sampleP, fun k ↦ ?_⟩
  have hmeas : Measurable (sampleI k) := (measurable_dualEval k).comp measurable_fst
  refine ⟨hmeas, ⟨hmeas.aemeasurable, ?_⟩⟩
  have heq : sampleI k ∘ samplePhi = fun g : GoodHaarDomain ↦
      piLpIsonormal haarHilbertBasis k g.1 := rfl
  rw [sampleP, Measure.map_map hmeas measurable_samplePhi, heq]
  have hcomp : (fun g : GoodHaarDomain ↦ piLpIsonormal haarHilbertBasis k g.1) =
      piLpIsonormal haarHilbertBasis k ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map (measurable_piLpIsonormal haarHilbertBasis k) measurable_subtype_coe,
    measurePreserving_coe_Pgood.map_eq]
  exact ((isIsonormalProcess_piLpIsonormal haarHilbertBasis).hasLaw k).map_eq

private lemma isCameronMartinShift_sample :
    IsCameronMartinShift sampleI sampleP sampleTau := by
  have := isProbabilityMeasure_Pgood
  have := isProbabilityMeasure_sampleP
  let H := Lp ℝ 2 (volume : Measure ℝ)
  have hI_meas : ∀ k : H, Measurable (sampleI k) := fun k ↦
    (measurable_dualEval k).comp measurable_fst
  have hP_shift : ∀ h : H, sampleP.map (sampleTau h) =
      sampleP.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (sampleI h p - ‖h‖ ^ 2 / 2))) := by
    intro h
    let μ₁ : Measure SampleΩ := sampleP.map (sampleTau h)
    let μ₂ : Measure SampleΩ :=
      sampleP.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (sampleI h p - ‖h‖ ^ 2 / 2)))
    have hμ₁_univ : μ₁ Set.univ = 1 := by
      rw [Measure.map_apply (measurable_sampleTau h) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by rw [hμ₁_univ]; exact ENNReal.one_lt_top⟩
    have hexp_meas : Measurable (fun p : SampleΩ ↦ Real.exp (sampleI h p - ‖h‖ ^ 2 / 2)) :=
      ((hI_meas h).sub_const _).exp
    have hRN_int : Integrable (fun p : SampleΩ ↦ Real.exp (sampleI h p - ‖h‖ ^ 2 / 2))
        sampleP := by
      simpa [wickExp_def] using isIsonormalProcess_sampleI.integrable_wickExp h
    have hμ₂_univ : μ₂ Set.univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hRN_int
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      have hint1 : (∫ p : SampleΩ, Real.exp (sampleI h p - ‖h‖ ^ 2 / 2) ∂sampleP) = 1 := by
        simpa [wickExp_def] using isIsonormalProcess_sampleI.integral_wickExp h
      rw [hint1, ENNReal.ofReal_one]
    have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by rw [hμ₂_univ]; exact ENNReal.one_lt_top⟩
    let C : Set (Set SampleΩ) :=
      {S | ∃ (N : ℕ) (ks : Fin N → H) (B : Set (Fin N → ℝ)) (E : Set GoodHaarDomain),
        MeasurableSet B ∧ MeasurableSet E ∧
        S = ((fun p : SampleΩ ↦ fun i : Fin N ↦ p.1.toFun (ks i)) ⁻¹' B) ∩
          ((fun p : SampleΩ ↦ p.2) ⁻¹' E)}
    have hgen : (inferInstance : MeasurableSpace SampleΩ) = MeasurableSpace.generateFrom C := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le ?_ ?_
        · change MeasurableSpace.comap Prod.fst
              (MeasurableSpace.comap (fun d (k : H) ↦ d.toFun k) inferInstance) ≤
              MeasurableSpace.generateFrom C
          rw [MeasurableSpace.comap_comp]
          have hc : MeasurableSpace.comap (fun (p : SampleΩ) (k : H) ↦ p.1.toFun k) inferInstance ≤
              MeasurableSpace.generateFrom C := by
            rw [← @measurable_iff_comap_le SampleΩ (H → ℝ) (MeasurableSpace.generateFrom C)
              inferInstance (fun p k ↦ p.1.toFun k)]
            refine (@measurable_pi_iff SampleΩ H (fun _ ↦ ℝ) (MeasurableSpace.generateFrom C)
              (fun _ ↦ inferInstance) (fun p k ↦ p.1.toFun k)).mpr fun k A hA ↦ ?_
            refine MeasurableSpace.measurableSet_generateFrom
              ⟨1, fun _ ↦ k, (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' A, Set.univ,
                measurable_pi_apply 0 hA, MeasurableSet.univ, ?_⟩
            ext p; simp
          exact hc
        · intro S ⟨E, hE, hSE⟩
          subst hSE
          refine MeasurableSpace.measurableSet_generateFrom
            ⟨0, Fin.elim0, Set.univ, E, MeasurableSet.univ, hE, ?_⟩
          ext p; simp
      · rintro _ ⟨N, ks, B, E, hB, hE, rfl⟩
        exact ((measurable_pi_iff.mpr fun i ↦ hI_meas (ks i)) hB).inter (measurable_snd hE)
    have hpi : IsPiSystem C := by
      rintro _ ⟨N₁, ks₁, B₁, E₁, hB₁, hE₁, rfl⟩ _ ⟨N₂, ks₂, B₂, E₂, hB₂, hE₂, rfl⟩ -
      let ks : Fin (N₁ + N₂) → H := Fin.append ks₁ ks₂
      let B₁' : Set (Fin (N₁ + N₂) → ℝ) :=
        (fun x : Fin (N₁ + N₂) → ℝ ↦ fun i : Fin N₁ ↦ x (Fin.castAdd N₂ i)) ⁻¹' B₁
      let B₂' : Set (Fin (N₁ + N₂) → ℝ) :=
        (fun x : Fin (N₁ + N₂) → ℝ ↦ fun i : Fin N₂ ↦ x (Fin.natAdd N₁ i)) ⁻¹' B₂
      refine ⟨N₁ + N₂, ks, B₁' ∩ B₂', E₁ ∩ E₂,
        ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₁).inter
          ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₂),
        hE₁.inter hE₂, ?_⟩
      ext p
      simp only [Set.mem_preimage, Set.mem_inter_iff, B₁', B₂', ks,
        Fin.append_left, Fin.append_right]
      tauto
    change μ₁ = μ₂
    refine ext_of_generate_finite C hgen hpi (fun S ⟨N, ks, B, E, hB, hE, hS⟩ ↦ ?_)
      (by rw [hμ₁_univ, hμ₂_univ])
    subst hS
    rw [MeasurableSpace.measurableSet_comap] at hE
    obtain ⟨E₀, hE₀_meas, rfl⟩ := hE
    let proj : SampleΩ → (Fin N → ℝ) := fun p i ↦ p.1.toFun (ks i)
    have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ hI_meas (ks i)
    have hS_meas : MeasurableSet ((proj ⁻¹' B) ∩ (Prod.snd ⁻¹' (Subtype.val ⁻¹' E₀))) :=
      (hproj_meas hB).inter ((measurable_subtype_coe.comp measurable_snd) hE₀_meas)
    let A : Set (ℕ → ℝ) :=
      ((fun ω i ↦ piLpIsonormal haarHilbertBasis (ks i) ω) ⁻¹' B) ∩ E₀
    have hA_meas : MeasurableSet A :=
      ((measurable_pi_iff.mpr fun i ↦ measurable_piLpIsonormal haarHilbertBasis (ks i)) hB).inter
        hE₀_meas
    have hae_coord : ∀ᵐ ω ∂piGaussianMeasure,
        (fun i : Fin N ↦ piLpIsonormal haarHilbertBasis (ks i) ω + inner ℝ h (ks i)) =
          (fun i : Fin N ↦
            piLpIsonormal haarHilbertBasis (ks i) (piGaussianShift haarHilbertBasis h ω)) := by
      have hall : ∀ᵐ ω ∂piGaussianMeasure, ∀ i : Fin N,
          piLpIsonormal haarHilbertBasis (ks i) (piGaussianShift haarHilbertBasis h ω) =
            piLpIsonormal haarHilbertBasis (ks i) ω + inner ℝ (ks i) h :=
        ae_all_iff.mpr fun i ↦ piLpIsonormal_piGaussianShift_ae haarHilbertBasis h (ks i)
      filter_upwards [hall] with ω hω
      ext i
      rw [real_inner_comm]
      exact (hω i).symm
    have hμ₁_eq : μ₁ ((proj ⁻¹' B) ∩ (Prod.snd ⁻¹' (Subtype.val ⁻¹' E₀))) =
        (piGaussianMeasure.map (piGaussianShift haarHilbertBasis h)) A := by
      rw [Measure.map_apply (measurable_sampleTau h) hS_meas,
        sampleP, Measure.map_apply measurable_samplePhi ((measurable_sampleTau h) hS_meas),
        Measure.map_apply (measurable_piGaussianShift haarHilbertBasis h) hA_meas,
        ← measurePreserving_coe_Pgood.measure_preimage
          ((measurable_piGaussianShift haarHilbertBasis h) hA_meas).nullMeasurableSet]
      refine measure_congr ?_
      filter_upwards [measurePreserving_coe_Pgood.quasiMeasurePreserving.ae hae_coord]
        with g hg
      have hcoord_eq : (fun i : Fin N ↦ (sampleTau h (samplePhi g)).1.toFun (ks i)) =
          (fun i : Fin N ↦
            piLpIsonormal haarHilbertBasis (ks i) (piGaussianShift haarHilbertBasis h g.1)) := by
        simpa [sampleTau, samplePhi, dualPhi] using hg
      simp only [Set.mem_preimage, Set.mem_inter_iff, proj, A]
      rw [hcoord_eq]
      rfl
    have hμ₂_eq : μ₂ ((proj ⁻¹' B) ∩ (Prod.snd ⁻¹' (Subtype.val ⁻¹' E₀))) =
        (piGaussianMeasure.withDensity (fun ω ↦
          ENNReal.ofReal (Real.exp (piLpIsonormal haarHilbertBasis h ω - ‖h‖ ^ 2 / 2)))) A := by
      rw [withDensity_apply _ hS_meas, ← lintegral_indicator hS_meas, sampleP,
        lintegral_map (Measurable.indicator hexp_meas.ennreal_ofReal hS_meas) measurable_samplePhi,
        withDensity_apply _ hA_meas, ← lintegral_indicator hA_meas,
        ← measurePreserving_coe_Pgood.lintegral_comp
          (Measurable.indicator
            ((measurable_piLpIsonormal haarHilbertBasis h).sub_const _).exp.ennreal_ofReal hA_meas)]
      refine lintegral_congr fun g ↦ ?_
      by_cases hg : g.1 ∈ A
      · have hg' : samplePhi g ∈ (proj ⁻¹' B) ∩ (Prod.snd ⁻¹' (Subtype.val ⁻¹' E₀)) := hg
        rw [Set.indicator_of_mem (s := (proj ⁻¹' B) ∩ (Prod.snd ⁻¹' (Subtype.val ⁻¹' E₀))) hg',
          Set.indicator_of_mem hg]
        rfl
      · have hg' : samplePhi g ∉ (proj ⁻¹' B) ∩ (Prod.snd ⁻¹' (Subtype.val ⁻¹' E₀)) := hg
        rw [Set.indicator_of_notMem
            (s := (proj ⁻¹' B) ∩ (Prod.snd ⁻¹' (Subtype.val ⁻¹' E₀))) hg',
          Set.indicator_of_notMem hg]
    rw [hμ₁_eq, hμ₂_eq, map_piGaussianShift_eq_withDensity]
  refine
    { isonormal := isIsonormalProcess_sampleI
      measurable_shift := measurable_sampleTau
      shift_isonormal := fun h k p ↦ by
        change p.1.toFun k + inner ℝ h k = p.1.toFun k + inner ℝ k h
        rw [real_inner_comm]
      integrable_shift_iff := fun h {F} ↦ by
        let eτ : SampleΩ ≃ᵐ SampleΩ :=
          { toFun := sampleTau h
            invFun := sampleTau (-h)
            left_inv := fun p ↦ by
              ext k
              · simp [sampleTau]
              · simp [sampleTau, piGaussianShift_apply]
            right_inv := fun p ↦ by
              ext k
              · simp [sampleTau]
              · simp [sampleTau, piGaussianShift_apply]
            measurable_toFun := measurable_sampleTau h
            measurable_invFun := measurable_sampleTau (-h) }
        have heq : (fun p ↦ F (sampleTau h p)) = F ∘ eτ := rfl
        rw [heq, eτ.measurableEmbedding.integrable_map_iff.symm]
        change Integrable F (sampleP.map (sampleTau h)) ↔ _
        rw [hP_shift h, integrable_withDensity_iff
          ((hI_meas h).sub_const _).exp.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
      integral_shift := fun h {F} hF ↦ by
        let eτ : SampleΩ ≃ᵐ SampleΩ :=
          { toFun := sampleTau h
            invFun := sampleTau (-h)
            left_inv := fun p ↦ by
              ext k
              · simp [sampleTau]
              · simp [sampleTau, piGaussianShift_apply]
            right_inv := fun p ↦ by
              ext k
              · simp [sampleTau]
              · simp [sampleTau, piGaussianShift_apply]
            measurable_toFun := measurable_sampleTau h
            measurable_invFun := measurable_sampleTau (-h) }
        have hF_map : Integrable F (sampleP.map (sampleTau h)) :=
          eτ.measurableEmbedding.integrable_map_iff.mpr hF
        rw [← integral_map (measurable_sampleTau h).aemeasurable hF_map.aestronglyMeasurable,
          hP_shift h, integral_withDensity_eq_integral_toReal_smul
            ((hI_meas h).sub_const _).exp.ennreal_ofReal
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm] }

private noncomputable def sampleW (y : ℝ) (p : SampleΩ) : ℝ :=
  piTwoSidedWiener p.2.1 y

private noncomputable def sampleZ (t x y : ℝ) (_ : SampleΩ) : ℝ :=
  lineHeatKernel 1 t (x - y)

private lemma measurable_sampleW_eval (y : ℝ) : Measurable (sampleW y) := by
  have heq : (fun g : GoodHaarDomain ↦ piTwoSidedWiener g.1 y) =
      fun g : GoodHaarDomain ↦ ∑' n : ℕ, g.1 n * haarAntideriv (haarEquiv n) y :=
    funext fun g ↦ piTwoSidedWiener_def g.1 y
  have hm_lim : ∀ n : ℕ, Measurable (fun g : GoodHaarDomain ↦
      ∑ m ∈ Finset.range n, g.1 m * haarAntideriv (haarEquiv m) y) := fun n ↦
    Finset.measurable_sum _ fun m _ ↦
      ((measurable_pi_apply m).comp measurable_subtype_coe).mul measurable_const
  have hm_sub : Measurable (fun g : GoodHaarDomain ↦ piTwoSidedWiener g.1 y) := by
    rw [heq]
    exact measurable_of_tendsto_metrizable hm_lim (tendsto_pi_nhds.mpr fun g ↦
      (summable_haarSeries_of_good g.2 y).hasSum.tendsto_sum_nat)
  exact hm_sub.comp measurable_snd

private lemma sampleW_ae_eq_twoSidedWiener (y : ℝ) :
    sampleW y =ᵐ[sampleP] twoSidedWiener sampleI y := by
  have h1 : ∀ᵐ ω ∂piGaussianMeasure,
      piTwoSidedWiener ω y = piLpIsonormal haarHilbertBasis (signedIndicatorLp y) ω :=
    piTwoSidedWiener_ae_eq_isonormal y
  have h2 : ∀ᵐ g ∂Pgood,
      piTwoSidedWiener g.1 y = piLpIsonormal haarHilbertBasis (signedIndicatorLp y) g.1 :=
    measurePreserving_coe_Pgood.quasiMeasurePreserving.ae h1
  have hm : MeasurableSet {p : SampleΩ | sampleW y p = twoSidedWiener sampleI y p} := by
    have hmI : Measurable (twoSidedWiener sampleI y) :=
      (measurable_dualEval (signedIndicatorLp y)).comp measurable_fst
    exact measurableSet_eq_fun (measurable_sampleW_eval y) hmI
  change ∀ᵐ p ∂sampleP, sampleW y p = twoSidedWiener sampleI y p
  have hsub : {p : SampleΩ | ¬ sampleW y p = twoSidedWiener sampleI y p} =
      {p : SampleΩ | sampleW y p = twoSidedWiener sampleI y p}ᶜ := rfl
  rw [ae_iff, hsub, sampleP, Measure.map_apply measurable_samplePhi hm.compl, ← hsub]
  rw [ae_iff] at h2
  exact h2

private lemma measurable_sampleW_uncurry :
    Measurable (fun q : ℝ × SampleΩ ↦ sampleW q.1 q.2) := by
  let app : ℕ → (ℝ × SampleΩ → ℝ) := fun n q ↦
    sampleW ((⌊(2 : ℝ) ^ n * q.1⌋ : ℝ) / (2 : ℝ) ^ n) q.2
  have happ_meas : ∀ n : ℕ, Measurable (app n) := fun n s hs ↦ by
    have hpre : app n ⁻¹' s = ⋃ k : ℤ,
        ({y : ℝ | ⌊(2 : ℝ) ^ n * y⌋ = k} ×ˢ
          {p : SampleΩ | sampleW ((k : ℝ) / (2 : ℝ) ^ n) p ∈ s}) := by
      ext ⟨y, p⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, app]
      exact ⟨fun h ↦ ⟨⌊(2 : ℝ) ^ n * y⌋, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      ((Int.measurable_floor.comp (measurable_const.mul measurable_id))
          (measurableSet_singleton k)).prod
        ((measurable_sampleW_eval ((k : ℝ) / (2 : ℝ) ^ n)) hs)
  have htend : ∀ q : ℝ × SampleΩ,
      Tendsto (fun n : ℕ ↦ app n q) atTop (𝓝 (sampleW q.1 q.2)) := fun ⟨y, p⟩ ↦ by
    have hdy : Tendsto (fun n : ℕ ↦ (⌊(2 : ℝ) ^ n * y⌋ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 y) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 : (⌊(2 : ℝ) ^ n * y⌋ : ℝ) ≤ (2 : ℝ) ^ n * y := Int.floor_le _
      have h2 : (2 : ℝ) ^ n * y - 1 < (⌊(2 : ℝ) ^ n * y⌋ : ℝ) := by
        linarith [Int.lt_floor_add_one ((2 : ℝ) ^ n * y)]
      rw [Real.norm_eq_abs, abs_le]
      have hdiv : ((2 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ n := by rw [one_div, inv_pow]
      rw [← hdiv]
      constructor
      · rw [neg_le_sub_iff_le_add]
        have hle : y ≤ (⌊(2 : ℝ) ^ n * y⌋ : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ := by
          have h' : (2 : ℝ) ^ n * y ≤ (⌊(2 : ℝ) ^ n * y⌋ : ℝ) + 1 := by linarith
          have h'' := div_le_div_of_nonneg_right h' hpos.le
          rw [mul_div_cancel_left₀ _ hpos.ne', add_div, one_div] at h''
          exact h''
        linarith
      · rw [sub_le_iff_le_add]
        have hle : (⌊(2 : ℝ) ^ n * y⌋ : ℝ) / (2 : ℝ) ^ n ≤ y :=
          (div_le_iff₀ hpos).mpr (by linarith [mul_comm y ((2 : ℝ) ^ n)])
        have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := inv_pos.mpr hpos
        linarith
    exact (continuous_piTwoSidedWiener p.2.2).continuousAt.tendsto.comp hdy
  exact measurable_of_tendsto_metrizable happ_meas (tendsto_pi_nhds.mpr htend)

private lemma isGaussianProcess_of_isIsonormalProcess {H Ω' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω']
    {I : H →ₗ[ℝ] (Ω' → ℝ)} {P : Measure Ω'} (hI : IsIsonormalProcess I P) :
    IsGaussianProcess (fun (h : H) (ω : Ω') ↦ I h ω) P where
  hasGaussianLaw J := by
    have := hI.isProbabilityMeasure
    classical
    let X : Ω' → (J → ℝ) := fun ω j ↦ I j.1 ω
    have hX_meas : Measurable X := measurable_pi_iff.mpr fun j ↦ hI.measurable j.1
    change HasGaussianLaw X P
    rw [hasGaussianLaw_iff_charFunDual_map_eq hX_meas.aemeasurable]
    intro L
    let hL : H := ∑ j : J, L (Pi.single j 1) • j.1
    have hLX : L ∘ X = I hL := by
      ext ω
      have hsum : X ω = ∑ j : J, (X ω j) • (Pi.single j (1 : ℝ) : J → ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      change L (X ω) = I hL ω
      conv_lhs => rw [hsum, map_sum]
      dsimp only [hL]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hGaussL : HasGaussianLaw (L ∘ X) P := by
      rw [hLX]
      exact (hI.hasLaw hL).hasGaussianLaw
    have hcf := hGaussL.charFunDual_map_eq (ContinuousLinearMap.id ℝ ℝ)
    have hcf1 : charFunDual (P.map X) L =
        charFunDual (P.map (L ∘ X)) (ContinuousLinearMap.id ℝ ℝ) := by
      rw [charFunDual_apply, charFunDual_apply,
        integral_map hX_meas.aemeasurable (by fun_prop),
        integral_map (hLX ▸ (hI.measurable hL).aemeasurable) (by fun_prop)]
      rfl
    simpa [hcf1] using hcf

private lemma signedIndicator_eq_sub_le (y u : ℝ) :
    signedIndicator y u = (if u ≤ y then (1 : ℝ) else 0) - (if u ≤ 0 then (1 : ℝ) else 0) := by
  rcases lt_trichotomy 0 y with hy | rfl | hy
  · rw [signedIndicator_of_pos hy, Set.indicator_apply]
    simp only [Set.mem_Ioc, Pi.one_apply]
    by_cases hu0 : u ≤ 0 <;> by_cases huy : u ≤ y
    · simp [hu0, huy, not_lt_of_ge hu0]
    · exfalso; linarith
    · simp [hu0, huy, not_le.mp hu0]
    · simp [hu0, huy]
  · simp
  · rw [signedIndicator_of_neg hy, Set.indicator_apply]
    simp only [Set.mem_Ioc, Pi.one_apply]
    by_cases huy : u ≤ y <;> by_cases hu0 : u ≤ 0
    · simp [huy, hu0, not_lt_of_ge huy]
    · exfalso; linarith
    · simp [huy, hu0, not_le.mp huy]
    · simp [huy, hu0]

private lemma signedIndicator_add_sub (x y u : ℝ) :
    signedIndicator (x + y) u - signedIndicator x u = signedIndicator y (u - x) := by
  rw [signedIndicator_eq_sub_le (x + y) u, signedIndicator_eq_sub_le x u,
    signedIndicator_eq_sub_le y (u - x)]
  simp only [sub_le_iff_le_add']
  by_cases h1 : u ≤ x + y <;> by_cases h2 : u ≤ x <;> simp [h1, h2]; ring

private lemma signedIndicator_neg_ae (y : ℝ) :
    (fun u : ℝ ↦ signedIndicator (-y) (-u)) =ᵐ[volume] fun u : ℝ ↦ -signedIndicator y u := by
  have h0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simp [measure_singleton]
  have hy : ∀ᵐ u : ℝ ∂volume, u ≠ y := by
    rw [ae_iff]
    simp [measure_singleton]
  filter_upwards [h0, hy] with u hu0 huy
  rw [signedIndicator_eq_sub_le (-y) (-u), signedIndicator_eq_sub_le y u]
  have hle0 : (-u ≤ 0) ↔ ¬ (u ≤ 0) := by
    constructor
    · intro h1 h2; exact hu0 (le_antisymm h2 (neg_nonpos.mp h1))
    · intro h1; linarith [not_le.mp h1]
  have hley : (-u ≤ -y) ↔ ¬ (u ≤ y) := by
    constructor
    · intro h1 h2; exact huy (le_antisymm h2 (neg_le_neg_iff.mp h1))
    · intro h1; linarith [not_le.mp h1]
  by_cases hA : u ≤ y <;> by_cases hB : u ≤ 0 <;> simp [hle0, hley, hA, hB]

private lemma identDistrib_continuousMap_of_gaussian {X Y : SampleΩ → C(ℝ, ℝ)}
    (hX_meas : ∀ y : ℝ, Measurable (fun ω ↦ X ω y))
    (hY_meas : ∀ y : ℝ, Measurable (fun ω ↦ Y ω y))
    (hX_gp : IsGaussianProcess (fun y ω ↦ X ω y) sampleP)
    (hY_gp : IsGaussianProcess (fun y ω ↦ Y ω y) sampleP)
    (hm : ∀ y : ℝ, (∫ ω, X ω y ∂sampleP) = ∫ ω, Y ω y ∂sampleP)
    (hcov : ∀ s t : ℝ,
      cov[fun ω ↦ X ω s, fun ω ↦ X ω t; sampleP] =
        cov[fun ω ↦ Y ω s, fun ω ↦ Y ω t; sampleP]) :
    IdentDistrib X Y sampleP sampleP := by
  have := isProbabilityMeasure_sampleP
  have hX_map : Measurable X := ContinuousMap.measurable_iff_eval.mpr hX_meas
  have hY_map : Measurable Y := ContinuousMap.measurable_iff_eval.mpr hY_meas
  obtain ⟨hK₁, hlaw₁⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hX_meas hX_gp
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨hK₂, hlaw₂⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp
    (fun y ↦ (hm y).symm) (fun s t ↦ (hcov s t).symm)
  have hpath_eq : sampleP.map (fun ω y ↦ X ω y) = sampleP.map (fun ω y ↦ Y ω y) :=
    hlaw₁.trans hlaw₂.symm
  refine ⟨hX_map.aemeasurable, hY_map.aemeasurable, ?_⟩
  let Cyl : Set (Set C(ℝ, ℝ)) :=
    {S | ∃ (I : Finset ℝ) (B : Set (I → ℝ)),
      MeasurableSet B ∧ S = (fun f : C(ℝ, ℝ) ↦ I.restrict f) ⁻¹' B}
  have hgen : (inferInstance : MeasurableSpace C(ℝ, ℝ)) = MeasurableSpace.generateFrom Cyl := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := C(ℝ, ℝ)), ContinuousMap.borel_eq_iSup_comap_eval]
      refine iSup_le fun y ↦ ?_
      intro S hS
      rw [MeasurableSpace.measurableSet_comap] at hS
      obtain ⟨A, hA, rfl⟩ := hS
      rw [← BorelSpace.measurable_eq (α := ℝ)] at hA
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨{y}, (fun x : ({y} : Finset ℝ) → ℝ ↦ x ⟨y, Finset.mem_singleton_self y⟩) ⁻¹' A,
          measurable_pi_apply _ hA, ?_⟩
      ext f; rfl
    · rintro _ ⟨I, B, hB, rfl⟩
      have hres : Measurable (fun f : C(ℝ, ℝ) ↦ I.restrict f) :=
        measurable_pi_iff.mpr fun i ↦ ContinuousMap.measurable_eval i.1
      exact hres hB
  have hpi : IsPiSystem Cyl := by
    classical
    rintro _ ⟨I₁, B₁, hB₁, rfl⟩ _ ⟨I₂, B₂, hB₂, rfl⟩ -
    let B₁' : Set ((I₁ ∪ I₂ : Finset ℝ) → ℝ) :=
      (fun x (i : I₁) ↦ x ⟨i.1, Finset.mem_union_left I₂ i.2⟩) ⁻¹' B₁
    let B₂' : Set ((I₁ ∪ I₂ : Finset ℝ) → ℝ) :=
      (fun x (i : I₂) ↦ x ⟨i.1, Finset.mem_union_right I₁ i.2⟩) ⁻¹' B₂
    refine ⟨I₁ ∪ I₂, B₁' ∩ B₂',
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₁).inter
        ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hB₂), ?_⟩
    ext f; rfl
  refine ext_of_generate_finite Cyl hgen hpi (fun S ⟨I, B, hB, hS⟩ ↦ ?_)
    (by simp [measure_univ])
  subst hS
  have hres_c : Measurable (fun f : C(ℝ, ℝ) ↦ I.restrict f) :=
    measurable_pi_iff.mpr fun i ↦ ContinuousMap.measurable_eval i.1
  have hX_pi : Measurable (fun ω y ↦ X ω y) := measurable_pi_iff.mpr hX_meas
  have hY_pi : Measurable (fun ω y ↦ Y ω y) := measurable_pi_iff.mpr hY_meas
  rw [Measure.map_apply hX_map (hres_c hB), Measure.map_apply hY_map (hres_c hB)]
  change sampleP ((I.restrict ∘ (fun ω y ↦ X ω y)) ⁻¹' B) =
    sampleP ((I.restrict ∘ (fun ω y ↦ Y ω y)) ⁻¹' B)
  rw [← Measure.map_apply (Finset.measurable_restrict I |>.comp hX_pi) hB,
    ← Measure.map_apply (Finset.measurable_restrict I |>.comp hY_pi) hB,
    ← Measure.map_map (Finset.measurable_restrict I) hX_pi,
    ← Measure.map_map (Finset.measurable_restrict I) hY_pi, hpath_eq]

private lemma measurable_shePartition_sample {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Measurable (fun p : SampleΩ ↦ shePartition sampleZ sampleW 1 t x p) := by
  have hj : StronglyMeasurable (Function.uncurry fun p : SampleΩ ↦ fun y : ℝ ↦
      lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p)) :=
    Measurable.stronglyMeasurable <|
      ((continuous_lineHeatKernel_sub ht x).measurable.comp measurable_snd).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_sampleW_uncurry.comp (measurable_snd.prodMk measurable_fst))))
  have hm := StronglyMeasurable.integral_prod_right (ν := volume) hj
  simpa [shePartition_def, sampleZ, Function.uncurry] using hm.measurable

private lemma integrable_shePartition_integrand_sample {t : ℝ} (ht : 0 < t) (x : ℝ) (p : SampleΩ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p)) volume := by
  have hm : Continuous (fun y : ℝ ↦
      lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p)) :=
    (continuous_lineHeatKernel_sub ht x).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_piTwoSidedWiener p.2.2)))
  have hdom : Integrable (fun y : ℝ ↦
      Real.exp (cTot p.2) * (Real.exp (43 * |y|) * lineHeatKernel 1 t (x - y))) volume :=
    (integrable_exp_abs_mul_lineHeatKernel ht 43 x).const_mul _
  refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have hk := lineHeatKernel_nonneg 1 t (x - y)
  rw [Real.norm_of_nonneg (mul_nonneg hk (Real.exp_pos _).le)]
  have hw : 1 * sampleW y p ≤ cTot p.2 + 43 * |y| := by
    simpa [one_mul] using (le_abs_self (sampleW y p)).trans (abs_piTwoSidedWiener_le_cTot p.2 y)
  calc lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p)
      ≤ lineHeatKernel 1 t (x - y) * Real.exp (cTot p.2 + 43 * |y|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) hk
    _ = Real.exp (cTot p.2) * (Real.exp (43 * |y|) * lineHeatKernel 1 t (x - y)) := by
        rw [Real.exp_add]; ring

private lemma shePartition_sample_lower {t : ℝ} (ht : 0 < t) {R x : ℝ} (p : SampleΩ)
    (hxR : |x| ≤ R) :
    ((2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((R + 1) ^ 2 / (2 * t)) - 43)) * Real.exp (-cTot p.2) ≤
      shePartition sampleZ sampleW 1 t x p := by
  let cLow : ℝ := (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-((R + 1) ^ 2 / (2 * t)))
  have hcLow_pos : 0 < cLow := by positivity
  have hint_all := integrable_shePartition_integrand_sample ht x p
  have hset : (∫ y in Set.Icc (0 : ℝ) 1, cLow * Real.exp (-cTot p.2 - 43)) ≤
      ∫ y in Set.Icc (0 : ℝ) 1, lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p) := by
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint_all.integrableOn measurableSet_Icc fun y hy ↦ ?_
    have hy_abs : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have hxy : |x - y| ≤ R + 1 := (abs_sub x y).trans (by linarith)
    have hsq : (x - y) ^ 2 ≤ (R + 1) ^ 2 := by
      rw [← sq_abs (x - y)]; exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
    have hk_low : cLow ≤ lineHeatKernel 1 t (x - y) := by
      dsimp only [cLow]
      rw [lineHeatKernel_of_pos zero_lt_one ht]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [neg_div, neg_le_neg_iff]
      have : 2 * 1 * t = 2 * t := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have hw_low : -cTot p.2 - 43 ≤ 1 * sampleW y p := by
      have h1 : -(cTot p.2 + 43 * |y|) ≤ sampleW y p :=
        (abs_le.mp (abs_piTwoSidedWiener_le_cTot p.2 y)).1
      linarith
    exact mul_le_mul hk_low (Real.exp_le_exp.mpr hw_low) (Real.exp_pos _).le
      (lineHeatKernel_nonneg 1 t (x - y))
  have hge : (∫ y in Set.Icc (0 : ℝ) 1, lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p)) ≤
      shePartition sampleZ sampleW 1 t x p := by
    rw [shePartition_def]
    exact setIntegral_le_integral hint_all (Eventually.of_forall fun y ↦
      mul_nonneg (lineHeatKernel_nonneg 1 t (x - y)) (Real.exp_pos _).le)
  have hconst_int : (∫ _ in Set.Icc (0 : ℝ) 1, cLow * Real.exp (-cTot p.2 - 43)) =
      cLow * Real.exp (-cTot p.2 - 43) := by
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Icc]
  have hset' : cLow * Real.exp (-cTot p.2 - 43) ≤
      ∫ y in Set.Icc (0 : ℝ) 1, lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p) :=
    hconst_int ▸ hset
  refine le_trans ?_ (hset'.trans hge)
  dsimp only [cLow]
  rw [sub_eq_add_neg (-((R + 1) ^ 2 / (2 * t))) 43,
    sub_eq_add_neg (-cTot p.2) 43, Real.exp_add, Real.exp_add]
  ring_nf; rfl

private lemma shePartition_sample_upper {t : ℝ} (ht : 0 < t) (x : ℝ) (p : SampleΩ) :
    shePartition sampleZ sampleW 1 t x p ≤
      Real.exp (cTot p.2) * (2 * Real.exp (43 * |x| + 43 ^ 2 * t / 2)) := by
  have hint_all := integrable_shePartition_integrand_sample ht x p
  have hdom : Integrable (fun y : ℝ ↦
      Real.exp (cTot p.2) * (Real.exp (43 * |y|) * lineHeatKernel 1 t (x - y))) volume :=
    (integrable_exp_abs_mul_lineHeatKernel ht 43 x).const_mul _
  rw [shePartition_def]
  calc (∫ y : ℝ, lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p))
      ≤ ∫ y : ℝ, Real.exp (cTot p.2) * (Real.exp (43 * |y|) * lineHeatKernel 1 t (x - y)) :=
        integral_mono hint_all hdom fun y ↦ by
          have hw : 1 * sampleW y p ≤ cTot p.2 + 43 * |y| := by
            simpa [one_mul] using
              (le_abs_self (sampleW y p)).trans (abs_piTwoSidedWiener_le_cTot p.2 y)
          calc lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p)
              ≤ lineHeatKernel 1 t (x - y) * Real.exp (cTot p.2 + 43 * |y|) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw)
                  (lineHeatKernel_nonneg 1 t (x - y))
            _ = Real.exp (cTot p.2) * (Real.exp (43 * |y|) * lineHeatKernel 1 t (x - y)) := by
                rw [Real.exp_add]; ring
    _ = Real.exp (cTot p.2) * ∫ y : ℝ, Real.exp (43 * |y|) * lineHeatKernel 1 t (x - y) :=
        integral_const_mul _ _
    _ ≤ Real.exp (cTot p.2) * (2 * Real.exp (43 * |x| + 43 ^ 2 * t / 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        simpa using integral_exp_abs_mul_lineHeatKernel_le ht 43 x

private lemma exp_mul_quenchedDensity_sample_le {t : ℝ} (ht : 0 < t) {R z : ℝ} (p : SampleΩ)
    (hzR : |z| ≤ R) (M y : ℝ) :
    Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 z t y p ≤
      ((2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-((R + 1) ^ 2 / (2 * t)) - 43))⁻¹ *
        Real.exp (2 * cTot p.2) *
        (Real.exp ((|M| + 43) * |y|) * lineHeatKernel 1 t (z - y)) := by
  let cLow : ℝ := (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((R + 1) ^ 2 / (2 * t)) - 43)
  have hcLow_pos : 0 < cLow := by positivity
  have hpl := shePartition_sample_lower ht p hzR
  have hinv : (shePartition sampleZ sampleW 1 t z p)⁻¹ ≤ cLow⁻¹ * Real.exp (cTot p.2) := by
    have h1 : (shePartition sampleZ sampleW 1 t z p)⁻¹ ≤ (cLow * Real.exp (-cTot p.2))⁻¹ :=
      inv_anti₀ (mul_pos hcLow_pos (Real.exp_pos _)) hpl
    simpa [mul_inv, Real.exp_neg, inv_inv, mul_comm] using h1
  have hw : 1 * sampleW y p ≤ cTot p.2 + 43 * |y| := by
    simpa [one_mul] using (le_abs_self (sampleW y p)).trans (abs_piTwoSidedWiener_le_cTot p.2 y)
  have hM : M * |y| ≤ |M| * |y| := mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg y)
  have hexp : Real.exp (M * |y|) * Real.exp (1 * sampleW y p) ≤
      Real.exp (cTot p.2) * Real.exp ((|M| + 43) * |y|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hk := lineHeatKernel_nonneg 1 t (z - y)
  rw [quenchedDensity_def, sampleZ, div_eq_mul_inv]
  calc Real.exp (M * |y|) * (lineHeatKernel 1 t (z - y) * Real.exp (1 * sampleW y p) *
        (shePartition sampleZ sampleW 1 t z p)⁻¹)
      ≤ Real.exp (M * |y|) * lineHeatKernel 1 t (z - y) * Real.exp (1 * sampleW y p) *
          (cLow⁻¹ * Real.exp (cTot p.2)) := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hinv
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hk) (Real.exp_pos _).le)
    _ ≤ lineHeatKernel 1 t (z - y) * (Real.exp (cTot p.2) * Real.exp ((|M| + 43) * |y|)) *
          (cLow⁻¹ * Real.exp (cTot p.2)) := by
        have : Real.exp (M * |y|) * lineHeatKernel 1 t (z - y) * Real.exp (1 * sampleW y p) =
            lineHeatKernel 1 t (z - y) * (Real.exp (M * |y|) * Real.exp (1 * sampleW y p)) := by
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hk) (by positivity)
    _ = cLow⁻¹ * (Real.exp (cTot p.2) * Real.exp (cTot p.2)) *
          (Real.exp ((|M| + 43) * |y|) * lineHeatKernel 1 t (z - y)) := by ring
    _ = cLow⁻¹ * Real.exp (2 * cTot p.2) *
          (Real.exp ((|M| + 43) * |y|) * lineHeatKernel 1 t (z - y)) := by
        have hexp2 : Real.exp (cTot p.2) * Real.exp (cTot p.2) = Real.exp (2 * cTot p.2) := by
          rw [← Real.exp_add, two_mul]
        rw [hexp2]

private lemma integrable_exp_mul_quenchedDensity_sample_prod {t : ℝ} (ht : 0 < t) (x M : ℝ)
    (hP_cTot_int : Integrable (fun p : SampleΩ ↦ Real.exp (2 * cTot p.2)) sampleP) :
    Integrable (Function.uncurry fun (y : ℝ) (p : SampleΩ) ↦
      Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 x t y p) (volume.prod sampleP) := by
  have hm : Measurable (Function.uncurry fun (y : ℝ) (p : SampleΩ) ↦
      Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 x t y p) := by
    have hm_num : Measurable (Function.uncurry fun (y : ℝ) (p : SampleΩ) ↦
        Real.exp (M * |y|) * (lineHeatKernel 1 t (x - y) * Real.exp (1 * sampleW y p))) :=
      ((Real.continuous_exp.measurable.comp
          (measurable_const.mul continuous_abs.measurable)).comp measurable_fst).mul
        (((continuous_lineHeatKernel_sub ht x).measurable.comp measurable_fst).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_sampleW_uncurry)))
    have heq : (Function.uncurry fun (y : ℝ) (p : SampleΩ) ↦
        Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 x t y p) =
        fun q : ℝ × SampleΩ ↦
          (Real.exp (M * |q.1|) *
            (lineHeatKernel 1 t (x - q.1) * Real.exp (1 * sampleW q.1 q.2))) /
            shePartition sampleZ sampleW 1 t x q.2 := by
      ext ⟨y, p⟩
      simp only [Function.uncurry_apply_pair, quenchedDensity_def, sampleZ, mul_div_assoc]
    rw [heq]
    exact hm_num.div ((measurable_shePartition_sample ht x).comp measurable_snd)
  let cLow : ℝ := (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-((|x| + 1) ^ 2 / (2 * t)) - 43)
  have hcLow_pos : 0 < cLow := by positivity
  have hdom : Integrable (fun q : ℝ × SampleΩ ↦
      (cLow⁻¹ * (Real.exp ((|M| + 43) * |q.1|) * lineHeatKernel 1 t (x - q.1))) *
        Real.exp (2 * cTot q.2.2)) (volume.prod sampleP) :=
    ((integrable_exp_abs_mul_lineHeatKernel ht (|M| + 43) x).const_mul cLow⁻¹).mul_prod
      hP_cTot_int
  refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ⟨y, p⟩ ↦ ?_)
  have hp_pos : 0 < shePartition sampleZ sampleW 1 t x p :=
    lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _)) (shePartition_sample_lower ht p le_rfl)
  have hdens_nn : 0 ≤ Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 x t y p := by
    rw [quenchedDensity_def]; dsimp only [sampleZ]
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg
      (lineHeatKernel_nonneg 1 t (x - y)) (Real.exp_pos _).le) hp_pos.le)
  rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hdens_nn]
  refine (exp_mul_quenchedDensity_sample_le ht p le_rfl M y).trans_eq ?_
  dsimp only [cLow]
  ring

end SampleSpace

/-! ### 2. Main Non-Vacuity Theorem -/

public section

/-- Explicit infinite-dimensional non-vacuity witness for `IsCameronMartinShift` and
`IsSheGreenKernel` under standard Lean axioms, built from the Lévy–Ciesielski Haar Brownian path
`piTwoSidedWiener` and the deterministic whole-line heat kernel `lineHeatKernel 1 t (x - y)`,
together with continuity of `annealedDensity` and non-degenerate Brownian variance
`Var[W y; P] = |y|`. -/
theorem exists_isSheGreenKernel_nontrivial :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (I : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ))
      (P : Measure Ω)
      (τ : Lp ℝ 2 (volume : Measure ℝ) → Ω → Ω)
      (Z : ℝ → ℝ → ℝ → Ω → ℝ) (W : ℝ → Ω → ℝ) (σ : ℝ),
      Nontrivial Ω ∧
      IsProbabilityMeasure P ∧
      IsCameronMartinShift I P τ ∧
      IsSheGreenKernel I P τ Z W σ ∧
      (∀ {t : ℝ}, 0 < t → Continuous (annealedDensity P Z W σ 0 t)) ∧
      (∀ y : ℝ, Var[W y; P] = |y|) := by
  have := isProbabilityMeasure_Pgood
  have := isProbabilityMeasure_sampleP
  have hτ : IsCameronMartinShift sampleI sampleP sampleTau := isCameronMartinShift_sample
  have hI := isIsonormalProcess_sampleI
  have hNontriv : Nontrivial SampleΩ := ⟨⟨(⟨0⟩, ⟨0, goodHaarPath_zero⟩),
    (⟨0⟩, ⟨_, goodHaarPath_single⟩), fun h ↦ by
      have h0 := congrFun (congrArg Subtype.val (congrArg Prod.snd h)) 0
      simp at h0⟩⟩
  have hP_cTot_two : MemLp (fun p : SampleΩ ↦ Real.exp (2 * cTot p.2)) 2 sampleP := by
    have hm : Measurable (fun p : SampleΩ ↦ Real.exp (2 * cTot p.2)) :=
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_cTot)).comp
        measurable_snd
    rw [sampleP, memLp_map_measure_iff hm.aestronglyMeasurable measurable_samplePhi.aemeasurable]
    exact memLp_two_exp_two_cTot
  have hP_cTot_int : Integrable (fun p : SampleΩ ↦ Real.exp (2 * cTot p.2)) sampleP :=
    hP_cTot_two.integrable one_le_two
  have hP_lin_two : MemLp (fun p : SampleΩ ↦ cTot p.2) 2 sampleP := by
    have hm : Measurable (fun p : SampleΩ ↦ cTot p.2) := measurable_cTot.comp measurable_snd
    rw [sampleP, memLp_map_measure_iff hm.aestronglyMeasurable measurable_samplePhi.aemeasurable]
    exact memLp_two_cTot
  have hZ : IsSheGreenKernel sampleI sampleP sampleTau sampleZ sampleW 1 := by
    refine
      { sigma_pos := zero_lt_one
        wiener_modification := sampleW_ae_eq_twoSidedWiener
        wiener_continuous := fun p ↦ continuous_piTwoSidedWiener p.2.2
        wiener_sublinear := fun p ↦ abs_piTwoSidedWiener_le p.2.2
        wiener_shift := fun h y p ↦ piTwoSidedWiener_shift_eq p.2.2 h y
        kernel_continuous := fun {t} ht x _ ↦ continuous_lineHeatKernel_sub ht x
        kernel_measurable := fun {t} ht x ↦
          (continuous_lineHeatKernel_sub ht x).measurable.comp measurable_fst
        kernel_pos := fun {t} ht x y _ ↦ lineHeatKernel_pos zero_lt_one ht (x - y)
        integrable_kernel_exp := fun {t} ht x M _ ↦ integrable_exp_abs_mul_lineHeatKernel ht M x
        integrable_quenched_exp := fun {t} ht x M ↦
          integrable_exp_mul_quenchedDensity_sample_prod ht x M hP_cTot_int
        integrable_annealed_exp := fun {t} ht x M ↦ ?_
        height_continuous := fun {t} ht p ↦ ?_
        memLp_log_partition := fun {t} ht x ↦ ?_
        memLp_sup_height_on_Icc := fun {t} ht a b ↦ ?_
        memLp_sup_quenched_exp_on_Icc := fun {t} ht a b M ↦ ?_
        shift_invariant_kernel := fun {t} _ x y h p ↦ rfl
        spatial_shift_law := fun {t} ht x ↦ ?_
        reflection_law_zero := fun {t} ht ↦ ?_ }
    · have hint_left :=
        (integrable_exp_mul_quenchedDensity_sample_prod ht x M hP_cTot_int).integral_prod_left
      refine hint_left.congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Function.uncurry_apply_pair, annealedDensity_def, integral_const_mul]
    · rw [continuous_iff_continuousAt]
      intro z₀
      rw [show (fun z : ℝ ↦ kpzHeight sampleZ sampleW 1 t z p) =
          fun z : ℝ ↦ Real.log (shePartition sampleZ sampleW 1 t z p) from
        funext fun z ↦ kpzHeight_of_pos sampleZ sampleW 1 ht z p]
      have hcont_part : ContinuousAt (fun z : ℝ ↦ shePartition sampleZ sampleW 1 t z p) z₀ := by
        let bound : ℝ → ℝ := fun y ↦ Real.sqrt 2 * Real.exp (1 / (2 * t)) *
          Real.exp (cTot p.2) * (Real.exp (43 * |y|) * lineHeatKernel 1 (2 * t) (z₀ - y))
        have h2t : 0 < 2 * t := by linarith
        have hbound_int : Integrable bound volume :=
          ((integrable_exp_abs_mul_lineHeatKernel h2t 43 z₀).const_mul _)
        have hcont_ev : ∀ z : ℝ, Continuous (fun y ↦
            lineHeatKernel 1 t (z - y) * Real.exp (1 * sampleW y p)) := fun z ↦
          (continuous_lineHeatKernel_sub ht z).mul
            (Real.continuous_exp.comp (continuous_const.mul (continuous_piTwoSidedWiener p.2.2)))
        refine continuousAt_of_dominated
          (Eventually.of_forall fun z ↦ (hcont_ev z).aestronglyMeasurable) ?_ hbound_int
          (Eventually.of_forall fun y ↦ ?_)
        · filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
          refine Eventually.of_forall fun y ↦ ?_
          have hz' : |z - z₀| ≤ 1 := by
            rw [Metric.mem_ball, Real.dist_eq] at hz
            exact hz.le
          have hk := lineHeatKernel_nonneg 1 t (z - y)
          dsimp only [sampleZ]
          rw [Real.norm_of_nonneg (mul_nonneg hk (Real.exp_pos _).le)]
          have hw : 1 * sampleW y p ≤ cTot p.2 + 43 * |y| := by
            simpa [one_mul] using
              (le_abs_self (sampleW y p)).trans (abs_piTwoSidedWiener_le_cTot p.2 y)
          have hk_le := lineHeatKernel_le_double_time ht hz' y
          have hexp_le : Real.exp (1 * sampleW y p) ≤ Real.exp (cTot p.2) * Real.exp (43 * |y|) :=
            (Real.exp_le_exp.mpr hw).trans_eq (Real.exp_add _ _)
          calc lineHeatKernel 1 t (z - y) * Real.exp (1 * sampleW y p)
              ≤ (Real.sqrt 2 * Real.exp (1 ^ 2 / (2 * t)) * lineHeatKernel 1 (2 * t) (z₀ - y)) *
                  (Real.exp (cTot p.2) * Real.exp (43 * |y|)) :=
                mul_le_mul hk_le hexp_le (Real.exp_pos _).le
                  (mul_nonneg (by positivity) (lineHeatKernel_nonneg 1 (2 * t) (z₀ - y)))
            _ = bound y := by dsimp [bound]; ring
        · have hpart_cont : Continuous (fun z : ℝ ↦
              lineHeatKernel 1 t (z - y) * Real.exp (1 * sampleW y p)) := by
            have heq : (fun z : ℝ ↦ lineHeatKernel 1 t (z - y) * Real.exp (1 * sampleW y p)) =
                fun z : ℝ ↦ ((2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-((z - y) ^ 2) / (2 * 1 * t))) * Real.exp (1 * sampleW y p) :=
              funext fun z ↦ by rw [lineHeatKernel_of_pos zero_lt_one ht]
            rw [heq]
            fun_prop
          exact hpart_cont.continuousAt
      have hpos : shePartition sampleZ sampleW 1 t z₀ p ≠ 0 := by
        have hpl := shePartition_sample_lower ht p (le_refl |z₀|)
        have hcLow_pos : 0 < (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((|z₀| + 1) ^ 2 / (2 * t)) - 43) := by positivity
        exact (lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _)) hpl).ne'
      exact hcont_part.log hpos
    · have hm : Measurable (kpzHeight sampleZ sampleW 1 t x) := by
        rw [show kpzHeight sampleZ sampleW 1 t x =
            fun p ↦ Real.log (shePartition sampleZ sampleW 1 t x p) from
          funext fun p ↦ kpzHeight_of_pos sampleZ sampleW 1 ht x p]
        exact Real.measurable_log.comp (measurable_shePartition_sample ht x)
      let cLow : ℝ := (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((|x| + 1) ^ 2 / (2 * t)) - 43)
      have hcLow_pos : 0 < cLow := by positivity
      let cHi : ℝ := 2 * Real.exp (43 * |x| + 43 ^ 2 * t / 2)
      have hcHi_pos : 0 < cHi := by positivity
      let C_b : ℝ := max |Real.log cLow| |Real.log cHi|
      refine (hP_lin_two.add (memLp_const C_b)).mono hm.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      rw [kpzHeight_of_pos sampleZ sampleW 1 ht, Real.norm_eq_abs, Real.norm_eq_abs]
      have hpl := shePartition_sample_lower ht p (le_refl |x|)
      have hph := shePartition_sample_upper ht x p
      have hlow_log : -cTot p.2 + Real.log cLow ≤
          Real.log (shePartition sampleZ sampleW 1 t x p) := by
        have h1 := Real.log_le_log (mul_pos hcLow_pos (Real.exp_pos _)) hpl
        rw [Real.log_mul hcLow_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
        linarith
      have hhi_log : Real.log (shePartition sampleZ sampleW 1 t x p) ≤ cTot p.2 + Real.log cHi := by
        have hp_pos : 0 < shePartition sampleZ sampleW 1 t x p :=
          lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _)) hpl
        have h1 := Real.log_le_log hp_pos hph
        rw [Real.log_mul (Real.exp_ne_zero _) hcHi_pos.ne', Real.log_exp] at h1
        exact h1
      have habs : |Real.log (shePartition sampleZ sampleW 1 t x p)| ≤ cTot p.2 + C_b := by
        rw [abs_le]
        constructor <;> linarith [neg_abs_le (Real.log cLow), le_abs_self (Real.log cHi),
          le_max_left |Real.log cLow| |Real.log cHi|,
          le_max_right |Real.log cLow| |Real.log cHi|]
      exact habs.trans (le_abs_self _)
    · let R : ℝ := max |a| |b|
      let cLow : ℝ := (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((R + 1) ^ 2 / (2 * t)) - 43)
      have hcLow_pos : 0 < cLow := by positivity
      let cHi : ℝ := 2 * Real.exp (43 * R + 43 ^ 2 * t / 2)
      have hcHi_pos : 0 < cHi := by positivity
      let C_b : ℝ := max |Real.log cLow| |Real.log cHi|
      refine ⟨fun p ↦ cTot p.2 + C_b, hP_lin_two.add (memLp_const C_b), fun z hz p ↦ ?_⟩
      have hz_abs : |z| ≤ R := by
        rw [abs_le]
        exact ⟨by linarith [hz.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hz.2, le_abs_self b, le_max_right |a| |b|]⟩
      rw [kpzHeight_of_pos sampleZ sampleW 1 ht]
      have hpl := shePartition_sample_lower ht p hz_abs
      have hph : shePartition sampleZ sampleW 1 t z p ≤ Real.exp (cTot p.2) * cHi := by
        refine (shePartition_sample_upper ht z p).trans
          (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      have hlow_log : -cTot p.2 + Real.log cLow ≤
          Real.log (shePartition sampleZ sampleW 1 t z p) := by
        have h1 := Real.log_le_log (mul_pos hcLow_pos (Real.exp_pos _)) hpl
        rw [Real.log_mul hcLow_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
        linarith
      have hhi_log : Real.log (shePartition sampleZ sampleW 1 t z p) ≤ cTot p.2 + Real.log cHi := by
        have hp_pos : 0 < shePartition sampleZ sampleW 1 t z p :=
          lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _)) hpl
        have h1 := Real.log_le_log hp_pos hph
        rw [Real.log_mul (Real.exp_ne_zero _) hcHi_pos.ne', Real.log_exp] at h1
        exact h1
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (Real.log cLow), le_abs_self (Real.log cHi),
        le_max_left |Real.log cLow| |Real.log cHi|,
        le_max_right |Real.log cLow| |Real.log cHi|]
    · let R : ℝ := max |a| |b|
      let cLow : ℝ := (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((R + 1) ^ 2 / (2 * t)) - 43)
      have hcLow_pos : 0 < cLow := by positivity
      let C_b : ℝ := cLow⁻¹ * (2 * Real.exp ((|M| + 43) * R + (|M| + 43) ^ 2 * t / 2))
      refine ⟨fun p ↦ C_b * Real.exp (2 * cTot p.2), hP_cTot_two.const_mul C_b, fun z hz p ↦ ?_⟩
      have hz_abs : |z| ≤ R := by
        rw [abs_le]
        exact ⟨by linarith [hz.1, neg_abs_le a, le_max_left |a| |b|],
          by linarith [hz.2, le_abs_self b, le_max_right |a| |b|]⟩
      have hp_pos : 0 < shePartition sampleZ sampleW 1 t z p :=
        lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _)) (shePartition_sample_lower ht p hz_abs)
      have hdom : Integrable (fun y : ℝ ↦
          cLow⁻¹ * Real.exp (2 * cTot p.2) * (Real.exp ((|M| + 43) * |y|) *
            lineHeatKernel 1 t (z - y))) volume :=
        (integrable_exp_abs_mul_lineHeatKernel ht (|M| + 43) z).const_mul _
      have hint_q : Integrable (fun y : ℝ ↦
          Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 z t y p) volume := by
        have hm_q : Continuous (fun y : ℝ ↦
            Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 z t y p) := by
          have heq : (fun y : ℝ ↦ Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 z t y p) =
              fun y : ℝ ↦ Real.exp (M * |y|) *
                (lineHeatKernel 1 t (z - y) * Real.exp (1 * sampleW y p) /
                  shePartition sampleZ sampleW 1 t z p) :=
            funext fun y ↦ by rw [quenchedDensity_def]; dsimp only [sampleZ]
          rw [heq]
          exact (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
            (((continuous_lineHeatKernel_sub ht z).mul
              (Real.continuous_exp.comp
                (continuous_const.mul (continuous_piTwoSidedWiener p.2.2)))).div_const _)
        refine hdom.mono' hm_q.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
        have hk := lineHeatKernel_nonneg 1 t (z - y)
        have hnn : 0 ≤ Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 z t y p := by
          rw [quenchedDensity_def]; dsimp only [sampleZ]
          exact mul_nonneg (Real.exp_pos _).le (div_nonneg (mul_nonneg hk (Real.exp_pos _).le)
            hp_pos.le)
        rw [Real.norm_of_nonneg hnn]
        exact exp_mul_quenchedDensity_sample_le ht p hz_abs M y
      rw [quenchedExpectation_def]
      calc (∫ y : ℝ, Real.exp (M * |y|) * quenchedDensity sampleZ sampleW 1 z t y p)
          ≤ ∫ y : ℝ, cLow⁻¹ * Real.exp (2 * cTot p.2) *
              (Real.exp ((|M| + 43) * |y|) * lineHeatKernel 1 t (z - y)) :=
            integral_mono hint_q hdom fun y ↦ exp_mul_quenchedDensity_sample_le ht p hz_abs M y
        _ = cLow⁻¹ * Real.exp (2 * cTot p.2) *
              ∫ y : ℝ, Real.exp ((|M| + 43) * |y|) * lineHeatKernel 1 t (z - y) :=
            integral_const_mul _ _
        _ ≤ cLow⁻¹ * Real.exp (2 * cTot p.2) *
              (2 * Real.exp (abs (|M| + 43) * |z| + (|M| + 43) ^ 2 * t / 2)) :=
            mul_le_mul_of_nonneg_left (integral_exp_abs_mul_lineHeatKernel_le ht (|M| + 43) z)
              (by positivity)
        _ ≤ C_b * Real.exp (2 * cTot p.2) := by
            have habs_M : abs (|M| + 43) = |M| + 43 := abs_of_nonneg (by positivity)
            rw [habs_M]
            have hle_R : (|M| + 43) * |z| ≤ (|M| + 43) * R :=
              mul_le_mul_of_nonneg_left hz_abs (by positivity)
            have hexp_le : 2 * Real.exp ((|M| + 43) * |z| + (|M| + 43) ^ 2 * t / 2) ≤
                2 * Real.exp ((|M| + 43) * R + (|M| + 43) ^ 2 * t / 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
            dsimp only [C_b]
            calc cLow⁻¹ * Real.exp (2 * cTot p.2) *
                  (2 * Real.exp ((|M| + 43) * |z| + (|M| + 43) ^ 2 * t / 2))
                = cLow⁻¹ * (2 * Real.exp ((|M| + 43) * |z| + (|M| + 43) ^ 2 * t / 2)) *
                    Real.exp (2 * cTot p.2) := by ring
              _ ≤ cLow⁻¹ * (2 * Real.exp ((|M| + 43) * R + (|M| + 43) ^ 2 * t / 2)) *
                    Real.exp (2 * cTot p.2) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (Real.exp_pos _).le
    · let zPath : C(ℝ, ℝ) := ⟨fun y : ℝ ↦ lineHeatKernel 1 t (0 - y),
        continuous_lineHeatKernel_sub ht 0⟩
      let WL : SampleΩ → C(ℝ, ℝ) := fun p ↦
        ⟨fun y : ℝ ↦ sampleW (x + y) p - sampleW x p,
          ((continuous_piTwoSidedWiener p.2.2).comp (continuous_const.add continuous_id)).sub
            continuous_const⟩
      let WR : SampleΩ → C(ℝ, ℝ) := fun p ↦
        ⟨fun y : ℝ ↦ sampleW y p, continuous_piTwoSidedWiener p.2.2⟩
      have hgp_I : IsGaussianProcess (fun h p ↦ sampleI h p) sampleP :=
        isGaussianProcess_of_isIsonormalProcess hI
      have hgp_W : IsGaussianProcess (fun y p ↦ sampleW y p) sampleP :=
        (hgp_I.comp_right signedIndicatorLp).congr
          (fun y ↦ (sampleW_ae_eq_twoSidedWiener y).symm)
      have hgp_L : IsGaussianProcess (fun y p ↦ WL p y) sampleP :=
        hgp_W.shift x
      have hWL : ∀ p y, WL p y = sampleW (x + y) p - sampleW x p := fun _ _ ↦ rfl
      have hWR : ∀ p y, WR p y = sampleW y p := fun _ _ ↦ rfl
      have hid_W : IdentDistrib WL WR sampleP sampleP := by
        refine identDistrib_continuousMap_of_gaussian
          (fun y ↦ (measurable_sampleW_eval (x + y)).sub (measurable_sampleW_eval x))
          (fun y ↦ measurable_sampleW_eval y) hgp_L hgp_W (fun y ↦ ?_) (fun s t' ↦ ?_)
        · have hae : (fun p ↦ WL p y) =ᵐ[sampleP]
              fun p ↦ sampleI (signedIndicatorLp (x + y) - signedIndicatorLp x) p := by
            filter_upwards [sampleW_ae_eq_twoSidedWiener (x + y),
              sampleW_ae_eq_twoSidedWiener x] with p hp1 hp2
            rw [hWL, hp1, hp2, twoSidedWiener_apply, twoSidedWiener_apply, map_sub, Pi.sub_apply]
          simp only [hWR]
          rw [integral_congr_ae hae, hI.integral_eq_zero,
            integral_congr_ae (sampleW_ae_eq_twoSidedWiener y), integral_twoSidedWiener hI y]
        · have hae_s : (fun p ↦ WL p s) =ᵐ[sampleP]
              fun p ↦ sampleI (signedIndicatorLp (x + s) - signedIndicatorLp x) p := by
            filter_upwards [sampleW_ae_eq_twoSidedWiener (x + s),
              sampleW_ae_eq_twoSidedWiener x] with p hp1 hp2
            rw [hWL, hp1, hp2, twoSidedWiener_apply, twoSidedWiener_apply, map_sub, Pi.sub_apply]
          have hae_t : (fun p ↦ WL p t') =ᵐ[sampleP]
              fun p ↦ sampleI (signedIndicatorLp (x + t') - signedIndicatorLp x) p := by
            filter_upwards [sampleW_ae_eq_twoSidedWiener (x + t'),
              sampleW_ae_eq_twoSidedWiener x] with p hp1 hp2
            rw [hWL, hp1, hp2, twoSidedWiener_apply, twoSidedWiener_apply, map_sub, Pi.sub_apply]
          simp only [hWR]
          rw [TauCeti.covariance_congr_ae hae_s hae_t,
            TauCeti.covariance_congr_ae (sampleW_ae_eq_twoSidedWiener s)
              (sampleW_ae_eq_twoSidedWiener t')]
          change cov[sampleI (signedIndicatorLp (x + s) - signedIndicatorLp x),
              sampleI (signedIndicatorLp (x + t') - signedIndicatorLp x); sampleP] =
            cov[sampleI (signedIndicatorLp s), sampleI (signedIndicatorLp t'); sampleP]
          rw [covariance_eq_sub (hI.memLp _ (by norm_num)) (hI.memLp _ (by norm_num)),
            covariance_eq_sub (hI.memLp _ (by norm_num)) (hI.memLp _ (by norm_num))]
          simp only [hI.integral_eq_zero, mul_zero, sub_zero]
          change (∫ ω, sampleI (signedIndicatorLp (x + s) - signedIndicatorLp x) ω *
              sampleI (signedIndicatorLp (x + t') - signedIndicatorLp x) ω ∂sampleP) =
            ∫ ω, sampleI (signedIndicatorLp s) ω * sampleI (signedIndicatorLp t') ω ∂sampleP
          rw [hI.integral_mul, hI.integral_mul,
            MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
          have hcongr1 : (fun u : ℝ ↦ inner ℝ
                ((signedIndicatorLp (x + s) - signedIndicatorLp x) u)
                ((signedIndicatorLp (x + t') - signedIndicatorLp x) u)) =ᵐ[volume]
              fun u : ℝ ↦ signedIndicator s (u - x) * signedIndicator t' (u - x) := by
            filter_upwards [Lp.coeFn_sub (signedIndicatorLp (x + s)) (signedIndicatorLp x),
              Lp.coeFn_sub (signedIndicatorLp (x + t')) (signedIndicatorLp x),
              coeFn_signedIndicatorLp (x + s), coeFn_signedIndicatorLp (x + t'),
              coeFn_signedIndicatorLp x] with u hs_sub ht_sub hs_1 ht_1 hx_1
            rw [hs_sub, ht_sub, Pi.sub_apply, Pi.sub_apply, hs_1, ht_1, hx_1,
              RCLike.inner_apply, conj_trivial, signedIndicator_add_sub, signedIndicator_add_sub,
              mul_comm]
          have hcongr2 : (fun u : ℝ ↦
                inner ℝ (signedIndicatorLp s u) (signedIndicatorLp t' u)) =ᵐ[volume]
              fun u : ℝ ↦ signedIndicator s u * signedIndicator t' u := by
            filter_upwards [coeFn_signedIndicatorLp s,
              coeFn_signedIndicatorLp t'] with u hus hut
            rw [hus, hut, RCLike.inner_apply, conj_trivial, mul_comm]
          rw [integral_congr_ae hcongr1, integral_congr_ae hcongr2,
            integral_sub_right_eq_self
              (fun u : ℝ ↦ signedIndicator s u * signedIndicator t' u) x]
      have hpair := hid_W.comp (measurable_const.prodMk measurable_id :
        Measurable fun w : C(ℝ, ℝ) ↦ (zPath, w))
      have hL : (fun p : SampleΩ ↦
          ((⟨fun y : ℝ ↦ sampleZ t x (x + y) p,
              (continuous_lineHeatKernel_sub ht x).comp
                (continuous_const.add continuous_id)⟩ : C(ℝ, ℝ)),
            (⟨fun y : ℝ ↦ sampleW (x + y) p - sampleW x p,
              ((continuous_piTwoSidedWiener p.2.2).comp
                (continuous_const.add continuous_id)).sub continuous_const⟩ : C(ℝ, ℝ)))) =
          fun p ↦ (zPath, WL p) :=
        funext fun p ↦ Prod.ext (ContinuousMap.ext fun y ↦ by
          simp only [ContinuousMap.coe_mk, sampleZ, zPath, sub_add_cancel_left, zero_sub,
            lineHeatKernel_neg]) rfl
      have hR : (fun p : SampleΩ ↦
          ((⟨fun y : ℝ ↦ sampleZ t 0 y p, continuous_lineHeatKernel_sub ht 0⟩ : C(ℝ, ℝ)),
            (⟨fun y : ℝ ↦ sampleW y p, continuous_piTwoSidedWiener p.2.2⟩ : C(ℝ, ℝ)))) =
          fun p ↦ (zPath, WR p) := funext fun _ ↦ Prod.ext rfl rfl
      rw [hL, hR]
      exact hpair
    · let zPath : C(ℝ, ℝ) := ⟨fun y : ℝ ↦ lineHeatKernel 1 t (0 - y),
        continuous_lineHeatKernel_sub ht 0⟩
      let WL : SampleΩ → C(ℝ, ℝ) := fun p ↦
        ⟨fun y : ℝ ↦ sampleW (-y) p, (continuous_piTwoSidedWiener p.2.2).comp continuous_neg⟩
      let WR : SampleΩ → C(ℝ, ℝ) := fun p ↦
        ⟨fun y : ℝ ↦ sampleW y p, continuous_piTwoSidedWiener p.2.2⟩
      have hgp_I : IsGaussianProcess (fun h p ↦ sampleI h p) sampleP :=
        isGaussianProcess_of_isIsonormalProcess hI
      have hgp_W : IsGaussianProcess (fun y p ↦ sampleW y p) sampleP :=
        (hgp_I.comp_right signedIndicatorLp).congr
          (fun y ↦ (sampleW_ae_eq_twoSidedWiener y).symm)
      have hgp_L : IsGaussianProcess (fun y p ↦ WL p y) sampleP :=
        hgp_W.comp_right Neg.neg
      have hWL : ∀ p y, WL p y = sampleW (-y) p := fun _ _ ↦ rfl
      have hWR : ∀ p y, WR p y = sampleW y p := fun _ _ ↦ rfl
      have hid_W : IdentDistrib WL WR sampleP sampleP := by
        refine identDistrib_continuousMap_of_gaussian
          (fun y ↦ measurable_sampleW_eval (-y))
          (fun y ↦ measurable_sampleW_eval y) hgp_L hgp_W (fun y ↦ ?_) (fun s t' ↦ ?_)
        · simp only [hWL, hWR]
          rw [integral_congr_ae (sampleW_ae_eq_twoSidedWiener (-y)),
            integral_twoSidedWiener hI (-y),
            integral_congr_ae (sampleW_ae_eq_twoSidedWiener y), integral_twoSidedWiener hI y]
        · simp only [hWL, hWR]
          rw [TauCeti.covariance_congr_ae (sampleW_ae_eq_twoSidedWiener (-s))
              (sampleW_ae_eq_twoSidedWiener (-t')),
            TauCeti.covariance_congr_ae (sampleW_ae_eq_twoSidedWiener s)
              (sampleW_ae_eq_twoSidedWiener t')]
          change cov[sampleI (signedIndicatorLp (-s)), sampleI (signedIndicatorLp (-t'));
              sampleP] =
            cov[sampleI (signedIndicatorLp s), sampleI (signedIndicatorLp t'); sampleP]
          rw [covariance_eq_sub (hI.memLp _ (by norm_num)) (hI.memLp _ (by norm_num)),
            covariance_eq_sub (hI.memLp _ (by norm_num)) (hI.memLp _ (by norm_num))]
          simp only [hI.integral_eq_zero, mul_zero, sub_zero]
          change (∫ ω, sampleI (signedIndicatorLp (-s)) ω *
              sampleI (signedIndicatorLp (-t')) ω ∂sampleP) =
            ∫ ω, sampleI (signedIndicatorLp s) ω * sampleI (signedIndicatorLp t') ω ∂sampleP
          rw [hI.integral_mul, hI.integral_mul,
            MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
          have hcongr1 : (fun u : ℝ ↦
                inner ℝ (signedIndicatorLp (-s) u) (signedIndicatorLp (-t') u)) =ᵐ[volume]
              fun u : ℝ ↦ signedIndicator (-s) u * signedIndicator (-t') u := by
            filter_upwards [coeFn_signedIndicatorLp (-s),
              coeFn_signedIndicatorLp (-t')] with u hus hut
            rw [hus, hut, RCLike.inner_apply, conj_trivial, mul_comm]
          have hcongr2 : (fun u : ℝ ↦
                inner ℝ (signedIndicatorLp s u) (signedIndicatorLp t' u)) =ᵐ[volume]
              fun u : ℝ ↦ signedIndicator s u * signedIndicator t' u := by
            filter_upwards [coeFn_signedIndicatorLp s,
              coeFn_signedIndicatorLp t'] with u hus hut
            rw [hus, hut, RCLike.inner_apply, conj_trivial, mul_comm]
          rw [integral_congr_ae hcongr1, integral_congr_ae hcongr2,
            ← (Measure.measurePreserving_neg volume).integral_comp' (f := MeasurableEquiv.neg ℝ)
              (fun u : ℝ ↦ signedIndicator (-s) u * signedIndicator (-t') u)]
          refine integral_congr_ae ?_
          filter_upwards [signedIndicator_neg_ae s, signedIndicator_neg_ae t'] with u hus hut
          change signedIndicator (-s) (-u) * signedIndicator (-t') (-u) =
            signedIndicator s u * signedIndicator t' u
          rw [hus, hut]
          ring
      have hpair := hid_W.comp (measurable_const.prodMk measurable_id :
        Measurable fun w : C(ℝ, ℝ) ↦ (zPath, w))
      have hL : (fun p : SampleΩ ↦
          ((⟨fun y : ℝ ↦ sampleZ t 0 (-y) p,
              (continuous_lineHeatKernel_sub ht 0).comp continuous_neg⟩ : C(ℝ, ℝ)),
            (⟨fun y : ℝ ↦ sampleW (-y) p,
              (continuous_piTwoSidedWiener p.2.2).comp continuous_neg⟩ : C(ℝ, ℝ)))) =
          fun p ↦ (zPath, WL p) :=
        funext fun p ↦ Prod.ext (ContinuousMap.ext fun y ↦ by
          simp only [ContinuousMap.coe_mk, sampleZ, zPath, sub_neg_eq_add, zero_add, zero_sub,
            lineHeatKernel_neg]) rfl
      have hR : (fun p : SampleΩ ↦
          ((⟨fun y : ℝ ↦ sampleZ t 0 y p, continuous_lineHeatKernel_sub ht 0⟩ : C(ℝ, ℝ)),
            (⟨fun y : ℝ ↦ sampleW y p, continuous_piTwoSidedWiener p.2.2⟩ : C(ℝ, ℝ)))) =
          fun p ↦ (zPath, WR p) := funext fun _ ↦ Prod.ext rfl rfl
      rw [hL, hR]
      exact hpair
  refine ⟨SampleΩ, inferInstance, sampleI, sampleP, sampleTau, sampleZ, sampleW, 1,
    hNontriv, isProbabilityMeasure_sampleP, hτ, hZ, ?_, ?_⟩
  · intro t ht
    rw [continuous_iff_continuousAt]
    intro y₀
    let cLow : ℝ := (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 ^ 2 / (2 * t)) - 43)
    have hcLow_pos : 0 < cLow := by positivity
    let cHK : ℝ := (2 * Real.pi * 1 * t) ^ (-(1 / 2 : ℝ))
    let bound : SampleΩ → ℝ := fun p ↦
      cLow⁻¹ * cHK * Real.exp (43 * (|y₀| + 1)) * Real.exp (2 * cTot p.2)
    have hbound_int : Integrable bound sampleP := hP_cTot_int.const_mul _
    have hmeas_q : ∀ y : ℝ, AEStronglyMeasurable
        (fun p : SampleΩ ↦ quenchedDensity sampleZ sampleW 1 0 t y p) sampleP := fun y ↦ by
      have hm_num : Measurable (fun p : SampleΩ ↦
          lineHeatKernel 1 t (0 - y) * Real.exp (1 * sampleW y p)) :=
        measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_sampleW_eval y)))
      exact (hm_num.div (measurable_shePartition_sample ht 0)).aestronglyMeasurable
    refine continuousAt_of_dominated (Eventually.of_forall hmeas_q) ?_ hbound_int
      (Eventually.of_forall fun p ↦ ?_)
    · filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
      refine Eventually.of_forall fun p ↦ ?_
      have hy_abs : |y| ≤ |y₀| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        linarith [abs_sub_abs_le_abs_sub y y₀]
      have hpl := shePartition_sample_lower ht (R := 0) (x := 0) p (by simp)
      have hpl' : cLow * Real.exp (-cTot p.2) ≤ shePartition sampleZ sampleW 1 t 0 p := by
        simpa [cLow, abs_zero, zero_add] using hpl
      have hp_pos : 0 < shePartition sampleZ sampleW 1 t 0 p :=
        lt_of_lt_of_le (mul_pos hcLow_pos (Real.exp_pos _)) hpl'
      have hinv : (shePartition sampleZ sampleW 1 t 0 p)⁻¹ ≤ cLow⁻¹ * Real.exp (cTot p.2) := by
        have h1 : (shePartition sampleZ sampleW 1 t 0 p)⁻¹ ≤ (cLow * Real.exp (-cTot p.2))⁻¹ :=
          inv_anti₀ (mul_pos hcLow_pos (Real.exp_pos _)) hpl'
        simpa [mul_inv, Real.exp_neg, inv_inv, mul_comm] using h1
      have hnn : 0 ≤ quenchedDensity sampleZ sampleW 1 0 t y p := by
        rw [quenchedDensity_def]; dsimp only [sampleZ]
        exact div_nonneg (mul_nonneg (lineHeatKernel_nonneg 1 t (0 - y)) (Real.exp_pos _).le)
          hp_pos.le
      rw [Real.norm_of_nonneg hnn, quenchedDensity_def, sampleZ, div_eq_mul_inv]
      have hk_le : lineHeatKernel 1 t (0 - y) ≤ cHK := by
        rw [lineHeatKernel_of_pos zero_lt_one ht]
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity)))
      have hw : 1 * sampleW y p ≤ cTot p.2 + 43 * (|y₀| + 1) := by
        have h1 : 1 * sampleW y p ≤ cTot p.2 + 43 * |y| := by
          simpa [one_mul] using
            (le_abs_self (sampleW y p)).trans (abs_piTwoSidedWiener_le_cTot p.2 y)
        linarith
      have hexp_le : Real.exp (1 * sampleW y p) ≤
          Real.exp (43 * (|y₀| + 1)) * Real.exp (cTot p.2) :=
        (Real.exp_le_exp.mpr hw).trans_eq (by rw [Real.exp_add]; ring)
      calc lineHeatKernel 1 t (0 - y) * Real.exp (1 * sampleW y p) *
            (shePartition sampleZ sampleW 1 t 0 p)⁻¹
          ≤ (cHK * (Real.exp (43 * (|y₀| + 1)) * Real.exp (cTot p.2))) *
              (cLow⁻¹ * Real.exp (cTot p.2)) :=
            mul_le_mul (mul_le_mul hk_le hexp_le (Real.exp_pos _).le (by positivity)) hinv
              (inv_nonneg.mpr hp_pos.le) (by positivity)
        _ = bound p := by
            dsimp only [bound]
            calc cHK * (Real.exp (43 * (|y₀| + 1)) * Real.exp (cTot p.2)) *
                  (cLow⁻¹ * Real.exp (cTot p.2))
                = cLow⁻¹ * cHK * Real.exp (43 * (|y₀| + 1)) *
                    (Real.exp (cTot p.2) * Real.exp (cTot p.2)) := by ring
              _ = cLow⁻¹ * cHK * Real.exp (43 * (|y₀| + 1)) * Real.exp (2 * cTot p.2) := by
                  rw [← Real.exp_add, two_mul]
    · have hnum_cont : Continuous (fun y : ℝ ↦
          lineHeatKernel 1 t (0 - y) * Real.exp (1 * sampleW y p)) :=
        (continuous_lineHeatKernel_sub ht 0).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_piTwoSidedWiener p.2.2)))
      exact (hnum_cont.div_const (shePartition sampleZ sampleW 1 t 0 p)).continuousAt
  · intro y
    rw [variance_congr (sampleW_ae_eq_twoSidedWiener y)]
    exact variance_twoSidedWiener hI y

end

end Papers.arxiv_2208_14987
