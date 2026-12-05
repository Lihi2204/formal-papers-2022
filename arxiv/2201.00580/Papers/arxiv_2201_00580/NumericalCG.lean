module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, G. El Guermai, L. Maniar, W.
   Zouhair, "Identification of source terms in wave equation with dynamic boundary conditions",
   arXiv:2201.00580, https://arxiv.org/abs/2201.00580, DOI: https://doi.org/10.1002/mma.8556.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DescentRecurrence
public import PaperLib.Optimization.FirstOrder.SubspaceGradientDescent
public import Papers.arxiv_2201_00580.GradientLipschitz

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spatial Source Identification and Conjugate Gradient Algorithm

Formalizes Section 5 of the paper: the spatial-temporal separated
source system `\eqref{1deq1to4}` for `f(x) r(t, x)`, its input-output operator
`spatialPsiLin` / `spatialPsiFull`, compactness, Tikhonov functional `J_\varepsilon(f)`, backward
adjoint system `\eqref{1daeq1to4}`, explicit Riesz gradient formula `\eqref{1dj'}`, convergence
and accuracy errors `\eqref{err}`, normal-equation SPD reformulation, the Conjugate Gradient (CG)
Algorithm `alg1` with full orthogonality/conjugacy invariants and geometric convergence under
`0 < \varepsilon`, and the exact source terms of Examples 1–3 on `T = 2, l = 1, r = 1,
Y_0 = 0, \varepsilon = 10^{-8}`.

## Main declarations

* `Papers.arxiv_2201_00580.continuousOn_uncurry_of_c1_continuousMap`: joint continuity of
  `(t, x) ↦ rC1 t x` for `C([0, T]; C([0, l]))` / `C^1([0, T]; C([0, l]))` weights.
* `Papers.arxiv_2201_00580.spatialMulWeightL`,
  `Papers.arxiv_2201_00580.spatialForceToL2T`,
  `Papers.arxiv_2201_00580.spatialPsiLin`, `Papers.arxiv_2201_00580.spatialPsiFull`:
  separated spatial source operator `\eqref{1deq1to4}` and compactness.
* `Papers.arxiv_2201_00580.spatialJEps`, `Papers.arxiv_2201_00580.spatialJEpsGrad`,
  `Papers.arxiv_2201_00580.hasGradientAt_spatialJEps`,
  `Papers.arxiv_2201_00580.spatialJEpsGrad_ae_eq`: Tikhonov functional, gradient formula,
  and integral representation `\eqref{1dj'}`.
* `Papers.arxiv_2201_00580.normalOp`, `Papers.arxiv_2201_00580.isSPD_normalOp`,
  `Papers.arxiv_2201_00580.cgStep`, `Papers.arxiv_2201_00580.cgF`,
  `Papers.arxiv_2201_00580.tendsto_cgF_normalOp`: normal equation and CG Algorithm `alg1`.
* `Papers.arxiv_2201_00580.ex1Source`, `Papers.arxiv_2201_00580.ex2Source`,
  `Papers.arxiv_2201_00580.ex3Source`,
  `Papers.arxiv_2201_00580.cg_examples_noiseless_converge`: exact test sources and CG
  convergence witnesses for Examples 1–3.

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec5`, L540–L689):
  `\eqref{1deq1to4}`, `\eqref{1daeq1to4}`, `\eqref{1dj'}`, `\eqref{err}`, Algorithm `alg1`,
  and exact test source definitions of Examples 1–3.

## Formalization Notes

* In Algorithm `alg1` (`L595`–`L607`), when `J_\varepsilon'(f_k) = 0`, the exact solution is
  already reached and the denominators `\langle p_k, A p_k \rangle` and
  `\|J_\varepsilon'(f_{k-1})\|^2` vanish; the formalized CG recurrence guards zero denominators
  cleanly by freezing the iterate once `r_k = 0`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_00580

open TauCeti

private lemma isFiniteMeasure_Ioo_ncg (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma prod_measure_ne_top_ncg (T l : ℝ) :
    ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) Set.univ ≠ ⊤ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo_ncg 0 T
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo_ncg 0 l
  exact measure_ne_top _ _

private lemma sfinite_spatial_ncg (l : ℝ) : SFinite (volume.restrict (Ioo 0 l)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo_ncg 0 l
  infer_instance

private lemma sfinite_time_ncg (T : ℝ) : SFinite (volume.restrict (Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo_ncg 0 T
  infer_instance

/-! ### 1. Spatial source operator `(t, x) ↦ f(x) r(t, x)` (`\eqref{1deq1to4}`) -/

/-- Joint continuity of `(t, x) ↦ rC1 t ⟨x, hx⟩` on `[0, T] × [0, l]` whenever
`rC1 : ℝ → C(Icc 0 l, ℝ)` is continuous on `[0, T]` (in particular for
`rC1 ∈ C¹([0, T]; C([0, l]))` as in `\eqref{1deq1to4}`). -/
theorem continuousOn_uncurry_of_c1_continuousMap {T l : ℝ} (hT : 0 ≤ T) (hl : 0 ≤ l)
    (rC1 : ℝ → C(Icc 0 l, ℝ)) (hr : ContinuousOn rC1 (Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ rC1 (projIcc 0 T hT p.1) (projIcc 0 l hl p.2))
      (Icc 0 T ×ˢ Icc 0 l) := by
  have h1 : Continuous fun p : ℝ × ℝ ↦ rC1 (projIcc 0 T hT p.1) :=
    hr.comp_continuous (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst))
      fun p ↦ (projIcc 0 T hT p.1).2
  have h2 : Continuous fun p : ℝ × ℝ ↦ projIcc 0 l hl p.2 :=
    continuous_projIcc.comp continuous_snd
  exact (h1.eval h2).continuousOn

/-- Pointwise extension `x ↦ rC1 t ⟨x, hx⟩` coincides with
`rC1 (projIcc 0 T hT t) (projIcc 0 l hl x)` on `[0, T] × [0, l]`. -/
theorem c1_continuousMap_eqOn {T l : ℝ} (hT : 0 ≤ T) (hl : 0 ≤ l)
    (rC1 : ℝ → C(Icc 0 l, ℝ)) :
    EqOn (fun p : ℝ × ℝ ↦ rC1 (projIcc 0 T hT p.1) (projIcc 0 l hl p.2))
      (fun p : ℝ × ℝ ↦ if h : p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc 0 l then rC1 p.1 ⟨p.2, h.2⟩ else 0)
      (Icc 0 T ×ˢ Icc 0 l) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  simp [ht, hx, projIcc_of_mem hT ht, projIcc_of_mem hl hx]

private lemma spatialMulWeight_memLp {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    {r : ℝ × ℝ → ℝ} (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (f : SpatialL2 l) :
    MemLp (fun p : ℝ × ℝ ↦ f p.2 * r p) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) := by
  let μT := volume.restrict (Ioo 0 T)
  let μL := volume.restrict (Ioo 0 l)
  let μP := μT.prod μL
  have : IsFiniteMeasure μT := isFiniteMeasure_Ioo_ncg 0 T
  have : IsFiniteMeasure μL := isFiniteMeasure_Ioo_ncg 0 l
  have : SFinite μL := sfinite_spatial_ncg l
  let rExt : ℝ × ℝ → ℝ := fun p ↦ r (projIcc 0 T hT p.1, projIcc 0 l hl.le p.2)
  have hrExt_cont : Continuous rExt := by
    have hp : Continuous fun p : ℝ × ℝ ↦
        ((projIcc 0 T hT p.1 : ℝ), (projIcc 0 l hl.le p.2 : ℝ)) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    exact hr.comp_continuous hp fun p ↦ ⟨(projIcc 0 T hT p.1).2, (projIcc 0 l hl.le p.2).2⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hr
  have hf_prod : MemLp (fun p : ℝ × ℝ ↦ f p.2) 2 μP := (Lp.memLp f).comp_snd μT
  have hae : ∀ᵐ p : ℝ × ℝ ∂μP, p ∈ Ioo 0 T ×ˢ Ioo 0 l := by
    dsimp only [μP, μT, μL]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hmul_ext : MemLp (fun p : ℝ × ℝ ↦ f p.2 * rExt p) 2 μP := by
    refine hf_prod.of_le_mul ?_ (c := max B 0) ?_
    · exact (Lp.aestronglyMeasurable f).comp_snd.mul hrExt_cont.aestronglyMeasurable
    · filter_upwards [hae] with p hp
      have hp_icc : p ∈ Icc 0 T ×ˢ Icc 0 l :=
        ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      have hrb : ‖rExt p‖ ≤ max B 0 := by
        simpa only [rExt, projIcc_of_mem hT hp_icc.1, projIcc_of_mem hl.le hp_icc.2] using
          (hB p hp_icc).trans (le_max_left B 0)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hrb (norm_nonneg _)
  refine hmul_ext.ae_eq ?_
  filter_upwards [hae] with p hp
  simp only [rExt, projIcc_of_mem hT (Ioo_subset_Icc_self hp.1),
    projIcc_of_mem hl.le (Ioo_subset_Icc_self hp.2)]

/-- Continuous linear map `f ↦ ((t, x) ↦ f(x) r(t, x))` from `L²(0, l)` to
`L²((0, T) × (0, l))` for any continuous weight `r` on `[0, T] × [0, l]`. -/
def spatialMulWeightL {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) : SpatialL2 l →L[ℝ] SpaceTimeL2 T l := by
  classical
  let hBex := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hr
  let B : ℝ := max (Classical.choose hBex) 0
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ (spatialMulWeight_memLp hT hl hr f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        have h1 := (spatialMulWeight_memLp hT hl hr (f₁ + f₂)).coeFn_toLp
        have h2 := (spatialMulWeight_memLp hT hl hr f₁).coeFn_toLp
        have h3 := (spatialMulWeight_memLp hT hl hr f₂).coeFn_toLp
        have hadd := Lp.coeFn_add ((spatialMulWeight_memLp hT hl hr f₁).toLp _)
          ((spatialMulWeight_memLp hT hl hr f₂).toLp _)
        have hsnd : (fun p : ℝ × ℝ ↦ (f₁ + f₂ : SpatialL2 l) p.2) =ᵐ[
            (volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))]
            fun p : ℝ × ℝ ↦ f₁ p.2 + f₂ p.2 := by
          have hadd_f : (fun x : ℝ ↦ (f₁ + f₂ : SpatialL2 l) x) =ᵐ[volume.restrict (Ioo 0 l)]
              fun x : ℝ ↦ f₁ x + f₂ x := by
            filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
            exact hx
          exact (@Measure.quasiMeasurePreserving_snd ℝ ℝ _ _
            (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo 0 l))).tendsto_ae.eventually
            hadd_f
        filter_upwards [h1, h2, h3, hadd, hsnd] with p hp hp1 hp2 ha hs
        have hs' : (f₁ + f₂ : SpatialL2 l) p.2 = f₁ p.2 + f₂ p.2 := hs
        have ha' : (((spatialMulWeight_memLp hT hl hr f₁).toLp _ +
            (spatialMulWeight_memLp hT hl hr f₂).toLp _ : SpaceTimeL2 T l) : ℝ × ℝ → ℝ) p =
            (spatialMulWeight_memLp hT hl hr f₁).toLp _ p +
            (spatialMulWeight_memLp hT hl hr f₂).toLp _ p := ha
        rw [hp, ha', hp1, hp2, hs', add_mul]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        have h1 := (spatialMulWeight_memLp hT hl hr (c • f)).coeFn_toLp
        have h2 := (spatialMulWeight_memLp hT hl hr f).coeFn_toLp
        have hsm := Lp.coeFn_smul c ((spatialMulWeight_memLp hT hl hr f).toLp _)
        have hsnd : (fun p : ℝ × ℝ ↦ (c • f : SpatialL2 l) p.2) =ᵐ[
            (volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))]
            fun p : ℝ × ℝ ↦ c * f p.2 := by
          have hsm_f : (fun x : ℝ ↦ (c • f : SpatialL2 l) x) =ᵐ[volume.restrict (Ioo 0 l)]
              fun x : ℝ ↦ c * f x := by
            filter_upwards [Lp.coeFn_smul c f] with x hx
            exact hx
          exact (@Measure.quasiMeasurePreserving_snd ℝ ℝ _ _
            (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo 0 l))).tendsto_ae.eventually
            hsm_f
        filter_upwards [h1, h2, hsm, hsnd] with p hp hp2 hs hfs
        have hfs' : (c • f : SpatialL2 l) p.2 = c * f p.2 := hfs
        have hs' : ((c • (spatialMulWeight_memLp hT hl hr f).toLp _ :
            SpaceTimeL2 T l) : ℝ × ℝ → ℝ) p =
            c * (spatialMulWeight_memLp hT hl hr f).toLp _ p := hs
        rw [hp, RingHom.id_apply, hs', hp2, hfs']
        ring }
    (Real.sqrt T * B) fun f ↦ ?_
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hBspec := Classical.choose_spec hBex
  let μT := volume.restrict (Ioo 0 T)
  let μL := volume.restrict (Ioo 0 l)
  let μP := μT.prod μL
  have : SFinite μT := sfinite_time_ncg T
  have : SFinite μL := sfinite_spatial_ncg l
  have : IsFiniteMeasure μT := isFiniteMeasure_Ioo_ncg 0 T
  have : IsFiniteMeasure μL := isFiniteMeasure_Ioo_ncg 0 l
  have hsq : ‖(spatialMulWeight_memLp hT hl hr f).toLp _‖ ^ 2 ≤ (Real.sqrt T * B * ‖f‖) ^ 2 := by
    rw [MemLp.norm_toLp_sq]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ‖f p.2 * r p‖ ^ 2) μP :=
      (spatialMulWeight_memLp hT hl hr f).integrable_norm_pow two_ne_zero
    have hconst_int : Integrable (fun p : ℝ × ℝ ↦ B ^ 2 * (f p.2) ^ 2) μP := by
      have hc : Integrable (fun _ : ℝ ↦ B ^ 2) μT :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hf2 : Integrable (fun x : ℝ ↦ (f x) ^ 2) μL := by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_norm_pow two_ne_zero
      simpa only [Pi.mul_apply] using hc.mul_prod hf2
    have hae_le : (fun p : ℝ × ℝ ↦ ‖f p.2 * r p‖ ^ 2) ≤ᵐ[μP]
        fun p : ℝ × ℝ ↦ B ^ 2 * (f p.2) ^ 2 := by
      have hae : ∀ᵐ p : ℝ × ℝ ∂μP, p ∈ Ioo 0 T ×ˢ Ioo 0 l := by
        dsimp only [μP, μT, μL]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hae] with p hp
      have hp_icc : p ∈ Icc 0 T ×ˢ Icc 0 l := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp
      have hrb : |r p| ≤ B := (hBspec p hp_icc).trans (le_max_left _ 0)
      rw [Real.norm_eq_abs, sq_abs, mul_pow]
      have hr2 : (r p) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (r p)]
        exact pow_le_pow_left₀ (abs_nonneg (r p)) hrb 2
      calc (f p.2) ^ 2 * (r p) ^ 2 = (r p) ^ 2 * (f p.2) ^ 2 := mul_comm _ _
        _ ≤ B ^ 2 * (f p.2) ^ 2 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
    have hmono := integral_mono_ae hprod_int hconst_int hae_le
    have hcalc : ∫ p : ℝ × ℝ, B ^ 2 * (f p.2) ^ 2 ∂μP = T * B ^ 2 * ‖f‖ ^ 2 := by
      rw [integral_prod_mul (μ := μT) (ν := μL) (fun _ ↦ B ^ 2) (fun x ↦ (f x) ^ 2)]
      have hT_int : ∫ _ : ℝ, B ^ 2 ∂μT = T * B ^ 2 := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hT, smul_eq_mul]
      have hf_int : ∫ x : ℝ, (f x) ^ 2 ∂μL = ‖f‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq f
      rw [hT_int, hf_int]
    rw [hcalc] at hmono
    calc ∫ p : ℝ × ℝ, ‖f p.2 * r p‖ ^ 2 ∂μP ≤ T * B ^ 2 * ‖f‖ ^ 2 := hmono
      _ = (Real.sqrt T * B * ‖f‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hT]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

theorem spatialMulWeightL_ae {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (f : SpatialL2 l) :
    (spatialMulWeightL hT hl hr f : ℝ × ℝ → ℝ) =ᵐ[
        (volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))]
      fun p : ℝ × ℝ ↦ f p.2 * r p := by
  change ((spatialMulWeight_memLp hT hl hr f).toLp _ : ℝ × ℝ → ℝ) =ᵐ[_] _
  exact (spatialMulWeight_memLp hT hl hr f).coeFn_toLp

/-- Embedding `f ↦ (f(x) r(t, x), 0)` of spatial sources `L²(0, l)` into `𝕃²_T` for
`\eqref{1deq1to4}`. -/
def spatialForceToL2T {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) : SpatialL2 l →L[ℝ] L2TSpace T l :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkL2T (spatialMulWeightL hT hl hr f) 0
      map_add' := fun f₁ f₂ ↦ by apply l2TSpace_ext <;> simp
      map_smul' := fun c f ↦ by apply l2TSpace_ext <;> simp }
    ‖spatialMulWeightL hT hl hr‖ fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hnorm : ‖mkL2T (spatialMulWeightL hT hl hr f) (0 : TimeL2 T)‖ =
          ‖spatialMulWeightL hT hl hr f‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (mkL2T (spatialMulWeightL hT hl hr f) (0 : TimeL2 T))),
          l2TSpace_norm_sq_eq]
        simp [Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm]
      exact (spatialMulWeightL hT hl hr).le_opNorm f

@[simp]
theorem l2TFst_spatialForceToL2T {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (f : SpatialL2 l) :
    l2TFst (spatialForceToL2T hT hl hr f) = spatialMulWeightL hT hl hr f := by
  rw [spatialForceToL2T, LinearMap.mkContinuous_apply]
  exact l2TFst_mkL2T (spatialMulWeightL hT hl hr f) 0

@[simp]
theorem l2TSnd_spatialForceToL2T {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (f : SpatialL2 l) :
    l2TSnd (spatialForceToL2T hT hl hr f) = 0 := by
  rw [spatialForceToL2T, LinearMap.mkContinuous_apply]
  exact l2TSnd_mkL2T (spatialMulWeightL hT hl hr f) 0

/-- Linear input-output operator `Ψ_s : L²(0, l) →L[ℝ] 𝕃²` for the separated source
`f(x) r(t, x)` with zero initial data. -/
def spatialPsiLin {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) : SpatialL2 l →L[ℝ] L2Space l :=
  (psiLin hT hl).comp (spatialForceToL2T hT hl hr)

@[simp]
theorem spatialPsiLin_apply {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (f : SpatialL2 l) :
    spatialPsiLin hT hl hr f = psiLin hT hl (spatialForceToL2T hT hl hr f) := by
  rw [spatialPsiLin, ContinuousLinearMap.comp_apply]

/-- Full affine input-output operator `Ψ(f) = Y(T, ·, f) ∈ 𝕃²` solving `\eqref{1deq1to4}` with
initial data `Y₀ ∈ ℋ_{en}`. -/
def spatialPsiFull (T : ℝ) {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (f : SpatialL2 l) : L2Space l :=
  psiFull T hl Y₀ (spatialForceToL2T hT hl hr f)

theorem spatialPsiFull_def (T : ℝ) {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (f : SpatialL2 l) :
    spatialPsiFull T hl hT hr Y₀ f = psiFull T hl Y₀ (spatialForceToL2T hT hl hr f) := by
  rw [spatialPsiFull]

theorem spatialPsiFull_eq_add_spatialPsiLin {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (f : SpatialL2 l) :
    spatialPsiFull T hl hT hr Y₀ f =
      h1ToL2L hl (hEnFst (waveGroup hl T Y₀)) + spatialPsiLin hT hl hr f := by
  rw [spatialPsiFull_def, psiFull_eq_add_psiLin hT hl Y₀, spatialPsiLin_apply]

theorem isCompactOperator_spatialPsiLin {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) :
    IsCompactOperator (spatialPsiLin hT hl hr) :=
  (isCompactOperator_psiLin hT hl).comp_clm (spatialForceToL2T hT hl hr)

theorem isCompactOperator_spatialPsiFull {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) :
    IsCompactOperator (spatialPsiFull T hl hT hr Y₀) :=
  (isCompactOperator_psiFull hT hl Y₀).comp_clm (spatialForceToL2T hT hl hr)

/-! ### 2. Tikhonov functional `J_ε(f)`, adjoint `\eqref{1daeq1to4}`, and gradient `\eqref{1dj'}` -/

/-- Tikhonov functional `J_ε(f) = ½ ‖Y(T, ·, f) - Y_T^δ‖²_{𝕃²} + (ε/2) ‖f‖²_{L²(0, l)}`
from Section 5 (L558–L559). -/
def spatialJEps (T : ℝ) {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f : SpatialL2 l) : ℝ :=
  (1 / 2 : ℝ) * ‖spatialPsiFull T hl hT hr Y₀ f - YTd‖ ^ 2 + (ε / 2) * ‖f‖ ^ 2

theorem spatialJEps_def (T : ℝ) {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f : SpatialL2 l) :
    spatialJEps T hl hT hr Y₀ YTd ε f =
      (1 / 2 : ℝ) * ‖spatialPsiFull T hl hT hr Y₀ f - YTd‖ ^ 2 + (ε / 2) * ‖f‖ ^ 2 := by
  rw [spatialJEps]

/-- Exact expanded sum of bulk + left + right + regularization terms for `J_ε(f)` (L559). -/
theorem spatialJEps_eq (T : ℝ) {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f : SpatialL2 l) :
    spatialJEps T hl hT hr Y₀ YTd ε f =
      (1 / 2 : ℝ) *
        (‖l2Bulk (spatialPsiFull T hl hT hr Y₀ f) - l2Bulk YTd‖ ^ 2 +
          (l2Left (spatialPsiFull T hl hT hr Y₀ f) - l2Left YTd) ^ 2 +
          (l2Right (spatialPsiFull T hl hT hr Y₀ f) - l2Right YTd) ^ 2 +
          ε * ‖f‖ ^ 2) := by
  rw [spatialJEps_def, l2Space_norm_sq_eq (spatialPsiFull T hl hT hr Y₀ f - YTd),
    l2Bulk_sub, l2Left_sub, l2Right_sub]
  ring

/-- Link between `spatialJEps` and `costJEps` on the ambient space `𝕃²_T`: they coincide whenever
`‖spatialForceToL2T ... f‖ = ‖f‖` (for instance `T = 1` and `r = 1`). -/
theorem spatialJEps_eq_costJEps_of_norm_eq (T : ℝ) {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hT : 0 ≤ T) (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l)
    (ε : ℝ) {f : SpatialL2 l} (hnorm : ‖spatialForceToL2T hT hl hr f‖ = ‖f‖) :
    spatialJEps T hl hT hr Y₀ YTd ε f =
      costJEps T hl Y₀ YTd ε (spatialForceToL2T hT hl hr f) := by
  rw [spatialJEps_def, costJEps_def, costJ_def, spatialPsiFull_def, hnorm]

/-- Backward mild solution `\Phi(t)` of the spatial-source adjoint system `\eqref{1daeq1to4}`. -/
def spatialAdjointState (T : ℝ) {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l)
    (f : SpatialL2 l) (t : ℝ) : HEn hl :=
  adjointState T hl Y₀ YTd (spatialForceToL2T hT hl hr f) t

/-- Riesz gradient `J_ε'(f) ∈ L²(0, l)` of `spatialJEps`. -/
def spatialJEpsGrad {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f : SpatialL2 l) : SpatialL2 l :=
  (spatialForceToL2T hT hl hr).adjoint (gradJ hT hl Y₀ YTd (spatialForceToL2T hT hl hr f)) + ε • f

theorem spatialJEpsGrad_def {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f : SpatialL2 l) :
    spatialJEpsGrad hT hl hr Y₀ YTd ε f =
      (spatialForceToL2T hT hl hr).adjoint
        (gradJ hT hl Y₀ YTd (spatialForceToL2T hT hl hr f)) + ε • f := by
  rw [spatialJEpsGrad]

/-- Fréchet gradient of `spatialJEps` is `spatialJEpsGrad`. -/
theorem hasGradientAt_spatialJEps {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f : SpatialL2 l) :
    HasGradientAt (spatialJEps T hl hT hr Y₀ YTd ε) (spatialJEpsGrad hT hl hr Y₀ YTd ε f) f := by
  let S := spatialForceToL2T hT hl hr
  have hcost : HasFDerivAt (fun g ↦ costJ T hl Y₀ YTd (S g))
      ((innerSL ℝ (gradJ hT hl Y₀ YTd (S f))).comp S) f :=
    (hasFDerivAt_costJ hT hl Y₀ YTd (S f)).comp f S.hasFDerivAt
  have h1 : HasFDerivAt (fun g ↦ costJ T hl Y₀ YTd (S g))
      (innerSL ℝ (S.adjoint (gradJ hT hl Y₀ YTd (S f)))) f := by
    rwa [ContinuousLinearMap.innerSL_apply_comp] at hcost
  have h2 : HasFDerivAt (fun g : SpatialL2 l ↦ (ε / 2) * ‖g‖ ^ 2) (innerSL ℝ (ε • f)) f := by
    have hs := (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt f).const_mul ε
    have hfun : (fun g : SpatialL2 l ↦ ε * (‖g‖ ^ 2 / 2)) = fun g ↦ (ε / 2) * ‖g‖ ^ 2 := by
      ext g; ring
    have hd : ε • innerSL ℝ (id f) = innerSL ℝ (ε • f) := by
      ext v
      simp only [smul_apply, id_eq, innerSL_apply_apply, smul_eq_mul,
        inner_smul_left, RCLike.conj_to_real]
    rw [hfun, hd] at hs
    exact hs
  have heq : spatialJEps T hl hT hr Y₀ YTd ε =
      fun g ↦ costJ T hl Y₀ YTd (S g) + (ε / 2) * ‖g‖ ^ 2 := by
    ext g
    rw [spatialJEps_def, spatialPsiFull_def, costJ_def]
  have hd_sum : innerSL ℝ (S.adjoint (gradJ hT hl Y₀ YTd (S f))) + innerSL ℝ (ε • f) =
      innerSL ℝ (spatialJEpsGrad hT hl hr Y₀ YTd ε f) := by
    ext v
    simp only [add_apply, innerSL_apply_apply, spatialJEpsGrad_def, S, inner_add_left]
  rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL,
    heq, ← hd_sum]
  exact h1.add h2

/-- Explicit formula `\eqref{1dj'}`:
`J_ε'(f)(x) = ∫_0^T φ(t, x, f) r(t, x) dt + ε f(x)` for a.e. `x ∈ (0, l)`. -/
theorem spatialJEpsGrad_ae_eq {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f : SpatialL2 l) :
    (spatialJEpsGrad hT hl hr Y₀ YTd ε f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 l)]
      fun x ↦
        (∫ t in Ioo 0 T,
          W1p.intervalRepresentativeL hl
            (h1ToW1pL hl (hEnFst (spatialAdjointState T hl hT hr Y₀ YTd f t)))
            (projIcc 0 l hl.le x) * r (t, x)) + ε * f x := by
  let μT := volume.restrict (Ioo 0 T)
  let μL := volume.restrict (Ioo 0 l)
  let μP := μT.prod μL
  have : IsFiniteMeasure μT := isFiniteMeasure_Ioo_ncg 0 T
  have : IsFiniteMeasure μL := isFiniteMeasure_Ioo_ncg 0 l
  have : SFinite μT := sfinite_time_ncg T
  have : SFinite μL := sfinite_spatial_ncg l
  let φ : ℝ → H1Space hl := fun τ ↦ hEnFst (spatialAdjointState T hl hT hr Y₀ YTd f τ)
  have hφ_cont : Continuous φ :=
    continuous_adjointState_fst T hl Y₀ YTd (spatialForceToL2T hT hl hr f)
  let φRep : ℝ × ℝ → ℝ := fun p ↦
    W1p.intervalRepresentativeL hl (h1ToW1pL hl (φ (projIcc 0 T hT p.1))) (projIcc 0 l hl.le p.2)
  have hφRep_cont : Continuous φRep := by
    have hu_proj : Continuous fun t : ℝ ↦ φ (projIcc 0 T hT t) :=
      hφ_cont.comp (continuous_subtype_val.comp continuous_projIcc)
    have hmap : Continuous fun t : ℝ ↦
        W1p.intervalRepresentativeL hl (h1ToW1pL hl (φ (projIcc 0 T hT t))) :=
      (W1p.intervalRepresentativeL hl).continuous.comp ((h1ToW1pL hl).continuous.comp hu_proj)
    have hprojL : Continuous (projIcc 0 l hl.le) := continuous_projIcc
    exact continuous_eval.comp ((hmap.comp continuous_fst).prodMk (hprojL.comp continuous_snd))
  let rExt : ℝ × ℝ → ℝ := fun p ↦ r (projIcc 0 T hT p.1, projIcc 0 l hl.le p.2)
  have hrExt_cont : Continuous rExt := by
    have hp : Continuous fun p : ℝ × ℝ ↦
        ((projIcc 0 T hT p.1 : ℝ), (projIcc 0 l hl.le p.2 : ℝ)) :=
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    exact hr.comp_continuous hp fun p ↦ ⟨(projIcc 0 T hT p.1).2, (projIcc 0 l hl.le p.2).2⟩
  obtain ⟨Bφ, hBφ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hφRep_cont.continuousOn
  obtain ⟨Br, hBr⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hr
  let C : ℝ := max Bφ 0 * max Br 0
  have hC : 0 ≤ C := by positivity
  have hae_P : ∀ᵐ p : ℝ × ℝ ∂μP, p ∈ Ioo 0 T ×ˢ Ioo 0 l := by
    dsimp only [μP, μT, μL]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hprod_cont : Continuous fun p : ℝ × ℝ ↦ φRep p * rExt p := hφRep_cont.mul hrExt_cont
  have hprod_bd : ∀ p ∈ Icc 0 T ×ˢ Icc 0 l, ‖φRep p * rExt p‖ ≤ C := fun p hp ↦ by
    have h1 : ‖φRep p‖ ≤ max Bφ 0 := (hBφ p hp).trans (le_max_left _ 0)
    have h2 : ‖rExt p‖ ≤ max Br 0 := by
      simpa only [rExt, projIcc_of_mem hT hp.1, projIcc_of_mem hl.le hp.2] using
        (hBr p hp).trans (le_max_left _ 0)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  let gFun : ℝ → ℝ := fun x ↦ ∫ t in Ioo 0 T, φRep (t, x) * rExt (t, x)
  have hg_mem : MemLp gFun 2 μL := by
    have h_int_prod : Integrable (fun p : ℝ × ℝ ↦ φRep p * rExt p) μP := by
      have : IsFiniteMeasure μP := ⟨lt_top_iff_ne_top.mpr (prod_measure_ne_top_ncg T l)⟩
      refine (MemLp.of_bound hprod_cont.aestronglyMeasurable C ?_).integrable one_le_two
      filter_upwards [hae_P] with p hp
      exact hprod_bd p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
    have hg_meas : AEStronglyMeasurable gFun μL :=
      h_int_prod.integral_prod_right.aestronglyMeasurable
    refine MemLp.of_bound hg_meas (T * C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h_bd_x : ∀ t ∈ Ioo 0 T, ‖φRep (t, x) * rExt (t, x)‖ ≤ C := fun t ht ↦
      hprod_bd (t, x) ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hx⟩
    have h_int_x : Integrable (fun t ↦ φRep (t, x) * rExt (t, x)) μT := by
      refine (MemLp.of_bound
        (hprod_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        C ?_).integrable one_le_two
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact h_bd_x t ht
    calc ‖gFun x‖
        ≤ ∫ t in Ioo 0 T, ‖φRep (t, x) * rExt (t, x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioo 0 T, C := setIntegral_mono_on h_int_x.norm
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo h_bd_x
      _ = T * C := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal hT, smul_eq_mul]
  let gLp : SpatialL2 l := hg_mem.toLp gFun
  have hadj_eq : (spatialForceToL2T hT hl hr).adjoint
      (gradJ hT hl Y₀ YTd (spatialForceToL2T hT hl hr f)) = gLp := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, gradJ_eq_adjointControl,
      inner_adjointControl_eq_bulk_add_bdry, l2TSnd_spatialForceToL2T]
    have hbdry0 : ∫ t in Ioo 0 T,
        h1Left (adjointState T hl Y₀ YTd (spatialForceToL2T hT hl hr f) t |> hEnFst) *
        (0 : TimeL2 T) t = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 μT] with t ht
      rw [ht, Pi.zero_apply, mul_zero]
    rw [hbdry0, add_zero]
    have hv_prod : Integrable (fun p : ℝ × ℝ ↦ φRep p * rExt p * v p.2) μP := by
      have hv_mem : MemLp (fun p : ℝ × ℝ ↦ v p.2) 2 μP := (Lp.memLp v).comp_snd μT
      have hpr_mem : MemLp (fun p : ℝ × ℝ ↦ φRep p * rExt p) 2 μP := by
        have : IsFiniteMeasure μP := ⟨lt_top_iff_ne_top.mpr (prod_measure_ne_top_ncg T l)⟩
        refine MemLp.of_bound hprod_cont.aestronglyMeasurable C ?_
        filter_upwards [hae_P] with p hp
        exact hprod_bd p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
      exact hpr_mem.integrable_mul hv_mem
    have h_lhs : ∫ t in Ioo 0 T,
        ⟪W1p.value (h1ToW1pL hl (φ t)),
          bulkTimeSlice (l2TFst (spatialForceToL2T hT hl hr v)) t⟫_ℝ =
        ∫ z : ℝ × ℝ, φRep z * rExt z * v z.2 ∂μP := by
      rw [integral_prod _ hv_prod]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        bulkTimeSlice_ae (l2TFst (spatialForceToL2T hT hl hr v)),
        Measure.ae_ae_of_ae_prod (spatialMulWeightL_ae hT hl hr v)] with t ht hslice hmul
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hval := W1p.value_ae_eq_intervalRepresentativeL hl (h1ToW1pL hl (φ t))
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hslice, hmul, hval] with x hx hsl hm hvx
      have hpt : projIcc 0 T hT t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
        projIcc_of_mem hT (Ioo_subset_Icc_self ht)
      have hpx : projIcc 0 l hl.le x = ⟨x, Ioo_subset_Icc_self hx⟩ :=
        projIcc_of_mem hl.le (Ioo_subset_Icc_self hx)
      have hsl' : bulkTimeSlice (l2TFst (spatialForceToL2T hT hl hr v)) t x =
          l2TFst (spatialForceToL2T hT hl hr v) (t, x) := hsl
      have hm' : l2TFst (spatialForceToL2T hT hl hr v) (t, x) = v x * r (t, x) := by
        rw [l2TFst_spatialForceToL2T]; exact hm
      have hr_eq : rExt (t, x) = r (t, x) := by simp only [rExt, hpt, hpx]
      have hφ_eq : φRep (t, x) = W1p.value (h1ToW1pL hl (φ t)) x := by
        dsimp only [φRep]
        rw [hpt, hvx]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hsl', hm', hr_eq, hφ_eq]
      ring
    have h_rhs : ∫ z : ℝ × ℝ, φRep z * rExt z * v z.2 ∂μP = ⟪gLp, v⟫_ℝ := by
      rw [integral_prod_symm _ hv_prod]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial, integral_mul_const]
      rw [hx]
      exact mul_comm (gFun x) (v x)
    exact h_lhs.trans h_rhs
  have hgrad_eq : spatialJEpsGrad hT hl hr Y₀ YTd ε f = gLp + ε • f := by
    rw [spatialJEpsGrad_def, hadj_eq]
  have hae_sum : (spatialJEpsGrad hT hl hr Y₀ YTd ε f : ℝ → ℝ) =ᵐ[μL]
      fun x ↦ gFun x + ε * f x := by
    rw [hgrad_eq]
    filter_upwards [Lp.coeFn_add gLp (ε • f), hg_mem.coeFn_toLp, Lp.coeFn_smul ε f]
      with x hxadd hxg hxsm
    rw [hxadd, Pi.add_apply, hxg, hxsm, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hae_sum, ae_restrict_mem measurableSet_Ioo] with x hx hxL
  rw [hx]
  dsimp only [gFun]
  have hint_eq : ∫ t in Ioo 0 T, φRep (t, x) * rExt (t, x) =
      ∫ t in Ioo 0 T,
        W1p.intervalRepresentativeL hl (h1ToW1pL hl (φ t)) (projIcc 0 l hl.le x) * r (t, x) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hpt : projIcc 0 T hT t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
      projIcc_of_mem hT (Ioo_subset_Icc_self ht)
    have hpx : projIcc 0 l hl.le x = ⟨x, Ioo_subset_Icc_self hxL⟩ :=
      projIcc_of_mem hl.le (Ioo_subset_Icc_self hxL)
    dsimp only [φRep, rExt]
    rw [hpt, hpx]
  rw [hint_eq]

/-! ### 3. Convergence and accuracy errors (`\eqref{err}`) -/

/-- Convergence error `e(k, f_k) = ‖Ψ f_k - Y_T‖²_{𝕃²}` (`\eqref{err}`, L582). -/
def convError (T : ℝ) {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YT : L2Space l)
    (fk : SpatialL2 l) : ℝ :=
  ‖spatialPsiFull T hl hT hr Y₀ fk - YT‖ ^ 2

theorem convError_def (T : ℝ) {l : ℝ} (hl : 0 < l) {r : ℝ × ℝ → ℝ} (hT : 0 ≤ T)
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YT : L2Space l)
    (fk : SpatialL2 l) :
    convError T hl hT hr Y₀ YT fk = ‖spatialPsiFull T hl hT hr Y₀ fk - YT‖ ^ 2 := by
  rw [convError]

/-- Accuracy error `E(k, f_k) = ‖f_exact - f_k‖_{L²(0, l)}` (`\eqref{err}`, L583). -/
def accError (l : ℝ) (fExact fk : SpatialL2 l) : ℝ :=
  ‖fExact - fk‖

theorem accError_def (l : ℝ) (fExact fk : SpatialL2 l) :
    accError l fExact fk = ‖fExact - fk‖ := by
  rw [accError]

/-! ### 4. Normal equation SPD operator and Conjugate Gradient Algorithm `alg1` -/

/-- Normal operator `A_ε = Ψ_s† Ψ_s + ε I : L²(0, l) →L[ℝ] L²(0, l)` for Tikhonov minimization. -/
def normalOp {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (ε : ℝ) : SpatialL2 l →L[ℝ] SpatialL2 l :=
  (spatialPsiLin hT hl hr).adjoint.comp (spatialPsiLin hT hl hr) +
    ε • ContinuousLinearMap.id ℝ (SpatialL2 l)

/-- Right-hand side `b = Ψ_s† (Y_T^δ - ι y_hom(T))` of the normal equation `A_ε f = b`. -/
def normalRhs {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) : SpatialL2 l :=
  (spatialPsiLin hT hl hr).adjoint (YTd - h1ToL2L hl (hEnFst (waveGroup hl T Y₀)))

theorem normalOp_apply {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (ε : ℝ) (f : SpatialL2 l) :
    normalOp hT hl hr ε f =
      (spatialPsiLin hT hl hr).adjoint (spatialPsiLin hT hl hr f) + ε • f := by
  rw [normalOp, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply]

theorem inner_normalOp_eq {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (ε : ℝ) (f g : SpatialL2 l) :
    ⟪f, normalOp hT hl hr ε g⟫_ℝ =
      ⟪spatialPsiLin hT hl hr f, spatialPsiLin hT hl hr g⟫_ℝ + ε * ⟪f, g⟫_ℝ := by
  rw [normalOp_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_smul_right]

theorem mul_norm_sq_le_inner_normalOp {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) {ε : ℝ} (f : SpatialL2 l) :
    ε * ‖f‖ ^ 2 ≤ ⟪f, normalOp hT hl hr ε f⟫_ℝ := by
  rw [inner_normalOp_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖spatialPsiLin hT hl hr f‖]

theorem isSPD_normalOp {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) {ε : ℝ} (hε : 0 < ε) :
    Optimization.IsSPD (normalOp hT hl hr ε) := by
  refine ⟨?_, fun f hf ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    calc ⟪(normalOp hT hl hr ε) u, v⟫_ℝ
        = ⟪v, (normalOp hT hl hr ε) u⟫_ℝ := real_inner_comm _ _
      _ = ⟪spatialPsiLin hT hl hr v, spatialPsiLin hT hl hr u⟫_ℝ + ε * ⟪v, u⟫_ℝ :=
          inner_normalOp_eq hT hl hr ε v u
      _ = ⟪spatialPsiLin hT hl hr u, spatialPsiLin hT hl hr v⟫_ℝ + ε * ⟪u, v⟫_ℝ := by
          rw [real_inner_comm (spatialPsiLin hT hl hr v), real_inner_comm v u]
      _ = ⟪u, (normalOp hT hl hr ε) v⟫_ℝ := (inner_normalOp_eq hT hl hr ε u v).symm
  · have hnorm : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    exact lt_of_lt_of_le (mul_pos hε hnorm) (mul_norm_sq_le_inner_normalOp hT hl hr f)

theorem spatialJEpsGrad_eq_normalOp_sub {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f : SpatialL2 l) :
    spatialJEpsGrad hT hl hr Y₀ YTd ε f = normalOp hT hl hr ε f - normalRhs hT hl hr Y₀ YTd := by
  apply ext_inner_right ℝ
  intro v
  have h1 : ⟪spatialJEpsGrad hT hl hr Y₀ YTd ε f, v⟫_ℝ =
      ⟪spatialPsiFull T hl hT hr Y₀ f - YTd, spatialPsiLin hT hl hr v⟫_ℝ + ε * ⟪f, v⟫_ℝ := by
    rw [spatialJEpsGrad_def, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      inner_smul_left, RCLike.conj_to_real]
    have hadj : ⟪gradJ hT hl Y₀ YTd (spatialForceToL2T hT hl hr f),
        spatialForceToL2T hT hl hr v⟫_ℝ =
        ⟪spatialPsiFull T hl hT hr Y₀ f - YTd, spatialPsiLin hT hl hr v⟫_ℝ := by
      have hid := costJ_add_sub_eq_inner_adjoint hT hl Y₀ YTd
        (spatialForceToL2T hT hl hr f) (spatialForceToL2T hT hl hr v)
      have hsq : costJ T hl Y₀ YTd (spatialForceToL2T hT hl hr f + spatialForceToL2T hT hl hr v) -
          costJ T hl Y₀ YTd (spatialForceToL2T hT hl hr f) =
          ⟪psiFull T hl Y₀ (spatialForceToL2T hT hl hr f) - YTd,
            psiLin hT hl (spatialForceToL2T hT hl hr v)⟫_ℝ +
            (1 / 2 : ℝ) * ‖psiLin hT hl (spatialForceToL2T hT hl hr v)‖ ^ 2 := by
        have hdiff : psiFull T hl Y₀
            (spatialForceToL2T hT hl hr f + spatialForceToL2T hT hl hr v) - YTd =
            (psiFull T hl Y₀ (spatialForceToL2T hT hl hr f) - YTd) +
              psiLin hT hl (spatialForceToL2T hT hl hr v) := by
          calc psiFull T hl Y₀ (spatialForceToL2T hT hl hr f + spatialForceToL2T hT hl hr v) - YTd
              = (psiFull T hl Y₀ (spatialForceToL2T hT hl hr f) - YTd) +
                  (psiFull T hl Y₀ (spatialForceToL2T hT hl hr f + spatialForceToL2T hT hl hr v) -
                    psiFull T hl Y₀ (spatialForceToL2T hT hl hr f)) := by abel
            _ = _ := by rw [psiFull_add_sub_eq_psiLin]
        rw [costJ_def, costJ_def, hdiff, norm_add_sq_real]
        ring
      rw [gradJ_eq_adjointControl, spatialPsiFull_def, spatialPsiLin_apply]
      linarith
    rw [hadj]
  have h2 : ⟪normalOp hT hl hr ε f - normalRhs hT hl hr Y₀ YTd, v⟫_ℝ =
      ⟪spatialPsiFull T hl hT hr Y₀ f - YTd, spatialPsiLin hT hl hr v⟫_ℝ + ε * ⟪f, v⟫_ℝ := by
    rw [inner_sub_left]
    have hnop : ⟪(normalOp hT hl hr ε) f, v⟫_ℝ =
        ⟪spatialPsiLin hT hl hr f, spatialPsiLin hT hl hr v⟫_ℝ + ε * ⟪f, v⟫_ℝ := by
      calc ⟪(normalOp hT hl hr ε) f, v⟫_ℝ
          = ⟪v, (normalOp hT hl hr ε) f⟫_ℝ := real_inner_comm _ _
        _ = ⟪spatialPsiLin hT hl hr v, spatialPsiLin hT hl hr f⟫_ℝ + ε * ⟪v, f⟫_ℝ :=
            inner_normalOp_eq hT hl hr ε v f
        _ = ⟪spatialPsiLin hT hl hr f, spatialPsiLin hT hl hr v⟫_ℝ + ε * ⟪f, v⟫_ℝ := by
            rw [real_inner_comm (spatialPsiLin hT hl hr v), real_inner_comm v f]
    rw [hnop, normalRhs, ContinuousLinearMap.adjoint_inner_left,
      spatialPsiFull_eq_add_spatialPsiLin hT hl hr Y₀ f]
    have hsplit : (h1ToL2L hl (hEnFst (waveGroup hl T Y₀)) + spatialPsiLin hT hl hr f) - YTd =
        spatialPsiLin hT hl hr f - (YTd - h1ToL2L hl (hEnFst (waveGroup hl T Y₀))) := by abel
    rw [hsplit, inner_sub_left, inner_sub_left, inner_sub_left]
    ring
  exact h1.trans h2.symm

theorem spatialJEps_eq_quadraticEnergy {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f : SpatialL2 l) :
    spatialJEps T hl hT hr Y₀ YTd ε f =
      Optimization.quadraticEnergy (normalOp hT hl hr ε) (normalRhs hT hl hr Y₀ YTd) f +
        (1 / 2 : ℝ) * ‖h1ToL2L hl (hEnFst (waveGroup hl T Y₀)) - YTd‖ ^ 2 := by
  let y0 := h1ToL2L hl (hEnFst (waveGroup hl T Y₀)) - YTd
  have hdiff : spatialPsiFull T hl hT hr Y₀ f - YTd = spatialPsiLin hT hl hr f + y0 := by
    rw [spatialPsiFull_eq_add_spatialPsiLin]
    dsimp only [y0]
    abel
  rw [spatialJEps_def, hdiff, norm_add_sq_real, Optimization.quadraticEnergy_def,
    inner_normalOp_eq, normalRhs, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hy : YTd - h1ToL2L hl (hEnFst (waveGroup hl T Y₀)) = -y0 := by dsimp only [y0]; abel
  rw [hy, inner_neg_right, real_inner_comm y0 (spatialPsiLin hT hl hr f)]
  ring

theorem existsUnique_isMinOn_spatialJEps {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) {ε : ℝ}
    (hε : 0 < ε) :
    ∃! fstar : SpatialL2 l,
      normalOp hT hl hr ε fstar = normalRhs hT hl hr Y₀ YTd ∧
      IsMinOn (spatialJEps T hl hT hr Y₀ YTd ε) Set.univ fstar := by
  have hspd := isSPD_normalOp hT hl hr hε
  let A := normalOp hT hl hr ε
  let b := normalRhs hT hl hr Y₀ YTd
  have hex : ∃ fstar : SpatialL2 l, A fstar = b := by
    let B : SpatialL2 l →L[ℝ] SpatialL2 l →L[ℝ] ℝ := (innerSL ℝ).bilinearComp A (.id ℝ _)
    have hB : IsCoercive B := by
      refine ⟨ε, hε, fun u ↦ ?_⟩
      change ε * ‖u‖ * ‖u‖ ≤ ⟪A u, u⟫_ℝ
      rw [real_inner_comm, mul_assoc, ← sq]
      exact mul_norm_sq_le_inner_normalOp hT hl hr u
    refine ⟨hB.continuousLinearEquivOfBilin.symm b, ext_inner_right ℝ fun v ↦ ?_⟩
    have h := hB.continuousLinearEquivOfBilin_apply (hB.continuousLinearEquivOfBilin.symm b) v
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    simpa only [B, ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply] using h.symm
  obtain ⟨fstar, hfab⟩ := hex
  have hmin : IsMinOn (spatialJEps T hl hT hr Y₀ YTd ε) Set.univ fstar := by
    intro g _
    change spatialJEps T hl hT hr Y₀ YTd ε fstar ≤ spatialJEps T hl hT hr Y₀ YTd ε g
    rw [spatialJEps_eq_quadraticEnergy, spatialJEps_eq_quadraticEnergy]
    have hqmin : Optimization.quadraticEnergy A b fstar ≤ Optimization.quadraticEnergy A b g :=
      (Optimization.isMinOn_quadraticEnergy_iff_eq hspd b fstar).mpr hfab (Set.mem_univ g)
    linarith
  refine ⟨fstar, ⟨hfab, hmin⟩, fun g ⟨hgab, _⟩ ↦ hspd.injective (hgab.trans hfab.symm)⟩

section ConjugateGradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One guarded CG step on the state triple `(x_k, r_k, p_k) ∈ H × H × H` matching Algorithm
`alg1` (`r_k = A x_k - b` represents `J_ε'(f_k)`, `x_{k+1} = x_k - α_k p_k`,
`r_{k+1} = r_k - α_k A p_k`, `γ_{k+1} = ‖r_{k+1}‖² / ‖r_k‖²`, `p_{k+1} = r_{k+1} + γ_{k+1} p_k`).
When `r = 0` (or `⟪p, A p⟫ = 0`), the iterate is frozen (`α = 0`), preserving all
orthogonality/conjugacy invariants without `0 / 0` artifacts. -/
noncomputable def cgStep (A : H →L[ℝ] H) (s : H × H × H) : H × H × H :=
  let denom := ⟪s.2.2, A s.2.2⟫_ℝ
  let alpha := if denom = 0 then 0 else ‖s.2.1‖ ^ 2 / denom
  let xNext := s.1 - alpha • s.2.2
  let rNext := s.2.1 - alpha • A s.2.2
  let gamma := if ‖s.2.1‖ ^ 2 = 0 then 0 else ‖rNext‖ ^ 2 / ‖s.2.1‖ ^ 2
  let pNext := rNext + gamma • s.2.2
  (xNext, rNext, pNext)

/-- Sequence of CG state triples `(x_k, r_k, p_k)` starting from `(x₀, A x₀ - b, A x₀ - b)`. -/
noncomputable def cgSeq (A : H →L[ℝ] H) (b x₀ : H) : ℕ → H × H × H
  | 0 => (x₀, A x₀ - b, A x₀ - b)
  | k + 1 => cgStep A (cgSeq A b x₀ k)

/-- CG iterates `x_k = (cgSeq A b x₀ k).1`. -/
noncomputable def cgF (A : H →L[ℝ] H) (b x₀ : H) (k : ℕ) : H := (cgSeq A b x₀ k).1

/-- CG gradients `r_k = A x_k - b = (cgSeq A b x₀ k).2.1`. -/
noncomputable def cgR (A : H →L[ℝ] H) (b x₀ : H) (k : ℕ) : H := (cgSeq A b x₀ k).2.1

/-- CG search directions `p_k = (cgSeq A b x₀ k).2.2`. -/
noncomputable def cgP (A : H →L[ℝ] H) (b x₀ : H) (k : ℕ) : H := (cgSeq A b x₀ k).2.2

/-- Step size `α_k = ‖r_k‖² / ⟪p_k, A p_k⟫` (`0` if `⟪p_k, A p_k⟫ = 0`). -/
noncomputable def cgAlpha (A : H →L[ℝ] H) (b x₀ : H) (k : ℕ) : ℝ :=
  let s := cgSeq A b x₀ k
  if ⟪s.2.2, A s.2.2⟫_ℝ = 0 then 0 else ‖s.2.1‖ ^ 2 / ⟪s.2.2, A s.2.2⟫_ℝ

/-- Conjugacy parameter `γ_k = ‖r_k‖² / ‖r_{k-1}‖²` for `k ≥ 1`
(`0` if `k = 0` or `r_{k-1} = 0`). -/
noncomputable def cgGamma (A : H →L[ℝ] H) (b x₀ : H) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let s := cgSeq A b x₀ k
    let rNext := s.2.1 - cgAlpha A b x₀ k • A s.2.2
    if ‖s.2.1‖ ^ 2 = 0 then 0 else ‖rNext‖ ^ 2 / ‖s.2.1‖ ^ 2

theorem cgR_eq_sub (A : H →L[ℝ] H) (b x₀ : H) (k : ℕ) :
    cgR A b x₀ k = A (cgF A b x₀ k) - b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cgR, cgF, cgSeq, cgStep]
    rw [map_sub, map_smul]
    change (cgSeq A b x₀ k).2.1 - _ = A (cgSeq A b x₀ k).1 - _ - b
    have hih : (cgSeq A b x₀ k).2.1 = A (cgSeq A b x₀ k).1 - b := ih
    rw [hih]
    abel

theorem cgF_succ (A : H →L[ℝ] H) (b x₀ : H) (k : ℕ) :
    cgF A b x₀ (k + 1) = cgF A b x₀ k - cgAlpha A b x₀ k • cgP A b x₀ k := by
  rw [cgF, cgSeq, cgStep]
  rfl

theorem cgR_succ (A : H →L[ℝ] H) (b x₀ : H) (k : ℕ) :
    cgR A b x₀ (k + 1) = cgR A b x₀ k - cgAlpha A b x₀ k • A (cgP A b x₀ k) := by
  rw [cgR, cgSeq, cgStep]
  rfl

theorem cgP_succ (A : H →L[ℝ] H) (b x₀ : H) (k : ℕ) :
    cgP A b x₀ (k + 1) = cgR A b x₀ (k + 1) + cgGamma A b x₀ (k + 1) • cgP A b x₀ k := by
  rw [cgP, cgSeq, cgStep]
  rfl

private lemma cgAlpha_eq_zero_of_cgR_eq_zero (A : H →L[ℝ] H) (b x₀ : H) {k : ℕ}
    (hr0 : cgR A b x₀ k = 0) : cgAlpha A b x₀ k = 0 := by
  dsimp only [cgAlpha]
  split_ifs
  · rfl
  · have hr' : (cgSeq A b x₀ k).2.1 = 0 := hr0
    simp [hr']

private lemma cgGamma_succ_eq_zero_of_cgR_eq_zero (A : H →L[ℝ] H) (b x₀ : H) {k : ℕ}
    (hr0 : cgR A b x₀ k = 0) : cgGamma A b x₀ (k + 1) = 0 := by
  have hr' : (cgSeq A b x₀ k).2.1 = 0 := hr0
  simp [cgGamma, hr']

private lemma cgAlpha_eq_div [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A)
    (b x₀ : H) {k : ℕ} (hpne : cgP A b x₀ k ≠ 0) :
    cgAlpha A b x₀ k = ‖cgR A b x₀ k‖ ^ 2 / ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ := by
  have hpos : 0 < ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ := hA.inner_pos hpne
  change (if ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ = 0 then 0 else
    ‖cgR A b x₀ k‖ ^ 2 / ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne'

private lemma cgGamma_succ_eq_div (A : H →L[ℝ] H) (b x₀ : H) {k : ℕ}
    (hr0 : cgR A b x₀ k ≠ 0) :
    cgGamma A b x₀ (k + 1) = ‖cgR A b x₀ (k + 1)‖ ^ 2 / ‖cgR A b x₀ k‖ ^ 2 := by
  have hnorm_ne : ‖cgR A b x₀ k‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hr0)).ne'
  change (if ‖cgR A b x₀ k‖ ^ 2 = 0 then 0 else
    ‖cgR A b x₀ (k + 1)‖ ^ 2 / ‖cgR A b x₀ k‖ ^ 2) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnorm_ne

private lemma cg_invariants_aux [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) (b x₀ : H) :
    ∀ k : ℕ,
      ⟪cgR A b x₀ k, cgP A b x₀ k⟫_ℝ = ‖cgR A b x₀ k‖ ^ 2 ∧
      (∀ j ≤ k, cgR A b x₀ j ≠ 0 → cgP A b x₀ j ≠ 0) ∧
      (∀ j < k, ⟪cgR A b x₀ k, cgR A b x₀ j⟫_ℝ = 0) ∧
      (∀ j < k, ⟪cgR A b x₀ k, cgP A b x₀ j⟫_ℝ = 0) ∧
      (∀ j < k, ⟪cgP A b x₀ k, A (cgP A b x₀ j)⟫_ℝ = 0) ∧
      (∀ j ≤ k, cgR A b x₀ j = 0 → cgR A b x₀ k = 0) := by
  intro k
  induction k with
  | zero =>
    refine ⟨real_inner_self_eq_norm_sq _, fun j hj hne ↦ ?_,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      fun j hj h0 ↦ ?_⟩
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      exact hne
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      exact h0
  | succ k ih =>
    obtain ⟨ih_rp, ih_pne, ih_rr, ih_rP, ih_pAp, ih_zero⟩ := ih
    have hrrk_prev : ⟪cgR A b x₀ (k + 1), cgR A b x₀ k⟫_ℝ = 0 := by
      rw [cgR_succ, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      by_cases hr0 : cgR A b x₀ k = 0
      · simp [hr0]
      · have hpne : cgP A b x₀ k ≠ 0 := ih_pne k le_rfl hr0
        have hpos : 0 < ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ := hA.inner_pos hpne
        have hα := cgAlpha_eq_div hA b x₀ hpne
        have hAPr : ⟪A (cgP A b x₀ k), cgR A b x₀ k⟫_ℝ = ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ := by
          rw [real_inner_comm]
          cases k with
          | zero => rfl
          | succ m =>
            have hP_prev : ⟪cgP A b x₀ (m + 1), A (cgP A b x₀ m)⟫_ℝ = 0 :=
              ih_pAp m (Nat.lt_succ_self m)
            have hsplit : cgR A b x₀ (m + 1) =
                cgP A b x₀ (m + 1) - cgGamma A b x₀ (m + 1) • cgP A b x₀ m := by
              rw [cgP_succ]; abel
            rw [hsplit, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
            have hsym_prev : ⟪cgP A b x₀ m, A (cgP A b x₀ (m + 1))⟫_ℝ = 0 := by
              rw [hA.inner_symm, real_inner_comm]; exact hP_prev
            rw [hsym_prev, mul_zero, sub_zero]
        rw [hα, hAPr, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hpos.ne', sub_self]
    have hAP_orth : ∀ j ≤ k, ⟪cgR A b x₀ (k + 1), cgP A b x₀ j⟫_ℝ = 0 := fun j hj ↦ by
      rcases lt_or_eq_of_le hj with hlt | rfl
      · have hP : ⟪A (cgP A b x₀ k), cgP A b x₀ j⟫_ℝ = 0 := by
          rw [real_inner_comm, hA.inner_symm, real_inner_comm]; exact ih_pAp j hlt
        rw [cgR_succ, inner_sub_left, inner_smul_left, RCLike.conj_to_real, ih_rP j hlt,
          hP, mul_zero, sub_zero]
      · rw [cgR_succ, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        by_cases hr0 : cgR A b x₀ j = 0
        · have hp0 := cgAlpha_eq_zero_of_cgR_eq_zero A b x₀ hr0
          rw [hr0, hp0, zero_mul, inner_zero_left, sub_zero]
        · have hpne : cgP A b x₀ j ≠ 0 := ih_pne j le_rfl hr0
          have hpos : 0 < ⟪cgP A b x₀ j, A (cgP A b x₀ j)⟫_ℝ := hA.inner_pos hpne
          have hα := cgAlpha_eq_div hA b x₀ hpne
          have hsym : ⟪A (cgP A b x₀ j), cgP A b x₀ j⟫_ℝ =
              ⟪cgP A b x₀ j, A (cgP A b x₀ j)⟫_ℝ :=
            real_inner_comm _ _
          rw [hα, hsym, div_mul_cancel₀ _ hpos.ne', ih_rp, sub_self]
    have hrr_orth : ∀ j < k + 1, ⟪cgR A b x₀ (k + 1), cgR A b x₀ j⟫_ℝ = 0 := fun j hj ↦ by
      have hjle : j ≤ k := Nat.lt_succ_iff.mp hj
      rcases lt_or_eq_of_le hjle with hlt | rfl
      · rw [cgR_succ, inner_sub_left, inner_smul_left, RCLike.conj_to_real, ih_rr j hlt]
        by_cases hr0 : cgR A b x₀ k = 0
        · rw [cgAlpha_eq_zero_of_cgR_eq_zero A b x₀ hr0, zero_mul, sub_zero]
        · have halpha_r : ⟪A (cgP A b x₀ k), cgR A b x₀ j⟫_ℝ = 0 := by
            cases j with
            | zero =>
              have h0eq : cgR A b x₀ 0 = cgP A b x₀ 0 := rfl
              rw [h0eq, real_inner_comm, hA.inner_symm, real_inner_comm]
              exact ih_pAp 0 hlt
            | succ m =>
              have hp : cgR A b x₀ (m + 1) =
                  cgP A b x₀ (m + 1) - cgGamma A b x₀ (m + 1) • cgP A b x₀ m := by
                rw [cgP_succ]; abel
              have h1 : ⟪A (cgP A b x₀ k), cgP A b x₀ (m + 1)⟫_ℝ = 0 := by
                rw [real_inner_comm, hA.inner_symm, real_inner_comm]; exact ih_pAp (m + 1) hlt
              have h2 : ⟪A (cgP A b x₀ k), cgP A b x₀ m⟫_ℝ = 0 := by
                rw [real_inner_comm, hA.inner_symm, real_inner_comm]
                exact ih_pAp m (Nat.lt_trans (Nat.lt_succ_self m) hlt)
              rw [hp, inner_sub_right, inner_smul_right, h1, h2, mul_zero, sub_zero]
          rw [halpha_r, mul_zero, sub_zero]
      · exact hrrk_prev
    have hrp_next : ⟪cgR A b x₀ (k + 1), cgP A b x₀ (k + 1)⟫_ℝ = ‖cgR A b x₀ (k + 1)‖ ^ 2 := by
      rw [cgP_succ, inner_add_right, inner_smul_right, hAP_orth k le_rfl, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    have hpAp_orth : ∀ j < k + 1, ⟪cgP A b x₀ (k + 1), A (cgP A b x₀ j)⟫_ℝ = 0 := fun j hj ↦ by
      have hjle : j ≤ k := Nat.lt_succ_iff.mp hj
      rw [cgP_succ, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      by_cases hr0 : cgR A b x₀ k = 0
      · have halpha0 := cgAlpha_eq_zero_of_cgR_eq_zero A b x₀ hr0
        have hrnext0 : cgR A b x₀ (k + 1) = 0 := by rw [cgR_succ, hr0, halpha0, zero_smul, sub_zero]
        have hgam0 := cgGamma_succ_eq_zero_of_cgR_eq_zero A b x₀ hr0
        rw [hrnext0, hgam0, zero_mul, inner_zero_left, add_zero]
      · have hpne : cgP A b x₀ k ≠ 0 := ih_pne k le_rfl hr0
        have hpos : 0 < ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ := hA.inner_pos hpne
        have hα := cgAlpha_eq_div hA b x₀ hpne
        have hrj0 : cgR A b x₀ j ≠ 0 := fun hj_zero ↦ hr0 (ih_zero j hjle hj_zero)
        have hpjne : cgP A b x₀ j ≠ 0 := ih_pne j hjle hrj0
        have hposj : 0 < ⟪cgP A b x₀ j, A (cgP A b x₀ j)⟫_ℝ := hA.inner_pos hpjne
        have hαj := cgAlpha_eq_div hA b x₀ hpjne
        have hαj_ne : cgAlpha A b x₀ j ≠ 0 := by
          rw [hαj]
          exact div_ne_zero (sq_pos_of_pos (norm_pos_iff.mpr hrj0)).ne' hposj.ne'
        have hApj : A (cgP A b x₀ j) =
            (1 / cgAlpha A b x₀ j) • (cgR A b x₀ j - cgR A b x₀ (j + 1)) := by
          rw [cgR_succ A b x₀ j]
          have hsub : cgR A b x₀ j - (cgR A b x₀ j - cgAlpha A b x₀ j • A (cgP A b x₀ j)) =
              cgAlpha A b x₀ j • A (cgP A b x₀ j) := by abel
          rw [hsub, smul_smul, one_div_mul_cancel hαj_ne, one_smul]
        rcases lt_or_eq_of_le hjle with hlt | heq
        · have hrj_orth1 : ⟪cgR A b x₀ (k + 1), cgR A b x₀ j⟫_ℝ = 0 := hrr_orth j hj
          have hrj_orth2 : ⟪cgR A b x₀ (k + 1), cgR A b x₀ (j + 1)⟫_ℝ = 0 :=
            hrr_orth (j + 1) (Nat.succ_lt_succ hlt)
          have h1 : ⟪cgR A b x₀ (k + 1), A (cgP A b x₀ j)⟫_ℝ = 0 := by
            rw [hApj, inner_smul_right, inner_sub_right, hrj_orth1, hrj_orth2, sub_zero, mul_zero]
          rw [h1, ih_pAp j hlt, mul_zero, add_zero]
        · subst heq
          have hgam := cgGamma_succ_eq_div A b x₀ hr0
          have hrk_orth : ⟪cgR A b x₀ (j + 1), cgR A b x₀ j⟫_ℝ = 0 := hrrk_prev
          have hrnext_sq : ⟪cgR A b x₀ (j + 1), cgR A b x₀ (j + 1)⟫_ℝ = ‖cgR A b x₀ (j + 1)‖ ^ 2 :=
            real_inner_self_eq_norm_sq _
          have h1 : ⟪cgR A b x₀ (j + 1), A (cgP A b x₀ j)⟫_ℝ =
              -(‖cgR A b x₀ (j + 1)‖ ^ 2 / cgAlpha A b x₀ j) := by
            rw [hApj, inner_smul_right, inner_sub_right, hrk_orth, hrnext_sq, zero_sub]
            ring
          have h2 : ⟪cgP A b x₀ j, A (cgP A b x₀ j)⟫_ℝ =
              ‖cgR A b x₀ j‖ ^ 2 / cgAlpha A b x₀ j := by
            rw [hα]
            have hnorm_ne : ‖cgR A b x₀ j‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hr0)).ne'
            field_simp [hnorm_ne, hpos.ne']
          rw [h1, h2, hgam]
          have hα_ne : cgAlpha A b x₀ j ≠ 0 := by
            rw [hα]
            exact div_ne_zero (sq_pos_of_pos (norm_pos_iff.mpr hr0)).ne' hpos.ne'
          have hnorm_ne : ‖cgR A b x₀ j‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hr0)).ne'
          field_simp [hα_ne, hnorm_ne]
          ring
    have hzero_next : ∀ j ≤ k + 1, cgR A b x₀ j = 0 → cgR A b x₀ (k + 1) = 0 := fun j hj h0 ↦ by
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact h0
      · have hrk0 : cgR A b x₀ k = 0 := ih_zero j (Nat.lt_succ_iff.mp hlt) h0
        have hα0 := cgAlpha_eq_zero_of_cgR_eq_zero A b x₀ hrk0
        rw [cgR_succ, hrk0, hα0, zero_smul, sub_zero]
    have hpne_next : ∀ j ≤ k + 1, cgR A b x₀ j ≠ 0 → cgP A b x₀ j ≠ 0 := fun j hj hne hp0 ↦ by
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have h0 : ⟪cgR A b x₀ (k + 1), cgP A b x₀ (k + 1)⟫_ℝ = 0 := by rw [hp0, inner_zero_right]
        rw [hrp_next] at h0
        exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      · exact ih_pne j (Nat.lt_succ_iff.mp hlt) hne hp0
    exact ⟨hrp_next, hpne_next, hrr_orth, fun j hj ↦ hAP_orth j (Nat.lt_succ_iff.mp hj),
      hpAp_orth, hzero_next⟩

theorem inner_cgR_cgP [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A)
    (b x₀ : H) (k : ℕ) :
    ⟪cgR A b x₀ k, cgP A b x₀ k⟫_ℝ = ‖cgR A b x₀ k‖ ^ 2 :=
  (cg_invariants_aux hA b x₀ k).1

theorem inner_cgR_cgR_eq_zero [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A)
    (b x₀ : H) {j k : ℕ} (hjk : j < k) : ⟪cgR A b x₀ k, cgR A b x₀ j⟫_ℝ = 0 :=
  (cg_invariants_aux hA b x₀ k).2.2.1 j hjk

theorem inner_cgR_cgP_eq_zero [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A)
    (b x₀ : H) {j k : ℕ} (hjk : j < k) : ⟪cgR A b x₀ k, cgP A b x₀ j⟫_ℝ = 0 :=
  (cg_invariants_aux hA b x₀ k).2.2.2.1 j hjk

theorem inner_cgP_apply_cgP_eq_zero [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A)
    (b x₀ : H) {j k : ℕ} (hjk : j < k) : ⟪cgP A b x₀ k, A (cgP A b x₀ j)⟫_ℝ = 0 :=
  (cg_invariants_aux hA b x₀ k).2.2.2.2.1 j hjk

theorem cgR_eq_zero_of_le [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A)
    (b x₀ : H) {j k : ℕ} (hjk : j ≤ k) (hj : cgR A b x₀ j = 0) : cgR A b x₀ k = 0 :=
  (cg_invariants_aux hA b x₀ k).2.2.2.2.2 j hjk hj

theorem cgP_ne_zero_of_cgR_ne_zero [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A)
    (b x₀ : H) (k : ℕ) (hk : cgR A b x₀ k ≠ 0) : cgP A b x₀ k ≠ 0 :=
  (cg_invariants_aux hA b x₀ k).2.1 k le_rfl hk

/-- Exact identification of the CG step size `α_k` in Algorithm `alg1` (L602):
`α_k = ‖J_ε'(f_k)‖² / (‖Ψ_s p_k‖² + ε ‖p_k‖²) = ‖r_k‖² / ⟪p_k, A_ε p_k⟫`. -/
theorem cgAlpha_normalOp_eq {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (f₀ : SpatialL2 l) (k : ℕ) :
    let A := normalOp hT hl hr ε
    let b := normalRhs hT hl hr Y₀ YTd
    let rk := spatialJEpsGrad hT hl hr Y₀ YTd ε (cgF A b f₀ k)
    let pk := cgP A b f₀ k
    rk = cgR A b f₀ k ∧
      cgAlpha A b f₀ k =
        if ‖spatialPsiLin hT hl hr pk‖ ^ 2 + ε * ‖pk‖ ^ 2 = 0 then 0
        else ‖rk‖ ^ 2 / (‖spatialPsiLin hT hl hr pk‖ ^ 2 + ε * ‖pk‖ ^ 2) := by
  intro A b rk pk
  have hrk : rk = cgR A b f₀ k := by
    dsimp only [rk, A, b]
    rw [spatialJEpsGrad_eq_normalOp_sub, cgR_eq_sub]
  have hden : ⟪pk, A pk⟫_ℝ = ‖spatialPsiLin hT hl hr pk‖ ^ 2 + ε * ‖pk‖ ^ 2 := by
    dsimp only [pk, A]
    rw [inner_normalOp_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  refine ⟨hrk, ?_⟩
  rw [hrk]
  change (if ⟪pk, A pk⟫_ℝ = 0 then 0 else ‖cgR A b f₀ k‖ ^ 2 / ⟪pk, A pk⟫_ℝ) = _
  rw [hden]

theorem inner_cgP_apply_cgP_le_inner_cgR [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) (b x₀ : H) (k : ℕ) :
    ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ ≤ ⟪cgR A b x₀ k, A (cgR A b x₀ k)⟫_ℝ := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    have hsplit : cgR A b x₀ (k + 1) =
        cgP A b x₀ (k + 1) - cgGamma A b x₀ (k + 1) • cgP A b x₀ k := by
      rw [cgP_succ]; abel
    have horth : ⟪cgP A b x₀ (k + 1), A (cgP A b x₀ k)⟫_ℝ = 0 :=
      inner_cgP_apply_cgP_eq_zero hA b x₀ (Nat.lt_succ_self k)
    have horth' : ⟪cgP A b x₀ k, A (cgP A b x₀ (k + 1))⟫_ℝ = 0 := by
      rw [hA.inner_symm, real_inner_comm]; exact horth
    rw [hsplit, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      RCLike.conj_to_real, horth, horth']
    simp only [mul_zero, sub_zero]
    have hnonneg : 0 ≤ cgGamma A b x₀ (k + 1) * (cgGamma A b x₀ (k + 1) *
        ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ) := by
      rw [← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) (hA.inner_nonneg _)
    linarith

theorem inner_cgP_apply_cgP_le_opNorm [CompleteSpace H] {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) (b x₀ : H) (k : ℕ) :
    ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ ≤ ‖A‖ * ‖cgR A b x₀ k‖ ^ 2 := by
  refine (inner_cgP_apply_cgP_le_inner_cgR hA b x₀ k).trans ?_
  calc ⟪cgR A b x₀ k, A (cgR A b x₀ k)⟫_ℝ
      ≤ ‖cgR A b x₀ k‖ * ‖A (cgR A b x₀ k)‖ := real_inner_le_norm _ _
    _ ≤ ‖cgR A b x₀ k‖ * (‖A‖ * ‖cgR A b x₀ k‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * ‖cgR A b x₀ k‖ ^ 2 := by ring

theorem quadraticEnergy_cgF_step [CompleteSpace H] {A : H →L[ℝ] H} (hA : Optimization.IsSPD A)
    (b x₀ : H) (k : ℕ) :
    Optimization.quadraticEnergy A b (cgF A b x₀ k) -
        Optimization.quadraticEnergy A b (cgF A b x₀ (k + 1)) =
      (1 / 2 : ℝ) * cgAlpha A b x₀ k * ‖cgR A b x₀ k‖ ^ 2 := by
  have hnext : cgF A b x₀ (k + 1) = cgF A b x₀ k + (-cgAlpha A b x₀ k) • cgP A b x₀ k := by
    rw [cgF_succ, sub_eq_add_neg, neg_smul]
  have hexp := Optimization.quadraticEnergy_add hA.isSelfAdjoint b (cgF A b x₀ k)
    ((-cgAlpha A b x₀ k) • cgP A b x₀ k)
  rw [show Optimization.linearResidual A b (cgF A b x₀ k) = -cgR A b x₀ k by
    rw [Optimization.linearResidual_def, cgR_eq_sub]; abel] at hexp
  rw [hnext, hexp, inner_neg_left, inner_smul_right, inner_cgR_cgP hA, map_smul, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  by_cases hr0 : cgR A b x₀ k = 0
  · have hα := cgAlpha_eq_zero_of_cgR_eq_zero A b x₀ hr0
    simp [hr0, hα]
  · have hpne : cgP A b x₀ k ≠ 0 := cgP_ne_zero_of_cgR_ne_zero hA b x₀ k hr0
    have hpos : 0 < ⟪cgP A b x₀ k, A (cgP A b x₀ k)⟫_ℝ := hA.inner_pos hpne
    have hα := cgAlpha_eq_div hA b x₀ hpne
    rw [hα]
    field_simp [hpos.ne']
    ring

/-- Energy contraction bound for CG whenever `ε * ‖x‖^2 ≤ ⟪x, A x⟫` and `0 < ε` (`[Nontrivial H]`):
`Φ(x_k) - Φ(x_*) ≤ (1 - ε / ‖A‖)^k * (Φ(x_0) - Φ(x_*))`. -/
theorem quadraticEnergy_cgF_sub_min_le [CompleteSpace H] [Nontrivial H] {A : H →L[ℝ] H}
    (hA : Optimization.IsSPD A) {ε : ℝ} (hε : 0 < ε) (hcoerc : ∀ x : H, ε * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ)
    {b x₀ xstar : H} (hxstar : A xstar = b) (k : ℕ) :
    Optimization.quadraticEnergy A b (cgF A b x₀ k) - Optimization.quadraticEnergy A b xstar ≤
      (1 - ε / ‖A‖) ^ k *
        (Optimization.quadraticEnergy A b x₀ - Optimization.quadraticEnergy A b xstar) := by
  have hAne : A ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    intro h0
    have hpos := hA.inner_pos hv
    rw [h0, zero_apply, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hAnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  let Δ : ℕ → ℝ := fun j ↦
    Optimization.quadraticEnergy A b (cgF A b x₀ j) - Optimization.quadraticEnergy A b xstar
  have hΔ_eq : ∀ j : ℕ, Δ j = (1 / 2 : ℝ) * ⟪cgF A b x₀ j - xstar, A (cgF A b x₀ j - xstar)⟫_ℝ :=
    fun j ↦ by
      dsimp only [Δ]
      have harg : cgF A b x₀ j = xstar + (cgF A b x₀ j - xstar) := by abel
      conv_lhs => rw [harg]
      rw [Optimization.quadraticEnergy_add hA.isSelfAdjoint b xstar (cgF A b x₀ j - xstar),
        (Optimization.linearResidual_eq_zero_iff A b xstar).mpr hxstar, inner_zero_left, sub_zero]
      ring
  have hΔ_nonneg : ∀ j ≥ 0, 0 ≤ Δ j := fun j _ ↦ by
    rw [hΔ_eq]
    exact mul_nonneg (by norm_num) (hA.inner_nonneg _)
  have hΔ_le_r : ∀ j : ℕ, 2 * ε * Δ j ≤ ‖cgR A b x₀ j‖ ^ 2 := fun j ↦ by
    let d := cgF A b x₀ j - xstar
    have hr_eq : cgR A b x₀ j = A d := by rw [cgR_eq_sub, map_sub, hxstar]
    have hco := hcoerc d
    have hcs : ⟪d, A d⟫_ℝ ≤ ‖d‖ * ‖A d‖ := real_inner_le_norm d (A d)
    have h_norm : ε * ‖d‖ ≤ ‖A d‖ := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · exact le_of_mul_le_mul_right (by linarith [hco.trans hcs]) (norm_pos_iff.mpr hd0)
    have hprod : ε * ⟪d, A d⟫_ℝ ≤ ‖cgR A b x₀ j‖ ^ 2 := by
      rw [hr_eq, sq]
      calc ε * ⟪d, A d⟫_ℝ
          ≤ ε * (‖d‖ * ‖A d‖) := mul_le_mul_of_nonneg_left hcs hε.le
        _ = (ε * ‖d‖) * ‖A d‖ := by ring
        _ ≤ ‖A d‖ * ‖A d‖ := mul_le_mul_of_nonneg_right h_norm (norm_nonneg _)
    rw [hΔ_eq]
    linarith
  have hstep : ∀ j ≥ 0, (ε / ‖A‖) * Δ j ≤ Δ j - Δ (j + 1) := fun j _ ↦ by
    have hdrop : Δ j - Δ (j + 1) = (1 / 2 : ℝ) * cgAlpha A b x₀ j * ‖cgR A b x₀ j‖ ^ 2 := by
      have h := quadraticEnergy_cgF_step hA b x₀ j
      dsimp only [Δ]
      linarith
    by_cases hr0 : cgR A b x₀ j = 0
    · have hfx : cgF A b x₀ j = xstar := by
        have hsub : A (cgF A b x₀ j - xstar) = 0 := by rw [map_sub, hxstar, ← cgR_eq_sub, hr0]
        exact sub_eq_zero.mp (hA.injective (hsub.trans (map_zero A).symm))
      have hΔ0 : Δ j = 0 := by rw [hΔ_eq, hfx, sub_self, inner_zero_left, mul_zero]
      have hα0 := cgAlpha_eq_zero_of_cgR_eq_zero A b x₀ hr0
      rw [hdrop, hr0, hα0, hΔ0]
      norm_num
    · have hpne : cgP A b x₀ j ≠ 0 := cgP_ne_zero_of_cgR_ne_zero hA b x₀ j hr0
      have hpos : 0 < ⟪cgP A b x₀ j, A (cgP A b x₀ j)⟫_ℝ := hA.inner_pos hpne
      have hα := cgAlpha_eq_div hA b x₀ hpne
      have hbd := inner_cgP_apply_cgP_le_opNorm hA b x₀ j
      have hden_ge : 1 / ‖A‖ ≤ ‖cgR A b x₀ j‖ ^ 2 / ⟪cgP A b x₀ j, A (cgP A b x₀ j)⟫_ℝ := by
        rw [div_le_div_iff₀ hAnorm_pos hpos, one_mul]
        exact hbd.trans_eq (mul_comm _ _)
      have hle_drop : (1 / (2 * ‖A‖)) * ‖cgR A b x₀ j‖ ^ 2 ≤ Δ j - Δ (j + 1) := by
        rw [hdrop, hα]
        have hm := mul_le_mul_of_nonneg_right hden_ge (sq_nonneg ‖cgR A b x₀ j‖)
        have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hlhs : (1 / 2 : ℝ) * (1 / ‖A‖ * ‖cgR A b x₀ j‖ ^ 2) =
            1 / (2 * ‖A‖) * ‖cgR A b x₀ j‖ ^ 2 := by ring
        have hrhs : (1 / 2 : ℝ) *
            (‖cgR A b x₀ j‖ ^ 2 / ⟪cgP A b x₀ j, A (cgP A b x₀ j)⟫_ℝ * ‖cgR A b x₀ j‖ ^ 2) =
            1 / 2 * (‖cgR A b x₀ j‖ ^ 2 / ⟪cgP A b x₀ j, A (cgP A b x₀ j)⟫_ℝ) *
              ‖cgR A b x₀ j‖ ^ 2 := by ring
        rw [hlhs, hrhs] at hm2
        exact hm2
      have hle_gap := mul_le_mul_of_nonneg_left (hΔ_le_r j) (by positivity : 0 ≤ 1 / (2 * ‖A‖))
      calc (ε / ‖A‖) * Δ j = (1 / (2 * ‖A‖)) * (2 * ε * Δ j) := by
            field_simp [hAnorm_pos.ne']
        _ ≤ (1 / (2 * ‖A‖)) * ‖cgR A b x₀ j‖ ^ 2 := hle_gap
        _ ≤ Δ j - Δ (j + 1) := hle_drop
  have hdesc := Optimization.linear_descent_le_pow hΔ_nonneg hstep (Nat.zero_le k)
  change Δ k ≤ (1 - ε / ‖A‖) ^ k * Δ 0 at hdesc
  have hx0 : cgF A b x₀ 0 = x₀ := rfl
  simpa only [Δ, hx0] using hdesc

/-- Strong convergence of CG iterates `cgF` to the unique Tikhonov minimizer `f_*` of `J_ε`. -/
theorem tendsto_cgF_normalOp {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) {ε : ℝ}
    (hε : 0 < ε) (f₀ fstar : SpatialL2 l)
    (hfstar : normalOp hT hl hr ε fstar = normalRhs hT hl hr Y₀ YTd) :
    Tendsto (cgF (normalOp hT hl hr ε) (normalRhs hT hl hr Y₀ YTd) f₀) atTop (𝓝 fstar) := by
  have : Nontrivial (SpatialL2 l) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) l)) := isFiniteMeasure_Ioo_ncg 0 l
    have hm : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) l)) := memLp_const 1
    refine ⟨⟨hm.toLp _, 0, fun h0 ↦ ?_⟩⟩
    have hsq : ‖hm.toLp (fun _ : ℝ ↦ (1 : ℝ))‖ ^ 2 = l := by
      rw [MemLp.norm_toLp_sq, setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hl.le]
      simp
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    linarith
  let A := normalOp hT hl hr ε
  let b := normalRhs hT hl hr Y₀ YTd
  have hA := isSPD_normalOp hT hl hr hε
  have hcoerc : ∀ x : SpatialL2 l, ε * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ :=
    mul_norm_sq_le_inner_normalOp hT hl hr
  have hAne : A ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : SpatialL2 l)
    intro h0
    have hpos : 0 < ⟪v, A v⟫_ℝ := hA.inner_pos hv
    rw [h0, zero_apply, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hAnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hratio_ge : ε / ‖A‖ ≤ 1 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : SpatialL2 l)
    have h1 := hcoerc v
    have h2 : ⟪v, A v⟫_ℝ ≤ ‖A‖ * ‖v‖ ^ 2 := by
      calc ⟪v, A v⟫_ℝ ≤ ‖v‖ * ‖A v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)
        _ = ‖A‖ * ‖v‖ ^ 2 := by ring
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hle : ε ≤ ‖A‖ := le_of_mul_le_mul_right (h1.trans h2) hv2
    exact (div_le_one hAnorm_pos).mpr hle
  have hq_nonneg : 0 ≤ 1 - ε / ‖A‖ := sub_nonneg.mpr hratio_ge
  have hq_lt_one : 1 - ε / ‖A‖ < 1 := by linarith [div_pos hε hAnorm_pos]
  have hpow : Tendsto (fun k : ℕ ↦ (1 - ε / ‖A‖) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  have hΔ_lim : Tendsto (fun k : ℕ ↦
      Optimization.quadraticEnergy A b (cgF A b f₀ k) - Optimization.quadraticEnergy A b fstar)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        simpa only [zero_mul] using hpow.mul_const
          (Optimization.quadraticEnergy A b f₀ - Optimization.quadraticEnergy A b fstar))
      (fun k ↦ ?_) (fun k ↦ quadraticEnergy_cgF_sub_min_le hA hε hcoerc hfstar k)
    have hmin : Optimization.quadraticEnergy A b fstar ≤
        Optimization.quadraticEnergy A b (cgF A b f₀ k) :=
      (Optimization.isMinOn_quadraticEnergy_iff_eq hA b fstar).mpr hfstar (Set.mem_univ _)
    linarith
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖cgF A b f₀ k - fstar‖ ^ 2) atTop (𝓝 0) := by
    have hbound : ∀ k : ℕ, ‖cgF A b f₀ k - fstar‖ ^ 2 ≤ (2 / ε) *
        (Optimization.quadraticEnergy A b (cgF A b f₀ k) -
          Optimization.quadraticEnergy A b fstar) :=
      fun k ↦ by
        have harg : cgF A b f₀ k = fstar + (cgF A b f₀ k - fstar) := by abel
        have hdiff : Optimization.quadraticEnergy A b (cgF A b f₀ k) -
            Optimization.quadraticEnergy A b fstar =
            (1 / 2 : ℝ) * ⟪cgF A b f₀ k - fstar, A (cgF A b f₀ k - fstar)⟫_ℝ := by
          conv_lhs => rw [harg]
          rw [Optimization.quadraticEnergy_add hA.isSelfAdjoint b fstar (cgF A b f₀ k - fstar),
            (Optimization.linearResidual_eq_zero_iff A b fstar).mpr hfstar, inner_zero_left,
            sub_zero]
          ring
        rw [hdiff]
        have hco := hcoerc (cgF A b f₀ k - fstar)
        have hm := mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ 1 / ε)
        field_simp [hε.ne'] at hm ⊢
        linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using tendsto_const_nhds.mul hΔ_lim)
      (fun k ↦ sq_nonneg _) hbound
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_lim (δ ^ 2) (sq_pos_of_pos hδ)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_bd := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk_bd
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le hk_bd

/-- Convergence of the convergence error `e(k, f_k)` along CG iterates to `‖Ψ f_* - Y_T‖²`. -/
theorem tendsto_convError_cgF {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd YT : L2Space l) {ε : ℝ}
    (hε : 0 < ε) (f₀ fstar : SpatialL2 l)
    (hfstar : normalOp hT hl hr ε fstar = normalRhs hT hl hr Y₀ YTd) :
    Tendsto (fun k ↦ convError T hl hT hr Y₀ YT
        (cgF (normalOp hT hl hr ε) (normalRhs hT hl hr Y₀ YTd) f₀ k))
      atTop (𝓝 (convError T hl hT hr Y₀ YT fstar)) := by
  have hlim := tendsto_cgF_normalOp hT hl hr Y₀ YTd hε f₀ fstar hfstar
  have hcont : Continuous (fun f : SpatialL2 l ↦ convError T hl hT hr Y₀ YT f) := by
    have hpsi : Continuous (spatialPsiFull T hl hT hr Y₀) :=
      (continuous_psiFull hT hl Y₀).comp (spatialForceToL2T hT hl hr).continuous
    exact ((hpsi.sub continuous_const).norm.pow 2)
  exact (hcont.tendsto fstar).comp hlim

/-- Convergence of the accuracy error `E(k, f_k)` along CG iterates to `‖f_exact - f_*‖`. -/
theorem tendsto_accError_cgF {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l) {r : ℝ × ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 T ×ˢ Icc 0 l)) (Y₀ : HEn hl) (YTd : L2Space l) {ε : ℝ}
    (hε : 0 < ε) (f₀ fExact fstar : SpatialL2 l)
    (hfstar : normalOp hT hl hr ε fstar = normalRhs hT hl hr Y₀ YTd) :
    Tendsto (fun k ↦ accError l fExact
        (cgF (normalOp hT hl hr ε) (normalRhs hT hl hr Y₀ YTd) f₀ k))
      atTop (𝓝 (accError l fExact fstar)) := by
  have hlim := tendsto_cgF_normalOp hT hl hr Y₀ YTd hε f₀ fstar hfstar
  have hcont : Continuous (fun f : SpatialL2 l ↦ accError l fExact f) :=
    (continuous_const.sub continuous_id).norm
  exact (hcont.tendsto fstar).comp hlim

end ConjugateGradient

/-! ### 5. Exact source terms of Examples 1–3 (`L611–L686`) -/

/-- Constant weight `r(t, x) = 1` used in Examples 1–3 (`L592`). -/
def constOneWeight : ℝ × ℝ → ℝ := fun _ ↦ 1

theorem continuousOn_constOneWeight (T l : ℝ) :
    ContinuousOn constOneWeight (Icc 0 T ×ˢ Icc 0 l) :=
  continuousOn_const

private lemma memLp_of_continuous_ncg (f : ℝ → ℝ) (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo_ncg 0 1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hB x (Ioo_subset_Icc_self hx)

private def ex1Fn : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (Real.sin (Real.pi * x) + Real.sqrt x)

private lemma continuous_ex1Fn : Continuous ex1Fn :=
  continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).add
    continuous_id.sqrt)

private def ex2Fn : ℝ → ℝ := fun x ↦ 2 * Real.pi * x ^ 2 * (1 - x)

private lemma continuous_ex2Fn : Continuous ex2Fn :=
  (continuous_const.mul (continuous_id.pow 2)).mul (continuous_const.sub continuous_id)

private def ex3Fn : ℝ → ℝ :=
  fun x ↦ (1 / 4 : ℝ) * (Real.arctan (x / Real.pi) - Real.sin (2 * Real.pi * x)) + (1 / 2 : ℝ)

private lemma continuous_ex3Fn : Continuous ex3Fn :=
  (continuous_const.mul ((Real.continuous_arctan.comp (continuous_id.div_const Real.pi)).sub
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).add continuous_const

/-- Exact spatial source term of Example 1 (`L612`):
`f(x) = (1 / 2) (sin(π x) + √x)` on `(0, 1)`. -/
def ex1Source : SpatialL2 1 :=
  (memLp_of_continuous_ncg ex1Fn continuous_ex1Fn).toLp ex1Fn

theorem ex1Source_ae :
    (ex1Source : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (1 / 2 : ℝ) * (Real.sin (Real.pi * x) + Real.sqrt x) :=
  (memLp_of_continuous_ncg ex1Fn continuous_ex1Fn).coeFn_toLp

/-- Exact spatial source term of Example 2 (`L637`): `f(x) = 2 π x² (1 - x)` on `(0, 1)`. -/
def ex2Source : SpatialL2 1 :=
  (memLp_of_continuous_ncg ex2Fn continuous_ex2Fn).toLp ex2Fn

theorem ex2Source_ae :
    (ex2Source : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ 2 * Real.pi * x ^ 2 * (1 - x) :=
  (memLp_of_continuous_ncg ex2Fn continuous_ex2Fn).coeFn_toLp

/-- Exact spatial source term of Example 3 (`L662`):
`f(x) = (1 / 4) (arctan(x / π) - sin(2 π x)) + 1 / 2` on `(0, 1)`. -/
def ex3Source : SpatialL2 1 :=
  (memLp_of_continuous_ncg ex3Fn continuous_ex3Fn).toLp ex3Fn

theorem ex3Source_ae :
    (ex3Source : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ (1 / 4 : ℝ) * (Real.arctan (x / Real.pi) - Real.sin (2 * Real.pi * x)) +
        (1 / 2 : ℝ) :=
  (memLp_of_continuous_ncg ex3Fn continuous_ex3Fn).coeFn_toLp

/-- Joint instantiation witness on `T = 2, l = 1, Y₀ = 0, r = 1, ε = 10⁻⁸, f₀ = 0`: for each of
Examples 1–3 (`ex1Source`, `ex2Source`, `ex3Source`), with noiseless target data `YTd = Ψ f_exact`,
there exists a unique Tikhonov minimizer `f_*` to which the CG Algorithm `alg1` iterates converge
strongly in `L²(0, 1)`, and both `convError` and `accError` converge along the iterates. -/
theorem cg_examples_noiseless_converge :
    let hT : (0 : ℝ) ≤ 2 := by norm_num
    let hl : (0 : ℝ) < 1 := zero_lt_one
    let hr := continuousOn_constOneWeight 2 1
    let ε : ℝ := (10 : ℝ) ^ (-8 : ℤ)
    ∀ fExact ∈ ({ex1Source, ex2Source, ex3Source} : Set (SpatialL2 1)),
      let YTd := spatialPsiFull 2 hl hT hr 0 fExact
      ∃! fstar : SpatialL2 1,
        normalOp hT hl hr ε fstar = normalRhs hT hl hr 0 YTd ∧
        Tendsto (cgF (normalOp hT hl hr ε) (normalRhs hT hl hr 0 YTd) 0) atTop (𝓝 fstar) ∧
        Tendsto (fun k ↦ convError 2 hl hT hr 0 YTd
          (cgF (normalOp hT hl hr ε) (normalRhs hT hl hr 0 YTd) 0 k))
          atTop (𝓝 (convError 2 hl hT hr 0 YTd fstar)) ∧
        Tendsto (fun k ↦ accError 1 fExact
          (cgF (normalOp hT hl hr ε) (normalRhs hT hl hr 0 YTd) 0 k))
          atTop (𝓝 (accError 1 fExact fstar)) := by
  intro hT hl hr ε fExact _
  have hε : 0 < ε := by positivity
  let YTd := spatialPsiFull 2 hl hT hr 0 fExact
  obtain ⟨fstar, ⟨hf_eq, _⟩, hf_uniq⟩ :=
    existsUnique_isMinOn_spatialJEps hT hl hr 0 YTd hε
  refine ⟨fstar, ⟨hf_eq,
    tendsto_cgF_normalOp hT hl hr 0 YTd hε 0 fstar hf_eq,
    tendsto_convError_cgF hT hl hr 0 YTd YTd hε 0 fstar hf_eq,
    tendsto_accError_cgF hT hl hr 0 YTd hε 0 fExact fstar hf_eq⟩,
    fun g ⟨hg_eq, _⟩ ↦ hf_uniq g ⟨hg_eq, fun x _ ↦ by
      change spatialJEps 2 hl hT hr 0 YTd ε g ≤ spatialJEps 2 hl hT hr 0 YTd ε x
      rw [spatialJEps_eq_quadraticEnergy, spatialJEps_eq_quadraticEnergy]
      have hg_eq' : normalOp hT hl hr ε g = normalRhs hT hl hr 0 YTd := hg_eq
      have hmin : Optimization.quadraticEnergy (normalOp hT hl hr ε) (normalRhs hT hl hr 0 YTd) g ≤
          Optimization.quadraticEnergy (normalOp hT hl hr ε) (normalRhs hT hl hr 0 YTd) x :=
        (Optimization.isMinOn_quadraticEnergy_iff_eq
          (isSPD_normalOp hT hl hr hε) (normalRhs hT hl hr 0 YTd) g).mpr hg_eq' (Set.mem_univ x)
      exact add_le_add hmin le_rfl⟩⟩

end Papers.arxiv_2201_00580

end
