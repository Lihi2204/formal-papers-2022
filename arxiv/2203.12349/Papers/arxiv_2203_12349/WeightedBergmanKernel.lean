module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12349.WeightedBergman

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Möbius Action, Reproducing Kernels, Decay, and $A^2_\alpha$ Parseval

Formalizes the Möbius group action, normalized reproducing kernels, sharp point-evaluation bound,
uniform boundary decay, and $A^2_\alpha$ Parseval identity of Sections 1 and 5 of Aleksei Kulikov,
*Functionals with extrema at reproducing kernels* (`arXiv:2203.12349`):

1. **Möbius action and reproducing kernels**: `WeightedBergman.moebiusAct` (isometric on
   $A^p_\alpha$ and equidistributed on weighted superlevel sets) and `WeightedBergman.reproKernel`
   (normalized reproducing kernels of norm `1`).
2. **Sharp point bound and boundary decay**: `WeightedBergman.weightedBergman_point_bound`
   (`\eqref{pointh}`) and `WeightedBergman.tendsto_weightedBergman_weight_zero` (uniform decay to
   `0` as `‖z‖ → 1⁻`).
3. **$A^2_\alpha$ Parseval identity and negative membership witness**:
   `WeightedBergman.hasSum_norm_sq_weightedBergman_two` and
   `WeightedBergman.not_integrable_one_sub_inv_weightedBergmanMeasure`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349».WeightedBergman`:

* `moebiusAct`, `norm_moebiusAct_rpow_mul_weight`, `norm_moebiusAct`,
  `hypMeasure_superlevel_moebiusAct`
* `reproKernel`, `norm_reproKernel`
* `weightedBergman_point_bound`, `tendsto_weightedBergman_weight_zero`
* `hasSum_norm_sq_weightedBergman_two`, `not_integrable_one_sub_inv_weightedBergmanMeasure`

## Source correspondence

* `main.tex` (`arXiv:2203.12349`):
  - Lines 207--215 (`\eqref{pointh}` and boundary decay):
    `WeightedBergman.weightedBergman_point_bound`,
    `WeightedBergman.tendsto_weightedBergman_weight_zero`.
  - Lines 247--251: `WeightedBergman.moebiusAct`, `WeightedBergman.norm_moebiusAct`,
    `WeightedBergman.hypMeasure_superlevel_moebiusAct`, `WeightedBergman.reproKernel`,
    `WeightedBergman.norm_reproKernel`.
  - Line 419: `WeightedBergman.hasSum_norm_sq_weightedBergman_two`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2203_12349

namespace WeightedBergman

/-! ### 1. Möbius Action and Reproducing Kernels -/

section MoebiusAction

private lemma one_sub_mul_mem_slitPlane {w z : ℂ} (hw : ‖w‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - w * z ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have hmul : ‖w * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [_root_.norm_nonneg w, _root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hre := Complex.re_le_norm (w * z)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma one_sub_mul_ne_zero {w z : ℂ} (hw : ‖w‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - w * z ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hw hz)

private lemma continuousOn_one_sub_norm_sq_rpow (γ : ℝ) :
    ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ γ) (ball (0 : ℂ) 1) :=
  (continuous_const.sub (continuous_norm.pow 2)).continuousOn.rpow_const fun z hz ↦
    Or.inl (show 1 - ‖z‖ ^ 2 ≠ 0 by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz])

/-- Holomorphicity of the Möbius-transformed integrand on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_moebiusAct_fun (p α : ℝ) {w : ℂ} (hw : ‖w‖ < 1)
    (f : WeightedBergman p α) :
    DifferentiableOn ℂ
      (fun z ↦ f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
        (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ)) (ball (0 : ℂ) 1) := by
  have hcomp : DifferentiableOn ℂ (fun z ↦ f (discMoebius w z)) (ball (0 : ℂ) 1) :=
    f.differentiableOn.comp (differentiableOn_discMoebius hw) (mapsTo_ball_discMoebius hw)
  have hden : DifferentiableOn ℂ (fun z ↦ (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ)) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (((differentiableAt_const (1 : ℂ)).sub
      ((differentiableAt_const w).mul differentiableAt_id)).cpow_const
        (one_sub_mul_mem_slitPlane hw hz)).differentiableWithinAt
  refine (hcomp.mul (differentiableOn_const _)).div hden fun z hz ↦ ?_
  rw [Complex.cpow_ne_zero_iff]; exact Or.inl (one_sub_mul_ne_zero hw hz)

private lemma moebiusAct_norm_rpow_identity {p α : ℝ} (hp : 0 < p) {w z : ℂ} (hw : ‖w‖ < 1)
    (hz : z ∈ ball (0 : ℂ) 1) (f : WeightedBergman p α) :
    ((1 - ‖z‖ ^ 2) ^ α) *
        ‖f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
          (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ)‖ ^ p =
      (1 - ‖discMoebius w z‖ ^ 2) ^ α * ‖f (discMoebius w z)‖ ^ p := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [_root_.norm_nonneg w]
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
  have hden_ne : 1 - w * z ≠ 0 := one_sub_mul_ne_zero hw hz
  have hden_pos : 0 < ‖1 - w * z‖ := norm_pos_iff.mpr hden_ne
  have hc_pos : 0 < (1 - ‖w‖ ^ 2) ^ (α / p) := Real.rpow_pos_of_pos h1w _
  have hnorm_num : ‖(((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ)‖ = (1 - ‖w‖ ^ 2) ^ (α / p) :=
    Complex.norm_of_nonneg hc_pos.le
  have hnorm_den : ‖(1 - w * z) ^ ((2 * α / p : ℝ) : ℂ)‖ = ‖1 - w * z‖ ^ (2 * α / p) :=
    Complex.norm_cpow_real _ _
  have hnorm_g :
      ‖f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
          (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ)‖ ^ p =
        ‖f (discMoebius w z)‖ ^ p * (1 - ‖w‖ ^ 2) ^ α / ‖1 - w * z‖ ^ (2 * α) := by
    rw [norm_div, norm_mul, hnorm_num, hnorm_den,
      Real.div_rpow (mul_nonneg (_root_.norm_nonneg _) hc_pos.le)
        (Real.rpow_nonneg hden_pos.le _),
      Real.mul_rpow (_root_.norm_nonneg _) hc_pos.le, ← Real.rpow_mul h1w.le,
      ← Real.rpow_mul hden_pos.le, div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne']
  rw [hnorm_g, one_sub_norm_sq_discMoebius w z hden_ne,
    Real.div_rpow (mul_nonneg h1w.le h1z.le) (sq_nonneg _),
    Real.mul_rpow h1w.le h1z.le, ← Real.rpow_natCast ‖1 - w * z‖ 2,
    ← Real.rpow_mul hden_pos.le, show ((2 : ℕ) : ℝ) * α = 2 * α by norm_num]
  ring

/-- `L^p(weightedBergmanMeasure α)` integrability of the Möbius-transformed function. -/
theorem integrable_moebiusAct_fun {p α : ℝ} (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1)
    (f : WeightedBergman p α) :
    Integrable
      (fun z ↦ ‖f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
        (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ)‖ ^ p)
      (weightedBergmanMeasure α) := by
  rcases le_or_gt α 1 with hα | hα
  · rw [weightedBergmanMeasure_eq_zero_of_le_one hα]; exact integrable_zero_measure
  · let gFun : ℂ → ℂ := fun z ↦ f (discMoebius w z) *
      (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) / (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ)
    have hw_meas :
        Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)) := by fun_prop
    have hf_hyp :
        Integrable (fun z ↦ ((α - 1) * (1 - ‖z‖ ^ 2) ^ α) • ‖f z‖ ^ p) hypMeasure := by
      have hf' := f.integrable_norm_rpow
      rw [weightedBergmanMeasure_def,
        integrable_withDensity_iff_integrable_smul' hw_meas
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hf'
      refine hf'.congr (ae_norm_lt_one_hypMeasure.mono fun z hz ↦ ?_)
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z]
      dsimp only
      rw [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hα).le (Real.rpow_nonneg h1z.le _))]
    have hcomp := (measurePreserving_discMoebius_hypMeasure hw).integrable_comp_of_integrable hf_hyp
    have hg_hyp :
        Integrable (fun z ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)).toReal • ‖gFun z‖ ^ p)
          hypMeasure := by
      refine hcomp.congr (ae_mem_ball_hypMeasure.mono fun z hz ↦ ?_)
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
      dsimp only [Function.comp_apply]
      rw [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hα).le (Real.rpow_nonneg h1z.le _)),
        smul_eq_mul, smul_eq_mul]
      have hid := moebiusAct_norm_rpow_identity hp hw hz f
      calc
        ((α - 1) * (1 - ‖discMoebius w z‖ ^ 2) ^ α) * ‖f (discMoebius w z)‖ ^ p
            = (α - 1) * ((1 - ‖discMoebius w z‖ ^ 2) ^ α * ‖f (discMoebius w z)‖ ^ p) := by ring
        _ = (α - 1) * ((1 - ‖z‖ ^ 2) ^ α * ‖gFun z‖ ^ p) := by dsimp only [gFun]; rw [hid]
        _ = ((α - 1) * (1 - ‖z‖ ^ 2) ^ α) * ‖gFun z‖ ^ p := by ring
    rw [weightedBergmanMeasure_def,
      integrable_withDensity_iff_integrable_smul' hw_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact hg_hyp

/-- The isometric Möbius action on `WeightedBergman p α`. -/
def moebiusAct (p α : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1) (f : WeightedBergman p α) :
    WeightedBergman p α :=
  mkOfDifferentiableOn p α
    (fun z ↦ f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
      (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ))
    (differentiableOn_moebiusAct_fun p α hw f)
    (integrable_moebiusAct_fun hp hw f)

/-- Definitional expansion of `WeightedBergman.moebiusAct`. -/
theorem moebiusAct_def (p α : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1)
    (f : WeightedBergman p α) (z : ℂ) :
    moebiusAct p α hp w hw f z =
      (ball (0 : ℂ) 1).indicator
        (fun ζ ↦ f (discMoebius w ζ) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
          (1 - w * ζ) ^ ((2 * α / p : ℝ) : ℂ)) z :=
  rfl

@[simp, grind =]
theorem moebiusAct_apply_of_mem (p α : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1)
    (f : WeightedBergman p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    moebiusAct p α hp w hw f z =
      f (discMoebius w z) * (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) /
        (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ) :=
  mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `moebiusAct` vanishes. -/
@[grind =]
theorem moebiusAct_apply_of_notMem (p α : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1)
    (f : WeightedBergman p α) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    moebiusAct p α hp w hw f z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem p α _ _ _ hz

/-- Weighted pointwise norm identity for `moebiusAct` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_moebiusAct_rpow_mul_weight {p α : ℝ} (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1)
    (f : WeightedBergman p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖moebiusAct p α hp w hw f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α =
      ‖f (discMoebius w z)‖ ^ p * (1 - ‖discMoebius w z‖ ^ 2) ^ α := by
  rw [moebiusAct_apply_of_mem p α hp w hw f hz, mul_comm (‖_‖ ^ p),
    mul_comm (‖f _‖ ^ p)]
  exact moebiusAct_norm_rpow_identity hp hw hz f

/-- **Isometric invariance of `moebiusAct`**: `‖moebiusAct p α hp w hw f‖ = ‖f‖`. -/
theorem norm_moebiusAct {p α : ℝ} (hp : 0 < p) (hα : 1 < α) {w : ℂ} (hw : ‖w‖ < 1)
    (f : WeightedBergman p α) :
    ‖moebiusAct p α hp w hw f‖ = ‖f‖ := by
  have hpow : ‖moebiusAct p α hp w hw f‖ ^ p = ‖f‖ ^ p := by
    have hw_meas :
        Measurable (fun z : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)) := by fun_prop
    rw [norm_rpow_eq_integral hp, norm_rpow_eq_integral hp, weightedBergmanMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr1 :
        (fun z ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)).toReal •
            ‖moebiusAct p α hp w hw f z‖ ^ p) =ᵐ[hypMeasure]
          fun z ↦ (α - 1) * (‖f (discMoebius w z)‖ ^ p * (1 - ‖discMoebius w z‖ ^ 2) ^ α) := by
      filter_upwards [ae_mem_ball_hypMeasure] with z hz
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
      rw [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hα).le (Real.rpow_nonneg h1z.le _)),
        smul_eq_mul, mul_assoc, mul_comm ((1 - ‖z‖ ^ 2) ^ α),
        norm_moebiusAct_rpow_mul_weight hp hw f hz]
    have hcongr2 :
        (fun z ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖z‖ ^ 2) ^ α)).toReal • ‖f z‖ ^ p) =ᵐ[
          hypMeasure]
          fun z ↦ (α - 1) * (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) := by
      filter_upwards [ae_mem_ball_hypMeasure] with z hz
      have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
      rw [ENNReal.toReal_ofReal (mul_nonneg (sub_pos.mpr hα).le (Real.rpow_nonneg h1z.le _)),
        smul_eq_mul, mul_assoc, mul_comm ((1 - ‖z‖ ^ 2) ^ α)]
    rw [integral_congr_ae hcongr1, integral_congr_ae hcongr2]
    have haesm :
        AEStronglyMeasurable (fun z ↦ (α - 1) * (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α)) hypMeasure := by
      have hres :
          AEStronglyMeasurable (fun z ↦ (α - 1) * (‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α))
            (hypMeasure.restrict (ball (0 : ℂ) 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ isOpen_ball.measurableSet
        exact continuousOn_const.mul ((f.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul
          (continuousOn_one_sub_norm_sq_rpow α))
      rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_ball_hypMeasure] at hres
    exact integral_comp_discMoebius_hypMeasure hw haesm
  exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) hpow

/-- **Equidistribution of weighted superlevel sets under `moebiusAct`**. -/
theorem hypMeasure_superlevel_moebiusAct {p α : ℝ} (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1)
    (f : WeightedBergman p α) (t : ℝ) :
    hypMeasure {z ∈ ball (0 : ℂ) 1 | t < ‖moebiusAct p α hp w hw f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α} =
      hypMeasure {z ∈ ball (0 : ℂ) 1 | t < ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α} := by
  let S : Set ℂ := {z ∈ ball (0 : ℂ) 1 | t < ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α}
  have hS_open : IsOpen S := by
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) (ball (0 : ℂ) 1) :=
      (f.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul
        (continuousOn_one_sub_norm_sq_rpow α)
    exact hcont.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := t))
  have hpre :
      {z ∈ ball (0 : ℂ) 1 | t < ‖moebiusAct p α hp w hw f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α} =
        (discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1 := by
    ext z
    simp only [S, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    exact ⟨fun ⟨hz, hlt⟩ ↦ ⟨⟨mapsTo_ball_discMoebius hw hz, by
        rwa [← norm_moebiusAct_rpow_mul_weight hp hw f hz]⟩, hz⟩,
      fun ⟨⟨_, hlt⟩, hz⟩ ↦ ⟨hz, by rwa [norm_moebiusAct_rpow_mul_weight hp hw f hz]⟩⟩
  have hinter : hypMeasure ((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) =
      hypMeasure (discMoebius w ⁻¹' S) := by
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have hsub : discMoebius w ⁻¹' S ⊆
        ((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) ∪ (ball (0 : ℂ) 1)ᶜ := fun z hz ↦ by
      by_cases hzb : z ∈ ball (0 : ℂ) 1 <;> [exact Or.inl ⟨hz, hzb⟩; exact Or.inr hzb]
    calc
      hypMeasure (discMoebius w ⁻¹' S)
          ≤ hypMeasure (((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) ∪ (ball (0 : ℂ) 1)ᶜ) :=
            measure_mono hsub
      _ ≤ hypMeasure ((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) + hypMeasure (ball (0 : ℂ) 1)ᶜ :=
            measure_union_le _ _
      _ = hypMeasure ((discMoebius w ⁻¹' S) ∩ ball (0 : ℂ) 1) := by
            have h0 : hypMeasure (ball (0 : ℂ) 1)ᶜ = 0 := ae_iff.mp ae_mem_ball_hypMeasure
            rw [h0, add_zero]
  rw [hpre, hinter]
  exact (measurePreserving_discMoebius_hypMeasure hw).measure_preimage
    hS_open.measurableSet.nullMeasurableSet

/-- The normalized reproducing kernel at `w` (`‖w‖ < 1`) in `WeightedBergman p α`. -/
def reproKernel (p α : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1) : WeightedBergman p α :=
  moebiusAct p α hp w hw (constOne p α)

/-- Definitional expansion of `WeightedBergman.reproKernel`. -/
theorem reproKernel_def (p α : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1) :
    reproKernel p α hp w hw = moebiusAct p α hp w hw (constOne p α) := rfl

@[simp, grind =]
theorem reproKernel_apply_of_mem (p α : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    reproKernel p α hp w hw z =
      (((1 - ‖w‖ ^ 2 : ℝ) ^ (α / p) : ℝ) : ℂ) / (1 - w * z) ^ ((2 * α / p : ℝ) : ℂ) := by
  rw [reproKernel_def, moebiusAct_apply_of_mem p α hp w hw (constOne p α) hz,
    constOne_apply_of_mem p α (mapsTo_ball_discMoebius hw hz), one_mul]

/-- Outside `Metric.ball (0 : ℂ) 1`, `reproKernel p α hp w hw` vanishes. -/
@[grind =]
theorem reproKernel_apply_of_notMem (p α : ℝ) (hp : 0 < p) (w : ℂ) (hw : ‖w‖ < 1) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    reproKernel p α hp w hw z = 0 := by
  rw [reproKernel_def, moebiusAct_apply_of_notMem p α hp w hw (constOne p α) hz]

/-- Every normalized reproducing kernel has norm `1` in `WeightedBergman p α` (`0 < p`, `1 < α`). -/
theorem norm_reproKernel {p α : ℝ} (hp : 0 < p) (hα : 1 < α) (w : ℂ) (hw : ‖w‖ < 1) :
    ‖reproKernel p α hp w hw‖ = 1 := by
  rw [reproKernel_def, norm_moebiusAct hp hα hw, norm_constOne hp hα]

end MoebiusAction

/-! ### 2. Sharp Point Bound and Uniform Boundary Decay -/

section PointBoundAndDecay

private lemma integral_unitCircleMeasure_eq_circleAverage {g : ℂ → ℝ} {r : ℝ} :
    ∫ θ, g ((r : ℂ) * PolydiscHardyCore.circleChar θ) ∂PolydiscHardyCore.unitCircleMeasure =
      Real.circleAverage g 0 r := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.unitCircleMeasure_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0, zero_add]
  simp only [inv_one, one_smul]
  have hcomp : ∀ t : ℝ,
      g ((r : ℂ) * PolydiscHardyCore.circleChar (t : AddCircle (1 : ℝ))) =
      g (circleMap 0 r (2 * Real.pi * t)) := fun t ↦ by
    rw [PolydiscHardyCore.circleChar_coe_real, circleMap, zero_add,
      show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
        ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp_rw [hcomp]
  rw [Real.circleAverage_def, smul_eq_mul]
  simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ g (circleMap 0 r θ)) (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := 2 * Real.pi) Real.two_pi_pos.ne'

private lemma integral_Ioo_radial_weight_mul_le_setIntegral_ball {p α : ℝ} (hp : 0 < p)
    (hα : 1 < α) (g : WeightedBergman p α) {R : ℝ} (hR1 : R ≤ 1) :
    (∫ r in Ioo (0 : ℝ) R, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)) * ‖g 0‖ ^ p ≤
      ∫ w in ball (0 : ℂ) R, ‖g w‖ ^ p ∂weightedBergmanMeasure α := by
  rw [setIntegral_ball_weightedBergmanMeasure_eq_circleAverage hα hR1 g.integrable_norm_rpow]
  have hrhs_int :
      IntegrableOn
        (fun r : ℝ ↦
          2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) * Real.circleAverage (fun w ↦ ‖g w‖ ^ p) 0 r)
        (Ioo (0 : ℝ) R) :=
    (integrableOn_radial_circleAverage_weightedBergman hα g.integrable_norm_rpow).mono_set
      (Ioo_subset_Ioo_right hR1)
  rw [← integral_mul_const]
  refine setIntegral_mono_on ((integrableOn_radial_bergmanWeight hα hR1).mul_const _) hrhs_int
    measurableSet_Ioo fun r hr ↦ ?_
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2.trans_le hR1
  have h1r : 0 < (1 - r ^ 2) ^ (α - 2) := Real.rpow_pos_of_pos (by nlinarith) _
  have hw_nn : 0 ≤ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_pos.mpr hα).le) hr0.le) h1r.le
  refine mul_le_mul_of_nonneg_left ?_ hw_nn
  have hmono := PolydiscHardyCore.integral_norm_rpow_mono_of_differentiableOn g.differentiableOn hp
    le_rfl hr0.le hr1
  have hlhs :
      ∫ θ, ‖g (((0 : ℝ) : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure =
        ‖g 0‖ ^ p := by simp [MeasureTheory.probReal_univ]
  have hrhs := integral_unitCircleMeasure_eq_circleAverage (g := fun w ↦ ‖g w‖ ^ p) (r := r)
  linarith [hlhs, hrhs]

/-- **Sharp weighted point evaluation bound (`\eqref{pointh}`)**:
`‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α ≤ ‖f‖ ^ p` for `0 < p`, `1 < α`, and `z ∈ ball 0 1`. -/
theorem weightedBergman_point_bound {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α ≤ ‖f‖ ^ p := by
  let w : ℂ := -star z
  have hw : ‖w‖ < 1 := by simpa [w] using mem_ball_zero_iff.mp hz
  let g : WeightedBergman p α := moebiusAct p α hp w hw f
  have hle := integral_Ioo_radial_weight_mul_le_setIntegral_ball hp hα g le_rfl
  have hunit : ∫ r in Ioo (0 : ℝ) 1, 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) = 1 := by
    rw [integral_Ioo_radial_bergmanWeight hα zero_le_one le_rfl]
    simp [Real.zero_rpow (sub_pos.mpr hα).ne']
  have hg0 : ‖g 0‖ ^ p = ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α := by
    have hval := norm_moebiusAct_rpow_mul_weight hp hw f (mem_ball_self zero_lt_one)
    have hd0 : discMoebius w 0 = z := by simp [w, discMoebius_apply]
    rw [hd0] at hval
    simpa [g] using hval
  have hball : ∫ ζ in ball (0 : ℂ) 1, ‖g ζ‖ ^ p ∂weightedBergmanMeasure α = ‖g‖ ^ p := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ ↦ by
      simp [g.apply_of_notMem hζ, Real.zero_rpow hp.ne'], ← norm_rpow_eq_integral hp g]
  rw [hunit, one_mul, hg0, hball, norm_moebiusAct hp hα hw f] at hle
  exact hle

/-- **Uniform boundary decay (`main.tex:215`)**:
`‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α → 0` uniformly as `‖z‖ → 1⁻`. -/
theorem tendsto_weightedBergman_weight_zero {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : WeightedBergman p α) :
    ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α < ε := by
  intro ε hε
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  let c₀ : ℝ := 1 - (3 / 4 : ℝ) ^ (α - 1)
  have hc₀_pos : 0 < c₀ := by
    have hpow : (3 / 4 : ℝ) ^ (α - 1) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα1
    dsimp [c₀]; linarith
  have hc₀_eq :
      ∫ ρ in Ioo (0 : ℝ) (1 / 2), 2 * (α - 1) * ρ * (1 - ρ ^ 2) ^ (α - 2) = c₀ := by
    rw [integral_Ioo_radial_bergmanWeight hα (by norm_num) (by norm_num)]
    norm_num [c₀]
  let tailFun : ℕ → ℂ → ℝ := fun n ζ ↦
    (ball (0 : ℂ) 1 \ closedBall (0 : ℂ) (1 - (n + 2 : ℝ)⁻¹)).indicator (fun z ↦ ‖f z‖ ^ p) ζ
  have htail_lim :
      Tendsto (fun n : ℕ ↦ ∫ ζ, tailFun n ζ ∂weightedBergmanMeasure α) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ζ, (0 : ℝ) ∂weightedBergmanMeasure α by simp]
    refine tendsto_integral_of_dominated_convergence (fun ζ ↦ ‖f ζ‖ ^ p) ?_ f.integrable_norm_rpow
      ?_ ?_
    · intro n
      exact (aestronglyMeasurable_of_continuousOn_ball
        (f.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le)).indicator
        (isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet)
    · intro n
      refine Eventually.of_forall fun ζ ↦ ?_
      have hnn : ∀ z : ℂ, 0 ≤ ‖f z‖ ^ p := fun z ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p
      rw [Real.norm_of_nonneg (indicator_nonneg (fun z _ ↦ hnn z) _)]
      exact indicator_le_self' (fun z _ ↦ hnn z) ζ
    · filter_upwards [ae_mem_ball_weightedBergmanMeasure α] with ζ hζ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp hζ))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hinv : (n + 2 : ℝ)⁻¹ < 1 - ‖ζ‖ := by
        have h1 : (n + 2 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := by
          gcongr; linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
        linarith [show ((N : ℝ) + 1)⁻¹ = 1 / ((N : ℝ) + 1) from inv_eq_one_div _]
      have hmem : ζ ∈ closedBall (0 : ℂ) (1 - (n + 2 : ℝ)⁻¹) := by
        rw [mem_closedBall_zero_iff]; linarith
      simp [tailFun, hmem]
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htail_lim).2 (c₀ * ε) (mul_pos hc₀_pos hε)).exists
  let R : ℝ := 1 - (N + 2 : ℝ)⁻¹
  have hR0 : 0 < R := by
    have hinv_le : (N + 2 : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [R]; linarith
  have hR1 : R < 1 := by
    have : (0 : ℝ) < (N + 2 : ℝ)⁻¹ := by positivity
    dsimp [R]; linarith
  have h1R : 0 < 1 - R ^ 2 := by nlinarith
  refine ⟨max (1 / 2) (1 - (1 - R ^ 2) / 8), max_lt (by norm_num) (by linarith), ?_⟩
  intro z hz hrz
  have h1z_small : 1 - ‖z‖ ^ 2 < (1 - R ^ 2) / 4 := by
    have h1z_lin : 1 - ‖z‖ ≤ (1 - R ^ 2) / 8 := by linarith [(le_max_right _ _).trans hrz]
    have h1pz : 1 + ‖z‖ < 2 := by linarith [mem_ball_zero_iff.mp hz]
    calc
      1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
      _ ≤ ((1 - R ^ 2) / 8) * (1 + ‖z‖) :=
          mul_le_mul_of_nonneg_right h1z_lin (by linarith [_root_.norm_nonneg z])
      _ < ((1 - R ^ 2) / 8) * 2 := mul_lt_mul_of_pos_left h1pz (by linarith)
      _ = (1 - R ^ 2) / 4 := by ring
  let w : ℂ := -star z
  have hw : ‖w‖ < 1 := by simpa [w] using mem_ball_zero_iff.mp hz
  let g : WeightedBergman p α := moebiusAct p α hp w hw f
  have hball_le := integral_Ioo_radial_weight_mul_le_setIntegral_ball hp hα g
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hg0 : ‖g 0‖ ^ p = ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α := by
    have hval := norm_moebiusAct_rpow_mul_weight hp hw f (mem_ball_self zero_lt_one)
    have hd0 : discMoebius w 0 = z := by simp [w, discMoebius_apply]
    rw [hd0] at hval
    simpa [g] using hval
  rw [hc₀_eq, hg0] at hball_le
  let A : Set ℂ := ball (0 : ℂ) 1 \ closedBall (0 : ℂ) R
  have hA_meas : MeasurableSet A := isOpen_ball.measurableSet.diff isClosed_closedBall.measurableSet
  have himg_sub : discMoebius w '' ball (0 : ℂ) (1 / 2) ⊆ A := by
    rintro ζ ⟨ξ, hξ, rfl⟩
    have hξ1 : ξ ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hξ
    refine ⟨mapsTo_ball_discMoebius hw hξ1, ?_⟩
    rw [mem_closedBall_zero_iff, not_le]
    have hξ_lt : ‖ξ‖ < 1 / 2 := mem_ball_zero_iff.mp hξ
    have hden_ne : 1 - w * ξ ≠ 0 := one_sub_mul_ne_zero hw hξ1
    have hden_ge : 1 / 2 < ‖1 - w * ξ‖ := by
      have hmul : ‖w * ξ‖ < 1 / 2 := by
        rw [norm_mul]; nlinarith [_root_.norm_nonneg w, _root_.norm_nonneg ξ]
      have htri := norm_sub_norm_le (1 : ℂ) (w * ξ)
      rw [norm_one] at htri; linarith
    have hden_sq : 1 / 4 < ‖1 - w * ξ‖ ^ 2 := by nlinarith
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [_root_.norm_nonneg w]
    have h1ξ : 1 - ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [_root_.norm_nonneg ξ]
    have h1ζ_lt : 1 - ‖discMoebius w ξ‖ ^ 2 < 1 - R ^ 2 := by
      calc
        1 - ‖discMoebius w ξ‖ ^ 2 ≤ (1 - ‖w‖ ^ 2) * 1 / (1 / 4) := by
          rw [one_sub_norm_sq_discMoebius w ξ hden_ne]
          exact div_le_div₀ (mul_nonneg h1w.le zero_le_one)
            (mul_le_mul_of_nonneg_left h1ξ h1w.le) (by norm_num) hden_sq.le
        _ = 4 * (1 - ‖z‖ ^ 2) := by simp [w]; ring
        _ < 4 * ((1 - R ^ 2) / 4) := mul_lt_mul_of_pos_left h1z_small (by norm_num)
        _ = 1 - R ^ 2 := by ring
    nlinarith [_root_.norm_nonneg (discMoebius w ξ), hR0]
  let B : Set ℂ := discMoebius w '' ball (0 : ℂ) (1 / 2)
  have hB_eq : B = (discMoebius (-w) ⁻¹' ball (0 : ℂ) (1 / 2)) ∩ ball (0 : ℂ) 1 := by
    ext ζ; simp only [B, mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      have hξ1 : ξ ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hξ
      exact ⟨by rwa [discMoebius_neg_comp hw hξ1], mapsTo_ball_discMoebius hw hξ1⟩
    · rintro ⟨hpre, hζ1⟩
      exact ⟨discMoebius (-w) ζ, hpre, by
        simpa using discMoebius_neg_comp (w := -w) (by simpa using hw) hζ1⟩
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    have hmeas_neg : Measurable (discMoebius (-w)) :=
      (measurable_id.sub measurable_const).div
        (measurable_const.sub (measurable_const.mul measurable_id))
    exact (hmeas_neg isOpen_ball.measurableSet).inter isOpen_ball.measurableSet
  have hw_meas :
      Measurable (fun ζ : ℂ ↦ ENNReal.ofReal ((α - 1) * (1 - ‖ζ‖ ^ 2) ^ α)) := by fun_prop
  have hpre_eq :
      (ball (0 : ℂ) (1 / 2)).indicator
          (fun ξ ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖ξ‖ ^ 2) ^ α)).toReal • ‖g ξ‖ ^ p) =ᵐ[
          hypMeasure]
        fun ξ ↦ B.indicator
          (fun ζ ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖ζ‖ ^ 2) ^ α)).toReal • ‖f ζ‖ ^ p)
          (discMoebius w ξ) := by
    filter_upwards [ae_mem_ball_hypMeasure] with ξ hξ
    have h1ξ : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [_root_.norm_nonneg ξ, mem_ball_zero_iff.mp hξ]
    have hφξ := mapsTo_ball_discMoebius hw hξ
    have h1φξ : 0 < 1 - ‖discMoebius w ξ‖ ^ 2 := by
      nlinarith [_root_.norm_nonneg (discMoebius w ξ), mem_ball_zero_iff.mp hφξ]
    by_cases hmem : ξ ∈ ball (0 : ℂ) (1 / 2)
    · have hmemB : discMoebius w ξ ∈ B := ⟨ξ, hmem, rfl⟩
      rw [indicator_of_mem hmem, indicator_of_mem hmemB,
        ENNReal.toReal_ofReal (mul_nonneg hα1.le (Real.rpow_nonneg h1ξ.le _)),
        ENNReal.toReal_ofReal (mul_nonneg hα1.le (Real.rpow_nonneg h1φξ.le _)),
        smul_eq_mul, smul_eq_mul, mul_assoc, mul_comm ((1 - ‖ξ‖ ^ 2) ^ α),
        norm_moebiusAct_rpow_mul_weight hp hw f hξ, mul_assoc,
        mul_comm ((1 - ‖discMoebius w ξ‖ ^ 2) ^ α)]
    · have hnotB : discMoebius w ξ ∉ B := fun ⟨ξ', hξ', heq⟩ ↦
        hmem ((bijOn_ball_discMoebius hw).injOn (ball_subset_ball (by norm_num) hξ') hξ heq ▸ hξ')
      rw [indicator_of_notMem hmem, indicator_of_notMem hnotB]
  have htr_eq :
      ∫ ξ in ball (0 : ℂ) (1 / 2), ‖g ξ‖ ^ p ∂weightedBergmanMeasure α =
        ∫ ζ in B, ‖f ζ‖ ^ p ∂weightedBergmanMeasure α := by
    rw [weightedBergmanMeasure_def, restrict_withDensity isOpen_ball.measurableSet,
      restrict_withDensity hB_meas,
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← integral_indicator isOpen_ball.measurableSet, ← integral_indicator hB_meas,
      integral_congr_ae hpre_eq]
    have haesm_B :
        AEStronglyMeasurable
          (B.indicator fun ζ ↦ (ENNReal.ofReal ((α - 1) * (1 - ‖ζ‖ ^ 2) ^ α)).toReal • ‖f ζ‖ ^ p)
          hypMeasure := by
      have hres :
          AEStronglyMeasurable
            (B.indicator fun ζ ↦ ((α - 1) * (1 - ‖ζ‖ ^ 2) ^ α) • ‖f ζ‖ ^ p)
            (hypMeasure.restrict (ball (0 : ℂ) 1)) := by
        refine (ContinuousOn.aestronglyMeasurable ?_ isOpen_ball.measurableSet).indicator hB_meas
        exact (continuousOn_const.mul (continuousOn_one_sub_norm_sq_rpow α)).smul
          (f.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le)
      rw [Measure.restrict_eq_self_of_ae_mem ae_mem_ball_hypMeasure] at hres
      refine hres.congr (ae_mem_ball_hypMeasure.mono fun ζ hζ ↦ ?_)
      have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [_root_.norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
      by_cases hζB : ζ ∈ B
      · rw [indicator_of_mem hζB, indicator_of_mem hζB,
          ENNReal.toReal_ofReal (mul_nonneg hα1.le (Real.rpow_nonneg h1ζ.le _))]
      · rw [indicator_of_notMem hζB, indicator_of_notMem hζB]
    exact integral_comp_discMoebius_hypMeasure hw haesm_B
  have htr :
      ∫ ξ in ball (0 : ℂ) (1 / 2), ‖g ξ‖ ^ p ∂weightedBergmanMeasure α ≤
        ∫ ζ, tailFun N ζ ∂weightedBergmanMeasure α := by
    rw [htr_eq, ← show ∫ ζ in A, ‖f ζ‖ ^ p ∂weightedBergmanMeasure α =
      ∫ ζ, tailFun N ζ ∂weightedBergmanMeasure α from (integral_indicator hA_meas).symm]
    exact setIntegral_mono_set f.integrable_norm_rpow.integrableOn
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
      (Eventually.of_forall fun ζ hζ ↦ himg_sub hζ)
  exact lt_of_mul_lt_mul_left (hball_le.trans_lt (htr.trans_lt hN)) hc₀_pos.le

end PointBoundAndDecay

/-! ### 3. $A^2_\alpha$ Parseval Identity and Negative Membership Witness -/

section ParsevalAndWitness

private lemma circleAverage_star_pow_mul_pow {r : ℝ} (m n : ℕ) :
    Real.circleAverage (fun z : ℂ ↦ star (z ^ m) * z ^ n) 0 r =
      if m = n then ((r ^ (2 * n) : ℝ) : ℂ) else 0 := by
  rw [Real.circleAverage_def]
  have hpt : ∀ θ : ℝ, star (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ n =
      ((r ^ (m + n) : ℝ) : ℂ) * Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) := by
    intro θ
    have hstar_r : star (r : ℂ) = (r : ℂ) := by simp
    have hexp : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    simp only [circleMap, zero_add, mul_pow, star_mul', star_pow, hstar_r, hexp]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    rw [show ((r : ℂ) ^ m * Complex.exp (m * -(θ * Complex.I))) *
          ((r : ℂ) ^ n * Complex.exp (n * (θ * Complex.I))) =
        ((r : ℂ) ^ m * (r : ℂ) ^ n) *
          (Complex.exp (m * -(θ * Complex.I)) * Complex.exp (n * (θ * Complex.I))) by ring,
      ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hpt, intervalIntegral.integral_const_mul]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, ← two_mul]
    push_cast; field_simp [Real.two_pi_pos.ne']
  · have hnm_int : ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
    have hnm_c : ((n : ℤ) - (m : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hnm_int
    have hne : ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero hnm_c Complex.I_ne_zero
    have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) = 0 := by
      have heq : (fun θ : ℝ ↦ Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I))) =
          (fun θ : ℝ ↦ Complex.exp ((((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * θ)) := by
        funext θ; congr 1; ring
      rw [heq, integral_exp_mul_complex hne]
      have hper : Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
          1 := by
        rw [show ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
    rw [hint0, mul_zero, smul_zero]

private lemma hasSum_circleAverage_norm_sq {α : ℝ} (f : WeightedBergman 2 α) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ^ 2 * r ^ (2 * n))
      (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r) := by
  let c : ℕ → ℂ := fun n ↦ ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0
  let ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (f.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)))
  have hdiff_ρ : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) ρ) :=
    ⟨f.differentiableOn.mono (ball_subset_ball hρ1.le),
      f.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
  have hc_le : ∀ n : ℕ, ‖c n‖ ≤ max M 0 * ρ⁻¹ ^ n := fun n ↦ by
    have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ0 hdiff_ρ
      (C := max M 0) fun w hw ↦ (hM w hw).trans (le_max_left _ _)
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    dsimp [c]; rw [norm_mul, norm_inv, Complex.norm_natCast, inv_pow]
    calc
      (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖
          ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * max M 0 / ρ ^ n) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
      _ = max M 0 * (ρ ^ n)⁻¹ := by field_simp [hfac.ne']
  have hratio : 0 ≤ r / ρ ∧ r / ρ < 1 :=
    ⟨div_nonneg hr0.le hρ0.le, (div_lt_one hρ0).mpr (by dsimp [ρ]; linarith)⟩
  have hsum_maj : Summable (fun n : ℕ ↦ max M 0 * (r / ρ) ^ n) :=
    (summable_geometric_of_lt_one hratio.1 hratio.2).mul_left (max M 0)
  let B : ℝ := ∑' n : ℕ, max M 0 * (r / ρ) ^ n
  let S : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, c n * z ^ n
  have hS_bd : ∀ (N : ℕ) {z : ℂ}, ‖z‖ = r → ‖S N z‖ ≤ B := fun N z hzn ↦ by
    calc
      ‖S N z‖ ≤ ∑ n ∈ Finset.range N, ‖c n * z ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, max M 0 * (r / ρ) ^ n := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, norm_pow, hzn, div_pow]
          calc
            ‖c n‖ * r ^ n ≤ (max M 0 * ρ⁻¹ ^ n) * r ^ n :=
              mul_le_mul_of_nonneg_right (hc_le n) (pow_nonneg hr0.le n)
            _ = max M 0 * (r ^ n / ρ ^ n) := by rw [inv_pow, div_eq_mul_inv]; ring
      _ ≤ B := hsum_maj.sum_le_tsum (Finset.range N) fun n _ ↦
          mul_nonneg (le_max_right _ _) (pow_nonneg hratio.1 n)
  have hS_avg : ∀ N : ℕ,
      Real.circleAverage (fun z ↦ ‖S N z‖ ^ 2) 0 r =
        ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) := fun N ↦ by
    have hpt_c : ∀ z : ℂ, ((‖S N z‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (star (c m) * c n) * (star (z ^ m) * z ^ n) := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
      simp only [S, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hci : ∀ m n : ℕ,
        CircleIntegrable (fun z : ℂ ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n)) 0 r :=
      fun _ _ ↦ (Continuous.continuousOn (by fun_prop)).circleIntegrable'
    have hci_sum : ∀ m : ℕ,
        CircleIntegrable (fun z : ℂ ↦
          ∑ n ∈ Finset.range N, (star (c m) * c n) * (star (z ^ m) * z ^ n)) 0 r := fun _ ↦
      (Continuous.continuousOn (by fun_prop)).circleIntegrable'
    have havg_c :
        ((Real.circleAverage (fun z ↦ ‖S N z‖ ^ 2) 0 r : ℝ) : ℂ) =
          ((∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) := by
      have hci_sq : CircleIntegrable (fun z : ℂ ↦ ‖S N z‖ ^ 2) 0 r :=
        (Continuous.continuousOn (by fun_prop)).circleIntegrable'
      have hcomm :
          ((Real.circleAverage (fun z ↦ ‖S N z‖ ^ 2) 0 r : ℝ) : ℂ) =
            Real.circleAverage (fun z ↦ ((‖S N z‖ ^ 2 : ℝ) : ℂ)) 0 r :=
        (Complex.ofRealCLM.circleAverage_comp_comm hci_sq).symm
      rw [hcomm]
      have hfun_sum :
          (fun z : ℂ ↦ ((‖S N z‖ ^ 2 : ℝ) : ℂ)) =
            ∑ m ∈ Finset.range N, fun z : ℂ ↦
              ∑ n ∈ Finset.range N, (star (c m) * c n) * (star (z ^ m) * z ^ n) := by
        ext z; rw [hpt_c]; simp
      rw [hfun_sum, Real.circleAverage_sum (fun m _ ↦ hci_sum m)]
      have hinner : ∀ m ∈ Finset.range N,
          Real.circleAverage (fun z ↦ ∑ n ∈ Finset.range N,
              (star (c m) * c n) * (star (z ^ m) * z ^ n)) 0 r =
            ‖c m‖ ^ 2 * ((r ^ (2 * m) : ℝ) : ℂ) := fun m hm ↦ by
        have hfun_inner :
            (fun z : ℂ ↦ ∑ n ∈ Finset.range N, (star (c m) * c n) * (star (z ^ m) * z ^ n)) =
              ∑ n ∈ Finset.range N, fun z : ℂ ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n) := by
          ext z; simp
        rw [hfun_inner, Real.circleAverage_sum (fun n _ ↦ hci m n)]
        have hterm : ∀ n ∈ Finset.range N,
            Real.circleAverage (fun z ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n)) 0 r =
              if m = n then (star (c m) * c m) * ((r ^ (2 * m) : ℝ) : ℂ) else 0 := fun n _ ↦ by
          rw [show (fun z ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n)) =
              (star (c m) * c n) • (fun z ↦ star (z ^ m) * z ^ n) from rfl,
            Real.circleAverage_smul, smul_eq_mul, circleAverage_star_pow_mul_pow m n]
          split_ifs with hmn
          · subst hmn; rfl
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, ite_eq_left hm,
          Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        simp [sq]
      rw [Finset.sum_congr rfl hinner]; push_cast; rfl
    exact Complex.ofReal_injective havg_c
  have hlim_avg :
      Tendsto (fun N : ℕ ↦ Real.circleAverage (fun z ↦ ‖S N z‖ ^ 2) 0 r) atTop
        (𝓝 (Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r)) := by
    simp_rw [Real.circleAverage_def, smul_eq_mul]
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B ^ 2)
      (Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      _root_.intervalIntegrable_const ?_
    · refine Eventually.of_forall fun N ↦ Eventually.of_forall fun θ _ ↦ ?_
      have hzn : ‖circleMap 0 r θ‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr0]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (_root_.norm_nonneg _) (hS_bd N hzn) 2
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have hzn : ‖circleMap 0 r θ‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr0]
      have hzb : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; exact hr1
      have hts : HasSum (fun n ↦ c n * circleMap 0 r θ ^ n) (f (circleMap 0 r θ)) :=
        (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hzb).congr_fun fun n ↦ by
          dsimp [c]; rw [sub_zero]; ring
      exact ((continuous_norm.pow 2).tendsto _).comp hts.tendsto_sum_nat
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hr0.le _))
    _).mpr (by simpa only [hS_avg] using hlim_avg)

/-- **$A^2_\alpha$ Parseval identity**: for every `α > 1` and `f : WeightedBergman 2 α`,
`∑' n, ‖(n!)⁻¹ * iteratedDeriv n f 0‖ ^ 2 * ‖monomial 2 α _ n‖ ^ 2 = ‖f‖ ^ 2`. -/
theorem hasSum_norm_sq_weightedBergman_two {α : ℝ} (hα : 1 < α) (f : WeightedBergman 2 α) :
    HasSum (fun n : ℕ ↦
      ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ^ 2 *
        ‖monomial 2 α (by norm_num) n‖ ^ 2) (‖f‖ ^ 2) := by
  have hp2 : (0 : ℝ) < 2 := by norm_num
  let c : ℕ → ℝ := fun n ↦ ‖((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0‖ ^ 2
  let w : ℝ → ℝ := fun r ↦ 2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2)
  let F : ℝ → ℝ := fun r ↦ w r * Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r
  have hF_int : IntegrableOn F (Ioo (0 : ℝ) 1) :=
    integrableOn_radial_circleAverage_weightedBergman hα (by simpa using f.integrable_norm_rpow)
  let S : ℕ → ℝ → ℝ := fun N r ↦ ∑ n ∈ Finset.range N, w r * (c n * r ^ (2 * n))
  have hw_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r := fun r hr ↦ by
    have hα1 : 0 < α - 1 := sub_pos.mpr hα
    have hr0 : 0 < r := hr.1
    have h1r : 0 < (1 - r ^ 2) ^ (α - 2) := Real.rpow_pos_of_pos (by nlinarith [hr.1, hr.2]) _
    dsimp [w]; positivity
  have hterm_int : ∀ n : ℕ,
      IntegrableOn (fun r ↦ w r * (c n * r ^ (2 * n))) (Ioo (0 : ℝ) 1) := fun n ↦ by
    have hrad := integrableOn_radial_circleAverage_weightedBergman hα
      (by simpa using (monomial 2 α (by norm_num) n).integrable_norm_rpow)
    have hrad_c : IntegrableOn
        (fun r ↦ c n * (2 * (α - 1) * r * (1 - r ^ 2) ^ (α - 2) *
          Real.circleAverage (fun z ↦ ‖monomial 2 α (by norm_num) n z‖ ^ 2) 0 r))
        (Ioo (0 : ℝ) 1) :=
      hrad.const_mul (c n)
    refine hrad_c.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    have hcongr : Real.circleAverage (fun z ↦ ‖monomial 2 α (by norm_num) n z‖ ^ 2) 0 r =
        Real.circleAverage (fun _ ↦ r ^ (2 * n)) 0 r := by
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      have hzn : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr.1] using hz
      have hzb : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hzn]; exact hr.2
      rw [monomial_apply_of_mem _ _ _ _ hzb, norm_pow, hzn, ← pow_mul, mul_comm n 2]
    dsimp only; rw [hcongr, Real.circleAverage_const]; dsimp [w]; ring
  have hS_lim :
      Tendsto (fun N : ℕ ↦ ∫ r in Ioo (0 : ℝ) 1, S N r) atTop (𝓝 (∫ r in Ioo (0 : ℝ) 1, F r)) := by
    refine tendsto_integral_of_dominated_convergence F
      (fun N ↦ (MeasureTheory.integrable_finsetSum (Finset.range N)
        fun n _ ↦ hterm_int n).aestronglyMeasurable)
      hF_int ?_ ?_
    · intro N
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hS_nn : 0 ≤ S N r := Finset.sum_nonneg fun n _ ↦
        mul_nonneg (hw_nn r hr) (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
      have hhs := (hasSum_circleAverage_norm_sq f hr.1 hr.2).mul_left (w r)
      have hle : S N r ≤ F r := by
        dsimp [S, F]
        rw [← hhs.tsum_eq]
        exact hhs.summable.sum_le_tsum (Finset.range N) fun n _ ↦
          mul_nonneg (hw_nn r hr) (mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
      rw [Real.norm_of_nonneg hS_nn]
      exact hle
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact ((hasSum_circleAverage_norm_sq f hr.1 hr.2).mul_left (w r)).tendsto_sum_nat
  have hS_eval : ∀ N : ℕ,
      ∫ r in Ioo (0 : ℝ) 1, S N r =
        ∑ n ∈ Finset.range N, c n * ‖monomial 2 α (by norm_num) n‖ ^ 2 := fun N ↦ by
    dsimp [S]
    rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ hterm_int n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hrew :
        ∫ r in Ioo (0 : ℝ) 1, w r * (c n * r ^ (2 * n)) =
          c n * ∫ r in Ioo (0 : ℝ) 1,
            2 * (α - 1) * r ^ ((n : ℝ) * 2 + 1) * (1 - r ^ 2) ^ (α - 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hpow : r ^ ((n : ℝ) * 2 + 1) = r * r ^ (2 * n) := by
        rw [Real.rpow_add hr.1, Real.rpow_one, mul_comm, show (n : ℝ) * 2 = ((2 * n : ℕ) : ℝ) by
          push_cast; ring, Real.rpow_natCast]
      dsimp [w]; rw [hpow]; ring
    rw [hrew, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← norm_monomial_rpow_eq_integral hp2 hα n, Real.rpow_two]
  have hF_eval : ∫ r in Ioo (0 : ℝ) 1, F r = ‖f‖ ^ 2 := by
    rw [← Real.rpow_two ‖f‖, norm_rpow_eq_integral hp2 f,
      integral_weightedBergmanMeasure_eq_integral_circleAverage hα
        (by simpa using f.integrable_norm_rpow)]
    exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by simp [F, w, smul_eq_mul]
  rw [hF_eval] at hS_lim
  simp_rw [hS_eval] at hS_lim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) _).mpr
    hS_lim

/-- **Negative integrability witness**: `z ↦ (1 - z)⁻¹` fails square-integrability against
`weightedBergmanMeasure 2`, witnessing that `WeightedBergman 2 2` is strictly smaller than the
space of all holomorphic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem not_integrable_one_sub_inv_weightedBergmanMeasure :
    ¬Integrable (fun z : ℂ ↦ ‖(1 - z)⁻¹‖ ^ 2) (weightedBergmanMeasure 2) := by
  intro hint
  rw [weightedBergmanMeasure_two] at hint
  have hsub :
      IntegrableOn (fun r : ℝ ↦ 2 * r * Real.circleAverage (fun z : ℂ ↦ ‖(1 - z)⁻¹‖ ^ 2) 0 r)
        (Ioo (1 / 2 : ℝ) 1) volume :=
    (Complex.integrableOn_radial_circleAverage hint).mono_set (Ioo_subset_Ioo_left (by norm_num))
  have hlow : ∀ r ∈ Ioo (1 / 2 : ℝ) 1,
      (8 * Real.pi)⁻¹ * (1 - r)⁻¹ ≤
        2 * r * Real.circleAverage (fun z : ℂ ↦ ‖(1 - z)⁻¹‖ ^ 2) 0 r := fun r ⟨hr0, hr1⟩ ↦ by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have h1r_lt : 1 - r < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hci : CircleIntegrable (fun z : ℂ ↦ ‖(1 - z)⁻¹‖ ^ 2) 0 r := by
      refine ContinuousOn.circleIntegrable' ?_
      refine ((continuousOn_const.sub continuousOn_id).inv₀ fun z hz ↦ ?_).norm.pow 2
      rw [mem_sphere_zero_iff_norm, abs_of_pos (by linarith)] at hz
      intro h0; have h1 : z = 1 := (sub_eq_zero.mp h0).symm; subst h1; simp at hz; linarith
    have havg_ge : (8 * Real.pi)⁻¹ * (1 - r)⁻¹ ≤
        Real.circleAverage (fun z : ℂ ↦ ‖(1 - z)⁻¹‖ ^ 2) 0 r := by
      rw [Real.circleAverage_def, smul_eq_mul]
      have hsplit :
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(1 - circleMap 0 r θ)⁻¹‖ ^ 2 =
            (∫ θ in (0 : ℝ)..(1 - r), ‖(1 - circleMap 0 r θ)⁻¹‖ ^ 2) +
              ∫ θ in (1 - r)..(2 * Real.pi), ‖(1 - circleMap 0 r θ)⁻¹‖ ^ 2 :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hci.mono_set (by rw [uIcc_of_le h1r.le, uIcc_of_le Real.two_pi_pos.le]
                            exact Icc_subset_Icc_right h1r_lt.le))
          (hci.mono_set (by rw [uIcc_of_le h1r_lt.le, uIcc_of_le Real.two_pi_pos.le]
                            exact Icc_subset_Icc_left h1r.le))).symm
      have htail_nn : 0 ≤ ∫ θ in (1 - r)..(2 * Real.pi), ‖(1 - circleMap 0 r θ)⁻¹‖ ^ 2 :=
        intervalIntegral.integral_nonneg h1r_lt.le fun _ _ ↦ sq_nonneg _
      have harc_ge : (1 - r) * (4 * (1 - r) ^ 2)⁻¹ ≤
          ∫ θ in (0 : ℝ)..(1 - r), ‖(1 - circleMap 0 r θ)⁻¹‖ ^ 2 := by
        have hconst :
            ∫ _θ in (0 : ℝ)..(1 - r), (4 * (1 - r) ^ 2)⁻¹ = (1 - r) * (4 * (1 - r) ^ 2)⁻¹ := by
          simp [smul_eq_mul]; ring
        rw [← hconst]
        refine intervalIntegral.integral_mono_on h1r.le intervalIntegrable_const
          (hci.mono_set (by rw [uIcc_of_le h1r.le, uIcc_of_le Real.two_pi_pos.le]
                            exact Icc_subset_Icc_right h1r_lt.le)) fun θ hθ ↦ ?_
        have hsq : ‖1 - circleMap 0 r θ‖ ^ 2 = (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
          rw [circleMap, zero_add, Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
            have h := Real.cos_two_mul' (θ / 2)
            rw [mul_div_cancel₀ _ two_ne_zero] at h
            linarith [Real.sin_sq_add_cos_sq (θ / 2)]
          have hsc := Real.sin_sq_add_cos_sq θ
          nlinarith
        have hsin : Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 / 4 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := θ / 2)) 2
          rw [sq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_pow, sq_abs] at h1
          linarith
        have hle_sq : ‖1 - circleMap 0 r θ‖ ^ 2 ≤ 4 * (1 - r) ^ 2 := by
          rw [hsq]
          have hr_le : 4 * r * Real.sin (θ / 2) ^ 2 ≤ (1 - r) ^ 2 := by
            calc
              4 * r * Real.sin (θ / 2) ^ 2 ≤ 4 * 1 * (θ ^ 2 / 4) :=
                mul_le_mul (by linarith) hsin (sq_nonneg _) (by positivity)
              _ = θ ^ 2 := by ring
              _ ≤ (1 - r) ^ 2 := pow_le_pow_left₀ hθ.1 hθ.2 2
          nlinarith
        have hne : 1 - circleMap 0 r θ ≠ 0 := fun h0 ↦ by
          have h1 : circleMap 0 r θ = 1 := (sub_eq_zero.mp h0).symm
          have hr_pos : 0 < r := by linarith
          have hn : ‖circleMap 0 r θ‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr_pos]
          rw [h1, norm_one] at hn; linarith
        rw [norm_inv, inv_pow]
        exact inv_anti₀ (sq_pos_of_pos (norm_pos_iff.mpr hne)) hle_sq
      calc
        (8 * Real.pi)⁻¹ * (1 - r)⁻¹
            = (2 * Real.pi)⁻¹ * ((1 - r) * (4 * (1 - r) ^ 2)⁻¹) := by
              field_simp [Real.pi_ne_zero, h1r.ne']; ring
        _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(1 - r), ‖(1 - circleMap 0 r θ)⁻¹‖ ^ 2 :=
            mul_le_mul_of_nonneg_left harc_ge (inv_nonneg.mpr Real.two_pi_pos.le)
        _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖(1 - circleMap 0 r θ)⁻¹‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
            linarith [hsplit, htail_nn]
    calc
      (8 * Real.pi)⁻¹ * (1 - r)⁻¹ ≤ (2 * r) * ((8 * Real.pi)⁻¹ * (1 - r)⁻¹) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ (2 * r) * Real.circleAverage (fun z : ℂ ↦ ‖(1 - z)⁻¹‖ ^ 2) 0 r :=
          mul_le_mul_of_nonneg_left havg_ge (by linarith)
  have hinv_int : IntegrableOn (fun r : ℝ ↦ (1 - r)⁻¹) (Ioo (1 / 2 : ℝ) 1) volume := by
    have haesm :
        AEStronglyMeasurable (fun r : ℝ ↦ (1 - r)⁻¹) (volume.restrict (Ioo (1 / 2 : ℝ) 1)) :=
      (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
        fun r hr ↦ by linarith [hr.2]).aestronglyMeasurable measurableSet_Ioo
    refine (hsub.const_mul (8 * Real.pi)).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hr.2).le)]
    have hmul := mul_le_mul_of_nonneg_left (hlow r hr) (show 0 ≤ 8 * Real.pi by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
  have h0_int : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Ioo (0 : ℝ) (1 / 2)) volume := by
    have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Ioo (1 / 2 : ℝ) 1 = Ioo (0 : ℝ) (1 / 2) := by
      ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    have hcomp := ((Measure.measurePreserving_sub_left volume 1).integrableOn_comp_preimage
      (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding).mpr hinv_int
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun u _ ↦ by simp) measurableSet_Ioo
  have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioo (0 : ℝ) (1 / 2)) volume :=
    h0_int.congr_fun (fun u _ ↦ (Real.rpow_neg_one u).symm) measurableSet_Ioo
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hpow
  linarith

end ParsevalAndWitness

end WeightedBergman

end Papers.arxiv_2203_12349
