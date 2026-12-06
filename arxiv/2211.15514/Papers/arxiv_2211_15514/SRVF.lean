module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Basu Bal, Xiaoyang Guo, Tom Needham,
   Anuj Srivastava, "Statistical Shape Analysis of Shape Graphs with Applications to Retinal
   Blood-Vessel Networks", arXiv:2211.15514 (v1), https://arxiv.org/abs/2211.15514. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2211_15514.AttributedGraph

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Full $L^2([0, 1], \mathbb{R}^2) // \Gamma$ Elastic Shape Space

This module extends the continuous-SRVF submodel of `Papers.arxiv_2211_15514.AttributedGraph` to the
full Hilbert-space SRVF carrier $L^2([0, 1], \mathbb{R}^2)$ and its elastic shape quotient
$\mathcal{S} = L^2([0, 1], \mathbb{R}^2) // \Gamma$ from Section 2.2 of Aditi Basu Bal,
Xiaoyang Guo, Tom Needham, and Anuj Srivastava, *Statistical Shape Analysis of Shape Graphs with
Applications to Retinal Blood-Vessel Networks* (`arXiv:2211.15514v1`).

## Main definitions and results

* `unitIntervalMeasure`, `L2SRVF`: Lebesgue measure restricted to `[0, 1]` and the real Hilbert
  space `L2SRVF = MeasureTheory.Lp PlanarPoint 2 unitIntervalMeasure` ($L^2([0, 1], \mathbb{R}^2)$).
* `srvfActionL2`, `dist_srvfActionL2`, `srvfActionL2_comp`, `srvfActionL2_symm`: the right
  isometric action of `UnitIntervalDiffeo` (`Γ`) on all of `L2SRVF`.
* `srvfDistL2`, `SRVF`, `instPseudoMetricSpaceSRVF`, `SRVFShape`: the full elastic SRV
  pseudometric `d_SRV` on `L2SRVF` and its canonical separation quotient `MetricSpace`
  `SRVFShape = SeparationQuotient SRVF`.
* `ContinuousSRVF.toSRVF`, `ContinuousSRVFShape.toSRVFShape`, `PlanarCurveEdge.toSRVF`,
  `PlanarCurveEdge.toSRVFShape`: isometric embeddings of the continuous submodel and smooth
  immersed curves into `SRVF` / `SRVFShape`.
* `stepL2SRVF`, `stepSRVF`, `stepSRVF_dist_zero`, `stepL2SRVF_not_continuous`: non-continuous
  step-function witness in `L2SRVF` verifying that `SRVF` / `SRVFShape` strictly extend
  `ContinuousSRVF` / `ContinuousSRVFShape`.
-/

public section

namespace Papers.arxiv_2211_15514

open Set MeasureTheory Filter
open scoped BigOperators ENNReal

/-! ### Full Hilbert space `L2SRVF = L²([0, 1], ℝ²)` and `Γ`-isometry -/

/-- Lebesgue measure restricted to the closed unit interval `[0, 1]`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Icc (0 : ℝ) 1) := by
  rfl

theorem unitIntervalMeasure_univ_eq_one : unitIntervalMeasure Set.univ = 1 := by
  simp [unitIntervalMeasure]

theorem unitIntervalMeasure_univ_lt_top : unitIntervalMeasure Set.univ < ⊤ := by
  rw [unitIntervalMeasure_univ_eq_one]
  exact ENNReal.one_lt_top

theorem unitIntervalMeasure_isFiniteMeasure : IsFiniteMeasure unitIntervalMeasure :=
  ⟨unitIntervalMeasure_univ_lt_top⟩

/-- The full real Hilbert space $L^2([0, 1], \mathbb{R}^2)$ of square-integrable SRVFs on
`[0, 1]` with respect to `unitIntervalMeasure`. -/
abbrev L2SRVF : Type :=
  MeasureTheory.Lp PlanarPoint 2 unitIntervalMeasure

private theorem unitIntervalDiffeo_image_Icc (γ : UnitIntervalDiffeo) :
    γ.toFun '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact γ.mapsTo_Icc ht
  · intro hs
    have hmem : γ.invFun s ∈ Icc (0 : ℝ) 1 := by
      rw [← γ.symm_toFun]
      exact γ.symm.mapsTo_Icc hs
    exact ⟨γ.invFun s, hmem, γ.right_inv s hs⟩

private theorem lintegral_Icc_comp_unitIntervalDiffeo (γ : UnitIntervalDiffeo)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (deriv γ.toFun t) * g (γ.toFun t) =
      ∫⁻ s in Icc (0 : ℝ) 1, g s := by
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ.toFun (deriv γ.toFun t) (Icc 0 1) t :=
    fun t ht ↦ (γ.differentiableAt_toFun ht).hasDerivAt.hasDerivWithinAt
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hderiv
    γ.strictMonoOn_toFun.injOn g
  rw [unitIntervalDiffeo_image_Icc γ] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
  rw [abs_of_pos (γ.deriv_toFun_pos t ht)]

private theorem ae_comp_unitIntervalDiffeo_of_ae {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂unitIntervalMeasure, P s) (γ : UnitIntervalDiffeo) :
    ∀ᵐ t ∂unitIntervalMeasure, P (γ.toFun t) := by
  have hzero : volume (Icc (0 : ℝ) 1 ∩ {s | ¬P s}) = 0 := by
    have h1 := ae_iff.mp hP
    rw [unitIntervalMeasure, Measure.restrict_apply' measurableSet_Icc] at h1
    simpa [Set.inter_comm] using h1
  obtain ⟨N, hNsub, hNmeas, hNvol⟩ := exists_measurable_superset_of_null hzero
  let N₀ : Set ℝ := N ∩ Icc (0 : ℝ) 1
  have hN₀_meas : MeasurableSet N₀ := hNmeas.inter measurableSet_Icc
  have hN₀_vol : volume N₀ = 0 := measure_mono_null Set.inter_subset_left hNvol
  have hinv_deriv :
      ∀ s ∈ N₀, HasDerivWithinAt γ.invFun (deriv γ.invFun s) N₀ s :=
    fun s hs ↦ (γ.differentiableAt_invFun hs.2).hasDerivAt.hasDerivWithinAt
  have hinv_mono : StrictMonoOn γ.invFun (Icc (0 : ℝ) 1) := by
    simpa [γ.symm_toFun] using γ.symm.strictMonoOn_toFun
  have hinv_inj : InjOn γ.invFun N₀ :=
    hinv_mono.injOn.mono Set.inter_subset_right
  have himg_vol : volume (γ.invFun '' N₀) = 0 := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul hN₀_meas hinv_deriv hinv_inj
      (fun _ ↦ (1 : ℝ≥0∞))
    have hzero_int :
        ∫⁻ s in N₀, ENNReal.ofReal |deriv γ.invFun s| * 1 = 0 := by
      simp [Measure.restrict_eq_zero.mpr hN₀_vol]
    rw [hzero_int] at h
    simpa [setLIntegral_one] using h
  rw [unitIntervalMeasure, ae_restrict_iff' measurableSet_Icc]
  have hae : ∀ᵐ t ∂volume, t ∉ γ.invFun '' N₀ := by
    rw [ae_iff]
    convert himg_vol using 2
    ext t
    simp
  refine hae.mono fun t ht htm ↦ ?_
  by_contra hnP
  have hmem : γ.toFun t ∈ N₀ := ⟨hNsub ⟨γ.mapsTo_Icc htm, hnP⟩, γ.mapsTo_Icc htm⟩
  exact ht ⟨γ.toFun t, hmem, γ.left_inv t htm⟩

private theorem aestronglyMeasurable_comp_unitIntervalDiffeo {f : ℝ → PlanarPoint}
    (hf : AEStronglyMeasurable f unitIntervalMeasure) (γ : UnitIntervalDiffeo) :
    AEStronglyMeasurable (fun t ↦ f (γ.toFun t)) unitIntervalMeasure := by
  let g := hf.mk f
  have hfg : f =ᵐ[unitIntervalMeasure] g := hf.ae_eq_mk
  have hg_meas : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hclamp_cont : Continuous (fun t : ℝ ↦ γ.toFun (max 0 (min 1 t))) := by
    refine γ.continuousOn_toFun.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun t ↦ ?_
    refine ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩
  have hmeas_comp : StronglyMeasurable (fun t : ℝ ↦ g (γ.toFun (max 0 (min 1 t)))) :=
    hg_meas.comp_measurable hclamp_cont.measurable
  refine ⟨_, hmeas_comp, ?_⟩
  filter_upwards [ae_comp_unitIntervalDiffeo_of_ae hfg γ,
    ae_restrict_mem measurableSet_Icc] with t ht htm
  have hclamp : max 0 (min 1 t) = t := by
    rw [min_eq_right htm.2, max_eq_right htm.1]
  simpa [hclamp] using ht

private theorem aestronglyMeasurable_srvfAction {f : ℝ → PlanarPoint}
    (hf : AEStronglyMeasurable f unitIntervalMeasure) (γ : UnitIntervalDiffeo) :
    AEStronglyMeasurable (srvfAction f γ.toFun) unitIntervalMeasure := by
  have hsqrt : ContinuousOn (fun t ↦ Real.sqrt (deriv γ.toFun t)) (Icc 0 1) :=
    Continuous.comp_continuousOn Real.continuous_sqrt γ.continuousOn_deriv_toFun
  have hsqrt_meas :
      AEStronglyMeasurable (fun t ↦ Real.sqrt (deriv γ.toFun t)) unitIntervalMeasure :=
    hsqrt.aestronglyMeasurable measurableSet_Icc
  have heq : srvfAction f γ.toFun = (fun t ↦ Real.sqrt (deriv γ.toFun t)) •
      (fun t ↦ f (γ.toFun t)) := by
    ext t i
    simp [srvfAction_def]
  rw [heq]
  exact hsqrt_meas.smul (aestronglyMeasurable_comp_unitIntervalDiffeo hf γ)

private theorem eLpNorm_srvfAction_eq {f : ℝ → PlanarPoint}
    (hf : AEStronglyMeasurable f unitIntervalMeasure) (γ : UnitIntervalDiffeo) :
    eLpNorm (srvfAction f γ.toFun) 2 unitIntervalMeasure =
      eLpNorm f 2 unitIntervalMeasure := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (aestronglyMeasurable_srvfAction hf γ),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  have hcongr :
      ∫⁻ t in Icc (0 : ℝ) 1, ‖srvfAction f γ.toFun t‖ₑ ^ (2 : ℝ) =
        ∫⁻ t in Icc (0 : ℝ) 1,
          ENNReal.ofReal (deriv γ.toFun t) * ‖f (γ.toFun t)‖ₑ ^ (2 : ℝ) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hder : 0 ≤ deriv γ.toFun t := (γ.deriv_toFun_pos t ht).le
    rw [srvfAction_def, eNorm_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.rpow_two, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hder]
  rw [unitIntervalMeasure, hcongr, lintegral_Icc_comp_unitIntervalDiffeo γ
    (fun s ↦ ‖f s‖ₑ ^ (2 : ℝ))]

private theorem memLp_srvfAction {f : ℝ → PlanarPoint}
    (hf : MemLp f 2 unitIntervalMeasure) (γ : UnitIntervalDiffeo) :
    MemLp (srvfAction f γ.toFun) 2 unitIntervalMeasure := by
  rw [memLp_iff, eLpNorm_srvfAction_eq hf.aestronglyMeasurable γ]
  exact hf.eLpNorm_lt_top

/-- The right isometric action `(q, γ) ↦ (q ∘ γ) √(γ')` of `UnitIntervalDiffeo` (`Γ`) on
arbitrary square-integrable SRVFs `q : L2SRVF`. -/
noncomputable def srvfActionL2 (q : L2SRVF) (γ : UnitIntervalDiffeo) : L2SRVF :=
  MemLp.toLp (srvfAction q γ.toFun) (memLp_srvfAction (Lp.memLp q) γ)

theorem srvfActionL2_ae_eq (q : L2SRVF) (γ : UnitIntervalDiffeo) :
    srvfActionL2 q γ =ᵐ[unitIntervalMeasure] srvfAction q γ.toFun :=
  MemLp.coeFn_toLp _

theorem srvfActionL2_sub (q₁ q₂ : L2SRVF) (γ : UnitIntervalDiffeo) :
    srvfActionL2 (q₁ - q₂) γ = srvfActionL2 q₁ γ - srvfActionL2 q₂ γ := by
  ext1
  refine ((srvfActionL2_ae_eq (q₁ - q₂) γ).trans ?_).trans
    (((srvfActionL2_ae_eq q₁ γ).sub (srvfActionL2_ae_eq q₂ γ)).symm.trans
      (Lp.coeFn_sub (srvfActionL2 q₁ γ) (srvfActionL2 q₂ γ)).symm)
  filter_upwards [ae_comp_unitIntervalDiffeo_of_ae (Lp.coeFn_sub q₁ q₂) γ] with t ht
  simp only [Pi.sub_apply] at ht ⊢
  rw [srvfAction_def, srvfAction_def, srvfAction_def, ht, smul_sub]

@[simp]
theorem srvfActionL2_zero (γ : UnitIntervalDiffeo) :
    srvfActionL2 0 γ = 0 := by
  ext1
  refine (srvfActionL2_ae_eq 0 γ).trans ?_
  filter_upwards [ae_comp_unitIntervalDiffeo_of_ae
    (Lp.coeFn_zero PlanarPoint 2 unitIntervalMeasure) γ,
    Lp.coeFn_zero PlanarPoint 2 unitIntervalMeasure] with t ht h0
  rw [srvfAction_def, ht, Pi.zero_apply, smul_zero, h0, Pi.zero_apply]

@[simp]
theorem norm_srvfActionL2 (q : L2SRVF) (γ : UnitIntervalDiffeo) :
    ‖srvfActionL2 q γ‖ = ‖q‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae (srvfActionL2_ae_eq q γ),
    eLpNorm_srvfAction_eq (Lp.aestronglyMeasurable q) γ]

@[simp]
theorem dist_srvfActionL2 (q₁ q₂ : L2SRVF) (γ : UnitIntervalDiffeo) :
    dist (srvfActionL2 q₁ γ) (srvfActionL2 q₂ γ) = dist q₁ q₂ := by
  rw [dist_eq_norm, dist_eq_norm, ← srvfActionL2_sub, norm_srvfActionL2]

@[simp]
theorem srvfActionL2_id (q : L2SRVF) :
    srvfActionL2 q UnitIntervalDiffeo.id = q := by
  ext1
  filter_upwards [srvfActionL2_ae_eq q UnitIntervalDiffeo.id] with t ht
  simpa [srvfAction_id] using ht

theorem srvfActionL2_comp (q : L2SRVF) (γ₁ γ₂ : UnitIntervalDiffeo) :
    srvfActionL2 (srvfActionL2 q γ₁) γ₂ = srvfActionL2 q (γ₁.comp γ₂) := by
  ext1
  filter_upwards [srvfActionL2_ae_eq (srvfActionL2 q γ₁) γ₂,
    ae_comp_unitIntervalDiffeo_of_ae (srvfActionL2_ae_eq q γ₁) γ₂,
    ae_restrict_mem measurableSet_Icc, srvfActionL2_ae_eq q (γ₁.comp γ₂)] with s hs1 hs2 hm hcomp
  rw [hs1, srvfAction_def, hs2, ← srvfAction_def, srvfAction_comp q γ₁ γ₂ hm, hcomp]

@[simp]
theorem srvfActionL2_symm (q : L2SRVF) (γ : UnitIntervalDiffeo) :
    srvfActionL2 (srvfActionL2 q γ) γ.symm = q := by
  ext1
  filter_upwards [srvfActionL2_ae_eq (srvfActionL2 q γ) γ.symm,
    ae_comp_unitIntervalDiffeo_of_ae (srvfActionL2_ae_eq q γ) γ.symm,
    ae_restrict_mem measurableSet_Icc] with s hs1 hs2 hm
  rw [hs1, srvfAction_def, hs2, ← srvfAction_def, srvfAction_symm q γ hm]

@[simp]
theorem srvfActionL2_symm_left (q : L2SRVF) (γ : UnitIntervalDiffeo) :
    srvfActionL2 (srvfActionL2 q γ.symm) γ = q := by
  ext1
  filter_upwards [srvfActionL2_ae_eq (srvfActionL2 q γ.symm) γ,
    ae_comp_unitIntervalDiffeo_of_ae (srvfActionL2_ae_eq q γ.symm) γ,
    ae_restrict_mem measurableSet_Icc] with s hs1 hs2 hm
  have hleft : γ.symm.toFun (γ.toFun s) = s := by
    rw [γ.symm_toFun]
    exact γ.left_inv s hm
  have hmul : deriv γ.symm.toFun (γ.toFun s) * deriv γ.toFun s = 1 := by
    have hprod := γ.symm.deriv_toFun_mul_deriv_invFun hm
    rwa [γ.symm_invFun] at hprod
  have hsqrt : Real.sqrt (deriv γ.toFun s) * Real.sqrt (deriv γ.symm.toFun (γ.toFun s)) = 1 := by
    rw [← Real.sqrt_mul (γ.deriv_toFun_pos s hm).le, mul_comm, hmul, Real.sqrt_one]
  rw [hs1, srvfAction_def, hs2, srvfAction_def, smul_smul, hsqrt, one_smul, hleft]

/-! ### Full elastic SRV pseudometric `d_SRV`, `SRVF`, and quotient `MetricSpace` `SRVFShape` -/

/-- The elastic SRV pseudometric $d_{\mathrm{SRV}}([q_0], [q_1]) =
\inf_{\gamma \in \Gamma} \|q_0 - (q_1 \circ \gamma)\sqrt{\dot{\gamma}}\|_{L^2}$ on all of
`L2SRVF = L²([0, 1], ℝ²)`. -/
noncomputable def srvfDistL2 (q₁ q₂ : L2SRVF) : ℝ :=
  ⨅ γ : UnitIntervalDiffeo, dist q₁ (srvfActionL2 q₂ γ)

theorem srvfDistL2_def (q₁ q₂ : L2SRVF) :
    srvfDistL2 q₁ q₂ = ⨅ γ : UnitIntervalDiffeo, dist q₁ (srvfActionL2 q₂ γ) := by
  rfl

theorem srvfDistL2_nonneg (q₁ q₂ : L2SRVF) : 0 ≤ srvfDistL2 q₁ q₂ :=
  Real.iInf_nonneg fun _ ↦ dist_nonneg

theorem srvfDistL2_le (q₁ q₂ : L2SRVF) (γ : UnitIntervalDiffeo) :
    srvfDistL2 q₁ q₂ ≤ dist q₁ (srvfActionL2 q₂ γ) :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩ γ

@[simp]
theorem srvfDistL2_self (q : L2SRVF) : srvfDistL2 q q = 0 := by
  refine le_antisymm ?_ (srvfDistL2_nonneg q q)
  calc
    srvfDistL2 q q ≤ dist q (srvfActionL2 q UnitIntervalDiffeo.id) :=
      srvfDistL2_le q q UnitIntervalDiffeo.id
    _ = 0 := by simp

theorem srvfDistL2_comm (q₁ q₂ : L2SRVF) :
    srvfDistL2 q₁ q₂ = srvfDistL2 q₂ q₁ := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun γ ↦ ?_
    have h1 := srvfDistL2_le q₁ q₂ γ.symm
    have h2 : dist q₁ (srvfActionL2 q₂ γ.symm) = dist q₂ (srvfActionL2 q₁ γ) := by
      rw [← dist_srvfActionL2 q₁ (srvfActionL2 q₂ γ.symm) γ, srvfActionL2_symm_left, dist_comm]
    linarith
  · refine le_ciInf fun γ ↦ ?_
    have h1 := srvfDistL2_le q₂ q₁ γ.symm
    have h2 : dist q₂ (srvfActionL2 q₁ γ.symm) = dist q₁ (srvfActionL2 q₂ γ) := by
      rw [← dist_srvfActionL2 q₂ (srvfActionL2 q₁ γ.symm) γ, srvfActionL2_symm_left, dist_comm]
    linarith

theorem srvfDistL2_triangle (q₁ q₂ q₃ : L2SRVF) :
    srvfDistL2 q₁ q₃ ≤ srvfDistL2 q₁ q₂ + srvfDistL2 q₂ q₃ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ₁, hγ₁⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (srvfDistL2 q₁ q₂) (half_pos hε))
  obtain ⟨γ₂, hγ₂⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (srvfDistL2 q₂ q₃) (half_pos hε))
  have htri :
      dist q₁ (srvfActionL2 q₃ (γ₂.comp γ₁)) ≤
        dist q₁ (srvfActionL2 q₂ γ₁) + dist (srvfActionL2 q₂ γ₁) (srvfActionL2 q₃ (γ₂.comp γ₁)) :=
    dist_triangle _ _ _
  have hiso :
      dist (srvfActionL2 q₂ γ₁) (srvfActionL2 q₃ (γ₂.comp γ₁)) = dist q₂ (srvfActionL2 q₃ γ₂) := by
    rw [← srvfActionL2_comp, dist_srvfActionL2]
  calc
    srvfDistL2 q₁ q₃ ≤ dist q₁ (srvfActionL2 q₃ (γ₂.comp γ₁)) := srvfDistL2_le q₁ q₃ (γ₂.comp γ₁)
    _ ≤ dist q₁ (srvfActionL2 q₂ γ₁) + dist q₂ (srvfActionL2 q₃ γ₂) := by linarith
    _ ≤ (srvfDistL2 q₁ q₂ + ε / 2) + (srvfDistL2 q₂ q₃ + ε / 2) := by linarith
    _ = srvfDistL2 q₁ q₂ + srvfDistL2 q₂ q₃ + ε := by ring

@[simp]
theorem srvfDistL2_srvfActionL2_right (q₁ q₂ : L2SRVF) (γ₀ : UnitIntervalDiffeo) :
    srvfDistL2 q₁ (srvfActionL2 q₂ γ₀) = srvfDistL2 q₁ q₂ := by
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun γ ↦ ?_
    have hcomp := srvfDistL2_le q₁ (srvfActionL2 q₂ γ₀) (γ₀.symm.comp γ)
    rw [← srvfActionL2_comp, srvfActionL2_symm] at hcomp
    exact hcomp
  · refine le_ciInf fun γ ↦ ?_
    simpa [srvfActionL2_comp] using srvfDistL2_le q₁ q₂ (γ₀.comp γ)

@[simp]
theorem srvfDistL2_srvfActionL2_left (q₁ q₂ : L2SRVF) (γ₀ : UnitIntervalDiffeo) :
    srvfDistL2 (srvfActionL2 q₁ γ₀) q₂ = srvfDistL2 q₁ q₂ := by
  rw [srvfDistL2_comm, srvfDistL2_srvfActionL2_right, srvfDistL2_comm]

/-- A square-integrable SRVF `q ∈ L²([0, 1], ℝ²)`, carrying the elastic SRV pseudometric
`srvfDistL2` (`d_SRV`) rather than the bare `L²` norm. -/
@[ext]
structure SRVF where
  /-- Underlying element of `L2SRVF = L²([0, 1], ℝ²)`. -/
  toLp : L2SRVF

/-- The null SRVF `0 ∈ L²([0, 1], ℝ²)`. -/
noncomputable def SRVF.zero : SRVF where
  toLp := 0

@[simp]
theorem SRVF.zero_toLp : SRVF.zero.toLp = 0 := by
  rfl

/-- Canonical elastic SRV pseudometric space structure on `SRVF = L²([0, 1], ℝ²)`. -/
noncomputable instance instPseudoMetricSpaceSRVF : PseudoMetricSpace SRVF where
  dist q₁ q₂ := srvfDistL2 q₁.toLp q₂.toLp
  dist_self q := srvfDistL2_self q.toLp
  dist_comm q₁ q₂ := srvfDistL2_comm q₁.toLp q₂.toLp
  dist_triangle q₁ q₂ q₃ := srvfDistL2_triangle q₁.toLp q₂.toLp q₃.toLp

theorem SRVF.dist_eq (q₁ q₂ : SRVF) :
    dist q₁ q₂ = srvfDistL2 q₁.toLp q₂.toLp := by
  rfl

@[simp]
theorem SRVF.dist_zero_right (q : SRVF) : dist q SRVF.zero = ‖q.toLp‖ := by
  rw [SRVF.dist_eq, SRVF.zero_toLp, srvfDistL2_def]
  have hconst : (fun γ : UnitIntervalDiffeo ↦ dist q.toLp (srvfActionL2 0 γ)) =
      fun _ ↦ ‖q.toLp‖ := by
    ext γ
    simp
  rw [hconst, ciInf_const]

/-- The full elastic curve shape space $\mathcal{S} = \{[q] \mid q \in L^2([0, 1], \mathbb{R}^2)\}$
from Section 2.2 of `arXiv:2211.15514v1`, realized as the canonical Mathlib `MetricSpace`
separation quotient of `SRVF` modulo zero elastic SRV pseudodistance `d_SRV`. -/
abbrev SRVFShape : Type :=
  SeparationQuotient SRVF

/-- Quotient projection `q ↦ [q]` from `SRVF` to `SRVFShape`. -/
noncomputable def toSRVFShape (q : SRVF) : SRVFShape :=
  SeparationQuotient.mk q

theorem toSRVFShape_def (q : SRVF) :
    toSRVFShape q = SeparationQuotient.mk q := by
  rfl

@[simp]
theorem dist_toSRVFShape (q₁ q₂ : SRVF) :
    dist (toSRVFShape q₁) (toSRVFShape q₂) = dist q₁ q₂ := by
  rw [toSRVFShape_def, toSRVFShape_def, SeparationQuotient.dist_mk]

/-- The null curve shape `[0] ∈ SRVFShape`. -/
noncomputable def SRVFShape.zero : SRVFShape :=
  toSRVFShape SRVF.zero

theorem SRVFShape.zero_def :
    SRVFShape.zero = toSRVFShape SRVF.zero := by
  rfl

/-- Reparameterization invariance in `SRVFShape`: acting by any `γ ∈ Γ` preserves the shape
equivalence class `[q]`. -/
@[simp]
theorem toSRVFShape_srvfActionL2 (q : SRVF) (γ : UnitIntervalDiffeo) :
    toSRVFShape ⟨srvfActionL2 q.toLp γ⟩ = toSRVFShape q := by
  rw [← dist_eq_zero, dist_toSRVFShape, SRVF.dist_eq, srvfDistL2_srvfActionL2_left,
    srvfDistL2_self]

/-! ### Isometric embedding of `ContinuousSRVF` / `PlanarCurveEdge` and discontinuous witness -/

private theorem memLp_of_continuousOn {f : ℝ → PlanarPoint} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 unitIntervalMeasure := by
  have : IsFiniteMeasure unitIntervalMeasure := unitIntervalMeasure_isFiniteMeasure
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by norm_num⟩ hf.norm
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) ‖f t₀‖ ?_
  rw [unitIntervalMeasure, ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun t ht ↦ ht₀ ht

/-- Canonical embedding of a continuous SRVF `q : ContinuousSRVF` into `L2SRVF`. -/
noncomputable def ContinuousSRVF.toL2SRVF (q : ContinuousSRVF) : L2SRVF :=
  MemLp.toLp q.toFun (memLp_of_continuousOn q.continuousOn)

theorem ContinuousSRVF.toL2SRVF_ae_eq (q : ContinuousSRVF) :
    q.toL2SRVF =ᵐ[unitIntervalMeasure] q.toFun :=
  MemLp.coeFn_toLp _

/-- Canonical embedding of `ContinuousSRVF` into `SRVF`. -/
noncomputable def ContinuousSRVF.toSRVF (q : ContinuousSRVF) : SRVF :=
  ⟨q.toL2SRVF⟩

@[simp]
theorem ContinuousSRVF.toSRVF_toLp (q : ContinuousSRVF) :
    q.toSRVF.toLp = q.toL2SRVF := by
  rfl

@[simp]
theorem ContinuousSRVF.zero_toL2SRVF :
    ContinuousSRVF.zero.toL2SRVF = 0 := by
  ext1
  refine ContinuousSRVF.zero.toL2SRVF_ae_eq.trans ?_
  filter_upwards [Lp.coeFn_zero PlanarPoint 2 unitIntervalMeasure] with t ht
  rw [ht, ContinuousSRVF.zero_toFun]

@[simp]
theorem ContinuousSRVF.zero_toSRVF :
    ContinuousSRVF.zero.toSRVF = SRVF.zero := by
  ext1
  simp

private theorem norm_toLp_sub_eq_srvfL2Dist {f g : ℝ → PlanarPoint}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    dist (MemLp.toLp f (memLp_of_continuousOn hf)) (MemLp.toLp g (memLp_of_continuousOn hg)) =
      srvfL2Dist f g := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [dist_eq_norm, Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable _), srvfL2Dist_def]
  simp only [ENNReal.toReal_ofNat]
  have hcongr :
      ∫⁻ t, ‖(MemLp.toLp f (memLp_of_continuousOn hf) -
          MemLp.toLp g (memLp_of_continuousOn hg)) t‖ₑ ^ (2 : ℝ) ∂unitIntervalMeasure =
        ∫⁻ t, ENNReal.ofReal (‖f t - g t‖ ^ 2) ∂unitIntervalMeasure := by
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (MemLp.toLp f (memLp_of_continuousOn hf))
      (MemLp.toLp g (memLp_of_continuousOn hg)),
      MemLp.coeFn_toLp (memLp_of_continuousOn hf),
      MemLp.coeFn_toLp (memLp_of_continuousOn hg)] with t hsub htf htg
    rw [hsub, Pi.sub_apply, htf, htg, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    simp [ENNReal.ofReal, Real.toNNReal_of_nonneg (norm_nonneg _)]
    rfl
  have hint_eq :
      ∫⁻ t, ENNReal.ofReal (‖f t - g t‖ ^ 2) ∂unitIntervalMeasure =
        ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖f t - g t‖ ^ 2) := by
    have hcont : ContinuousOn (fun t ↦ ‖f t - g t‖ ^ 2) (Icc 0 1) :=
      (hf.sub hg).norm.pow 2
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, unitIntervalMeasure_def]
    exact (ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖f t - g t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  rw [hcongr, hint_eq, ENNReal.ofReal_rpow_of_nonneg hnonneg (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _), ← Real.sqrt_eq_rpow]

theorem ContinuousSRVF.toL2SRVF_srvfAction (q : ContinuousSRVF) (γ : UnitIntervalDiffeo) :
    srvfActionL2 q.toL2SRVF γ =
      (⟨srvfAction q.toFun γ.toFun, continuousOn_srvfAction q.continuousOn γ⟩ :
        ContinuousSRVF).toL2SRVF := by
  ext1
  refine (srvfActionL2_ae_eq q.toL2SRVF γ).trans ?_
  refine EventuallyEq.trans ?_ (ContinuousSRVF.toL2SRVF_ae_eq _).symm
  filter_upwards [ae_comp_unitIntervalDiffeo_of_ae q.toL2SRVF_ae_eq γ] with t ht
  rw [srvfAction_def, ht, ← srvfAction_def]

/-- The inclusion `ContinuousSRVF → SRVF` is an isometry for `d_SRV`. -/
@[simp]
theorem ContinuousSRVF.dist_toSRVF (q₁ q₂ : ContinuousSRVF) :
    dist q₁.toSRVF q₂.toSRVF = dist q₁ q₂ := by
  rw [SRVF.dist_eq, srvfDistL2_def, ContinuousSRVF.dist_eq, srvfDist_def]
  congr 1
  ext γ
  rw [ContinuousSRVF.toSRVF_toLp, ContinuousSRVF.toSRVF_toLp, ContinuousSRVF.toL2SRVF_srvfAction]
  exact norm_toLp_sub_eq_srvfL2Dist q₁.continuousOn (continuousOn_srvfAction q₂.continuousOn γ)

/-- Canonical isometric embedding `ContinuousSRVFShape → SRVFShape`. -/
noncomputable def ContinuousSRVFShape.toSRVFShape (x : ContinuousSRVFShape) : SRVFShape :=
  SeparationQuotient.lift (fun q : ContinuousSRVF ↦ Papers.arxiv_2211_15514.toSRVFShape q.toSRVF)
    (fun q₁ q₂ h ↦ by
      rw [← dist_eq_zero, dist_toSRVFShape, ContinuousSRVF.dist_toSRVF,
        ← dist_toContinuousSRVFShape, toContinuousSRVFShape_def, toContinuousSRVFShape_def,
        SeparationQuotient.mk_eq_mk.mpr h, dist_self]) x

@[simp]
theorem ContinuousSRVFShape.toSRVFShape_mk (q : ContinuousSRVF) :
    (toContinuousSRVFShape q).toSRVFShape = Papers.arxiv_2211_15514.toSRVFShape q.toSRVF := by
  rw [toContinuousSRVFShape_def]
  exact SeparationQuotient.lift_mk _ _

@[simp]
theorem ContinuousSRVFShape.zero_toSRVFShape :
    ContinuousSRVFShape.zero.toSRVFShape = SRVFShape.zero := by
  rw [ContinuousSRVFShape.zero_def, ContinuousSRVFShape.toSRVFShape_mk,
    ContinuousSRVF.zero_toSRVF, SRVFShape.zero_def]

/-- `ContinuousSRVFShape.toSRVFShape` is an isometric embedding of `ContinuousSRVFShape` into
`SRVFShape`. -/
@[simp]
theorem ContinuousSRVFShape.dist_toSRVFShape (x y : ContinuousSRVFShape) :
    dist x.toSRVFShape y.toSRVFShape = dist x y := by
  obtain ⟨q₁, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨q₂, rfl⟩ := SeparationQuotient.surjective_mk y
  rw [← toContinuousSRVFShape_def, ← toContinuousSRVFShape_def,
    ContinuousSRVFShape.toSRVFShape_mk, ContinuousSRVFShape.toSRVFShape_mk,
    Papers.arxiv_2211_15514.dist_toSRVFShape, ContinuousSRVF.dist_toSRVF,
    Papers.arxiv_2211_15514.dist_toContinuousSRVFShape]

/-- Full `SRVF` representative of a smooth immersed `PlanarCurveEdge`. -/
noncomputable def PlanarCurveEdge.toSRVF (C : PlanarCurveEdge) : SRVF :=
  C.toContinuousSRVF.toSRVF

/-- Elastic curve shape class `[q_C] ∈ SRVFShape` of a smooth immersed `PlanarCurveEdge`. -/
noncomputable def PlanarCurveEdge.toSRVFShape (C : PlanarCurveEdge) : SRVFShape :=
  C.toContinuousSRVFShape.toSRVFShape

theorem PlanarCurveEdge.toSRVFShape_def (C : PlanarCurveEdge) :
    C.toSRVFShape = Papers.arxiv_2211_15514.toSRVFShape C.toSRVF := by
  rw [PlanarCurveEdge.toSRVFShape, C.toContinuousSRVFShape_def,
    ContinuousSRVFShape.toSRVFShape_mk]
  rfl

/-- Distance in `SRVFShape` from a smooth immersed curve edge to `[0]` equals `√C.arcLength`. -/
theorem PlanarCurveEdge.dist_toSRVFShape_zero (C : PlanarCurveEdge) :
    dist C.toSRVFShape SRVFShape.zero = Real.sqrt C.arcLength := by
  rw [PlanarCurveEdge.toSRVFShape, ← ContinuousSRVFShape.zero_toSRVFShape,
    ContinuousSRVFShape.dist_toSRVFShape, C.dist_toContinuousSRVFShape_zero]

/-- Instantiation of single-edge null-curve deletion sensitivity on `PlanarCurveEdge` in the
full elastic SRV pseudometric space `SRVF`: deleting an edge `C` changes the product graph
distance by `√C.arcLength`. -/
theorem dist_adjacencyFun_singleEdge_delete_planarCurveEdge_srvf {V : Type*} [Fintype V]
    [DecidableEq V] (A : V × V → SRVF) (v₀ w₀ : V) (C : PlanarCurveEdge)
    (hA : A (v₀, w₀) = C.toSRVF) :
    dist (toAdjacencyFun A) (toAdjacencyFun (Function.update A (v₀, w₀) SRVF.zero)) =
      Real.sqrt C.arcLength := by
  rw [dist_adjacencyFun_singleEdge_delete A v₀ w₀ C.toSRVF SRVF.zero hA, SRVF.dist_eq,
    ← ContinuousSRVF.zero_toSRVF, PlanarCurveEdge.toSRVF, ← SRVF.dist_eq,
    ContinuousSRVF.dist_toSRVF, C.dist_toContinuousSRVF_zero]

/-! ### Non-continuous `L²` SRVF witness -/

private theorem unitIntervalMeasure_Ioc_half_ne_top :
    unitIntervalMeasure (Ioc (0 : ℝ) (1 / 2)) ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) unitIntervalMeasure_univ_lt_top)

/-- Step-function SRVF equal to `(1, 0)` on `(0, 1/2]` and `(0, 0)` on `(1/2, 1]`, witnessing
that `L2SRVF` / `SRVF` / `SRVFShape` strictly extend the continuous-SRVF submodel. -/
noncomputable def stepL2SRVF : L2SRVF :=
  indicatorConstLp 2 measurableSet_Ioc unitIntervalMeasure_Ioc_half_ne_top (planarPt 1 0)

/-- The step-function SRVF as a point of `SRVF`. -/
noncomputable def stepSRVF : SRVF :=
  ⟨stepL2SRVF⟩

/-- The elastic shape class `[stepSRVF] ∈ SRVFShape` of the discontinuous step SRVF. -/
noncomputable def stepSRVFShape : SRVFShape :=
  toSRVFShape stepSRVF

private theorem norm_planarPt_one_zero : ‖planarPt 1 0‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two]

private theorem unitIntervalMeasure_Ioc_half :
    unitIntervalMeasure.real (Ioc (0 : ℝ) (1 / 2)) = 1 / 2 := by
  have hsub : Ioc (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 = Ioc 0 (1 / 2) := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Icc, and_iff_left_iff_imp]
    intro ht
    exact ⟨ht.1.le, by linarith [ht.2]⟩
  rw [Measure.real_def, unitIntervalMeasure, Measure.restrict_apply measurableSet_Ioc, hsub,
    Real.volume_Ioc]
  norm_num

/-- The `SRVF` distance from `stepSRVF` to `SRVF.zero` is `√(1 / 2)` (hence nonzero). -/
theorem stepSRVF_dist_zero :
    dist stepSRVF SRVF.zero = Real.sqrt (1 / 2) := by
  rw [SRVF.dist_zero_right, stepSRVF, stepL2SRVF, norm_indicatorConstLp (by norm_num) (by norm_num),
    norm_planarPt_one_zero, unitIntervalMeasure_Ioc_half]
  norm_num [Real.sqrt_eq_rpow]

/-- `stepL2SRVF` is not represented by any `ContinuousSRVF`, proving that `L2SRVF` and `SRVFShape`
genuinely include discontinuous $L^2$ SRVFs absent from `ContinuousSRVF`. -/
theorem stepL2SRVF_not_continuous :
    ¬ ∃ q : ContinuousSRVF, q.toL2SRVF = stepL2SRVF := by
  rintro ⟨q, hq⟩
  have hae : q.toFun =ᵐ[unitIntervalMeasure]
      (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ planarPt 1 0) := by
    refine q.toL2SRVF_ae_eq.symm.trans ?_
    rw [hq]
    exact indicatorConstLp_coeFn
  have hzero :
      volume (Icc (0 : ℝ) 1 ∩ {t | q.toFun t ≠
        (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ planarPt 1 0) t}) = 0 := by
    have h1 := ae_iff.mp hae
    rw [unitIntervalMeasure, Measure.restrict_apply' measurableSet_Icc] at h1
    simpa [Set.inter_comm] using h1
  have hcont : ContinuousWithinAt q.toFun (Icc 0 1) (1 / 2) :=
    q.continuousOn (1 / 2) (by norm_num)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcont (1 / 4) (by norm_num)
  have hbad_lt_pos :
      volume (Ioo (max (1 / 4 : ℝ) (1 / 2 - δ)) (1 / 2)) > 0 := by
    rw [Real.volume_Ioo]
    simp only [ENNReal.ofReal_pos, sub_pos, max_lt_iff]
    constructor <;> linarith
  have hnot_sub_left : ¬ Ioo (max (1 / 4 : ℝ) (1 / 2 - δ)) (1 / 2) ⊆
      Icc (0 : ℝ) 1 ∩ {t | q.toFun t ≠
        (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ planarPt 1 0) t} := by
    intro hsub
    have hle := measure_mono (μ := volume) hsub
    rw [hzero] at hle
    exact (not_le_of_gt hbad_lt_pos) hle
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := Set.not_subset.mp hnot_sub_left
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(le_max_left (1 / 4 : ℝ) (1 / 2 - δ)).trans_lt ht₁_mem.1],
      by linarith [ht₁_mem.2]⟩
  have hq₁ : q.toFun t₁ = planarPt 1 0 := by
    by_contra hne
    have hmem_ioc : t₁ ∈ Ioc (0 : ℝ) (1 / 2) :=
      ⟨by linarith [(le_max_left (1 / 4 : ℝ) (1 / 2 - δ)).trans_lt ht₁_mem.1], ht₁_mem.2.le⟩
    refine ht₁_eq ⟨ht₁_Icc, ?_⟩
    change q.toFun t₁ ≠ (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ planarPt 1 0) t₁
    rw [Set.indicator_of_mem hmem_ioc]
    exact hne
  have hbad_rt_pos :
      volume (Ioo (1 / 2 : ℝ) (min (3 / 4 : ℝ) (1 / 2 + δ))) > 0 := by
    rw [Real.volume_Ioo]
    simp only [ENNReal.ofReal_pos, sub_pos, lt_min_iff]
    constructor <;> linarith
  have hnot_sub_rt : ¬ Ioo (1 / 2 : ℝ) (min (3 / 4 : ℝ) (1 / 2 + δ)) ⊆
      Icc (0 : ℝ) 1 ∩ {t | q.toFun t ≠
        (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ planarPt 1 0) t} := by
    intro hsub
    have hle := measure_mono (μ := volume) hsub
    rw [hzero] at hle
    exact (not_le_of_gt hbad_rt_pos) hle
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := Set.not_subset.mp hnot_sub_rt
  have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht₂_mem.1],
      by linarith [ht₂_mem.2.trans_le (min_le_left (3 / 4 : ℝ) (1 / 2 + δ))]⟩
  have hq₂ : q.toFun t₂ = 0 := by
    by_contra hne
    have hnot_mem : t₂ ∉ Ioc (0 : ℝ) (1 / 2) := fun h ↦ absurd h.2 (not_le.mpr ht₂_mem.1)
    refine ht₂_eq ⟨ht₂_Icc, ?_⟩
    change q.toFun t₂ ≠ (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ ↦ planarPt 1 0) t₂
    rw [Set.indicator_of_notMem hnot_mem]
    exact hne
  have hd₁ : dist (q.toFun t₁) (q.toFun (1 / 2)) < 1 / 4 :=
    hδ ht₁_Icc (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_mem.2)]
      linarith [(le_max_right (1 / 4 : ℝ) (1 / 2 - δ)).trans_lt ht₁_mem.1])
  have hd₂ : dist (q.toFun t₂) (q.toFun (1 / 2)) < 1 / 4 :=
    hδ ht₂_Icc (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂_mem.1)]
      linarith [ht₂_mem.2.trans_le (min_le_right (3 / 4 : ℝ) (1 / 2 + δ))])
  have hdist12 : dist (q.toFun t₁) (q.toFun t₂) = 1 := by
    rw [hq₁, hq₂, dist_zero_right, norm_planarPt_one_zero]
  have htri : dist (q.toFun t₁) (q.toFun t₂) ≤
      dist (q.toFun t₁) (q.toFun (1 / 2)) + dist (q.toFun (1 / 2)) (q.toFun t₂) :=
    dist_triangle _ _ _
  rw [dist_comm (q.toFun (1 / 2)) (q.toFun t₂)] at htri
  linarith

end Papers.arxiv_2211_15514
