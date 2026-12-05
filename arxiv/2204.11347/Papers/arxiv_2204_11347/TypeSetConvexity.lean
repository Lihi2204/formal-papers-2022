module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11347.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Measure-Convolution Extension and Riesz–Thorin Interpolation for $E_\mu$ (Section 4)

This module provides shared $L^p(\mathbb{R}^4) \to L^q(\mathbb{R}^4)$ measure-convolution
extension lemmas (`eLpNorm_measureConvolution_le_of_hasConvBound`,
`eLpNorm_measureConvolution_simpleFunc_le`), the diagonal endpoints `(0, 0)` and `(1, 1)`
(`hasConvBound_diag_zero`, `hasConvBound_diag_one`), Riesz–Thorin interpolation
(`hasConvBound_interp`), and a sector-$V_1$ boundedness helper (`exists_bound_norm_on_sectorV1`)
used in `TypeSetKernel` and `RestrictionAndTypeSet`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open MeasureTheory Set Filter Complex
open scoped Convolution ENNReal NNReal Topology SchwartzMap

/-! ### Sector-$V_1$ uniform bound and measure-convolution extensions -/

theorem exists_bound_norm_on_sectorV1 {φ : R2 → R2} {α₁ α₂ m a b c d : ℝ}
    (hac : a < c) (_hcd : c ≤ d) (hdb : d < b)
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b) :
    ∃ R_u M_φ : ℝ, 0 < R_u ∧ 0 < M_φ ∧
      ∀ u ∈ sectorV1 α₁ α₂ c d, ‖u‖ ≤ R_u ∧ ‖φ u‖ ≤ M_φ := by
  obtain ⟨hα₁, hα₂, _, hm_le, hhom⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  have hm : 0 < m := by linarith
  have hφ_cont : ContinuousOn φ (sectorV α₁ α₂ a b) :=
    ((hasHypH1_iff φ α₁ α₂ a b).mp hH1).continuousOn
  let K : Set R2 := (fun s : ℝ ↦ vec2 1 s) '' Icc c d
  have hK_comp : IsCompact K :=
    isCompact_Icc.image (continuous_vec2.comp (continuous_const.prodMk continuous_id))
  have hK_sub : K ⊆ sectorV α₁ α₂ a b := by
    intro y hy
    rcases hy with ⟨s, hs, rfl⟩
    exact mem_sectorV_iff.mpr ⟨s, ⟨lt_of_lt_of_le hac hs.1, lt_of_le_of_lt hs.2 hdb⟩,
      1, one_pos, by simp⟩
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hφ_cont.mono hK_sub)
  refine ⟨1 + max |c| |d| + 1, max 1 M, by positivity, by positivity, fun u hu ↦ ?_⟩
  rcases mem_sectorV1_iff.mp hu with ⟨s, hs, t, ht, rfl⟩
  have ht1 : t ^ α₁ ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hα₁.le
  have ht2 : t ^ α₂ ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hα₂.le
  have hs_abs : |s| ≤ max |c| |d| :=
    abs_le.mpr ⟨by linarith [hs.1, neg_abs_le c, le_max_left |c| |d|],
      by linarith [hs.2, le_abs_self d, le_max_right |c| |d|]⟩
  have hu_sq : ‖anisoDil α₁ α₂ t (vec2 1 s)‖ ^ 2 ≤ (1 + max |c| |d|) ^ 2 := by
    rw [anisoDil_def, norm_sq_vec2, vec2_apply_zero, vec2_apply_one, mul_one]
    have h0 : (t ^ α₁) ^ 2 ≤ 1 ^ 2 := by nlinarith [Real.rpow_pos_of_pos ht.1 α₁]
    have h1 : (t ^ α₂ * s) ^ 2 ≤ (max |c| |d|) ^ 2 := by
      have habs : |t ^ α₂ * s| ≤ max |c| |d| := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 α₂)]
        nlinarith [abs_nonneg s]
      nlinarith [sq_abs (t ^ α₂ * s), abs_nonneg (t ^ α₂ * s)]
    have hmax_nn : 0 ≤ max |c| |d| := le_trans (abs_nonneg c) (le_max_left |c| |d|)
    nlinarith
  have hu_le : ‖anisoDil α₁ α₂ t (vec2 1 s)‖ ≤ 1 + max |c| |d| + 1 := by
    have hrad : 0 ≤ 1 + max |c| |d| := by linarith [abs_nonneg c, le_max_left |c| |d|]
    nlinarith [norm_nonneg (anisoDil α₁ α₂ t (vec2 1 s))]
  have hv_mem : vec2 1 s ∈ sectorV α₁ α₂ a b := hK_sub ⟨s, Ioo_subset_Icc_self hs, rfl⟩
  have hscale : φ (anisoDil α₁ α₂ t (vec2 1 s)) = t ^ m • φ (vec2 1 s) :=
    hhom (vec2 1 s) hv_mem t ht.1
  have hφ_le : ‖φ (anisoDil α₁ α₂ t (vec2 1 s))‖ ≤ max 1 M := by
    rw [hscale, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht.1 m).le]
    have htm : t ^ m ≤ 1 := Real.rpow_le_one ht.1.le ht.2.le hm.le
    have hMs := (hM (vec2 1 s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_right 1 M)
    calc t ^ m * ‖φ (vec2 1 s)‖ ≤ 1 * max 1 M :=
          mul_le_mul htm hMs (norm_nonneg _) zero_le_one
      _ = max 1 M := one_mul _
  exact ⟨hu_le, hφ_le⟩

private noncomputable def mollifyKernelT (n : ℕ) : ContDiffBump (0 : R4) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    rw [div_lt_div_iff_of_pos_left zero_lt_one (by positivity) (by positivity)]
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]⟩

private noncomputable def mollifiedSchwartzT {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) (n : ℕ) : 𝓢(R4, ℂ) :=
  let ρ : R4 → ℂ := fun y ↦ ((mollifyKernelT n).normed volume y : ℂ)
  have hρ_cs : HasCompactSupport ρ :=
    (mollifyKernelT n).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    Complex.ofRealCLM.contDiff.comp (mollifyKernelT n).contDiff_normed
  have hconv_cs : HasCompactSupport (ρ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) :=
    hρ_cs.convolution (ContinuousLinearMap.mul ℂ ℂ) hf_cs
  have hconv_cd : ContDiff ℝ (⊤ : ℕ∞) (ρ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) := by
    have heq : (ρ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) =
        (ρ ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) := rfl
    rw [heq]
    exact hρ_cs.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) hρ_cd
      hf_int.locallyIntegrable
  hconv_cs.toSchwartzMap hconv_cd

private lemma mollifiedSchwartzT_apply {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) (n : ℕ) (x : R4) :
    mollifiedSchwartzT hf_int hf_cs n x =
      ((fun y : R4 ↦ ((mollifyKernelT n).normed volume y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ,
        volume] f) x := rfl

private lemma eLpNorm_mollifiedSchwartzT_le {f : R4 → ℂ} (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ) :
    eLpNorm (fun x ↦ mollifiedSchwartzT hf_int hf_cs n x) p volume ≤ eLpNorm f p volume := by
  simp_rw [mollifiedSchwartzT_apply]
  let ρ : R4 → ℂ := fun y ↦ ((mollifyKernelT n).normed volume y : ℂ)
  have hρ_int : Integrable ρ volume :=
    Complex.ofRealCLM.integrable_comp
      ((mollifyKernelT n).integrable_normed (μ := (volume : Measure R4)))
  have hconv := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
    hρ_int.aestronglyMeasurable hf_int.aestronglyMeasurable hp
  have hmul_norm : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le (𝕜 := ℂ) (R := ℂ))
  have hρ_one : eLpNorm ρ 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hρ_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hρ_int]
    have heq : ∫ y : R4, ‖ρ y‖ = ∫ y : R4, (mollifyKernelT n).normed volume y := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [ρ, Complex.norm_real, Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
    rw [heq, (mollifyKernelT n).integral_normed (μ := (volume : Measure R4)), ENNReal.ofReal_one]
  refine hconv.trans ?_
  have h1 : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm ρ 1 volume ≤ 1 := by simp [hρ_one]
  calc ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm ρ 1 volume * eLpNorm f p volume
      ≤ 1 * eLpNorm f p volume := by gcongr
    _ = eLpNorm f p volume := one_mul _

theorem integrable_measureConvolution_of_integrable {ν : Measure R4} [IsFiniteMeasure ν]
    {f : R4 → ℂ} (hf_meas : StronglyMeasurable f) (hf_int : Integrable f volume) :
    Integrable (measureConvolution ν f) volume := by
  let F : R4 × R4 → ℂ := fun p ↦ f (p.1 - p.2)
  have hF_meas : AEStronglyMeasurable F (volume.prod ν) :=
    (hf_meas.comp_measurable (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hF_int : Integrable F (volume.prod ν) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨Filter.Eventually.of_forall fun y ↦ hf_int.comp_sub_right y, ?_⟩
    have heq : (fun y : R4 ↦ ∫ x : R4, ‖F (x, y)‖) = fun _ ↦ ∫ u : R4, ‖f u‖ := by
      ext y; exact integral_sub_right_eq_self (fun u ↦ ‖f u‖) y
    rw [heq]
    exact integrable_const _
  simpa [measureConvolution_def] using hF_int.integral_prod_left

theorem eLpNorm_measureConvolution_le_of_hasConvBound
    {ν : Measure R4} [IsFiniteMeasure ν] {p q : ℝ≥0∞} (hp : 1 ≤ p)
    {C : ℝ} (hconv : ∀ f : 𝓢(R4, ℂ),
      eLpNorm (measureConvolution ν (fun x ↦ f x)) q volume ≤
        ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume)
    {f : R4 → ℂ} (hf_meas : StronglyMeasurable f) (hf_int : Integrable f volume)
    (hf_cs : HasCompactSupport f) :
    eLpNorm (measureConvolution ν f) q volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  let ψ : ℕ → 𝓢(R4, ℂ) := mollifiedSchwartzT hf_int hf_cs
  have hμf_int : Integrable (measureConvolution ν f) volume :=
    integrable_measureConvolution_of_integrable hf_meas hf_int
  have hψ_conv_eq : ∀ n x, measureConvolution ν (fun y ↦ ψ n y) x =
      ((mollifyKernelT n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        measureConvolution ν f) x := by
    intro n x
    obtain ⟨M_n, hM_n⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
      (mollifyKernelT n).continuous_normed.continuousOn
    let M : ℝ := max 0 M_n
    have hρ_le : ∀ t : R4, ‖((mollifyKernelT n).normed volume t : ℂ)‖ ≤ M := fun t ↦ by
      rw [Complex.norm_real]
      by_cases ht : t ∈ Metric.closedBall (0 : R4) 1
      · exact (hM_n t ht).trans (le_max_right 0 M_n)
      · have h0 : (mollifyKernelT n).normed volume t = 0 := by
          by_contra hnz
          have hmem : t ∈ Function.support ((mollifyKernelT n).normed volume) := hnz
          rw [(mollifyKernelT n).support_normed_eq, Metric.mem_ball] at hmem
          have hr1 : (mollifyKernelT n).rOut ≤ 1 := by
            dsimp [mollifyKernelT]; exact div_le_self zero_le_one (by linarith)
          exact ht (Metric.mem_closedBall.mpr (hmem.le.trans hr1))
        simp [h0, M]
    let G : R4 × R4 → ℂ := fun q ↦ ((mollifyKernelT n).normed volume q.2 : ℂ) * f (x - q.1 - q.2)
    have hG_meas : AEStronglyMeasurable G (ν.prod volume) :=
      (((Complex.continuous_ofReal.comp
        (mollifyKernelT n).continuous_normed).comp continuous_snd).stronglyMeasurable.mul
        (hf_meas.comp_measurable ((continuous_const.sub continuous_fst).sub
          continuous_snd).measurable)).aestronglyMeasurable
    have hG_int : Integrable G (ν.prod volume) := by
      rw [integrable_prod_iff hG_meas]
      have hrow : ∀ y : R4, Integrable (fun t : R4 ↦ G (y, t)) volume := fun y ↦ by
        have hf_shift : Integrable (fun t : R4 ↦ f ((x - y) - t)) volume :=
          ((Measure.measurePreserving_sub_left (volume : Measure R4) (x - y)).integrable_comp_emb
            (MeasurableEquiv.subLeft (x - y)).measurableEmbedding).mpr hf_int
        have hrow_meas : AEStronglyMeasurable (fun t : R4 ↦ G (y, t)) volume := by
          dsimp only [G]
          exact (Complex.continuous_ofReal.comp
            (mollifyKernelT n).continuous_normed).aestronglyMeasurable.mul
            (hf_meas.comp_measurable (measurable_const.sub measurable_id)).aestronglyMeasurable
        refine (hf_shift.norm.const_mul M).mono' hrow_meas (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [G]
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hρ_le t) (norm_nonneg _)
      refine ⟨Filter.Eventually.of_forall hrow, ?_⟩
      refine (integrable_const (M * ∫ u : R4, ‖f u‖)).mono'
        hG_meas.norm.integral_prod_right' (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ t : R4, ‖G (y, t)‖ ≤ ∫ t : R4, M * ‖f ((x - y) - t)‖ := by
            refine MeasureTheory.integral_mono (hrow y).norm ?_ fun t ↦ ?_
            · exact (((Measure.measurePreserving_sub_left
                (volume : Measure R4) (x - y)).integrable_comp_emb
                (MeasurableEquiv.subLeft (x - y)).measurableEmbedding).mpr hf_int).norm.const_mul
                M
            · dsimp only [G]
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hρ_le t) (norm_nonneg _)
        _ = M * ∫ u : R4, ‖f u‖ := by
            rw [MeasureTheory.integral_const_mul,
              MeasureTheory.integral_sub_left_eq_self (fun u ↦ ‖f u‖) volume (x - y)]
    rw [measureConvolution_apply]
    have h1 : (∫ y : R4, ψ n (x - y) ∂ν) = ∫ y : R4, (∫ t : R4, G (y, t)) ∂ν := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [ψ, G]
      rw [mollifiedSchwartzT_apply, convolution_def]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [ContinuousLinearMap.mul_apply']
    rw [h1, MeasureTheory.integral_integral_swap (f := fun y t ↦ G (y, t)) hG_int, convolution_def]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have heq_y : (fun y : R4 ↦ G (y, t)) =
        fun y : R4 ↦ ((mollifyKernelT n).normed volume t : ℂ) * f ((x - t) - y) := by
      ext y; dsimp only [G]; rw [sub_right_comm]
    dsimp only
    rw [heq_y, MeasureTheory.integral_const_mul, ContinuousLinearMap.lsmul_apply, Complex.real_smul,
      ← measureConvolution_apply]
  have hrOut_tend : Tendsto (fun n ↦ (mollifyKernelT n).rOut) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero.comp hnat).congr fun n ↦ by simp [mollifyKernelT]
  have hratio : ∀ᶠ n in atTop, (mollifyKernelT n).rOut ≤ 2 * (mollifyKernelT n).rIn :=
    Filter.Eventually.of_forall fun n ↦ by
      dsimp only [mollifyKernelT]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; exact le_rfl
  have hae_tend := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (g := measureConvolution ν f) hrOut_tend hratio hμf_int.locallyIntegrable
  have hconv_tend : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ measureConvolution ν (fun y ↦ ψ n y) x) atTop
        (𝓝 (measureConvolution ν f x)) := by
    filter_upwards [hae_tend] with x hx
    simpa only [hψ_conv_eq] using hx
  have hmeas_n : ∀ n, AEStronglyMeasurable (measureConvolution ν (fun y ↦ ψ n y)) volume :=
    fun n ↦ (integrable_measureConvolution_of_integrable (ψ n).continuous.stronglyMeasurable
      (ψ n).integrable).aestronglyMeasurable
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume) (p := q) hmeas_n
    (measureConvolution ν f) hμf_int.aestronglyMeasurable hconv_tend
  refine hfatou.trans (liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
    fun b hb ↦ ?_)
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((hconv (ψ n)).trans ?_)
  exact mul_le_mul_of_nonneg_left (eLpNorm_mollifiedSchwartzT_le hf_int hf_cs hp n) zero_le

private lemma aestronglyMeasurable_measureConvolution_simpleFunc (ν : Measure R4) [SFinite ν]
    (s : SimpleFunc R4 ℂ) :
    AEStronglyMeasurable (measureConvolution ν (fun x ↦ s x)) volume := by
  have heq : measureConvolution ν (fun x ↦ s x) =
      fun x : R4 ↦ ∫ y : R4, (fun p : R4 × R4 ↦ s (p.1 - p.2)) (x, y) ∂ν := by
    ext x; simp [measureConvolution_apply]
  rw [heq]
  exact (s.stronglyMeasurable.comp_measurable
    (measurable_fst.sub measurable_snd)).integral_prod_right'.aestronglyMeasurable

theorem eLpNorm_measureConvolution_simpleFunc_le {ν : Measure R4} [IsFiniteMeasure ν]
    {p q : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ}
    (hconv : ∀ f : 𝓢(R4, ℂ),
      eLpNorm (measureConvolution ν (fun x ↦ f x)) q volume ≤
        ENNReal.ofReal C * eLpNorm (fun x ↦ f x) p volume)
    (s : SimpleFunc R4 ℂ) (hs : MemLp s 1 volume) :
    eLpNorm (measureConvolution ν (fun x ↦ s x)) q volume ≤
      ENNReal.ofReal C * eLpNorm s p volume := by
  let gn : ℕ → R4 → ℂ := fun n x ↦ (Metric.closedBall (0 : R4) (n : ℝ)).indicator s x
  have hgn_meas : ∀ n, StronglyMeasurable (gn n) := fun n ↦
    s.stronglyMeasurable.indicator measurableSet_closedBall
  have hgn_int : ∀ n, Integrable (gn n) volume := fun n ↦
    (memLp_one_iff_integrable.mp hs).indicator measurableSet_closedBall
  have hgn_cs : ∀ n, HasCompactSupport (gn n) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R4) n)
      fun x hx ↦ by by_contra hnot; exact hx (Set.indicator_of_notMem hnot _)
  let B : ℝ := ∑ z ∈ s.range, ‖z‖
  have hs_bd : ∀ z : R4, ‖s z‖ ≤ B := fun z ↦
    Finset.single_le_sum (f := fun w ↦ ‖w‖) (fun w _ ↦ norm_nonneg w) (s.mem_range_self z)
  have hgn_tend : ∀ x : R4,
      Tendsto (fun n ↦ measureConvolution ν (gn n) x) atTop
        (𝓝 (measureConvolution ν (fun y ↦ s y) x)) := fun x ↦ by
    simp_rw [measureConvolution_apply]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (bound := fun _ : R4 ↦ B)
      (fun n ↦ ((hgn_meas n).comp_measurable
        (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (integrable_const B)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
        by_cases hy : x - y ∈ Metric.closedBall (0 : R4) n
        · simpa [gn, hy] using hs_bd (x - y)
        · simpa [gn, hy] using show 0 ≤ B from Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun y ↦ by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge ‖x - y‖
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hy : x - y ∈ Metric.closedBall (0 : R4) n := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hN.trans (Nat.cast_le.mpr hn)
        simp [gn, hy])
  have hmeas_gn : ∀ n, AEStronglyMeasurable (measureConvolution ν (gn n)) volume := fun n ↦
    (integrable_measureConvolution_of_integrable (hgn_meas n) (hgn_int n)).aestronglyMeasurable
  have hmeas_s : AEStronglyMeasurable (measureConvolution ν (fun y ↦ s y)) volume :=
    aestronglyMeasurable_measureConvolution_simpleFunc ν s
  have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume) (p := q) hmeas_gn
    (measureConvolution ν (fun y ↦ s y)) hmeas_s (Filter.Eventually.of_forall hgn_tend)
  refine hfatou.trans (liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ bot_le⟩
    fun b hb ↦ ?_)
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((eLpNorm_measureConvolution_le_of_hasConvBound hp hconv (hgn_meas n) (hgn_int n)
    (hgn_cs n)).trans ?_)
  gcongr
  exact eLpNorm_mono (hgn_int n).aestronglyMeasurable fun x ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : R4) n <;> simp [gn, hx]

/-! ### Diagonal $E_\mu$ bounds and Riesz–Thorin interpolation -/

private lemma eLpNorm_measureConvolution_top_le (ν : Measure R4) [IsFiniteMeasure ν]
    (f : 𝓢(R4, ℂ)) :
    eLpNorm (measureConvolution ν (fun x ↦ f x)) ∞ volume ≤
      ENNReal.ofReal (ν.real univ + 1) * eLpNorm (fun x ↦ f x) ∞ volume := by
  by_cases hfin : eLpNorm (fun x ↦ f x) ∞ volume = ∞
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  · let M : ℝ := (eLpNorm (fun x ↦ f x) ∞ volume).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hM_eq : ENNReal.ofReal M = eLpNorm (fun x ↦ f x) ∞ volume := ENNReal.ofReal_toReal hfin
    have hpt : ∀ y : R4, ‖f y‖ ≤ M := by
      have hae : ∀ᵐ z ∂volume, ‖f z‖ ≤ M := by
        have h1 := ae_le_eLpNormEssSup (f := fun x ↦ f x) (μ := volume)
        filter_upwards [h1] with z hz
        rw [← eLpNorm_exponent_top f.continuous.aestronglyMeasurable, ← hM_eq, ← ofReal_norm,
          ENNReal.ofReal_le_ofReal_iff hM_nn] at hz
        exact hz
      have hopen : IsOpen {z : R4 | M < ‖f z‖} := isOpen_lt continuous_const f.continuous.norm
      have hzero : volume {z : R4 | M < ‖f z‖} = 0 := by simpa [ae_iff] using hae
      have hemp : {z : R4 | M < ‖f z‖} = ∅ :=
        (hopen.measure_eq_zero_iff (volume : Measure R4)).mp hzero
      intro y
      by_contra hlt
      push Not at hlt
      have hy : y ∈ ({z : R4 | M < ‖f z‖} : Set R4) := hlt
      rw [hemp] at hy
      exact hy
    have hconv_meas : AEStronglyMeasurable (measureConvolution ν (fun x ↦ f x)) volume :=
      (integrable_measureConvolution_of_integrable f.continuous.stronglyMeasurable
        f.integrable).aestronglyMeasurable
    rw [eLpNorm_exponent_top hconv_meas]
    refine (eLpNormEssSup_le_of_ae_eNorm_bound (μ := volume)
      (C := ENNReal.ofReal (ν.real univ * M)) (Filter.Eventually.of_forall fun x ↦ by
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [measureConvolution_apply]
        calc ‖∫ y : R4, f (x - y) ∂ν‖ ≤ ∫ _ : R4, M ∂ν :=
              MeasureTheory.norm_integral_le_of_norm_le (integrable_const M)
                (Filter.Eventually.of_forall fun y ↦ hpt (x - y))
          _ = ν.real univ * M := by simp [smul_eq_mul])).trans ?_
    rw [← hM_eq, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [measureReal_nonneg (μ := ν) (s := univ)])

theorem hasConvBound_diag_zero {ν : Measure R4} [IsFiniteMeasure ν] :
    HasConvBound ν ∞ ∞ :=
  (hasConvBound_iff ν ∞ ∞).mpr ⟨ν.real univ + 1, by positivity, eLpNorm_measureConvolution_top_le ν⟩

theorem hasConvBound_diag_one {ν : Measure R4} [IsFiniteMeasure ν] :
    HasConvBound ν 1 1 := by
  rw [hasConvBound_iff]
  refine ⟨ν.real univ + 1, by positivity, fun f ↦ ?_⟩
  have hconv_int : Integrable (measureConvolution ν (fun x ↦ f x)) volume :=
    integrable_measureConvolution_of_integrable f.continuous.stronglyMeasurable f.integrable
  rw [eLpNorm_one_eq_lintegral_eNorm hconv_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hconv_int,
    eLpNorm_one_eq_lintegral_eNorm f.continuous.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (f.integrable (μ := volume))]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  let G : R4 × R4 → ℝ := fun q ↦ ‖f (q.1 - q.2)‖
  have hG_meas : AEStronglyMeasurable G (volume.prod ν) :=
    (f.continuous.norm.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  have hG_int : Integrable G (volume.prod ν) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨Filter.Eventually.of_forall fun y ↦ (f.integrable.norm.comp_sub_right y), ?_⟩
    have heq : (fun y : R4 ↦ ∫ x : R4, ‖G (x, y)‖) = fun _ ↦ ∫ u : R4, ‖f u‖ := by
      ext y; simp only [G, Real.norm_of_nonneg (norm_nonneg _)]
      exact integral_sub_right_eq_self (fun u ↦ ‖f u‖) y
    rw [heq]; exact integrable_const _
  calc ∫ x : R4, ‖measureConvolution ν (fun y ↦ f y) x‖
      ≤ ∫ x : R4, (∫ y : R4, ‖f (x - y)‖ ∂ν) := by
        refine MeasureTheory.integral_mono hconv_int.norm hG_int.integral_prod_left fun x ↦ ?_
        rw [measureConvolution_apply]
        exact MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ y : R4, (∫ x : R4, ‖f (x - y)‖) ∂ν :=
        MeasureTheory.integral_integral_swap (f := fun x y ↦ ‖f (x - y)‖) hG_int
    _ = ν.real univ * ∫ x : R4, ‖f x‖ := by
        simp_rw [integral_sub_right_eq_self (fun u ↦ ‖f u‖)]
        rw [integral_const, smul_eq_mul]
    _ ≤ (ν.real univ + 1) * ∫ x : R4, ‖f x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ norm_nonneg _)

theorem hasConvBound_interp {ν : Measure R4} [IsFiniteMeasure ν]
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    (hp₀_top : p₀ ≠ ∞ ∨ (p₀ = ∞ ∧ q₀ = ∞))
    (hp₁_top : p₁ ≠ ∞ ∨ (p₁ = ∞ ∧ q₁ = ∞))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hC₀_bd : HasConvBound ν p₀ q₀) (hC₁_bd : HasConvBound ν p₁ q₁) :
    HasConvBound ν p q := by
  classical
  rw [hasConvBound_iff] at hC₀_bd hC₁_bd ⊢
  obtain ⟨C₀, hC₀, hR₀_bd⟩ := hC₀_bd
  obtain ⟨C₁, hC₁, hR₁_bd⟩ := hC₁_bd
  let T : SimpleFunc R4 ℂ →ₗ[ℂ] (R4 →ₘ[volume] ℂ) :=
    { toFun := fun s ↦
        AEEqFun.mk (measureConvolution ν (fun x ↦ s x))
          (aestronglyMeasurable_measureConvolution_simpleFunc ν s)
      map_add' := fun a b ↦ by
        apply AEEqFun.ext
        have ha_m := aestronglyMeasurable_measureConvolution_simpleFunc ν a
        have hb_m := aestronglyMeasurable_measureConvolution_simpleFunc ν b
        have hab_m := aestronglyMeasurable_measureConvolution_simpleFunc ν (a + b)
        let Ba : ℝ := ∑ z ∈ a.range, ‖z‖
        let Bb : ℝ := ∑ z ∈ b.range, ‖z‖
        filter_upwards
          [AEEqFun.coeFn_mk (measureConvolution ν (fun x ↦ (a + b) x)) hab_m,
           AEEqFun.coeFn_mk (measureConvolution ν (fun x ↦ a x)) ha_m,
           AEEqFun.coeFn_mk (measureConvolution ν (fun x ↦ b x)) hb_m,
           AEEqFun.coeFn_add
             (AEEqFun.mk (measureConvolution ν (fun x ↦ a x)) ha_m)
             (AEEqFun.mk (measureConvolution ν (fun x ↦ b x)) hb_m)] with x h1 h2 h3 h4
        rw [h1, h4, Pi.add_apply, h2, h3]
        simp only [measureConvolution_apply, FunLike.coe_add, Pi.add_apply]
        have hia : Integrable (fun y : R4 ↦ a (x - y)) ν :=
          (integrable_const Ba).mono'
            (a.stronglyMeasurable.comp_measurable (measurable_const.sub measurable_id)
              |>.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y ↦
              Finset.single_le_sum (f := fun w ↦ ‖w‖) (fun _ _ ↦ norm_nonneg _)
                (a.mem_range_self _))
        have hib : Integrable (fun y : R4 ↦ b (x - y)) ν :=
          (integrable_const Bb).mono'
            (b.stronglyMeasurable.comp_measurable (measurable_const.sub measurable_id)
              |>.aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y ↦
              Finset.single_le_sum (f := fun w ↦ ‖w‖) (fun _ _ ↦ norm_nonneg _)
                (b.mem_range_self _))
        exact MeasureTheory.integral_add hia hib
      map_smul' := fun c a ↦ by
        apply AEEqFun.ext
        have ha_m := aestronglyMeasurable_measureConvolution_simpleFunc ν a
        have hca_m := aestronglyMeasurable_measureConvolution_simpleFunc ν (c • a)
        filter_upwards
          [AEEqFun.coeFn_mk (measureConvolution ν (fun x ↦ (c • a) x)) hca_m,
           AEEqFun.coeFn_mk (measureConvolution ν (fun x ↦ a x)) ha_m,
           AEEqFun.coeFn_smul c
             (AEEqFun.mk (measureConvolution ν (fun x ↦ a x)) ha_m)] with x h1 h2 h3
        rw [RingHom.id_apply, h1, h3, Pi.smul_apply, smul_eq_mul, h2]
        simp only [measureConvolution_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          MeasureTheory.integral_const_mul] }
  have hT_eq : ∀ s : SimpleFunc R4 ℂ,
      (T s : R4 → ℂ) =ᵐ[volume] measureConvolution ν (fun x ↦ s x) := fun s ↦
    AEEqFun.coeFn_mk _ _
  have hbd_simple : ∀ {r t : ℝ≥0∞} {C_r : ℝ} (_hCr : 0 < C_r) (hr1 : 1 ≤ r)
      (hr_top : r ≠ ∞ ∨ (r = ∞ ∧ t = ∞))
      (hR_r : ∀ f : 𝓢(R4, ℂ),
        eLpNorm (measureConvolution ν (fun x ↦ f x)) t volume ≤
          ENNReal.ofReal C_r * eLpNorm (fun x ↦ f x) r volume)
      (s : SimpleFunc R4 ℂ),
      eLpNorm (T s) t volume ≤ ENNReal.ofReal (max C_r (ν.real univ + 1)) * eLpNorm s r volume := by
    intro r t C_r _hCr hr1 hr_top hR_r s
    rw [eLpNorm_congr_ae (hT_eq s)]
    rcases hr_top with hr_ne_top | ⟨rfl, rfl⟩
    · by_cases hs1 : MemLp s 1 volume
      · refine (eLpNorm_measureConvolution_simpleFunc_le hr1 hR_r s hs1).trans ?_
        gcongr; exact le_max_left _ _
      · have hsr_top : eLpNorm s r volume = ∞ := by
          by_contra hlt
          have hmem : MemLp s r volume := memLp_iff.2 (Ne.lt_top hlt)
          have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp (zero_lt_one.trans_le hr1).ne'
            hr_ne_top s hmem
          exact hs1 (SimpleFunc.memLp_of_finite_measure_preimage 1 hfib)
        rw [hsr_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
        exact le_top
    · by_cases hinf : eLpNorm s ∞ volume = ∞
      · rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
      · let Ms : ℝ := (eLpNorm s ∞ volume).toReal
        have hMs_nn : 0 ≤ Ms := ENNReal.toReal_nonneg
        have hMs_eq : ENNReal.ofReal Ms = eLpNorm s ∞ volume := ENNReal.ofReal_toReal hinf
        have hs_m : AEStronglyMeasurable (measureConvolution ν (fun x ↦ s x)) volume :=
          aestronglyMeasurable_measureConvolution_simpleFunc ν s
        rw [eLpNorm_exponent_top hs_m]
        have hae_s : ∀ᵐ z ∂volume, ‖s z‖ ≤ Ms := by
          have hae := ae_le_eLpNormEssSup (f := (s : R4 → ℂ)) (μ := volume)
          filter_upwards [hae] with z hz
          rw [← eLpNorm_exponent_top s.aestronglyMeasurable, ← hMs_eq, ← ofReal_norm,
            ENNReal.ofReal_le_ofReal_iff hMs_nn] at hz
          exact hz
        have hvol_ae : ∀ᵐ x ∂volume, ∀ᵐ y ∂ν, ‖s (x - y)‖ ≤ Ms :=
          Measure.ae_ae_of_ae_prod
            ((quasiMeasurePreserving_sub_of_right_invariant (μ := (volume : Measure R4))
              (ν := ν)).ae hae_s)
        refine (eLpNormEssSup_le_of_ae_eNorm_bound (μ := volume)
          (C := ENNReal.ofReal (ν.real univ * Ms)) ?_).trans ?_
        · filter_upwards [hvol_ae] with x hx
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [measureConvolution_apply]
          have hbound_int : Integrable (fun _ : R4 ↦ Ms) ν := integrable_const Ms
          calc ‖∫ y : R4, s (x - y) ∂ν‖ ≤ ∫ _ : R4, Ms ∂ν :=
                MeasureTheory.norm_integral_le_of_norm_le hbound_int hx
            _ = ν.real univ * Ms := by simp [smul_eq_mul]
        · rw [← hMs_eq, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by
            nlinarith [le_max_right C_r (ν.real univ + 1), measureReal_nonneg (μ := ν) (s := univ)])
  let D₀ : ℝ := max C₀ (ν.real univ + 1)
  let D₁ : ℝ := max C₁ (ν.real univ + 1)
  let M₀ : ℝ≥0 := ⟨D₀, by positivity⟩
  let M₁ : ℝ≥0 := ⟨D₁, by positivity⟩
  have hinterp := fun s : SimpleFunc R4 ℂ ↦
    TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm (μ := (volume : Measure R4)) (T := T)
      hq₀ hq₁ hθ hp hq (M₀ := M₀) (M₁ := M₁)
      (fun f ↦ (hbd_simple hC₀ hp₀ hp₀_top hR₀_bd f).trans_eq
        (by rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl))
      (fun f ↦ (hbd_simple hC₁ hp₁ hp₁_top hR₁_bd f).trans_eq
        (by rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]; rfl))
      s
  let M : ℝ := ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ)
  have hM₀_pos : (0 : ℝ≥0) < M₀ := Subtype.mk_lt_mk.mpr (by dsimp [D₀]; positivity)
  have hM₁_pos : (0 : ℝ≥0) < M₁ := Subtype.mk_lt_mk.mpr (by dsimp [D₁]; positivity)
  have hM_pos : 0 < M := mul_pos (NNReal.rpow_pos hM₀_pos) (NNReal.rpow_pos hM₁_pos)
  refine ⟨M, hM_pos, fun f ↦ ?_⟩
  have hp1 : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₀ hp₁ (Set.Ioo_subset_Icc_self hθ) hp
  by_cases hp_top : p = ∞
  · have hboth := (TauCeti.eq_top_iff_of_inv_eq hθ hp).mp hp_top
    have hq_eq_top : q = ∞ := by
      rcases hp₀_top with h | ⟨_, hq₀_top⟩
      · exact (h hboth.1).elim
      rcases hp₁_top with h | ⟨_, hq₁_top⟩
      · exact (h hboth.2).elim
      rw [← ENNReal.inv_eq_zero, hq, hq₀_top, hq₁_top]
      simp
    subst hp_top hq_eq_top
    have hM_ge : ν.real univ + 1 ≤ M := by
      have h0 : ν.real univ + 1 ≤ (M₀ : ℝ) := le_max_right _ _
      have h1 : ν.real univ + 1 ≤ (M₁ : ℝ) := le_max_right _ _
      have hnn : (ν.real univ + 1) ^ (1 - θ) * (ν.real univ + 1) ^ θ ≤
          (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) h0 (by linarith [hθ.2]))
          (Real.rpow_le_rpow (by positivity) h1 hθ.1.le) (by positivity) (by positivity)
      have hr : (ν.real univ + 1) ^ (1 - θ) * (ν.real univ + 1) ^ θ = ν.real univ + 1 := by
        rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
      have hMeq : M = (M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ := by
        dsimp only [M]; push_cast; rfl
      linarith
    exact (eLpNorm_measureConvolution_top_le ν f).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hM_ge) zero_le)
  · let s : ℕ → SimpleFunc R4 ℂ := fun n ↦
      SimpleFunc.approxOn (f : R4 → ℂ) f.continuous.measurable
        (Set.range (f : R4 → ℂ) ∪ {0}) 0 (by simp) n
    have hs_int : ∀ n, Integrable (s n) volume := fun n ↦
      SimpleFunc.integrable_approxOn_range f.continuous.measurable (f.integrable (μ := volume)) n
    have hs_norm : ∀ n x, ‖s n x‖ ≤ 2 * ‖f x‖ := fun n x ↦
      (SimpleFunc.norm_approxOn_zero_le f.continuous.measurable (by simp) x n).trans_eq (by ring)
    have exists_norm_le_schwartz : ∃ B : ℝ, ∀ x : R4, ‖f x‖ ≤ B := by
      obtain ⟨Cf, _, hCf⟩ := f.decay 0 0
      exact ⟨Cf, fun x ↦ by simpa using hCf x⟩
    have hconv_tend : ∀ x : R4,
        Tendsto (fun n ↦ measureConvolution ν (fun y ↦ s n y) x) atTop
          (𝓝 (measureConvolution ν (fun y ↦ f y) x)) := fun x ↦ by
      simp_rw [measureConvolution_apply]
      obtain ⟨Bf, hBf⟩ := exists_norm_le_schwartz
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun _ : R4 ↦ 2 * Bf)
        (fun n ↦ ((s n).stronglyMeasurable.comp_measurable
          (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (integrable_const _)
        (fun n ↦ Filter.Eventually.of_forall fun y ↦
          (hs_norm n (x - y)).trans (mul_le_mul_of_nonneg_left (hBf (x - y)) two_pos.le))
        (Filter.Eventually.of_forall fun y ↦ SimpleFunc.tendsto_approxOn f.continuous.measurable
          (y₀ := (0 : ℂ)) (by simp)
          (subset_closure (by simp : f (x - y) ∈ Set.range (f : R4 → ℂ) ∪ {0})))
    have hmeas_s : ∀ n, AEStronglyMeasurable (measureConvolution ν (fun y ↦ s n y)) volume :=
      fun n ↦ (integrable_measureConvolution_of_integrable (s n).stronglyMeasurable
        (hs_int n)).aestronglyMeasurable
    have hmeas_f : AEStronglyMeasurable (measureConvolution ν (fun y ↦ f y)) volume :=
      (integrable_measureConvolution_of_integrable f.continuous.stronglyMeasurable
        f.integrable).aestronglyMeasurable
    have hfatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (μ := volume) (p := q) hmeas_s
      (measureConvolution ν (fun y ↦ f y)) hmeas_f (Filter.Eventually.of_forall hconv_tend)
    have hp_eLp : Tendsto (fun n ↦ eLpNorm (⇑(s n) - (f : R4 → ℂ)) p volume) atTop (𝓝 0) :=
      SimpleFunc.tendsto_approxOn_range_Lp_eLpNorm hp_top f.continuous.measurable
        (f.memLp p volume).eLpNorm_lt_top
    have hrhs_tend : Tendsto (fun n ↦ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) *
        (eLpNorm (fun x ↦ f x) p volume + eLpNorm (⇑(s n) - (f : R4 → ℂ)) p volume))
        atTop (𝓝 (↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm (fun x ↦ f x) p volume)) := by
      have hsum : Tendsto (fun n ↦ eLpNorm (fun x ↦ f x) p volume +
          eLpNorm (⇑(s n) - (f : R4 → ℂ)) p volume)
          atTop (𝓝 (eLpNorm (fun x ↦ f x) p volume)) := by
        simpa using (tendsto_const_nhds (x := eLpNorm (fun x ↦ f x) p volume)).add hp_eLp
      exact ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.coe_ne_top)
    have hle_seq : ∀ n, eLpNorm (measureConvolution ν (fun x ↦ s n x)) q volume ≤
        ↑(M₀ ^ (1 - θ) * M₁ ^ θ) *
          (eLpNorm (fun x ↦ f x) p volume + eLpNorm (⇑(s n) - (f : R4 → ℂ)) p volume) := fun n ↦ by
      have hstep := hinterp (s n)
      rw [eLpNorm_congr_ae (hT_eq (s n))] at hstep
      refine hstep.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
      have heq : (⇑(s n) : R4 → ℂ) = (fun x ↦ f x) + (⇑(s n) - (f : R4 → ℂ)) := by ext x; simp
      conv_lhs => rw [heq]
      exact eLpNorm_add_le hp1
    exact hfatou.trans ((liminf_le_liminf (Filter.Eventually.of_forall hle_seq)).trans_eq
      (hrhs_tend.liminf_eq.trans (by dsimp only [M]; rw [ENNReal.ofReal_coe_nnreal])))

end Papers.arxiv_2204_11347

end
