module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison H. Li, Art B. Owen, "A general
   characterization of optimal tie-breaker designs", arXiv:2202.12511 (v2),
   https://arxiv.org/abs/2202.12511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12511.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Short-Term Gain Bounds, Information Matrix Properties, and Moment Reduction

Short-term gain bounds via generalized regression discontinuity designs (Lemma 1), expected
information matrix properties, Schur-complement invertibility and Corollary 1 counterexample and
sharpening, equivalence of `D`-optimality and `c`-optimality, quadratic determinant optimization,
and convex-combination moment reduction for optimal tie-breaker designs under standard Lean axioms.

## Source correspondence

From `rev2.tex`:

- `\label{lemma:stg}`, `\label{eq:generalized_rdd}`, `\label{remark:generalized_RDD}`
  (`rev2.tex:700-777`): `lemma_stg_boundary_counterexample`, `genRdd_isRandomizedTest`, `ez_genRdd`,
  `genRdd_eq_ite_threshold`, `exz_le_exz_genRdd`, `genRdd_unique_ae`,
  `genRdd_ae_eq_twoLevelDesign_of_noAtoms`, `genRdd_threshold_measure_Ioo_zero`, `exzMin`,
  `exzMin_le_exz`, `exzMin_lt_zero_lt_exzMax`.
- `\label{eq:I}`, `\label{eq:var_beta_3}`, `\label{eq:M}`, `\label{corollary:M11}`
  (`rev2.tex:812-923`, `rev2.tex:2248-2267`): `infoMatrix_posSemidef`, `schurM_posSemidef`,
  `det_infoMatrix_eq`, `inv_infoMatrix_three_three`, `corollary_M11_counterexample`,
  `schurM_00_nonneg_of_feasible`, `schurM_00_pos_of_lt_exzMax`, `schurM_00_pos_of_not_twoPoint`,
  `schurM_00_pos_of_noAtoms`, `dOptimality_iff_eff`.
- `\label{eq:detM}`, `\label{eq:a_star}`, `\label{eq:quad_min}` (`rev2.tex:2348-2377`):
  `det_schurM_eq`, `aStar`, `optX2ZEff`, `det_schurM_le_of_aStar`, `optX2ZEff_unique_maximizer`.
- `\label{eq:argmax}`, `\label{eq:I_F}`, `\label{lemma:convex_combinations}`,
  `\label{eq:optimal_design}` (`rev2.tex:970-1052`): `attainableX2Z`,
  `attainableX2Z_subset_Icc`, `lemma_convex_combinations`, `infoMatrixFromMoments`,
  `convexCombinationOptimizer`, `convexCombinationOptimizer_isOptimal`.
-/

public section

namespace Papers.arxiv_2202_12511

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal

/-! ### 1. Generalized RDD, Boundary Counterexample, and Short-Term Gain Bounds -/

section ShortTermGainBounds

/-- The standard normal distribution `N(0, 1)` satisfies Assumption 1 (`IsCenteredFiniteVar`). -/
theorem isCenteredFiniteVar_gaussianReal_zero_one :
    IsCenteredFiniteVar (gaussianReal 0 1) := by
  refine isCenteredFiniteVar_iff.mpr ⟨inferInstance, memLp_id_gaussianReal 2,
    integral_id_gaussianReal, ?_⟩
  rw [variance_id_gaussianReal]
  norm_num

private lemma gaussianReal_zero_one_pos_of_volume_pos {s : Set ℝ}
    (hvol : 0 < volume s) : 0 < gaussianReal 0 1 s := by
  rw [gaussianReal_apply 0 one_ne_zero s,
    setLIntegral_pos_iff (measurable_gaussianPDF 0 1), support_gaussianPDF one_ne_zero, univ_inter]
  exact hvol

private lemma gaussianReal_zero_one_Ioi_pos (t : ℝ) : 0 < gaussianReal 0 1 (Ioi t) :=
  gaussianReal_zero_one_pos_of_volume_pos (by simp)

private lemma gaussianReal_zero_one_Iio_pos (t : ℝ) : 0 < gaussianReal 0 1 (Iio t) :=
  gaussianReal_zero_one_pos_of_volume_pos (by simp)

/-- Counterexample refuting the literal finite-threshold statement `t ∈ ℝ` of Lemma 1 at the
boundary levels `zBar ∈ {-1, 1}` on the standard Gaussian `gaussianReal 0 1`. -/
theorem lemma_stg_boundary_counterexample :
    IsCenteredFiniteVar (gaussianReal 0 1) ∧
      ∀ zBar ∈ ({-1, 1} : Set ℝ),
        ¬ ∃ (t : ℝ) (p : ℝ → ℝ), IsRandomizedTest p ∧
          ez (gaussianReal 0 1) p = zBar ∧
          (∀ x, t < x → p x = 1) ∧ (∀ x, x < t → p x = 0) := by
  refine ⟨isCenteredFiniteVar_gaussianReal_zero_one, ?_⟩
  rintro zBar (rfl | rfl) ⟨t, p, hp, hpz, hgt, hlt⟩
  · have hint0 : ∫ x, p x ∂gaussianReal 0 1 = 0 := by rw [ez_def] at hpz; linarith
    have hae0 : p =ᵐ[gaussianReal 0 1] 0 :=
      (integral_eq_zero_iff_of_nonneg hp.nonneg (hp.integrable _)).mp hint0
    have hsub : Ioi t ⊆ {x | p x ≠ 0} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, hgt x hx]
      exact one_ne_zero
    exact (gaussianReal_zero_one_Ioi_pos t).ne' (measure_mono_null hsub hae0)
  · have h1 : IsRandomizedTest (fun x ↦ 1 - p x) :=
      isRandomizedTest_iff.mpr ⟨measurable_const.sub hp.measurable,
        fun x ↦ ⟨sub_nonneg.mpr (hp.le_one x), by linarith [hp.nonneg x]⟩⟩
    have hint0 : ∫ x, (1 - p x) ∂gaussianReal 0 1 = 0 := by
      rw [integral_sub (integrable_const 1) (hp.integrable _), integral_const, probReal_univ,
        smul_eq_mul, mul_one]
      rw [ez_def] at hpz
      linarith
    have hae0 : (fun x ↦ 1 - p x) =ᵐ[gaussianReal 0 1] 0 :=
      (integral_eq_zero_iff_of_nonneg h1.nonneg (h1.integrable _)).mp hint0
    have hsub : Iio t ⊆ {x | 1 - p x ≠ 0} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, hlt x hx, sub_zero]
      exact one_ne_zero
    exact (gaussianReal_zero_one_Iio_pos t).ne' (measure_mono_null hsub hae0)

/-- The generalized RDD design `genRdd μ zBar` is a randomized test for every `zBar`. -/
theorem genRdd_isRandomizedTest (μ : Measure ℝ) [IsProbabilityMeasure μ] (zBar : ℝ) :
    IsRandomizedTest (genRdd μ zBar) :=
  isRandomizedTest_genRdd μ zBar

/-- The generalized RDD design `genRdd μ zBar` satisfies `ez μ (genRdd μ zBar) = zBar` for all
`zBar ∈ [-1, 1]`. -/
theorem ez_genRdd (μ : Measure ℝ) [IsProbabilityMeasure μ] {zBar : ℝ}
    (hz : zBar ∈ Icc (-1 : ℝ) 1) : ez μ (genRdd μ zBar) = zBar := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · rw [genRdd_of_one_le μ le_rfl, ez_const]; norm_num
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · rw [genRdd_of_le_neg_one μ le_rfl, ez_const]; norm_num
  rw [ez_def, genRdd_of_Ioo μ hz0 hz1]
  set u := (1 - zBar) / 2
  set t := μ.quantile u
  set c : ℝ := if 0 < μ.real {t} then (cdf μ t - u) / μ.real {t} else 0
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hfun : (fun x : ℝ ↦ if x < t then (0 : ℝ) else if t < x then 1 else c) =
      fun x ↦ (Ioi t).indicator (1 : ℝ → ℝ) x + c * ({t} : Set ℝ).indicator (1 : ℝ → ℝ) x := by
    ext x
    rcases lt_trichotomy x t with hxt | rfl | htx
    · have h1 : x ∉ Ioi t := mem_Ioi.not.mpr hxt.not_gt
      have h2 : x ∉ ({t} : Set ℝ) := fun hmem ↦ hxt.ne (mem_singleton_iff.mp hmem)
      simp [hxt, h1, h2]
    · have h1 : t ∉ Ioi t := lt_irrefl t
      simp [h1]
    · have h1 : x ∈ Ioi t := htx
      have h2 : x ∉ ({t} : Set ℝ) := fun hmem ↦ htx.ne' (mem_singleton_iff.mp hmem)
      simp [htx, htx.not_gt, h1, h2]
  have hi1 : Integrable ((Ioi t).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hi2 : Integrable (fun x ↦ c * ({t} : Set ℝ).indicator (1 : ℝ → ℝ) x) μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton t)).const_mul c
  have hIoi : μ.real (Ioi t) = 1 - cdf μ t := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  have hcdf_split : cdf μ t = μ.real (Iio t) + μ.real {t} := by
    have hset : Iio t ∪ {t} = Iic t := by ext z; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint (Iio t) {t} :=
      Set.disjoint_left.mpr fun z hz hzt ↦ absurd ((mem_singleton_iff.mp hzt) ▸ hz) (lt_irrefl t)
    rw [cdf_eq_real, ← hset, measureReal_union hdisj (measurableSet_singleton t)]
  have hint : ∫ x, (if x < t then (0 : ℝ) else if t < x then 1 else c) ∂μ = 1 - u := by
    rw [hfun, integral_add hi1 hi2, integral_const_mul, integral_indicator_one measurableSet_Ioi,
      integral_indicator_one (measurableSet_singleton t), hIoi]
    dsimp only [c]
    split_ifs with hpos
    · rw [div_mul_cancel₀ _ hpos.ne']; ring
    · have hzero : μ.real {t} = 0 := le_antisymm (not_lt.mp hpos) measureReal_nonneg
      have hlow : u ≤ cdf μ t := Measure.le_cdf_quantile μ hu1
      have hleft : μ.real (Iio t) ≤ u := Measure.measureReal_Iio_quantile_le μ hu0
      have hcdf_eq : cdf μ t = u := by linarith [hcdf_split, hzero]
      rw [hzero, mul_zero, add_zero, hcdf_eq]
  rw [hint]
  dsimp [u]
  ring

/-- Threshold characterization of `genRdd μ zBar` with extended threshold `genRddThreshold μ zBar`
for all `zBar : ℝ`. -/
theorem genRdd_eq_ite_threshold (μ : Measure ℝ) (zBar x : ℝ) :
    (genRddThreshold μ zBar < (x : EReal) → genRdd μ zBar x = 1) ∧
      ((x : EReal) < genRddThreshold μ zBar → genRdd μ zBar x = 0) := by
  rcases le_or_gt 1 zBar with hz1 | hz1
  · rw [genRddThreshold_of_one_le μ hz1, genRdd_of_one_le μ hz1]
    exact ⟨fun _ ↦ rfl, fun hx ↦ absurd hx not_lt_bot⟩
  rcases le_or_gt zBar (-1) with hz0 | hz0
  · rw [genRddThreshold_of_le_neg_one μ hz0, genRdd_of_le_neg_one μ hz0]
    exact ⟨fun hx ↦ absurd hx not_top_lt, fun _ ↦ rfl⟩
  rw [genRddThreshold_of_Ioo μ hz0 hz1, genRdd_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd hz1 h.not_gt),
    ite_eq_right_iff.mpr (fun h ↦ absurd hz0 h.not_gt)]
  simp only [EReal.coe_lt_coe_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [ite_eq_right (not_lt.mpr hx.le), ite_eq_left hx]
  · rw [ite_eq_left hx]

/-- When `zBar ∈ (-1, 1)`, `genRddThreshold μ zBar` is finite `t = μ.quantile ((1 - zBar) / 2)`
and `genRdd μ zBar` equals `1` above `t` and `0` below `t`. -/
theorem genRdd_threshold_finite_of_Ioo (μ : Measure ℝ) {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    let t := μ.quantile ((1 - zBar) / 2)
    genRddThreshold μ zBar = (t : EReal) ∧
      (∀ x, t < x → genRdd μ zBar x = 1) ∧ (∀ x, x < t → genRdd μ zBar x = 0) := by
  dsimp only
  refine ⟨genRddThreshold_of_Ioo μ hz.1 hz.2, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (genRdd_eq_ite_threshold μ zBar x).1
      (by rw [genRddThreshold_of_Ioo μ hz.1 hz.2]; exact EReal.coe_lt_coe_iff.mpr hx)
  · exact (genRdd_eq_ite_threshold μ zBar x).2
      (by rw [genRddThreshold_of_Ioo μ hz.1 hz.2]; exact EReal.coe_lt_coe_iff.mpr hx)

private lemma ae_eq_one_of_ez_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ → ℝ}
    (hp : IsRandomizedTest p) (hpz : ez μ p = 1) : p =ᵐ[μ] fun _ ↦ 1 := by
  have h1 : IsRandomizedTest (fun x ↦ 1 - p x) :=
    isRandomizedTest_iff.mpr ⟨measurable_const.sub hp.measurable,
      fun x ↦ ⟨sub_nonneg.mpr (hp.le_one x), by linarith [hp.nonneg x]⟩⟩
  have hint0 : ∫ x, (1 - p x) ∂μ = 0 := by
    rw [integral_sub (integrable_const 1) (hp.integrable μ), integral_const, probReal_univ,
      smul_eq_mul, mul_one]
    rw [ez_def] at hpz
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg h1.nonneg (h1.integrable μ)).mp hint0
  filter_upwards [hae] with x hx
  dsimp only [Pi.zero_apply] at hx
  linarith

private lemma ae_eq_zero_of_ez_eq_neg_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ → ℝ}
    (hp : IsRandomizedTest p) (hpz : ez μ p = -1) : p =ᵐ[μ] fun _ ↦ 0 := by
  have hint0 : ∫ x, p x ∂μ = 0 := by rw [ez_def] at hpz; linarith
  exact (integral_eq_zero_iff_of_nonneg hp.nonneg (hp.integrable μ)).mp hint0

private lemma integral_singleton_eq {μ : Measure ℝ} (t : ℝ) (f : ℝ → ℝ) :
    ∫ x in ({t} : Set ℝ), f x ∂μ = μ.real {t} * f t := by
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
    Measure.real]

private lemma ae_eq_of_ae_ne_eq_of_integral_sub_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p q : ℝ → ℝ} (hp : Integrable p μ) (hq : Integrable q μ)
    (hint : ∫ x, (p x - q x) ∂μ = 0) (t : ℝ)
    (hae : ∀ᵐ x ∂μ, x ≠ t → p x = q x) : p =ᵐ[μ] q := by
  by_cases ht : μ {t} = 0
  · have hne : ∀ᵐ x ∂μ, x ≠ t := by
      rw [ae_iff]; convert ht using 2; ext x; simp
    filter_upwards [hae, hne] with x h1 h2
    exact h1 h2
  · have ht_pos : 0 < μ.real {t} := ENNReal.toReal_pos ht (measure_ne_top μ {t})
    have hsplit : ∫ x, (p x - q x) ∂μ =
        (∫ x in ({t} : Set ℝ), (p x - q x) ∂μ) + ∫ x in ({t} : Set ℝ)ᶜ, (p x - q x) ∂μ :=
      (integral_add_compl (measurableSet_singleton t) (hp.sub hq)).symm
    have hcompl : ∫ x in ({t} : Set ℝ)ᶜ, (p x - q x) ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      have h1 : ∀ᵐ x ∂(μ.restrict ({t} : Set ℝ)ᶜ), x ∈ ({t} : Set ℝ)ᶜ :=
        ae_restrict_mem (measurableSet_singleton t).compl
      have h2 : ∀ᵐ x ∂(μ.restrict ({t} : Set ℝ)ᶜ), x ≠ t → p x = q x := ae_restrict_of_ae hae
      filter_upwards [h1, h2] with x hx1 hx2
      have hxne : x ≠ t := by simpa using hx1
      simp [hx2 hxne]
    rw [hint, integral_singleton_eq, hcompl, add_zero] at hsplit
    have hpt : p t = q t := by
      rcases mul_eq_zero.mp hsplit.symm with h0 | h0
      · exact absurd h0 ht_pos.ne'
      · linarith
    filter_upwards [hae] with x hx
    rcases eq_or_ne x t with rfl | hne
    · exact hpt
    · exact hx hne

/-- **Repaired Lemma 1 (`\label{lemma:stg}`)**: for `IsCenteredFiniteVar μ`, `zBar ∈ [-1, 1]`,
and any `p ∈ allDesigns` with `ez μ p = zBar`, `exz μ p ≤ exz μ (genRdd μ zBar) = exzMax μ zBar`,
with equality if and only if `p =ᵐ[μ] genRdd μ zBar`. -/
theorem exz_le_exz_genRdd {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Icc (-1 : ℝ) 1) {p : ℝ → ℝ}
    (hp : p ∈ allDesigns) (hpz : ez μ p = zBar) :
    exz μ p ≤ exz μ (genRdd μ zBar) ∧
      (exz μ p = exz μ (genRdd μ zBar) ↔ p =ᵐ[μ] genRdd μ zBar) := by
  have _ := hμ.isProbabilityMeasure
  have hpR : IsRandomizedTest p := mem_allDesigns_iff.mp hp
  rcases eq_or_lt_of_le hz.2 with rfl | hz1
  · have hae : p =ᵐ[μ] genRdd μ 1 := by
      rw [genRdd_of_one_le μ le_rfl]
      exact ae_eq_one_of_ez_eq_one hpR hpz
    have heq := exz_ae_eq hae
    exact ⟨heq.le, ⟨fun _ ↦ hae, fun _ ↦ heq⟩⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · have hae : p =ᵐ[μ] genRdd μ (-1) := by
      rw [genRdd_of_le_neg_one μ le_rfl]
      exact ae_eq_zero_of_ez_eq_neg_one hpR hpz
    have heq := exz_ae_eq hae
    exact ⟨heq.le, ⟨fun _ ↦ hae, fun _ ↦ heq⟩⟩
  set pStar := genRdd μ zBar
  set t := μ.quantile ((1 - zBar) / 2)
  have hpStar : IsRandomizedTest pStar := genRdd_isRandomizedTest μ zBar
  have hpStar_z : ez μ pStar = zBar := ez_genRdd μ hz
  have hint_sub : ∫ x, (pStar x - p x) ∂μ = 0 := by
    rw [integral_sub (hpStar.integrable μ) (hpR.integrable μ)]
    rw [ez_def] at hpz hpStar_z
    linarith
  have hxp : Integrable (fun x ↦ x * p x) μ := exz_integrable hμ hpR
  have hxpStar : Integrable (fun x ↦ x * pStar x) μ := exz_integrable hμ hpStar
  have hint_diff : Integrable (fun x ↦ (x - t) * (pStar x - p x)) μ := by
    have hrew : (fun x ↦ (x - t) * (pStar x - p x)) =
        fun x ↦ (x * pStar x - x * p x) - t * (pStar x - p x) := by ext x; ring
    rw [hrew]
    exact (hxpStar.sub hxp).sub (((hpStar.integrable μ).sub (hpR.integrable μ)).const_mul t)
  have hgap : exz μ pStar - exz μ p = 2 * ∫ x, (x - t) * (pStar x - p x) ∂μ := by
    have h1 : Integrable (fun x ↦ x * pStar x - x * p x) μ := hxpStar.sub hxp
    have h2 : Integrable (fun x ↦ t * (pStar x - p x)) μ :=
      ((hpStar.integrable μ).sub (hpR.integrable μ)).const_mul t
    have hrew : (fun x ↦ (x - t) * (pStar x - p x)) =
        fun x ↦ (x * pStar x - x * p x) - t * (pStar x - p x) := by ext x; ring
    rw [hrew, integral_sub h1 h2, integral_const_mul, hint_sub, mul_zero, sub_zero,
      integral_sub hxpStar hxp, exz_eq_two_mul_integral hμ, exz_eq_two_mul_integral hμ]
    ring
  have hnonneg : ∀ x, 0 ≤ (x - t) * (pStar x - p x) := fun x ↦ by
    rcases lt_trichotomy x t with hxt | rfl | htx
    · have hp0 : pStar x = 0 := (genRdd_threshold_finite_of_Ioo μ ⟨hz0, hz1⟩).2.2 x hxt
      rw [hp0, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxt.le) (neg_nonpos.mpr (hpR.nonneg x))
    · simp
    · have hp1 : pStar x = 1 := (genRdd_threshold_finite_of_Ioo μ ⟨hz0, hz1⟩).2.1 x htx
      rw [hp1]
      exact mul_nonneg (sub_nonneg.mpr htx.le) (sub_nonneg.mpr (hpR.le_one x))
  have hle : exz μ p ≤ exz μ pStar := by
    have hi0 : 0 ≤ ∫ x, (x - t) * (pStar x - p x) ∂μ := integral_nonneg hnonneg
    linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hae ↦ exz_ae_eq hae⟩⟩
  have hi_zero : ∫ x, (x - t) * (pStar x - p x) ∂μ = 0 := by linarith
  have hae_prod : (fun x ↦ (x - t) * (pStar x - p x)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint_diff).mp hi_zero
  have hae_ne : ∀ᵐ x ∂μ, x ≠ t → p x = pStar x := by
    filter_upwards [hae_prod] with x hx hne
    dsimp only [Pi.zero_apply] at hx
    rcases mul_eq_zero.mp hx with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · linarith
  have hint_sub' : ∫ x, (p x - pStar x) ∂μ = 0 := by
    have hrew : (fun x ↦ p x - pStar x) = fun x ↦ -(pStar x - p x) := by ext x; ring
    rw [hrew, integral_neg, hint_sub, neg_zero]
  exact ae_eq_of_ae_ne_eq_of_integral_sub_eq_zero (hpR.integrable μ) (hpStar.integrable μ)
    hint_sub' t hae_ne

/-- Short-term gain bound `exz μ p ≤ exzMax μ zBar` with equality iff `p =ᵐ[μ] genRdd μ zBar`. -/
theorem exz_le_exzMax {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Icc (-1 : ℝ) 1) {p : ℝ → ℝ}
    (hp : p ∈ allDesigns) (hpz : ez μ p = zBar) :
    exz μ p ≤ exzMax μ zBar ∧ (exz μ p = exzMax μ zBar ↔ p =ᵐ[μ] genRdd μ zBar) := by
  rw [exzMax_def]
  exact exz_le_exz_genRdd hμ hz hp hpz

private lemma genRdd_unique_ae_ordered {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p p' : ℝ → ℝ} (hp : IsRandomizedTest p) (hp' : IsRandomizedTest p')
    (hz : ez μ p = ez μ p') {t t' : EReal} (htt' : t ≤ t')
    (hpt : (∀ x : ℝ, t < (x : EReal) → p x = 1) ∧ (∀ x : ℝ, (x : EReal) < t → p x = 0))
    (hp't : (∀ x : ℝ, t' < (x : EReal) → p' x = 1) ∧ (∀ x : ℝ, (x : EReal) < t' → p' x = 0)) :
    p =ᵐ[μ] p' := by
  have hint_sub : ∫ x, (p x - p' x) ∂μ = 0 := by
    rw [integral_sub (hp.integrable μ) (hp'.integrable μ)]
    rw [ez_def, ez_def] at hz
    linarith
  rcases lt_or_eq_of_le htt' with hlt | rfl
  · have hnonneg : ∀ x, 0 ≤ p x - p' x := fun x ↦ by
      rcases lt_trichotomy (x : EReal) t with hx1 | hx1 | hx1
      · rw [hpt.2 x hx1, hp't.2 x (hx1.trans hlt), sub_self]
      · rw [hp't.2 x (hx1 ▸ hlt), sub_zero]
        exact hp.nonneg x
      · rw [hpt.1 x hx1]
        exact sub_nonneg.mpr (hp'.le_one x)
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg
      ((hp.integrable μ).sub (hp'.integrable μ))).mp hint_sub
    filter_upwards [hae] with x hx
    dsimp only [Pi.zero_apply] at hx
    linarith
  · cases t using EReal.rec with
    | bot =>
      refine ae_of_all μ fun x ↦ ?_
      rw [hpt.1 x (EReal.bot_lt_coe x), hp't.1 x (EReal.bot_lt_coe x)]
    | top =>
      refine ae_of_all μ fun x ↦ ?_
      rw [hpt.2 x (EReal.coe_lt_top x), hp't.2 x (EReal.coe_lt_top x)]
    | coe r =>
      refine ae_eq_of_ae_ne_eq_of_integral_sub_eq_zero (hp.integrable μ) (hp'.integrable μ)
        hint_sub r (ae_of_all μ fun x hne ↦ ?_)
      rcases lt_or_gt_of_ne hne with hx1 | hx1
      · rw [hpt.2 x (EReal.coe_lt_coe_iff.mpr hx1), hp't.2 x (EReal.coe_lt_coe_iff.mpr hx1)]
      · rw [hpt.1 x (EReal.coe_lt_coe_iff.mpr hx1), hp't.1 x (EReal.coe_lt_coe_iff.mpr hx1)]

/-- Almost-everywhere uniqueness of generalized RDD threshold designs: any two `p, p' ∈ allDesigns`
satisfying `ez μ p = ez μ p'` and the threshold form (`1` above `t`, `0` below `t`, for `t, t' ∈
EReal`) agree `μ`-almost everywhere. -/
theorem genRdd_unique_ae {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p p' : ℝ → ℝ} (hp : p ∈ allDesigns) (hp' : p' ∈ allDesigns) (hz : ez μ p = ez μ p')
    {t t' : EReal}
    (hpt : (∀ x : ℝ, t < (x : EReal) → p x = 1) ∧ (∀ x : ℝ, (x : EReal) < t → p x = 0))
    (hp't : (∀ x : ℝ, t' < (x : EReal) → p' x = 1) ∧ (∀ x : ℝ, (x : EReal) < t' → p' x = 0)) :
    p =ᵐ[μ] p' := by
  rcases le_total t t' with htt' | ht't
  · exact genRdd_unique_ae_ordered (mem_allDesigns_iff.mp hp) (mem_allDesigns_iff.mp hp')
      hz htt' hpt hp't
  · exact (genRdd_unique_ae_ordered (mem_allDesigns_iff.mp hp') (mem_allDesigns_iff.mp hp)
      hz.symm ht't hp't hpt).symm

/-- When `μ` is atomless and `zBar ∈ (-1, 1)`, `genRdd μ zBar` agrees `μ`-almost everywhere
with the sharp RDD `twoLevelDesign 0 1 t` at `t = μ.quantile ((1 - zBar) / 2)`. -/
theorem genRdd_ae_eq_twoLevelDesign_of_noAtoms {μ : Measure ℝ}
    [NullSingletonClass μ] {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    genRdd μ zBar =ᵐ[μ] twoLevelDesign 0 1 (μ.quantile ((1 - zBar) / 2) : EReal) := by
  set t := μ.quantile ((1 - zBar) / 2)
  have hne : ∀ᵐ x ∂μ, x ≠ t := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ≠ t} = {t} := by ext x; exact not_not
    rw [hset]
    exact measure_singleton t
  filter_upwards [hne] with x hxt
  rcases lt_or_gt_of_ne hxt with hx | hx
  · rw [(genRdd_threshold_finite_of_Ioo μ hz).2.2 x hx, twoLevelDesign_coe, ite_eq_left hx]
  · rw [(genRdd_threshold_finite_of_Ioo μ hz).2.1 x hx, twoLevelDesign_coe,
      ite_eq_right hx.not_gt]

/-- Remark 3 (`rev2.tex:736-739`), part 1: if two generalized RDD designs with the same `ez` have
real thresholds `t₁ < t₂`, then `μ (Ioo t₁ t₂) = 0`. Hence thresholds are unique whenever every
nonempty open interval has positive measure. -/
theorem genRdd_threshold_measure_Ioo_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p₁ p₂ : ℝ → ℝ} (hp₁ : p₁ ∈ allDesigns) (hp₂ : p₂ ∈ allDesigns) (hz : ez μ p₁ = ez μ p₂)
    {t₁ t₂ : ℝ} (_hlt : t₁ < t₂)
    (h1 : (∀ x, t₁ < x → p₁ x = 1) ∧ (∀ x, x < t₁ → p₁ x = 0))
    (h2 : (∀ x, t₂ < x → p₂ x = 1) ∧ (∀ x, x < t₂ → p₂ x = 0)) :
    μ (Ioo t₁ t₂) = 0 := by
  have hae : p₁ =ᵐ[μ] p₂ := genRdd_unique_ae hp₁ hp₂ hz
    ⟨fun x hx ↦ h1.1 x (EReal.coe_lt_coe_iff.mp hx),
      fun x hx ↦ h1.2 x (EReal.coe_lt_coe_iff.mp hx)⟩
    ⟨fun x hx ↦ h2.1 x (EReal.coe_lt_coe_iff.mp hx),
      fun x hx ↦ h2.2 x (EReal.coe_lt_coe_iff.mp hx)⟩
  have hsub : Ioo t₁ t₂ ⊆ {x | p₁ x ≠ p₂ x} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, h1.1 x hx.1, h2.2 x hx.2]
    exact one_ne_zero
  exact measure_mono_null hsub hae

/-- Remark 3 (`rev2.tex:736-739`), part 2: if `μ (Ioo t s) = 0` and `μ {t} = 0`, then every
step location `u ∈ Ico t s` gives an equivalent sharp RDD `twoLevelDesign 0 1 (u : EReal)`. -/
theorem twoLevelDesign_ae_eq_of_measure_Ioo_zero {μ : Measure ℝ} {t s u : ℝ}
    (hIoo : μ (Ioo t s) = 0) (ht : μ {t} = 0) (hu : u ∈ Ico t s) :
    twoLevelDesign 0 1 (u : EReal) =ᵐ[μ] twoLevelDesign 0 1 (t : EReal) := by
  have hnull : μ ({t} ∪ Ioo t s) = 0 := by
    rw [measure_union_null_iff]
    exact ⟨ht, hIoo⟩
  have hae : ∀ᵐ x ∂μ, x ∉ ({t} ∪ Ioo t s : Set ℝ) := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ∉ ({t} ∪ Ioo t s : Set ℝ)} = {t} ∪ Ioo t s := by
      ext x; exact not_not
    rw [hset]
    exact hnull
  filter_upwards [hae] with x hx
  simp only [mem_union, mem_singleton_iff, mem_Ioo, not_or, not_and, not_lt] at hx
  rcases hx with ⟨hxt, hxI⟩
  rw [twoLevelDesign_coe, twoLevelDesign_coe]
  by_cases hxlt : x < t
  · have hxu : x < u := hxlt.trans_le hu.1
    simp [hxlt, hxu]
  · have htx : t < x := lt_of_le_of_ne (not_lt.mp hxlt) (Ne.symm hxt)
    have hsx : s ≤ x := hxI htx
    have hux : u < x := hu.2.trans_le hsx
    simp [hux.not_gt, htx.not_gt]

/-- Minimum attainable short-term gain `xz_min(zBar) = -xz_max(-zBar)`. -/
noncomputable def exzMin (μ : Measure ℝ) (zBar : ℝ) : ℝ := -exzMax μ (-zBar)

theorem exzMin_def (μ : Measure ℝ) (zBar : ℝ) : exzMin μ zBar = -exzMax μ (-zBar) := by rfl

@[simp, grind =]
theorem exzMin_eq (μ : Measure ℝ) (zBar : ℝ) : exzMin μ zBar = -exzMax μ (-zBar) := by rfl

theorem ez_one_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ → ℝ}
    (hp : IsRandomizedTest p) : ez μ (fun x ↦ 1 - p x) = -ez μ p := by
  rw [ez_def, ez_def, integral_sub (integrable_const 1) (hp.integrable μ), integral_const,
    probReal_univ, smul_eq_mul, mul_one]
  ring

theorem exz_one_sub {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) {p : ℝ → ℝ}
    (hp : IsRandomizedTest p) : exz μ (fun x ↦ 1 - p x) = -exz μ p := by
  rw [exz_eq_two_mul_integral hμ, exz_eq_two_mul_integral hμ]
  have hrew : (fun x ↦ x * (1 - p x)) = fun x ↦ x - x * p x := by ext x; ring
  have hid : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable_id
  rw [hrew, integral_sub hid (exz_integrable hμ hp),
    show ∫ x : ℝ, x ∂μ = 0 from hμ.integral_id_eq_zero]
  ring

theorem exzMin_eq_exz {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) (zBar : ℝ) :
    exzMin μ zBar = exz μ (fun x ↦ 1 - genRdd μ (-zBar) x) := by
  have _ := hμ.isProbabilityMeasure
  rw [exzMin_eq, exzMax_def, exz_one_sub hμ (genRdd_isRandomizedTest μ (-zBar))]

/-- Lower short-term gain bound (`rev2.tex:775-777`): for any `p ∈ allDesigns` with `ez μ p =
zBar` (`zBar ∈ [-1, 1]`), `exzMin μ zBar ≤ exz μ p` with equality iff `p =ᵐ[μ] fun x ↦ 1 -
genRdd μ (-zBar) x`. -/
theorem exzMin_le_exz {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Icc (-1 : ℝ) 1) {p : ℝ → ℝ}
    (hp : p ∈ allDesigns) (hpz : ez μ p = zBar) :
    exzMin μ zBar ≤ exz μ p ∧
      (exz μ p = exzMin μ zBar ↔ p =ᵐ[μ] fun x ↦ 1 - genRdd μ (-zBar) x) := by
  have _ := hμ.isProbabilityMeasure
  have hpR : IsRandomizedTest p := mem_allDesigns_iff.mp hp
  let q : ℝ → ℝ := fun x ↦ 1 - p x
  have hq : q ∈ allDesigns := mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr
    ⟨measurable_const.sub hpR.measurable,
      fun x ↦ ⟨sub_nonneg.mpr (hpR.le_one x), by linarith [hpR.nonneg x]⟩⟩)
  have hqz : ez μ q = -zBar := by dsimp [q]; rw [ez_one_sub hpR, hpz]
  have hnegz : -zBar ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  obtain ⟨hle, heq_iff⟩ := exz_le_exzMax hμ hnegz hq hqz
  have hq_exz : exz μ q = -exz μ p := exz_one_sub hμ hpR
  rw [hq_exz] at hle heq_iff
  rw [exzMin_eq]
  refine ⟨by linarith, ?_⟩
  have hiff : exz μ p = -exzMax μ (-zBar) ↔ -exz μ p = exzMax μ (-zBar) := by
    constructor <;> intro h <;> linarith
  rw [hiff, heq_iff]
  constructor <;> intro hae <;> filter_upwards [hae] with x hx
  · dsimp only [q] at hx; linarith
  · dsimp only [q]; linarith

/-- On the interior `zBar ∈ (-1, 1)`, `exzMin μ zBar < 0 < exzMax μ zBar`. -/
theorem exzMin_lt_zero_lt_exzMax {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    exzMin μ zBar < 0 ∧ 0 < exzMax μ zBar := by
  have _ := hμ.isProbabilityMeasure
  have hpos_of_Ioo : ∀ w ∈ Ioo (-1 : ℝ) 1, 0 < exzMax μ w := by
    intro w hw
    let c := (1 + w) / 2
    have hc0 : 0 < c := by dsimp [c]; linarith [hw.1]
    have hc1 : c < 1 := by dsimp [c]; linarith [hw.2]
    let pConst : ℝ → ℝ := fun _ ↦ c
    have hpConst : pConst ∈ allDesigns :=
      mem_allDesigns_iff.mpr (isRandomizedTest_const ⟨hc0.le, hc1.le⟩)
    have hpConst_z : ez μ pConst = w := by
      rw [ez_const μ c]; dsimp [c]; ring
    have hpConst_xz : exz μ pConst = 0 := by
      rw [exz_eq_two_mul_integral hμ]
      have hrew : (fun x ↦ x * pConst x) = fun x ↦ c * x := by ext x; dsimp [pConst]; ring
      rw [hrew, integral_const_mul, hμ.integral_id_eq_zero, mul_zero, mul_zero]
    obtain ⟨hle, heq_iff⟩ := exz_le_exzMax hμ ⟨hw.1.le, hw.2.le⟩ hpConst hpConst_z
    rw [hpConst_xz] at hle heq_iff
    refine lt_of_le_of_ne hle fun h0 ↦ ?_
    have hae := heq_iff.mp h0
    set t := μ.quantile ((1 - w) / 2)
    have ht_eq : ∀ᵐ x ∂μ, x = t := by
      filter_upwards [hae] with x hx
      dsimp only [pConst] at hx
      rcases lt_trichotomy x t with hxt | rfl | htx
      · have hzero := (genRdd_threshold_finite_of_Ioo μ hw).2.2 x hxt
        linarith
      · rfl
      · have hone := (genRdd_threshold_finite_of_Ioo μ hw).2.1 x htx
        linarith
    have hint_sq_zero : ∫ x, x ^ 2 ∂μ = 0 := by
      have ht0 : t = 0 := by
        have hxt : ∫ x, x ∂μ = ∫ _x, t ∂μ := integral_congr_ae ht_eq
        rw [hμ.integral_id_eq_zero, integral_const, probReal_univ, smul_eq_mul] at hxt
        linarith
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ht_eq] with x hx
      rw [hx, ht0]; norm_num
    exact hμ.integral_sq_pos.ne' hint_sq_zero
  have h1 : 0 < exzMax μ zBar := hpos_of_Ioo zBar hz
  have h2 : 0 < exzMax μ (-zBar) := hpos_of_Ioo (-zBar) ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [exzMin_eq]
  exact ⟨by linarith, h1⟩

end ShortTermGainBounds

/-! ### 2. Expected Information Matrix, Schur Complement, Corollary 1, and Efficiency -/

section InformationMatrixAndCorollary1

/-- Quadratic form representation of `infoMatrix μ p`:
`w ⬝ᵥ (infoMatrix μ p *ᵥ w) = ∫ (p(x)(w₀ + w₁ x + w₂ + w₃ x)² + (1 - p(x))(w₀ + w₁ x - w₂ - w₃
x)²) dμ`. -/
theorem dotProduct_infoMatrix_mulVec {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) (w : Fin 4 → ℝ) :
    w ⬝ᵥ (infoMatrix μ p *ᵥ w) =
      ∫ x, (p x * (w 0 + w 1 * x + w 2 + w 3 * x) ^ 2 +
        (1 - p x) * (w 0 + w 1 * x - w 2 - w 3 * x) ^ 2) ∂μ := by
  have _ := hμ.isProbabilityMeasure
  have hpR : IsRandomizedTest p := mem_allDesigns_iff.mp hp
  let f0 : ℝ → ℝ := fun _ ↦ w 0 ^ 2 + w 2 ^ 2
  let f1 : ℝ → ℝ := fun x ↦ 2 * (w 0 * w 1 + w 2 * w 3) * x
  let f2 : ℝ → ℝ := fun x ↦ (w 1 ^ 2 + w 3 ^ 2) * x ^ 2
  let f3 : ℝ → ℝ := fun x ↦ 2 * w 0 * w 2 * (2 * p x - 1)
  let f4 : ℝ → ℝ := fun x ↦ 2 * (w 0 * w 3 + w 1 * w 2) * (x * (2 * p x - 1))
  let f5 : ℝ → ℝ := fun x ↦ 2 * w 1 * w 3 * (x ^ 2 * (2 * p x - 1))
  have hi0 : Integrable f0 μ := integrable_const _
  have hi1 : Integrable f1 μ := hμ.integrable_id.const_mul _
  have hi2 : Integrable f2 μ := hμ.integrable_sq.const_mul _
  have hi3 : Integrable f3 μ :=
    ((hpR.integrable μ).const_mul 2 |>.sub (integrable_const 1)).const_mul _
  have hi4 : Integrable f4 μ := by
    have hbase : Integrable (fun x : ℝ ↦ x * (2 * p x - 1)) μ :=
      (((exz_integrable hμ hpR).const_mul 2).sub hμ.integrable_id).congr
        (ae_of_all _ fun x ↦ by dsimp; ring)
    exact hbase.const_mul _
  have hi5 : Integrable f5 μ := by
    have hbase : Integrable (fun x : ℝ ↦ x ^ 2 * (2 * p x - 1)) μ :=
      (((ex2z_integrable hμ hpR).const_mul 2).sub hμ.integrable_sq).congr
        (ae_of_all _ fun x ↦ by dsimp; ring)
    exact hbase.const_mul _
  have hfun : (fun x : ℝ ↦ p x * (w 0 + w 1 * x + w 2 + w 3 * x) ^ 2 +
        (1 - p x) * (w 0 + w 1 * x - w 2 - w 3 * x) ^ 2) =
      fun x ↦ f0 x + f1 x + f2 x + f3 x + f4 x + f5 x := by
    ext x; dsimp [f0, f1, f2, f3, f4, f5]; ring
  rw [hfun]
  have hsum : ∫ x, (f0 x + f1 x + f2 x + f3 x + f4 x + f5 x) ∂μ =
      ∫ x, f0 x ∂μ + ∫ x, f1 x ∂μ + ∫ x, f2 x ∂μ +
        ∫ x, f3 x ∂μ + ∫ x, f4 x ∂μ + ∫ x, f5 x ∂μ := by
    have h01 : ∫ x, f0 x + f1 x ∂μ = ∫ x, f0 x ∂μ + ∫ x, f1 x ∂μ := integral_add hi0 hi1
    have h02 : ∫ x, (f0 x + f1 x) + f2 x ∂μ =
        ∫ x, f0 x + f1 x ∂μ + ∫ x, f2 x ∂μ := integral_add (hi0.add hi1) hi2
    have h03 : ∫ x, ((f0 x + f1 x) + f2 x) + f3 x ∂μ =
        ∫ x, (f0 x + f1 x) + f2 x ∂μ + ∫ x, f3 x ∂μ :=
      integral_add ((hi0.add hi1).add hi2) hi3
    have h04 : ∫ x, (((f0 x + f1 x) + f2 x) + f3 x) + f4 x ∂μ =
        ∫ x, ((f0 x + f1 x) + f2 x) + f3 x ∂μ + ∫ x, f4 x ∂μ :=
      integral_add (((hi0.add hi1).add hi2).add hi3) hi4
    have h05 : ∫ x, ((((f0 x + f1 x) + f2 x) + f3 x) + f4 x) + f5 x ∂μ =
        ∫ x, (((f0 x + f1 x) + f2 x) + f3 x) + f4 x ∂μ + ∫ x, f5 x ∂μ :=
      integral_add ((((hi0.add hi1).add hi2).add hi3).add hi4) hi5
    linarith
  rw [hsum]
  have hf0 : ∫ x, f0 x ∂μ = w 0 ^ 2 + w 2 ^ 2 := by
    dsimp [f0]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hf1 : ∫ x, f1 x ∂μ = 0 := by
    dsimp [f1]; rw [integral_const_mul, show ∫ x : ℝ, x ∂μ = 0 from hμ.integral_id_eq_zero,
      mul_zero]
  have hf2 : ∫ x, f2 x ∂μ = (w 1 ^ 2 + w 3 ^ 2) * ∫ x, x ^ 2 ∂μ := by
    dsimp [f2]; rw [integral_const_mul]
  have hf3 : ∫ x, f3 x ∂μ = 2 * w 0 * w 2 * ez μ p := by
    dsimp [f3]; rw [integral_const_mul, ← ez_eq_integral (hpR.integrable μ)]
  have hf4 : ∫ x, f4 x ∂μ = 2 * (w 0 * w 3 + w 1 * w 2) * exz μ p := by
    dsimp [f4]
    have hid' : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable_id
    have hid1 : Integrable (fun x : ℝ ↦ x ^ 1) μ := by simpa only [pow_one] using hid'
    have hxp1 : Integrable (fun x : ℝ ↦ x ^ 1 * p x) μ := by
      simpa only [pow_one] using exz_integrable hμ hpR
    have hpow : (fun x : ℝ ↦ x * (2 * p x - 1)) = fun x ↦ x ^ 1 * (2 * p x - 1) := by
      ext x; ring
    rw [integral_const_mul, hpow, ← exPowZ_one μ p, ← exPowZ_eq_integral hid1 hxp1]
  have hf5 : ∫ x, f5 x ∂μ = 2 * w 1 * w 3 * ex2z μ p := by
    dsimp [f5]
    rw [integral_const_mul, ← exPowZ_eq_integral hμ.integrable_sq (ex2z_integrable hμ hpR),
      exPowZ_two]
  rw [hf0, hf1, hf2, hf3, hf4, hf5]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue, infoMatrix_apply,
    Fin.reduceEq, ↓reduceIte]
  ring

/-- The expected information matrix `infoMatrix μ p` is positive semidefinite for any `p ∈
allDesigns`. -/
theorem infoMatrix_posSemidef {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) : (infoMatrix μ p).PosSemidef := by
  have hpR : IsRandomizedTest p := mem_allDesigns_iff.mp hp
  have hH : (infoMatrix μ p).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (infoMatrix_isSymm μ p).eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun w ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_infoMatrix_mulVec hμ hp w]
  refine integral_nonneg fun x ↦ add_nonneg ?_ ?_
  · exact mul_nonneg (hpR.nonneg x) (sq_nonneg _)
  · exact mul_nonneg (sub_nonneg.mpr (hpR.le_one x)) (sq_nonneg _)

/-- The diagonal block `blockD μ = diag(1, ∫ x^2 ∂μ)` is positive definite under Assumption 1. -/
theorem blockD_posDef {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) :
    (blockD μ).PosDef := by
  rw [blockD_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  · norm_num
  · exact hμ.integral_sq_pos

/-- The Schur complement `schurM μ p` is positive semidefinite for any `p ∈ allDesigns`. -/
theorem schurM_posSemidef {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) : (schurM μ p).PosSemidef := by
  let e := (finSumFinEquiv (m := 2) (n := 2)).symm
  have hpsd_re : (Matrix.reindex e e (infoMatrix μ p)).PosSemidef := by
    rw [Matrix.reindex_apply]
    exact (infoMatrix_posSemidef hμ hp).submatrix e.symm
  rw [infoMatrix_reindex_eq_fromBlocks] at hpsd_re
  have hpsd' : (Matrix.fromBlocks (blockD μ) (blockC μ p) (blockC μ p)ᴴ (blockD μ)).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, (blockC_isSymm μ p).eq] using hpsd_re
  rw [schurM_eq_schurComplement hμ.integral_sq_pos.ne' p]
  exact Matrix.posSemidef_schurComplement_of_fromBlocks hpsd' (blockD_posDef hμ)

/-- Determinant factorization `\det(I(p)) = \E(x^2) \det(M(p))` (`rev2.tex:914`). -/
theorem det_infoMatrix_eq {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) (p : ℝ → ℝ) :
    (infoMatrix μ p).det = (∫ x, x ^ 2 ∂μ) * (schurM μ p).det :=
  det_infoMatrix hμ.integral_sq_pos.ne' p

theorem schurM_det_nonneg {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) : 0 ≤ (schurM μ p).det :=
  (schurM_posSemidef hμ hp).det_nonneg

theorem infoMatrix_det_pos_iff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) (p : ℝ → ℝ) :
    0 < (infoMatrix μ p).det ↔ 0 < (schurM μ p).det := by
  rw [det_infoMatrix_eq hμ p, mul_pos_iff_of_pos_left hμ.integral_sq_pos]

private lemma reindex_inv {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (e : m ≃ n) (A : Matrix m m R) (hA : IsUnit A) :
    (Matrix.reindex e e A)⁻¹ = Matrix.reindex e e A⁻¹ := by
  simp only [Matrix.reindex_apply]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.submatrix_mul_equiv A A⁻¹ e.symm e.symm e.symm,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.submatrix_one_equiv e.symm]

/-- Block-inversion variance formula (`\label{eq:var_beta_3}`, `rev2.tex:881-882`):
when `0 < (schurM μ p).det`, `(infoMatrix μ p)⁻¹ 3 3 = schurM μ p 0 0 / (schurM μ p).det`. -/
theorem inv_infoMatrix_three_three {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hdet : 0 < (schurM μ p).det) :
    (infoMatrix μ p)⁻¹ 3 3 = schurM μ p 0 0 / (schurM μ p).det := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  let D := blockD μ
  let C := blockC μ p
  let M := schurM μ p
  have hs : ∫ x, x ^ 2 ∂μ ≠ 0 := hμ.integral_sq_pos.ne'
  have hD_unit : IsUnit D := by
    dsimp [D]
    rw [Matrix.isUnit_iff_isUnit_det, blockD_def, Matrix.det_diagonal]
    simp [Fin.prod_univ_two, hs]
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet.ne'.isUnit
  have hM_eq : M = D - C * D⁻¹ * C := by
    dsimp [M, D, C]
    rw [schurM_eq_schurComplement hs p, Matrix.schurComplement_eq_sub_transpose,
      (blockC_isSymm μ p).eq]
  have hD_mul : D * D⁻¹ = 1 :=
    Matrix.mul_nonsing_inv D ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit)
  have hM_mul : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
  let B := Matrix.fromBlocks D C C D
  let Q := Matrix.fromBlocks M⁻¹ (-D⁻¹ * C * M⁻¹) (-D⁻¹ * C * M⁻¹) M⁻¹
  have hBQ : B * Q = 1 := by
    dsimp [B, Q]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · calc D * M⁻¹ + C * (-D⁻¹ * C * M⁻¹)
          = (D - C * D⁻¹ * C) * M⁻¹ := by noncomm_ring
        _ = M * M⁻¹ := by rw [← hM_eq]
        _ = 1 := hM_mul
    · calc D * (-D⁻¹ * C * M⁻¹) + C * M⁻¹
          = -(D * D⁻¹) * (C * M⁻¹) + C * M⁻¹ := by noncomm_ring
        _ = 0 := by rw [hD_mul]; noncomm_ring
    · calc C * M⁻¹ + D * (-D⁻¹ * C * M⁻¹)
          = C * M⁻¹ - (D * D⁻¹) * (C * M⁻¹) := by noncomm_ring
        _ = 0 := by rw [hD_mul]; noncomm_ring
    · calc C * (-D⁻¹ * C * M⁻¹) + D * M⁻¹
          = (D - C * D⁻¹ * C) * M⁻¹ := by noncomm_ring
        _ = M * M⁻¹ := by rw [← hM_eq]
        _ = 1 := hM_mul
  have hB_inv : B⁻¹ = Q := Matrix.inv_eq_right_inv hBQ
  have hI_unit : IsUnit (infoMatrix μ p) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_infoMatrix_eq hμ p]
    exact (mul_ne_zero hs hdet.ne').isUnit
  have hreindex_inv : (Matrix.reindex e e (infoMatrix μ p))⁻¹ =
      Matrix.reindex e e (infoMatrix μ p)⁻¹ := reindex_inv e (infoMatrix μ p) hI_unit
  rw [infoMatrix_reindex_eq_fromBlocks] at hreindex_inv
  have h33 : (infoMatrix μ p)⁻¹ 3 3 =
      (Matrix.reindex e e (infoMatrix μ p)⁻¹) (Sum.inr 1) (Sum.inr 1) := by
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    have he : e.symm (Sum.inr 1) = 3 := by decide
    rw [he]
  have h33' : (infoMatrix μ p)⁻¹ 3 3 = M⁻¹ 1 1 := by
    rw [h33, ← hreindex_inv]
    change B⁻¹ (Sum.inr 1) (Sum.inr 1) = M⁻¹ 1 1
    rw [hB_inv]
    rfl
  rw [h33', Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_two, smul_eq_mul,
    Ring.inverse_eq_inv', div_eq_inv_mul]
  simp [M]

theorem inv_infoMatrix_three_three_eq_inv_eff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hdet : 0 < (schurM μ p).det) :
    (infoMatrix μ p)⁻¹ 3 3 = (eff μ p)⁻¹ := by
  rw [inv_infoMatrix_three_three hμ hdet, eff_def, inv_div]

private lemma twoPoint_integral_eq {f : ℝ → ℝ} :
    ∫ x, f x ∂((1 / 2 : ENNReal) • Measure.dirac (-1) + (1 / 2 : ENNReal) • Measure.dirac 1) =
      (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 := by
  have hint1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac (-1)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hint2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
  norm_num

/-- **Counterexample refuting unconditional strictness in Corollary 1 (`\label{corollary:M11}`,
`rev2.tex:900-906`)**: on the symmetric two-point measure `μ = (1/2) δ_{-1} + (1/2) δ_1`,
`IsCenteredFiniteVar μ` holds and `(0, 1) ∈ feasibleInputSpace μ`, yet `M₁₁ = 0`. -/
theorem corollary_M11_counterexample :
    let μ : Measure ℝ :=
      (1 / 2 : ENNReal) • Measure.dirac (-1) + (1 / 2 : ENNReal) • Measure.dirac 1
    IsCenteredFiniteVar μ ∧ (0, 1) ∈ feasibleInputSpace μ ∧
      schurM μ (genRdd μ 0) 0 0 = 0 ∧
      1 - (0 : ℝ) ^ 2 - (1 : ℝ) ^ 2 / (∫ x, x ^ 2 ∂μ) = 0 := by
  let μ : Measure ℝ :=
    (1 / 2 : ENNReal) • Measure.dirac (-1) + (1 / 2 : ENNReal) • Measure.dirac 1
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, one_div, ENNReal.inv_two_add_inv_two]
  have hid0 : ∫ x : ℝ, x ∂μ = 0 := by rw [twoPoint_integral_eq]; norm_num
  have hsq1 : ∫ x : ℝ, x ^ 2 ∂μ = 1 := by rw [twoPoint_integral_eq]; norm_num
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    refine Integrable.add_measure ?_ ?_ <;>
      exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hmemLp : MemLp id 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable]
    simpa [Real.norm_eq_abs, sq_abs] using hsq_int
  have hvar : 0 < variance id μ := by
    have hvar_eq : variance id μ = ∫ x : ℝ, x ^ 2 ∂μ := by
      simpa [id] using variance_of_integral_eq_zero measurable_id.aemeasurable hid0
    rw [hvar_eq, hsq1]
    norm_num
  have hμ : IsCenteredFiniteVar μ := isCenteredFiniteVar_iff.mpr ⟨hprob, hmemLp, hid0, hvar⟩
  have hcdf_neg1 : cdf μ (-1) = 1 / 2 := by
    rw [cdf_eq_real]
    have hmeas : μ (Iic (-1 : ℝ)) = 1 / 2 := by
      simp [μ, Measure.dirac_apply' _ measurableSet_Iic, show ¬ (1 : ℝ) ≤ -1 by norm_num]
    rw [Measure.real, hmeas]
    norm_num
  have hcdf_lt : ∀ x : ℝ, x < -1 → cdf μ x < 1 / 2 := by
    intro x hx
    rw [cdf_eq_real]
    have h1 : x < 1 := by linarith
    have hmeas : μ (Iic x) = 0 := by
      simp [μ, Measure.dirac_apply' _ measurableSet_Iic, hx.not_ge, h1.not_ge]
    rw [Measure.real, hmeas]
    norm_num
  have hq : μ.quantile ((1 - (0 : ℝ)) / 2) = -1 := by
    have h12 : (1 - (0 : ℝ)) / 2 = 1 / 2 := by norm_num
    rw [h12]
    refine le_antisymm ?_ ?_
    · exact (Measure.quantile_le_iff μ (by norm_num) (by norm_num)).mpr (by rw [hcdf_neg1])
    · by_contra! hlt
      have h1 := hcdf_lt _ hlt
      have h2 := Measure.le_cdf_quantile μ (by norm_num : (1 / 2 : ℝ) < 1)
      linarith
  have hreal_neg1 : μ.real {-1} = 1 / 2 := by
    have hmeas : μ {-1} = 1 / 2 := by
      simp [μ, Measure.dirac_apply' _ (measurableSet_singleton _),
        show (-1 : ℝ) ≠ 1 by norm_num]
    rw [Measure.real, hmeas]
    norm_num
  have hgen_neg1 : genRdd μ 0 (-1) = 0 := by
    rw [genRdd_apply]
    have hlt1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
    have hlt2 : ¬ (0 : ℝ) ≤ -1 := by norm_num
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    dsimp only
    rw [hq, ite_eq_right (lt_irrefl (-1)), ite_eq_right (lt_irrefl (-1)),
      ite_eq_left (by rw [hreal_neg1]; norm_num), hcdf_neg1]
    norm_num
  have hgen_1 : genRdd μ 0 1 = 1 := by
    rw [genRdd_apply]
    have hlt1 : ¬ (1 : ℝ) ≤ 0 := by norm_num
    have hlt2 : ¬ (0 : ℝ) ≤ -1 := by norm_num
    rw [ite_eq_right hlt1, ite_eq_right hlt2]
    dsimp only
    rw [hq, ite_eq_right (by norm_num : ¬ (1 : ℝ) < -1),
      ite_eq_left (by norm_num : (-1 : ℝ) < 1)]
  have hexz_val : exzMax μ 0 = 1 := by
    rw [exzMax_def, exz_def, hid0, sub_zero, twoPoint_integral_eq, hgen_neg1, hgen_1]
    norm_num
  have hez_val : ez μ (genRdd μ 0) = 0 := ez_genRdd μ ⟨by norm_num, by norm_num⟩
  refine ⟨hμ, mem_feasibleInputSpace_iff.mpr ⟨by norm_num, by norm_num, by norm_num,
    by rw [hexz_val]⟩, ?_, ?_⟩
  · rw [schurM_apply, hez_val, ← exzMax_def, hexz_val, hsq1]
    norm_num
  · rw [hsq1]; norm_num

private lemma cauchy_schwarz_weight {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x) (hw_le : ∀ x, w x ≤ 1) :
    (∫ x, x * w x ∂μ) ^ 2 ≤ (∫ x, x ^ 2 * w x ∂μ) * (∫ x, w x ∂μ) ∧
      (0 < ∫ x, w x ∂μ → (∫ x, x * w x ∂μ) ^ 2 = (∫ x, x ^ 2 * w x ∂μ) * (∫ x, w x ∂μ) →
        ∃ k : ℝ, ∀ᵐ x ∂μ, w x * (x - k) ^ 2 = 0) := by
  have _ := hμ.isProbabilityMeasure
  have hwR : IsRandomizedTest w :=
    isRandomizedTest_iff.mpr ⟨hw_meas, fun x ↦ ⟨hw_nonneg x, hw_le x⟩⟩
  have hi_w : Integrable w μ := hwR.integrable μ
  have hi_xw : Integrable (fun x ↦ x * w x) μ := exz_integrable hμ hwR
  have hi_x2w : Integrable (fun x ↦ x ^ 2 * w x) μ := ex2z_integrable hμ hwR
  let q := ∫ x, w x ∂μ
  let u := ∫ x, x * w x ∂μ
  let v := ∫ x, x ^ 2 * w x ∂μ
  have hquad : ∀ k : ℝ,
      ∫ x, w x * (x - k) ^ 2 ∂μ = v - 2 * k * u + k ^ 2 * q := fun k ↦ by
    have h1 : Integrable (fun x ↦ x ^ 2 * w x - (2 * k) * (x * w x)) μ :=
      hi_x2w.sub (hi_xw.const_mul (2 * k))
    have hrew : (fun x ↦ w x * (x - k) ^ 2) =
        fun x ↦ (x ^ 2 * w x - (2 * k) * (x * w x)) + k ^ 2 * w x := by ext x; ring
    rw [hrew, integral_add h1 (hi_w.const_mul (k ^ 2)),
      integral_sub hi_x2w (hi_xw.const_mul (2 * k)), integral_const_mul, integral_const_mul]
  have hle : u ^ 2 ≤ v * q := by
    rcases eq_or_lt_of_le (integral_nonneg hw_nonneg : 0 ≤ q) with hq0 | hq_pos
    · have hq0' : ∫ x, w x ∂μ = 0 := hq0.symm
      have hae : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hw_nonneg hi_w).mp hq0'
      have hu0 : u = 0 := integral_eq_zero_of_ae (hae.mono fun x hx ↦ by simp [hx])
      have hqz : q = 0 := hq0.symm
      rw [hu0, hqz]
      norm_num
    · have h0 : 0 ≤ ∫ x, w x * (x - u / q) ^ 2 ∂μ :=
        integral_nonneg fun x ↦ mul_nonneg (hw_nonneg x) (sq_nonneg (x - u / q))
      rw [hquad (u / q)] at h0
      have hq_ne : q ≠ 0 := hq_pos.ne'
      have hsimp : v - 2 * (u / q) * u + (u / q) ^ 2 * q = v - u ^ 2 / q := by
        field_simp [hq_ne]; ring
      rw [hsimp] at h0
      exact (div_le_iff₀ hq_pos).mp (sub_nonneg.mp h0)
  refine ⟨hle, fun hq_pos heq ↦ ⟨u / q, ?_⟩⟩
  have hint_fn : Integrable (fun x ↦ w x * (x - u / q) ^ 2) μ := by
    have hrew : (fun x ↦ w x * (x - u / q) ^ 2) =
        fun x ↦ (x ^ 2 * w x - (2 * (u / q)) * (x * w x)) + (u / q) ^ 2 * w x := by ext x; ring
    rw [hrew]
    exact (hi_x2w.sub (hi_xw.const_mul _)).add (hi_w.const_mul _)
  have h0 : ∫ x, w x * (x - u / q) ^ 2 ∂μ = 0 := by
    rw [hquad (u / q)]
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hsimp : v - 2 * (u / q) * u + (u / q) ^ 2 * q = (v * q - u ^ 2) / q := by
      field_simp [hq_ne]; ring
    have heq' : v * q = u ^ 2 := heq.symm
    rw [hsimp, heq', sub_self, zero_div]
  exact (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hw_nonneg x) (sq_nonneg _))
    hint_fn).mp h0

private lemma schurM_00_cs_analysis {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {p : ℝ → ℝ} (hp : p ∈ allDesigns) (hz : ez μ p ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ schurM μ p 0 0 ∧
      (schurM μ p 0 0 = 0 → ∃ a b : ℝ, ∀ᵐ x ∂μ, x = a ∨ x = b) := by
  have _ := hμ.isProbabilityMeasure
  have hpR : IsRandomizedTest p := mem_allDesigns_iff.mp hp
  have h1pR : IsRandomizedTest (fun x ↦ 1 - p x) := isRandomizedTest_iff.mpr
    ⟨measurable_const.sub hpR.measurable,
      fun x ↦ ⟨sub_nonneg.mpr (hpR.le_one x), by linarith [hpR.nonneg x]⟩⟩
  obtain ⟨hcs0, heq0⟩ := cauchy_schwarz_weight hμ hpR.measurable hpR.nonneg hpR.le_one
  obtain ⟨hcs1, heq1⟩ := cauchy_schwarz_weight hμ h1pR.measurable h1pR.nonneg h1pR.le_one
  let q0 := ∫ x, p x ∂μ
  let q1 := ∫ x, (1 - p x) ∂μ
  let u := ∫ x, x * p x ∂μ
  let v0 := ∫ x, x ^ 2 * p x ∂μ
  let v1 := ∫ x, x ^ 2 * (1 - p x) ∂μ
  let v := ∫ x, x ^ 2 ∂μ
  have hq0_eq : q0 = (1 + ez μ p) / 2 := by rw [ez_def]; ring
  have hq1_eq : q1 = (1 - ez μ p) / 2 := by
    dsimp [q1]
    rw [integral_sub (integrable_const 1) (hpR.integrable μ), integral_const, probReal_univ,
      smul_eq_mul, mul_one, ez_def]
    ring
  have hq0_pos : 0 < q0 := by rw [hq0_eq]; linarith [hz.1]
  have hq1_pos : 0 < q1 := by rw [hq1_eq]; linarith [hz.2]
  have hu1 : ∫ x, x * (1 - p x) ∂μ = -u := by
    have hrew : (fun x ↦ x * (1 - p x)) = fun x ↦ x - x * p x := by ext x; ring
    have hid : Integrable (fun x : ℝ ↦ x) μ := hμ.integrable_id
    rw [hrew, integral_sub hid (exz_integrable hμ hpR),
      show ∫ x : ℝ, x ∂μ = 0 from hμ.integral_id_eq_zero, zero_sub]
  have hv_sum : v0 + v1 = v := by
    dsimp [v0, v1, v]
    rw [← integral_add (ex2z_integrable hμ hpR) (ex2z_integrable hμ h1pR)]
    congr 1 with x; ring
  have hexz_u : exz μ p = 2 * u := exz_eq_two_mul_integral hμ p
  rw [hu1, neg_sq] at hcs1 heq1
  have hdiv0 : u ^ 2 / q0 ≤ v0 := (div_le_iff₀ hq0_pos).mpr hcs0
  have hdiv1 : u ^ 2 / q1 ≤ v1 := (div_le_iff₀ hq1_pos).mpr hcs1
  have hsum_le : u ^ 2 / q0 + u ^ 2 / q1 ≤ v := by linarith [add_le_add hdiv0 hdiv1, hv_sum]
  have h1z_pos : 0 < 1 - ez μ p ^ 2 := by nlinarith [hz.1, hz.2]
  have h1p_ne : 1 + ez μ p ≠ 0 := by linarith [hz.1]
  have h1m_ne : 1 - ez μ p ≠ 0 := by linarith [hz.2]
  have halg : u ^ 2 / q0 + u ^ 2 / q1 = exz μ p ^ 2 / (1 - ez μ p ^ 2) := by
    rw [hq0_eq, hq1_eq, hexz_u]
    field_simp [h1z_pos.ne', h1p_ne, h1m_ne]
    ring
  rw [halg] at hsum_le
  have hv_pos : 0 < v := hμ.integral_sq_pos
  have hm11_eq : schurM μ p 0 0 = 1 - ez μ p ^ 2 - exz μ p ^ 2 / v := by simp [schurM_apply, v]
  have hnonneg : 0 ≤ schurM μ p 0 0 := by
    rw [hm11_eq]
    have h2 : exz μ p ^ 2 ≤ v * (1 - ez μ p ^ 2) := (div_le_iff₀ h1z_pos).mp hsum_le
    have h3 : exz μ p ^ 2 / v ≤ 1 - ez μ p ^ 2 := (div_le_iff₀ hv_pos).mpr (by linarith)
    linarith
  refine ⟨hnonneg, fun hm0 ↦ ?_⟩
  rw [hm11_eq] at hm0
  have heq_xz : exz μ p ^ 2 / (1 - ez μ p ^ 2) = v := by
    have h1 : exz μ p ^ 2 / v = 1 - ez μ p ^ 2 := by linarith
    have h2 : exz μ p ^ 2 = (1 - ez μ p ^ 2) * v := (div_eq_iff hv_pos.ne').mp h1
    exact (div_eq_iff h1z_pos.ne').mpr (by linarith)
  have hsum_eq : u ^ 2 / q0 + u ^ 2 / q1 = v0 + v1 := by rw [halg, heq_xz, hv_sum]
  have h0_eq : u ^ 2 = v0 * q0 := (div_eq_iff hq0_pos.ne').mp (by linarith)
  have h1_eq : u ^ 2 = v1 * q1 := (div_eq_iff hq1_pos.ne').mp (by linarith)
  obtain ⟨a, ha⟩ := heq0 hq0_pos h0_eq
  obtain ⟨b, hb⟩ := heq1 hq1_pos h1_eq
  refine ⟨a, b, ?_⟩
  filter_upwards [ha, hb] with x hxa hxb
  by_contra! hne
  have ha0 : (x - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne.1)
  have hb0 : (x - b) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne.2)
  have hp0 : p x = 0 := (mul_eq_zero.mp hxa).resolve_right ha0
  have hp1 : 1 - p x = 0 := (mul_eq_zero.mp hxb).resolve_right hb0
  linarith

/-- Repaired Corollary 1 (`\label{corollary:M11}`), part 1: on `feasibleInputSpace μ`, `0 ≤ 1 -
zBar^2 - xzBar^2 / ∫ x^2 ∂μ` and `exzMax μ zBar ≤ √(∫ x^2 ∂μ * (1 - zBar^2))`. -/
theorem schurM_00_nonneg_of_feasible {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    0 ≤ 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) ∧
      exzMax μ zBar ≤ Real.sqrt ((∫ x, x ^ 2 ∂μ) * (1 - zBar ^ 2)) := by
  have _ := hμ.isProbabilityMeasure
  rw [mem_feasibleInputSpace_iff] at hq
  rcases hq with ⟨hz1, hz2, hxz0, hxz_max⟩
  let pStar := genRdd μ zBar
  have hpStar : pStar ∈ allDesigns := mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ zBar)
  have hpStar_z : ez μ pStar = zBar := ez_genRdd μ ⟨hz1.le, hz2.le⟩
  have hnonneg_star := (schurM_00_cs_analysis hμ hpStar (by rw [hpStar_z]; exact ⟨hz1, hz2⟩)).1
  simp only [schurM_apply, ↓reduceIte] at hnonneg_star
  rw [hpStar_z, ← exzMax_def] at hnonneg_star
  have hv_pos : 0 < ∫ x, x ^ 2 ∂μ := hμ.integral_sq_pos
  have hmax_sq : exzMax μ zBar ^ 2 ≤ (∫ x, x ^ 2 ∂μ) * (1 - zBar ^ 2) := by
    have hdiv : exzMax μ zBar ^ 2 / (∫ x, x ^ 2 ∂μ) ≤ 1 - zBar ^ 2 := by linarith
    exact (div_le_iff₀ hv_pos).mp hdiv |>.trans_eq (mul_comm _ _)
  have hxz_sq : xzBar ^ 2 ≤ exzMax μ zBar ^ 2 := by nlinarith
  have hdiv_xz : xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) ≤ exzMax μ zBar ^ 2 / (∫ x, x ^ 2 ∂μ) :=
    div_le_div_of_nonneg_right hxz_sq hv_pos.le
  refine ⟨by linarith, Real.le_sqrt_of_sq_le hmax_sq⟩

/-- Repaired Corollary 1 (`\label{corollary:M11}`), part 2: if `(zBar, xzBar) ∈ feasibleInputSpace
μ` and `xzBar < exzMax μ zBar`, then `0 < 1 - zBar^2 - xzBar^2 / ∫ x^2 ∂μ`. -/
theorem schurM_00_pos_of_lt_exzMax {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ)
    (hlt : xzBar < exzMax μ zBar) :
    0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := by
  rw [mem_feasibleInputSpace_iff] at hq
  rcases hq with ⟨hz1, hz2, hxz0, _⟩
  have hexz_pos : 0 ≤ exzMax μ zBar := (exzMin_lt_zero_lt_exzMax hμ ⟨hz1, hz2⟩).2.le
  have hstar := (schurM_00_nonneg_of_feasible hμ (zBar := zBar) (xzBar := exzMax μ zBar)
    (mem_feasibleInputSpace_iff.mpr ⟨hz1, hz2, hexz_pos, le_rfl⟩)).1
  have hsq_lt : xzBar ^ 2 < exzMax μ zBar ^ 2 := by nlinarith
  have hdiv_lt : xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) < exzMax μ zBar ^ 2 / (∫ x, x ^ 2 ∂μ) :=
    div_lt_div_of_pos_right hsq_lt hμ.integral_sq_pos
  linarith

/-- Repaired Corollary 1 (`\label{corollary:M11}`), part 3: if `μ` is not supported on at most two
points, then `0 < 1 - zBar^2 - xzBar^2 / ∫ x^2 ∂μ` for ALL `(zBar, xzBar) ∈ feasibleInputSpace
μ`. -/
theorem schurM_00_pos_of_not_twoPoint {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    (hnot : ¬ ∃ a b : ℝ, ∀ᵐ x ∂μ, x = a ∨ x = b)
    {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := by
  have _ := hμ.isProbabilityMeasure
  rw [mem_feasibleInputSpace_iff] at hq
  rcases hq with ⟨hz1, hz2, hxz0, hxz_max⟩
  let pStar := genRdd μ zBar
  have hpStar : pStar ∈ allDesigns := mem_allDesigns_iff.mpr (genRdd_isRandomizedTest μ zBar)
  have hpStar_z : ez μ pStar = zBar := ez_genRdd μ ⟨hz1.le, hz2.le⟩
  obtain ⟨hnn, hzero⟩ := schurM_00_cs_analysis hμ hpStar (by rw [hpStar_z]; exact ⟨hz1, hz2⟩)
  have hpos_star : 0 < schurM μ pStar 0 0 := lt_of_le_of_ne hnn fun heq ↦ hnot (hzero heq.symm)
  simp only [schurM_apply, ↓reduceIte] at hpos_star
  rw [hpStar_z, ← exzMax_def] at hpos_star
  have hsq : xzBar ^ 2 ≤ exzMax μ zBar ^ 2 := by nlinarith
  have hdiv : xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) ≤ exzMax μ zBar ^ 2 / (∫ x, x ^ 2 ∂μ) :=
    div_le_div_of_nonneg_right hsq hμ.integral_sq_pos.le
  linarith

/-- Repaired Corollary 1 (`\label{corollary:M11}`), part 4: if `NullSingletonClass μ`, then `0 < 1
- zBar^2 - xzBar^2 / ∫ x^2 ∂μ` for all `(zBar, xzBar) ∈ feasibleInputSpace μ`. -/
theorem schurM_00_pos_of_noAtoms {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    [NullSingletonClass μ] {zBar xzBar : ℝ} (hq : (zBar, xzBar) ∈ feasibleInputSpace μ) :
    0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := by
  have _ := hμ.isProbabilityMeasure
  refine schurM_00_pos_of_not_twoPoint hμ ?_ hq
  rintro ⟨a, b, hab⟩
  have hnull : μ ({a, b} : Set ℝ) = 0 := by
    rw [← singleton_union, measure_union_null_iff]
    exact ⟨measure_singleton a, measure_singleton b⟩
  have hae : ∀ᵐ x ∂μ, x ∉ ({a, b} : Set ℝ) := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ∉ ({a, b} : Set ℝ)} = {a, b} := by ext x; exact not_not
    rw [hset]
    exact hnull
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hab, hae] with x hx1 hx2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx2
    exact hx1.elim hx2.1 hx2.2
  have huniv0 : μ Set.univ = 0 := by
    have h1 : ∀ᵐ x ∂μ, x ∉ (Set.univ : Set ℝ) := hfalse.mono fun x hx _ ↦ hx
    rw [ae_iff] at h1
    simp at h1
  exact one_ne_zero (measure_univ.symm.trans huniv0)

/-- Pairwise equivalence between `eff` and `psiD` for designs sharing `(zBar, xzBar)` with `0 <
M₁₁` and positive information determinants (`rev2.tex:917-923`). -/
theorem eff_le_eff_iff_psiD_le {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hm11 : 0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ))
    {p q : ℝ → ℝ} (hpz : ez μ p = zBar) (hpxz : exz μ p = xzBar)
    (hqz : ez μ q = zBar) (hqxz : exz μ q = xzBar)
    (hp_det : 0 < (infoMatrix μ p).det) (hq_det : 0 < (infoMatrix μ q).det) :
    eff μ q ≤ eff μ p ↔ psiD (infoMatrix μ q) ≤ psiD (infoMatrix μ p) := by
  have hMp0 : schurM μ p 0 0 = 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := by
    simp [schurM_apply, hpz, hpxz]
  have hMq0 : schurM μ q 0 0 = 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := by
    simp [schurM_apply, hqz, hqxz]
  rw [eff_def, eff_def, hMp0, hMq0, div_le_div_iff_of_pos_right hm11, psiD_def, psiD_def,
    Real.log_le_log_iff hq_det hp_det, det_infoMatrix_eq hμ q, det_infoMatrix_eq hμ p,
    mul_le_mul_iff_right₀ hμ.integral_sq_pos]

/-- Accessors for `IsFeasibleFor`. -/
theorem IsFeasibleFor.mem {μ : Measure ℝ} {F : Set (ℝ → ℝ)} {zBar xzBar : ℝ} {p : ℝ → ℝ}
    (hp : IsFeasibleFor μ F zBar xzBar p) : p ∈ F := (isFeasibleFor_iff.mp hp).1

theorem IsFeasibleFor.ez_eq {μ : Measure ℝ} {F : Set (ℝ → ℝ)} {zBar xzBar : ℝ} {p : ℝ → ℝ}
    (hp : IsFeasibleFor μ F zBar xzBar p) : ez μ p = zBar := (isFeasibleFor_iff.mp hp).2.1

theorem IsFeasibleFor.exz_eq {μ : Measure ℝ} {F : Set (ℝ → ℝ)} {zBar xzBar : ℝ} {p : ℝ → ℝ}
    (hp : IsFeasibleFor μ F zBar xzBar p) : exz μ p = xzBar := (isFeasibleFor_iff.mp hp).2.2

/-- Equivalence between `D`-optimality (`psiD`) and `c`-optimality (`eff`) over feasible designs
with positive information determinant (`rev2.tex:917-923`). -/
theorem dOptimality_iff_eff {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    (F : Set (ℝ → ℝ)) {zBar xzBar : ℝ}
    (hm11 : 0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ)) {p : ℝ → ℝ} :
    IsOptimalDesign μ (F ∩ {q | 0 < (infoMatrix μ q).det}) psiD zBar xzBar p ↔
      IsFeasibleFor μ (F ∩ {q | 0 < (infoMatrix μ q).det}) zBar xzBar p ∧
        ∀ q, IsFeasibleFor μ (F ∩ {q | 0 < (infoMatrix μ q).det}) zBar xzBar q →
          eff μ q ≤ eff μ p := by
  rw [isOptimalDesign_iff]
  constructor <;> rintro ⟨hp_feas, hopt⟩ <;> refine ⟨hp_feas, fun q hq_feas ↦ ?_⟩
  · have hp_det : 0 < (infoMatrix μ p).det := hp_feas.mem.2
    have hq_det : 0 < (infoMatrix μ q).det := hq_feas.mem.2
    exact (eff_le_eff_iff_psiD_le hμ hm11 hp_feas.ez_eq hp_feas.exz_eq
      hq_feas.ez_eq hq_feas.exz_eq hp_det hq_det).mpr (hopt q hq_feas)
  · have hp_det : 0 < (infoMatrix μ p).det := hp_feas.mem.2
    have hq_det : 0 < (infoMatrix μ q).det := hq_feas.mem.2
    exact (eff_le_eff_iff_psiD_le hμ hm11 hp_feas.ez_eq hp_feas.exz_eq
      hq_feas.ez_eq hq_feas.exz_eq hp_det hq_det).mp (hopt q hq_feas)

end InformationMatrixAndCorollary1

/-! ### 3. Quadratic Determinant Formula and `a*` Efficiency Maximization -/

section QuadraticDeterminant

/-- Quadratic determinant formula (`\label{eq:detM}`, `rev2.tex:2351-2357`):
`\det(M(p))` as a concave quadratic function of `ex2z μ p`. -/
theorem det_schurM_eq {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ) (p : ℝ → ℝ) :
    let v := ∫ x, x ^ 2 ∂μ
    let zBar := ez μ p
    let xzBar := exz μ p
    let x2z := ex2z μ p
    (schurM μ p).det =
      -((1 - zBar ^ 2) * x2z ^ 2) / v - 2 * zBar * xzBar ^ 2 * x2z / v +
        v * (1 - zBar ^ 2) + xzBar ^ 2 * (xzBar ^ 2 / v - 2) := by
  have hv : ∫ x, x ^ 2 ∂μ ≠ 0 := hμ.integral_sq_pos.ne'
  rw [Matrix.det_fin_two]
  simp only [schurM_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
  field_simp [hv]
  ring

/-- Global maximizer `a*(zBar, xzBar) = -zBar * xzBar^2 / (1 - zBar^2)` of `\det(M)` with
respect to `x2z` (`\label{eq:a_star}`, `rev2.tex:2362-2364`). -/
noncomputable def aStar (zBar xzBar : ℝ) : ℝ := -(zBar * xzBar ^ 2) / (1 - zBar ^ 2)

theorem aStar_def (zBar xzBar : ℝ) : aStar zBar xzBar = -(zBar * xzBar ^ 2) / (1 - zBar ^ 2) := by
  rfl

/-- Clamped optimal `E_p(x^2 z)` value maximizing `eff` over `[x2zMin, x2zMax]`
(`\label{eq:quad_min}`, `rev2.tex:2370-2377`). -/
noncomputable def optX2ZEff (zBar xzBar x2zMin x2zMax : ℝ) : ℝ :=
  let a := aStar zBar xzBar
  if a ≤ x2zMin then x2zMin else if x2zMax ≤ a then x2zMax else a

theorem optX2ZEff_def (zBar xzBar x2zMin x2zMax : ℝ) :
    optX2ZEff zBar xzBar x2zMin x2zMax =
      let a := aStar zBar xzBar
      if a ≤ x2zMin then x2zMin else if x2zMax ≤ a then x2zMax else a := by rfl

theorem optX2ZEff_mem_Icc {zBar xzBar x2zMin x2zMax : ℝ} (hle : x2zMin ≤ x2zMax) :
    optX2ZEff zBar xzBar x2zMin x2zMax ∈ Icc x2zMin x2zMax := by
  rw [optX2ZEff_def]
  dsimp only
  split_ifs with h1 h2
  · exact ⟨le_rfl, hle⟩
  · exact ⟨hle, le_rfl⟩
  · exact ⟨(lt_of_not_ge h1).le, (lt_of_not_ge h2).le⟩

/-- Monotonicity of `\det(M(p))` with respect to distance `|ex2z μ p - aStar zBar xzBar|`
when `|zBar| < 1` (`rev2.tex:2359-2367`). -/
theorem det_schurM_le_of_aStar {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hz : |zBar| < 1) {p₁ p₂ : ℝ → ℝ}
    (hp₁z : ez μ p₁ = zBar) (hp₁xz : exz μ p₁ = xzBar)
    (hp₂z : ez μ p₂ = zBar) (hp₂xz : exz μ p₂ = xzBar) :
    ((schurM μ p₁).det ≤ (schurM μ p₂).det ↔
        |ex2z μ p₂ - aStar zBar xzBar| ≤ |ex2z μ p₁ - aStar zBar xzBar|) ∧
      ((schurM μ p₁).det < (schurM μ p₂).det ↔
        |ex2z μ p₂ - aStar zBar xzBar| < |ex2z μ p₁ - aStar zBar xzBar|) := by
  let v := ∫ x, x ^ 2 ∂μ
  have hv_pos : 0 < v := hμ.integral_sq_pos
  have hz_bnd := abs_lt.mp hz
  have h1z_pos : 0 < 1 - zBar ^ 2 := by nlinarith [hz_bnd.1, hz_bnd.2]
  have hdiff : (schurM μ p₂).det - (schurM μ p₁).det =
      ((1 - zBar ^ 2) / v) *
        ((ex2z μ p₁ - aStar zBar xzBar) ^ 2 - (ex2z μ p₂ - aStar zBar xzBar) ^ 2) := by
    rw [det_schurM_eq hμ p₁, det_schurM_eq hμ p₂, hp₁z, hp₁xz, hp₂z, hp₂xz, aStar_def]
    change _ = ((1 - zBar ^ 2) / (∫ x, x ^ 2 ∂μ)) * _
    field_simp [hv_pos.ne', h1z_pos.ne']
    ring
  have hc_pos : 0 < (1 - zBar ^ 2) / v := div_pos h1z_pos hv_pos
  have hsq_le : (ex2z μ p₂ - aStar zBar xzBar) ^ 2 ≤ (ex2z μ p₁ - aStar zBar xzBar) ^ 2 ↔
      |ex2z μ p₂ - aStar zBar xzBar| ≤ |ex2z μ p₁ - aStar zBar xzBar| := by
    simpa [sq_abs] using sq_le_sq
  have hsq_lt : (ex2z μ p₂ - aStar zBar xzBar) ^ 2 < (ex2z μ p₁ - aStar zBar xzBar) ^ 2 ↔
      |ex2z μ p₂ - aStar zBar xzBar| < |ex2z μ p₁ - aStar zBar xzBar| := by
    simpa [sq_abs] using sq_lt_sq
  refine ⟨?_, ?_⟩
  · rw [← sub_nonneg, hdiff, mul_nonneg_iff_of_pos_left hc_pos, sub_nonneg, hsq_le]
  · rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hc_pos, sub_pos, hsq_lt]

/-- `optX2ZEff` is the unique point in `[x2zMin, x2zMax]` minimizing distance to `aStar`. -/
theorem optX2ZEff_unique_maximizer {zBar xzBar x2zMin x2zMax γ : ℝ}
    (hγ : γ ∈ Icc x2zMin x2zMax) :
    |optX2ZEff zBar xzBar x2zMin x2zMax - aStar zBar xzBar| ≤ |γ - aStar zBar xzBar| ∧
      (|optX2ZEff zBar xzBar x2zMin x2zMax - aStar zBar xzBar| = |γ - aStar zBar xzBar| ↔
        γ = optX2ZEff zBar xzBar x2zMin x2zMax) := by
  let a := aStar zBar xzBar
  rw [optX2ZEff_def]
  dsimp only
  split_ifs with h1 h2
  · have hle' : 0 ≤ x2zMin - a := sub_nonneg.mpr h1
    have hγ' : x2zMin - a ≤ γ - a := by linarith [hγ.1]
    rw [abs_of_nonneg hle', abs_of_nonneg (hle'.trans hγ')]
    exact ⟨hγ', ⟨fun heq ↦ by linarith, fun heq ↦ by rw [heq]⟩⟩
  · have hle' : 0 ≤ a - x2zMax := sub_nonneg.mpr h2
    have hγ' : a - x2zMax ≤ a - γ := by linarith [hγ.2]
    rw [abs_sub_comm x2zMax a, abs_sub_comm γ a, abs_of_nonneg hle', abs_of_nonneg (hle'.trans hγ')]
    exact ⟨hγ', ⟨fun heq ↦ by linarith, fun heq ↦ by rw [heq]⟩⟩
  · have h0 : |a - a| = 0 := by simp
    rw [h0]
    exact ⟨abs_nonneg _, ⟨fun heq ↦ by rw [eq_comm, abs_eq_zero, sub_eq_zero] at heq; exact heq,
      fun heq ↦ by rw [heq, sub_self, abs_zero]⟩⟩

/-- Efficiency `eff μ p` is strictly decreasing in `|ex2z μ p - aStar zBar xzBar|` whenever
`|zBar| < 1` and `0 < 1 - zBar ^ 2 - xzBar ^ 2 / ∫ x^2 ∂μ`. -/
theorem eff_le_of_aStar {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {zBar xzBar : ℝ} (hz : |zBar| < 1)
    (hm11 : 0 < 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ))
    {p₁ p₂ : ℝ → ℝ} (hp₁z : ez μ p₁ = zBar) (hp₁xz : exz μ p₁ = xzBar)
    (hp₂z : ez μ p₂ = zBar) (hp₂xz : exz μ p₂ = xzBar) :
    (eff μ p₁ ≤ eff μ p₂ ↔
        |ex2z μ p₂ - aStar zBar xzBar| ≤ |ex2z μ p₁ - aStar zBar xzBar|) ∧
      (eff μ p₁ < eff μ p₂ ↔
        |ex2z μ p₂ - aStar zBar xzBar| < |ex2z μ p₁ - aStar zBar xzBar|) := by
  have hm1 : schurM μ p₁ 0 0 = 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := by
    simp [schurM_apply, hp₁z, hp₁xz]
  have hm2 : schurM μ p₂ 0 0 = 1 - zBar ^ 2 - xzBar ^ 2 / (∫ x, x ^ 2 ∂μ) := by
    simp [schurM_apply, hp₂z, hp₂xz]
  have hdet := det_schurM_le_of_aStar hμ hz hp₁z hp₁xz hp₂z hp₂xz
  rw [eff_def, eff_def, hm1, hm2, div_le_div_iff_of_pos_right hm11,
    div_lt_div_iff_of_pos_right hm11]
  exact hdet

end QuadraticDeterminant

/-! ### 4. Moment Reduction and Convex Combinations -/

section MomentReduction

/-- The set `I_F(zBar, xzBar)` of attainable values of `ex2z μ p` among feasible designs `p ∈ F`
(`\label{eq:I_F}`, `rev2.tex:999-1001`). -/
noncomputable def attainableX2Z (μ : Measure ℝ) (F : Set (ℝ → ℝ)) (zBar xzBar : ℝ) : Set ℝ :=
  ex2z μ '' {p | IsFeasibleFor μ F zBar xzBar p}

theorem attainableX2Z_def (μ : Measure ℝ) (F : Set (ℝ → ℝ)) (zBar xzBar : ℝ) :
    attainableX2Z μ F zBar xzBar = ex2z μ '' {p | IsFeasibleFor μ F zBar xzBar p} := by rfl

@[simp, grind =]
theorem mem_attainableX2Z_iff {μ : Measure ℝ} {F : Set (ℝ → ℝ)} {zBar xzBar γ : ℝ} :
    γ ∈ attainableX2Z μ F zBar xzBar ↔ ∃ p, IsFeasibleFor μ F zBar xzBar p ∧ ex2z μ p = γ := by
  rfl

/-- Inclusion `I_F(zBar, xzBar) ⊆ [-∫ x^2 ∂μ, ∫ x^2 ∂μ]` whenever `F ⊆ allDesigns`
(`rev2.tex:1000`). -/
theorem attainableX2Z_subset_Icc {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {F : Set (ℝ → ℝ)} (hF : F ⊆ allDesigns) (zBar xzBar : ℝ) :
    attainableX2Z μ F zBar xzBar ⊆ Icc (-(∫ x, x ^ 2 ∂μ)) (∫ x, x ^ 2 ∂μ) := by
  rintro γ hγ
  obtain ⟨p, hp_feas, rfl⟩ := mem_attainableX2Z_iff.mp hγ
  have hpR : IsRandomizedTest p := mem_allDesigns_iff.mp (hF hp_feas.mem)
  exact ⟨neg_integral_sq_le_ex2z hpR, ex2z_le_integral_sq hμ.integrable_sq hpR⟩

private lemma mix_isFeasibleFor {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {F : Set (ℝ → ℝ)} (hF : F ⊆ allDesigns) (hF_conv : Convex ℝ F)
    {zBar xzBar γ : ℝ} {p p' : ℝ → ℝ}
    (hp : IsFeasibleFor μ F zBar xzBar p) (hp' : IsFeasibleFor μ F zBar xzBar p')
    (hlt : ex2z μ p < ex2z μ p') (hlo : ex2z μ p ≤ γ) (hhi : γ ≤ ex2z μ p') :
    let lam := (ex2z μ p' - γ) / (ex2z μ p' - ex2z μ p)
    let pγ : ℝ → ℝ := fun x ↦ lam * p x + (1 - lam) * p' x
    IsFeasibleFor μ F zBar xzBar pγ ∧ ex2z μ pγ = γ := by
  have _ := hμ.isProbabilityMeasure
  let lam := (ex2z μ p' - γ) / (ex2z μ p' - ex2z μ p)
  have hden : 0 < ex2z μ p' - ex2z μ p := sub_pos.mpr hlt
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hhi) hden.le
  have h1lam0 : 0 ≤ 1 - lam := by
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  let pγ : ℝ → ℝ := fun x ↦ lam * p x + (1 - lam) * p' x
  have hpγ_mem : pγ ∈ F := by
    change lam • p + (1 - lam) • p' ∈ F
    exact hF_conv hp.mem hp'.mem hlam0 h1lam0 (add_sub_cancel lam 1)
  have hpR : IsRandomizedTest p := mem_allDesigns_iff.mp (hF hp.mem)
  have hp'R : IsRandomizedTest p' := mem_allDesigns_iff.mp (hF hp'.mem)
  have hpγ_ez : ez μ pγ = zBar := by
    dsimp [pγ]
    rw [ez_add_mix (hpR.integrable μ) (hp'R.integrable μ) (add_sub_cancel lam 1),
      hp.ez_eq, hp'.ez_eq]
    ring
  have hpγ_exz : exz μ pγ = xzBar := by
    dsimp [pγ]
    rw [exz_add_mix (exz_integrable hμ hpR) (exz_integrable hμ hp'R) (add_sub_cancel lam 1),
      hp.exz_eq, hp'.exz_eq]
    ring
  have hpγ_ex2z : ex2z μ pγ = γ := by
    dsimp [pγ]
    rw [ex2z_add_mix (ex2z_integrable hμ hpR) (ex2z_integrable hμ hp'R) (add_sub_cancel lam 1)]
    dsimp [lam]
    field_simp [hden.ne']
    ring
  exact ⟨isFeasibleFor_iff.mpr ⟨hpγ_mem, hpγ_ez, hpγ_exz⟩, hpγ_ex2z⟩

/-- **Lemma 2 (`\label{lemma:convex_combinations}`, `rev2.tex:1012-1027`)**: if `F ⊆ allDesigns`
is convex and `p, p' ∈ F` are feasible for `(zBar, xzBar)` with `ex2z μ p ≤ γ ≤ ex2z μ p'`, then
there exists a feasible `pγ ∈ F` with `ex2z μ pγ = γ`. -/
theorem lemma_convex_combinations {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {F : Set (ℝ → ℝ)} (hF : F ⊆ allDesigns) (hF_conv : Convex ℝ F)
    {zBar xzBar γ : ℝ} {p p' : ℝ → ℝ}
    (hp : IsFeasibleFor μ F zBar xzBar p) (hp' : IsFeasibleFor μ F zBar xzBar p')
    (hlo : ex2z μ p ≤ γ) (hhi : γ ≤ ex2z μ p') :
    ∃ pγ, IsFeasibleFor μ F zBar xzBar pγ ∧ ex2z μ pγ = γ := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with heq | hlt
  · rw [← heq] at hhi
    exact ⟨p, hp, le_antisymm hlo hhi⟩
  · exact ⟨_, mix_isFeasibleFor hμ hF hF_conv hp hp' hlt hlo hhi⟩

/-- When `F ⊆ allDesigns` is convex, `attainableX2Z μ F zBar xzBar` is order-connected (an
interval). -/
theorem ordConnected_attainableX2Z {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {F : Set (ℝ → ℝ)} (hF : F ⊆ allDesigns) (hF_conv : Convex ℝ F) (zBar xzBar : ℝ) :
    (attainableX2Z μ F zBar xzBar).OrdConnected := by
  refine ⟨fun a ha b hb c hc ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_attainableX2Z_iff.mp ha
  obtain ⟨p', hp', rfl⟩ := mem_attainableX2Z_iff.mp hb
  exact mem_attainableX2Z_iff.mpr (lemma_convex_combinations hμ hF hF_conv hp hp' hc.1 hc.2)

/-- Expected information matrix parametrized directly by the three design moments `(zBar, xzBar,
x2z)`. -/
noncomputable def infoMatrixFromMoments (μ : Measure ℝ) (zBar xzBar x2z : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else if j = 2 then zBar else xzBar)
    else if i = 1 then
      (if j = 0 then 0 else if j = 1 then ∫ x, x ^ 2 ∂μ else if j = 2 then xzBar else x2z)
    else if i = 2 then
      (if j = 0 then zBar else if j = 1 then xzBar else if j = 2 then 1 else 0)
    else
      (if j = 0 then xzBar else if j = 1 then x2z else if j = 2 then 0 else ∫ x, x ^ 2 ∂μ)

theorem infoMatrixFromMoments_def (μ : Measure ℝ) (zBar xzBar x2z : ℝ) :
    infoMatrixFromMoments μ zBar xzBar x2z = Matrix.of fun i j : Fin 4 ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else if j = 2 then zBar else xzBar)
      else if i = 1 then
        (if j = 0 then 0 else if j = 1 then ∫ x, x ^ 2 ∂μ else if j = 2 then xzBar else x2z)
      else if i = 2 then
        (if j = 0 then zBar else if j = 1 then xzBar else if j = 2 then 1 else 0)
      else
        (if j = 0 then xzBar else if j = 1 then x2z else if j = 2 then 0 else ∫ x, x ^ 2 ∂μ) :=
  by rfl

@[simp, grind =]
theorem infoMatrixFromMoments_apply (μ : Measure ℝ) (zBar xzBar x2z : ℝ) (i j : Fin 4) :
    infoMatrixFromMoments μ zBar xzBar x2z i j =
      if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else if j = 2 then zBar else xzBar)
      else if i = 1 then
        (if j = 0 then 0 else if j = 1 then ∫ x, x ^ 2 ∂μ else if j = 2 then xzBar else x2z)
      else if i = 2 then
        (if j = 0 then zBar else if j = 1 then xzBar else if j = 2 then 1 else 0)
      else
        (if j = 0 then xzBar else if j = 1 then x2z else if j = 2 then 0 else ∫ x, x ^ 2 ∂μ) :=
  by rfl

theorem infoMatrix_eq_infoMatrixFromMoments (μ : Measure ℝ) (p : ℝ → ℝ) :
    infoMatrix μ p = infoMatrixFromMoments μ (ez μ p) (exz μ p) (ex2z μ p) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Convex-combination optimal design (`\label{eq:optimal_design}`, `rev2.tex:1042-1052`)
interpolating between `pMin` and `pMax` to match target second-moment level `aStarOpt`. -/
noncomputable def convexCombinationOptimizer (μ : Measure ℝ) (pMin pMax : ℝ → ℝ)
    (aStarOpt : ℝ) : ℝ → ℝ :=
  if ex2z μ pMax ≤ aStarOpt then pMax
  else if aStarOpt ≤ ex2z μ pMin then pMin
  else
    let lam := (ex2z μ pMax - aStarOpt) / (ex2z μ pMax - ex2z μ pMin)
    fun x ↦ lam * pMin x + (1 - lam) * pMax x

theorem convexCombinationOptimizer_def (μ : Measure ℝ) (pMin pMax : ℝ → ℝ) (aStarOpt : ℝ) :
    convexCombinationOptimizer μ pMin pMax aStarOpt =
      if ex2z μ pMax ≤ aStarOpt then pMax
      else if aStarOpt ≤ ex2z μ pMin then pMin
      else
        let lam := (ex2z μ pMax - aStarOpt) / (ex2z μ pMax - ex2z μ pMin)
        fun x ↦ lam * pMin x + (1 - lam) * pMax x := by rfl

/-- Feasibility and attained `ex2z` value of `convexCombinationOptimizer`. -/
theorem convexCombinationOptimizer_feasible_and_ex2z {μ : Measure ℝ}
    (hμ : IsCenteredFiniteVar μ) {F : Set (ℝ → ℝ)} (hF : F ⊆ allDesigns) (hF_conv : Convex ℝ F)
    {zBar xzBar aStarOpt : ℝ} {pMin pMax : ℝ → ℝ}
    (hpMin : IsFeasibleFor μ F zBar xzBar pMin)
    (hpMax : IsFeasibleFor μ F zBar xzBar pMax)
    (ha_lo : ex2z μ pMin ≤ aStarOpt) (ha_hi : aStarOpt ≤ ex2z μ pMax) :
    IsFeasibleFor μ F zBar xzBar (convexCombinationOptimizer μ pMin pMax aStarOpt) ∧
      ex2z μ (convexCombinationOptimizer μ pMin pMax aStarOpt) = aStarOpt := by
  rw [convexCombinationOptimizer_def]
  split_ifs with h1 h2
  · exact ⟨hpMax, le_antisymm h1 ha_hi⟩
  · exact ⟨hpMin, le_antisymm ha_lo h2⟩
  · have hlt : ex2z μ pMin < ex2z μ pMax := lt_trans (lt_of_not_ge h2) (lt_of_not_ge h1)
    exact mix_isFeasibleFor hμ hF hF_conv hpMin hpMax hlt ha_lo ha_hi

/-- Optimality of the convex-combination design `convexCombinationOptimizer` (`\label{eq:argmax}`,
`\label{eq:optimal_design}`, `rev2.tex:993-1052`) for any objective `Ψ` and convex `F ⊆
allDesigns`. -/
theorem convexCombinationOptimizer_isOptimal {μ : Measure ℝ} (hμ : IsCenteredFiniteVar μ)
    {F : Set (ℝ → ℝ)} (hF : F ⊆ allDesigns) (hF_conv : Convex ℝ F)
    {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ} {zBar xzBar aStarOpt : ℝ}
    {pMin pMax : ℝ → ℝ}
    (hpMin : IsFeasibleFor μ F zBar xzBar pMin)
    (hpMax : IsFeasibleFor μ F zBar xzBar pMax)
    (hpMin_least : ∀ q, IsFeasibleFor μ F zBar xzBar q → ex2z μ pMin ≤ ex2z μ q)
    (hpMax_greatest : ∀ q, IsFeasibleFor μ F zBar xzBar q → ex2z μ q ≤ ex2z μ pMax)
    (haStar_mem : aStarOpt ∈ attainableX2Z μ F zBar xzBar)
    (haStar_max : ∀ a ∈ attainableX2Z μ F zBar xzBar,
      Ψ (infoMatrixFromMoments μ zBar xzBar a) ≤
        Ψ (infoMatrixFromMoments μ zBar xzBar aStarOpt)) :
    IsOptimalDesign μ F Ψ zBar xzBar (convexCombinationOptimizer μ pMin pMax aStarOpt) := by
  obtain ⟨pa, hpa_feas, hpa_eq⟩ := mem_attainableX2Z_iff.mp haStar_mem
  have ha_lo : ex2z μ pMin ≤ aStarOpt := hpa_eq ▸ hpMin_least pa hpa_feas
  have ha_hi : aStarOpt ≤ ex2z μ pMax := hpa_eq ▸ hpMax_greatest pa hpa_feas
  let pOpt := convexCombinationOptimizer μ pMin pMax aStarOpt
  have hpOpt_prop : IsFeasibleFor μ F zBar xzBar pOpt ∧ ex2z μ pOpt = aStarOpt :=
    convexCombinationOptimizer_feasible_and_ex2z hμ hF hF_conv hpMin hpMax ha_lo ha_hi
  refine isOptimalDesign_iff.mpr ⟨hpOpt_prop.1, fun q hq_feas ↦ ?_⟩
  rw [infoMatrix_eq_infoMatrixFromMoments μ q, infoMatrix_eq_infoMatrixFromMoments μ pOpt,
    hq_feas.ez_eq, hq_feas.exz_eq, hpOpt_prop.1.ez_eq, hpOpt_prop.1.exz_eq, hpOpt_prop.2]
  exact haStar_max (ex2z μ q) (mem_attainableX2Z_iff.mpr ⟨q, hq_feas, rfl⟩)

end MomentReduction

end Papers.arxiv_2202_12511
