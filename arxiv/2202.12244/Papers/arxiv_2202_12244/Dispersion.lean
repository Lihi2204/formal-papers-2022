module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bivek Gupta, Amit K. Verma, Carlo Cattani,
   "Linear canonical wavelet transform and the associated uncertainty principles",
   arXiv:2202.12244 (v1), https://arxiv.org/abs/2202.12244. Original paper copyright (c) 2022
   Bivek Gupta, Amit K. Verma, Carlo Cattani, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/
public import Papers.arxiv_2202_12244.Reconstruct
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Orthonormal Sequences and Shapiro's Dispersion Theorem for the LCWT

Formalization of Section 5 of *Linear canonical wavelet transform and the associated uncertainty
principles* by Bivek Gupta, Amit K. Verma, and Carlo Cattani (`arXiv:2202.12244v1`):
* `lcwtCutoffCLM`: orthogonal projection `P_Ω F = χ_Ω F` on `L²(ℝ⁺ × ℝ, dadb)`.
* `hilbertSchmidtNorm_sq_lcwtCutoff_comp_proj`, `lcwt_compl_energy_ge_of_measure_lt` (Theorem 5.1).
* `lcwtNormed`, `orthonormal_lcwtNormed`, `sum_one_sub_norm_compl_lcwt_le`,
  `tsum_one_sub_norm_compl_lcwt_le` (Theorem 5.2).
* `finite_and_ncard_le_of_isEpsConcentrated_lcwtHalfDisk`,
  `finite_and_ncard_le_of_lcwtDispersion_le` (Theorem 5.3, Corollary 5.1).
* `exists_two_zpow_le_lcwtDispersion`, `shapiro_dispersion_lcwt_edispersion`,
  `shapiro_dispersion_lcwt` (Lemma 5.1, Theorem 5.4).
-/

public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate Topology ENNReal MatrixGroups NNReal Real

namespace Papers.arxiv_2202_12244

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-! ### Phase-Space Cutoff Projection `P_Ω` -/

section CutoffOperator

/-- Pointwise indicator multiplication operator `P_Ω F = χ_Ω F` on `L²(ℝ⁺ × ℝ, dadb)`. -/
def lcwtCutoffCLM {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) :
    Lp ℂ 2 lcwtMeasure →L[ℂ] Lp ℂ 2 lcwtMeasure :=
  LinearMap.mkContinuous
    { toFun := fun F ↦
        ((Lp.memLp F).indicator hΩ.nullMeasurableSet).toLp (Ω.indicator (F : ℝ × ℝ → ℂ))
      map_add' := fun F G ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (F + G)).indicator hΩ.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp F).indicator hΩ.nullMeasurableSet).toLp _)
            (((Lp.memLp G).indicator hΩ.nullMeasurableSet).toLp _),
          ((Lp.memLp F).indicator hΩ.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp G).indicator hΩ.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add F G] with p h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hp : p ∈ Ω
        · simp only [hp, Set.indicator_of_mem, h5, Pi.add_apply]
        · simp [hp]
      map_smul' := fun c F ↦ by
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • F)).indicator hΩ.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp F).indicator hΩ.nullMeasurableSet).toLp _),
          ((Lp.memLp F).indicator hΩ.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c F] with p h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        rw [h1, h2, h3]; by_cases hp : p ∈ Ω <;> simp [hp, h4] }
    1
    (fun F ↦ by
      simp only [one_mul, Lp.norm_def, LinearMap.coe_mk, AddHom.coe_mk]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top F) ?_
      rw [eLpNorm_congr_ae ((Lp.memLp F).indicator hΩ.nullMeasurableSet).coeFn_toLp]
      exact eLpNorm_mono_ae ((Lp.aestronglyMeasurable F).indicator hΩ)
        (Filter.Eventually.of_forall fun p ↦ by by_cases hp : p ∈ Ω <;> simp [hp]))

/-- Almost-everywhere evaluation `(P_Ω F)(a, b) = χ_Ω(a, b) F(a, b)` on `ℝ⁺ × ℝ`. -/
theorem coeFn_lcwtCutoffCLM {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) (F : Lp ℂ 2 lcwtMeasure) :
    (lcwtCutoffCLM hΩ F : ℝ × ℝ → ℂ) =ᵐ[lcwtMeasure] Ω.indicator (F : ℝ × ℝ → ℂ) :=
  ((Lp.memLp F).indicator hΩ.nullMeasurableSet).coeFn_toLp

/-- Complementary cutoff decomposition `P_Ω F + P_{Ωᶜ} F = F`. -/
theorem lcwtCutoffCLM_add_compl {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (F : Lp ℂ 2 lcwtMeasure) : lcwtCutoffCLM hΩ F + lcwtCutoffCLM hΩ.compl F = F := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (lcwtCutoffCLM hΩ F) (lcwtCutoffCLM hΩ.compl F),
    coeFn_lcwtCutoffCLM hΩ F, coeFn_lcwtCutoffCLM hΩ.compl F] with p h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]; by_cases hp : p ∈ Ω <;> simp [hp]

/-- Idempotence `P_Ω (P_Ω F) = P_Ω F`. -/
theorem lcwtCutoffCLM_idem {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) (F : Lp ℂ 2 lcwtMeasure) :
    lcwtCutoffCLM hΩ (lcwtCutoffCLM hΩ F) = lcwtCutoffCLM hΩ F := by
  apply Lp.ext
  filter_upwards [coeFn_lcwtCutoffCLM hΩ (lcwtCutoffCLM hΩ F),
    coeFn_lcwtCutoffCLM hΩ F] with p h1 h2
  rw [h1]; by_cases hp : p ∈ Ω <;> simp [hp, h2]

/-- Inner-product symmetry `⟪P_Ω F, G⟫_ℂ = ⟪F, P_Ω G⟫_ℂ`. -/
theorem lcwtCutoffCLM_inner_left_eq_right {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (F G : Lp ℂ 2 lcwtMeasure) : ⟪lcwtCutoffCLM hΩ F, G⟫_ℂ = ⟪F, lcwtCutoffCLM hΩ G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_lcwtCutoffCLM hΩ F, coeFn_lcwtCutoffCLM hΩ G] with p h1 h2
  rw [h1, h2]; by_cases hp : p ∈ Ω <;> simp [hp]

/-- Contraction property `‖P_Ω F‖ ≤ ‖F‖`. -/
theorem norm_lcwtCutoffCLM_apply_le {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (F : Lp ℂ 2 lcwtMeasure) : ‖lcwtCutoffCLM hΩ F‖ ≤ ‖F‖ :=
  ((lcwtCutoffCLM hΩ).le_opNorm F).trans
    (mul_le_of_le_one_left (norm_nonneg F) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

/-- Squared norm of `P_{Ωᶜ} F` equals the set integral `∫_{Ωᶜ} ‖F‖² dadb`. -/
theorem norm_sq_lcwtCutoffCLM_compl_eq_setIntegral {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (F : Lp ℂ 2 lcwtMeasure) :
    ‖lcwtCutoffCLM hΩ.compl F‖ ^ 2 = ∫ p in Ωᶜ, ‖(F : ℝ × ℝ → ℂ) p‖ ^ 2 ∂lcwtMeasure := by
  rw [show ‖lcwtCutoffCLM hΩ.compl F‖ ^ 2 =
      RCLike.re ⟪lcwtCutoffCLM hΩ.compl F, lcwtCutoffCLM hΩ.compl F⟫_ℂ by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast,
    L2.inner_def, ← integral_re (L2.integrable_inner _ _), ← integral_indicator hΩ.compl]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lcwtCutoffCLM hΩ.compl F] with p hp
  rw [hp]; by_cases hpΩ : p ∈ Ωᶜ
  · simp only [hpΩ, Set.indicator_of_mem, RCLike.inner_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, RCLike.re_to_complex, Complex.ofReal_re]
  · simp [hpΩ]

/-- Pythagorean energy identity `‖P_Ω F‖² + ‖P_{Ωᶜ} F‖² = ‖F‖²`. -/
theorem norm_sq_lcwtCutoffCLM_add_compl {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (F : Lp ℂ 2 lcwtMeasure) :
    ‖lcwtCutoffCLM hΩ F‖ ^ 2 + ‖lcwtCutoffCLM hΩ.compl F‖ ^ 2 = ‖F‖ ^ 2 := by
  have horth : ⟪lcwtCutoffCLM hΩ F, lcwtCutoffCLM hΩ.compl F⟫_ℂ = 0 := by
    rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_lcwtCutoffCLM hΩ F, coeFn_lcwtCutoffCLM hΩ.compl F] with p h1 h2
    rw [h1, h2]; by_cases hp : p ∈ Ω <;> simp [hp]
  have hsum : ⟪lcwtCutoffCLM hΩ F + lcwtCutoffCLM hΩ.compl F,
      lcwtCutoffCLM hΩ F + lcwtCutoffCLM hΩ.compl F⟫_ℂ =
      ⟪lcwtCutoffCLM hΩ F, lcwtCutoffCLM hΩ F⟫_ℂ +
        ⟪lcwtCutoffCLM hΩ.compl F, lcwtCutoffCLM hΩ.compl F⟫_ℂ := by
    rw [inner_add_left, inner_add_right, inner_add_right, horth,
      show ⟪lcwtCutoffCLM hΩ.compl F, lcwtCutoffCLM hΩ F⟫_ℂ = 0 by
        rw [← inner_conj_symm, horth, map_zero], add_zero, zero_add]
  rw [lcwtCutoffCLM_add_compl hΩ F, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at hsum
  exact_mod_cast hsum.symm

end CutoffOperator

/-! ### Theorem 5.1: Hilbert–Schmidt Norm of `P_Ω P_ψ` and Complement Energy Lower Bound -/

section Theorem51

private lemma countable_of_orthonormal {ι : Type*} {v : ι → Lp ℂ 2 lcwtMeasure}
    (hv : Orthonormal ℂ v) : Countable ι := by
  have hsf : SigmaFinite lcwtMeasure := instSigmaFiniteLcwtMeasure
  have h2top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Lp ℂ 2 lcwtMeasure)
  choose f hfB hfD using fun i : ι ↦
    hD_dense.inter_open_nonempty (Metric.ball (v i) (1 / 2)) Metric.isOpen_ball
      ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have hinj : Function.Injective fun i : ι ↦ (⟨f i, hfD i⟩ : D) := by
    intro i j hij; by_contra hne
    have h1 : dist (v i) (f i) < 1 / 2 := by simpa [dist_comm] using Metric.mem_ball.mp (hfB i)
    have h2 : dist (f j) (v j) < 1 / 2 := Metric.mem_ball.mp (hfB j)
    have hfeq : f i = f j := congrArg (Subtype.val : D → Lp ℂ 2 lcwtMeasure) hij
    have hdist : dist (v i) (v j) < 1 :=
      (dist_triangle (v i) (f i) (v j)).trans_lt (by rw [hfeq] at h1 ⊢; linarith)
    have hsq : dist (v i) (v j) ^ 2 = 2 := by
      rw [dist_eq_norm]
      have h2c : ((‖v i - v j‖ ^ 2 : ℝ) : ℂ) = 2 := by
        push_cast; rw [← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          inner_sub_left, inner_sub_right, inner_sub_right,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
          hv.1 i, hv.1 j, hv.2 hne, hv.2 (Ne.symm hne)]; norm_num
      exact_mod_cast h2c
    nlinarith [dist_nonneg (x := v i) (y := v j)]
  have hcntD : Countable D := hD_cnt.to_subtype
  exact hinj.countable

private lemma ae_pos_fst_lcwtMeasure : ∀ᵐ p : ℝ × ℝ ∂lcwtMeasure, 0 < p.1 := by
  have hcompl : lcwtMeasure (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))ᶜ = 0 := by
    rw [lcwtMeasure_eq_restrict_volume,
      Measure.restrict_apply' (measurableSet_Ioi.prod MeasurableSet.univ),
      compl_inter_self, measure_empty]
  filter_upwards [ae_iff.mpr hcompl] with p hp; exact hp.1

private lemma integral_mul_star_lcwtKernel {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (F : Lp ℂ 2 lcwtMeasure) (p : ℝ × ℝ) :
    (∫ q : ℝ × ℝ, (F : ℝ × ℝ → ℂ) q * star (lcwtKernel M ψ q p) ∂lcwtMeasure) =
      ⟪lcwtKernelLp M ψ p, F⟫_ℂ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_lcwtKernelLp hB hψ p] with q hq
  rw [hq, RCLike.inner_apply, Complex.star_def]

private lemma enorm_sq_lcwtCutoff_comp_proj {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (F : Lp ℂ 2 lcwtMeasure) :
    ‖((lcwtCutoffCLM hΩ).comp (lcwtRangeProj M ψ)) F‖ₑ ^ 2 =
      ∫⁻ p : ℝ × ℝ,
        Ω.indicator (fun q : ℝ × ℝ ↦ ‖⟪lcwtKernelLp M ψ q, F⟫_ℂ‖ₑ ^ 2) p ∂lcwtMeasure := by
  set G : Lp ℂ 2 lcwtMeasure := lcwtCutoffCLM hΩ (lcwtRangeProj M ψ F)
  have hnorm : ‖G‖ₑ ^ 2 = ∫⁻ p : ℝ × ℝ, ‖(G : ℝ × ℝ → ℂ) p‖ₑ ^ 2 ∂lcwtMeasure := by
    rw [show ‖G‖ₑ = eLpNorm (G : ℝ × ℝ → ℂ) 2 lcwtMeasure by
        rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G)],
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable G)]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  change ‖G‖ₑ ^ 2 = _; rw [hnorm]; refine lintegral_congr_ae ?_
  filter_upwards [coeFn_lcwtCutoffCLM hΩ (lcwtRangeProj M ψ F),
    lcwtRangeProj_apply_ae hB hψ F] with p h1 h2
  rw [h1]; by_cases hp : p ∈ Ω
  · simp only [hp, Set.indicator_of_mem, h2, integral_mul_star_lcwtKernel hB hψ]
  · simp [hp]

/-- Hilbert–Schmidt energy of `P_Ω P_ψ` on `L²(ℝ⁺ × ℝ, dadb)` in any Hilbert basis `b`. -/
theorem hilbertSchmidtEnergy_lcwtCutoff_comp_proj {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 lcwtMeasure)) :
    ((lcwtCutoffCLM hΩ).comp (lcwtRangeProj M ψ)).hilbertSchmidtEnergy b =
      ENNReal.ofReal (‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ)) *
        lcwtMeasure Ω := by
  have hcnt : Countable ι := countable_of_orthonormal b.orthonormal
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  simp_rw [enorm_sq_lcwtCutoff_comp_proj hB hψ hΩ]
  have hasm : ∀ i : ι, AEMeasurable
      (fun p : ℝ × ℝ ↦ Ω.indicator (fun q : ℝ × ℝ ↦ ‖⟪lcwtKernelLp M ψ q, b i⟫_ℂ‖ₑ ^ 2) p)
      lcwtMeasure := fun i ↦ by
    have hae : (fun p : ℝ × ℝ ↦
          Ω.indicator (fun q : ℝ × ℝ ↦ ‖⟪lcwtKernelLp M ψ q, b i⟫_ℂ‖ₑ ^ 2) p) =ᵐ[lcwtMeasure]
        fun p : ℝ × ℝ ↦
          Ω.indicator (fun q : ℝ × ℝ ↦ ‖(lcwtRangeProj M ψ (b i) : ℝ × ℝ → ℂ) q‖ₑ ^ 2) p := by
      filter_upwards [lcwtRangeProj_apply_ae hB hψ (b i)] with p hp
      by_cases hpΩ : p ∈ Ω
      · simp only [hpΩ, Set.indicator_of_mem, hp, integral_mul_star_lcwtKernel hB hψ]
      · simp [hpΩ]
    exact ((Lp.aestronglyMeasurable (lcwtRangeProj M ψ (b i))).eNorm.pow_const 2).indicator
      hΩ |>.congr hae.symm
  rw [← lintegral_tsum hasm]
  simp_rw [show ∀ p : ℝ × ℝ,
      (∑' i : ι, Ω.indicator (fun q : ℝ × ℝ ↦ ‖⟪lcwtKernelLp M ψ q, b i⟫_ℂ‖ₑ ^ 2) p) =
        Ω.indicator (fun q : ℝ × ℝ ↦ ‖lcwtKernelLp M ψ q‖ₑ ^ 2) p from fun p ↦ by
    by_cases hp : p ∈ Ω
    · simp only [hp, Set.indicator_of_mem]
      simp_rw [show ∀ i : ι, ‖⟪lcwtKernelLp M ψ p, b i⟫_ℂ‖ₑ ^ 2 =
          ‖⟪b i, lcwtKernelLp M ψ p⟫_ℂ‖ₑ ^ 2 from fun i ↦ by
        rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]]
      exact b.tsum_enorm_sq_inner (lcwtKernelLp M ψ p)
    · simp [hp]]
  have hae_const :
      (fun p : ℝ × ℝ ↦ Ω.indicator (fun q : ℝ × ℝ ↦ ‖lcwtKernelLp M ψ q‖ₑ ^ 2) p) =ᵐ[
        lcwtMeasure]
      Ω.indicator (fun _ : ℝ × ℝ ↦
        ENNReal.ofReal (‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ))) := by
    filter_upwards [ae_pos_fst_lcwtMeasure] with p hp
    by_cases hpΩ : p ∈ Ω
    · simp only [hpΩ, Set.indicator_of_mem]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_lcwtKernelLp hB hψ hp]
    · simp [hpΩ]
  rw [lintegral_congr_ae hae_const, lintegral_indicator_const hΩ]

/-- Theorem 5.1 (Hilbert–Schmidt norm identity):
`‖P_Ω P_ψ‖_HS² = |Ω| ‖ψ‖² / (2π |B| C_{ψ, M})` whenever `|Ω| < ∞`. -/
theorem hilbertSchmidtNorm_sq_lcwtCutoff_comp_proj {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (_hΩ_fin : lcwtMeasure Ω ≠ ⊤) :
    ((lcwtCutoffCLM hΩ).comp (lcwtRangeProj M ψ)).hilbertSchmidtNorm ^ 2 =
      (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 lcwtMeasure)
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ b,
    hilbertSchmidtEnergy_lcwtCutoff_comp_proj hB hψ hΩ b,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := hψ.waveletConst_pos; positivity)]; ring

/-- Theorem 5.1 (complement concentration lower bound): if `|Ω| ‖ψ‖² < 2π |B| C_{ψ, M}`, then
`√(2π |B| C_{ψ, M} - |Ω| ‖ψ‖²) ‖f‖ ≤ ‖χ_{Ωᶜ} W^M_ψ f‖_{L²(ℝ⁺ × ℝ)}`. -/
theorem lcwt_compl_energy_ge_of_measure_lt {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hΩ_fin : lcwtMeasure Ω ≠ ⊤)
    (hsmall : (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 < 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ)
    (f : L2R) :
    Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ - (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2) *
        ‖f‖ ≤
      ‖lcwtCutoffCLM hΩ.compl (lcwtLp M ψ f)‖ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 lcwtMeasure)
  set T := (lcwtCutoffCLM hΩ).comp (lcwtRangeProj M ψ)
  have hT_fin : T.hilbertSchmidtEnergy b ≠ ⊤ := by
    rw [hilbertSchmidtEnergy_lcwtCutoff_comp_proj hB hψ hΩ b]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ_fin
  have hop_le : ‖lcwtCutoffCLM hΩ (lcwtLp M ψ f)‖ ≤ T.hilbertSchmidtNorm * ‖lcwtLp M ψ f‖ := by
    rw [← show T (lcwtLp M ψ f) = lcwtCutoffCLM hΩ (lcwtLp M ψ f) by
      simp only [T, ContinuousLinearMap.comp_apply, lcwtRangeProj_lcwtLp hB hψ f]]
    exact (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (T.norm_le_hilbertSchmidtNorm b hT_fin) (norm_nonneg _))
  have hc_pos : 0 < 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    have := hψ.waveletConst_pos; positivity
  have hplanch : ‖lcwtLp M ψ f‖ ^ 2 =
      (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) * ‖f‖ ^ 2 := by
    rw [norm_lcwtLp hB hψ f, mul_pow, Real.sq_sqrt hc_pos.le]
  have hsq_le : ‖lcwtCutoffCLM hΩ (lcwtLp M ψ f)‖ ^ 2 ≤
      ((lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2) * ‖f‖ ^ 2 := by
    calc ‖lcwtCutoffCLM hΩ (lcwtLp M ψ f)‖ ^ 2
        ≤ (T.hilbertSchmidtNorm * ‖lcwtLp M ψ f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop_le 2
      _ = ((lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ)) *
            ((2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) * ‖f‖ ^ 2) := by
          rw [mul_pow, hilbertSchmidtNorm_sq_lcwtCutoff_comp_proj hB hψ hΩ hΩ_fin, hplanch]
      _ = ((lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2) * ‖f‖ ^ 2 := by field_simp [hψ.waveletConst_ne_zero]
  have hsqrt := Real.sqrt_le_sqrt (show
      (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ - (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2) *
          ‖f‖ ^ 2 ≤
        ‖lcwtCutoffCLM hΩ.compl (lcwtLp M ψ f)‖ ^ 2 by
      linarith [norm_sq_lcwtCutoffCLM_add_compl hΩ (lcwtLp M ψ f), hplanch, hsq_le])
  rwa [Real.sqrt_mul (sub_nonneg.mpr hsmall.le), Real.sqrt_sq (norm_nonneg f),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt

end Theorem51

/-! ### Theorem 5.2: Orthonormal Sequence Concentration Sum Bound -/

section Theorem52

/-- `L²`-normalized LCWT `W^M_ψ(φ / √(2π |B| C_{ψ, M}))` for `φ ∈ L²(ℝ)`. -/
def lcwtNormed (M : SL(2, ℝ)) (ψ φ : L2R) : Lp ℂ 2 lcwtMeasure :=
  (((Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) : ℝ) : ℂ))⁻¹ • lcwtLp M ψ φ

/-- Norm preservation `‖lcwtNormed M ψ f‖ = ‖f‖` for `M 0 1 ≠ 0` and admissible `ψ`. -/
theorem norm_lcwtNormed {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) : ‖lcwtNormed M ψ f‖ = ‖f‖ := by
  have hc_pos : 0 < Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
    have := hψ.waveletConst_pos; positivity
  rw [lcwtNormed, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
    norm_lcwtLp hB hψ f, inv_mul_cancel_left₀ hc_pos.ne']

/-- `lcwtNormed M ψ f` lies in the range of `P_ψ`. -/
theorem lcwtRangeProj_lcwtNormed {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) (f : L2R) :
    lcwtRangeProj M ψ (lcwtNormed M ψ f) = lcwtNormed M ψ f := by
  rw [lcwtNormed, map_smul, lcwtRangeProj_lcwtLp hB hψ f]

/-- Orthonormality of `{W^M_ψ(φ_i / √(2π |B| C_{ψ, M}))}` for any orthonormal family `{φ_i}`. -/
theorem orthonormal_lcwtNormed {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {ι : Type*} {φ : ι → L2R} (hφ : Orthonormal ℂ φ) :
    Orthonormal ℂ (fun i : ι ↦ lcwtNormed M ψ (φ i)) := by
  classical
  rw [orthonormal_iff_ite]; intro i j
  have hc_pos : 0 < 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    have := hψ.waveletConst_pos; positivity
  rw [lcwtNormed, lcwtNormed, inner_smul_left, inner_smul_right,
    inner_lcwtLp_self hB hψ (φ i) (φ j), orthonormal_iff_ite.mp hφ i j]
  simp only [map_inv₀, Complex.conj_ofReal]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, mul_one]
    rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hc_pos.le,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
  · simp [hij]

/-- Theorem 5.2 (finite-subset form): for any orthonormal family `{φ_n}`, finite index set `s`,
and measurable `Ω` with `|Ω| < ∞`,
`∑ n ∈ s, (1 - ‖χ_{Ωᶜ} W^M_ψ(φ_n / √(2π |B| C_{ψ, M}))‖) ≤ |Ω| ‖ψ‖² / (2π |B| C_{ψ, M})`. -/
theorem sum_one_sub_norm_compl_lcwt_le {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hΩ_fin : lcwtMeasure Ω ≠ ⊤) {ι : Type*} {φ : ι → L2R} (hφ : Orthonormal ℂ φ)
    (s : Finset ι) :
    ∑ n ∈ s, (1 - ‖lcwtCutoffCLM hΩ.compl (lcwtNormed M ψ (φ n))‖) ≤
      (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
  set u : ι → Lp ℂ 2 lcwtMeasure := fun n ↦ lcwtNormed M ψ (φ n)
  have hu : Orthonormal ℂ u := orthonormal_lcwtNormed hB hψ hφ
  set T := (lcwtCutoffCLM hΩ).comp (lcwtRangeProj M ψ)
  have hterm : ∀ n : ι, 1 - ‖lcwtCutoffCLM hΩ.compl (u n)‖ ≤ ‖T (u n)‖ ^ 2 := fun n ↦ by
    have hunorm : ‖u n‖ = 1 := hu.1 n
    have hcs : RCLike.re ⟪lcwtCutoffCLM hΩ.compl (u n), u n⟫_ℂ ≤
        ‖lcwtCutoffCLM hΩ.compl (u n)‖ := by
      have h := re_inner_le_norm (𝕜 := ℂ) (lcwtCutoffCLM hΩ.compl (u n)) (u n)
      rwa [hunorm, mul_one] at h
    have hsplit : ⟪lcwtCutoffCLM hΩ (u n), u n⟫_ℂ + ⟪lcwtCutoffCLM hΩ.compl (u n), u n⟫_ℂ = 1 := by
      rw [← inner_add_left, lcwtCutoffCLM_add_compl hΩ (u n), inner_self_eq_norm_sq_to_K, hunorm]
      simp
    have hre_split : RCLike.re ⟪lcwtCutoffCLM hΩ (u n), u n⟫_ℂ +
        RCLike.re ⟪lcwtCutoffCLM hΩ.compl (u n), u n⟫_ℂ = 1 := by
      simpa only [map_add, RCLike.re_to_complex, Complex.one_re] using congrArg RCLike.re hsplit
    have hre_proj : RCLike.re ⟪lcwtCutoffCLM hΩ (u n), u n⟫_ℂ = ‖T (u n)‖ ^ 2 := by
      have hproj : ⟪lcwtCutoffCLM hΩ (u n), u n⟫_ℂ = ((‖T (u n)‖ ^ 2 : ℝ) : ℂ) := by
        rw [show T (u n) = lcwtCutoffCLM hΩ (u n) by
          simp only [T, ContinuousLinearMap.comp_apply, u, lcwtRangeProj_lcwtNormed hB hψ]]
        conv_lhs => rw [← lcwtCutoffCLM_idem hΩ (u n)]
        rw [lcwtCutoffCLM_inner_left_eq_right hΩ, inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hproj, RCLike.re_to_complex, Complex.ofReal_re]
    linarith
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 lcwtMeasure)
  have hsum_parseval : ∑ n ∈ s, ‖T (u n)‖ ^ 2 =
      ∑' k : w, ∑ n ∈ s, ‖⟪b k, T (u n)⟫_ℂ‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun n _ ↦ (b.tsum_norm_sq_inner (T (u n))).symm]
    exact (Summable.tsum_finsetSum fun n _ ↦ b.summable_norm_sq_inner (T (u n))).symm
  have hbessel : ∀ k : w, ∑ n ∈ s, ‖⟪b k, T (u n)⟫_ℂ‖ ^ 2 ≤
      ‖ContinuousLinearMap.adjoint T (b k)‖ ^ 2 := fun k ↦ by
    simp_rw [show ∀ n : ι, ‖⟪b k, T (u n)⟫_ℂ‖ ^ 2 =
        ‖⟪u n, ContinuousLinearMap.adjoint T (b k)⟫_ℂ‖ ^ 2 from fun n ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]]
    exact hu.sum_inner_products_le (ContinuousLinearMap.adjoint T (b k))
  have hsum_le_hs : ∑ n ∈ s, ‖T (u n)‖ ^ 2 ≤ T.hilbertSchmidtNorm ^ 2 := by
    rw [T.sq_hilbertSchmidtNorm b, ← ContinuousLinearMap.hilbertSchmidtEnergy_adjoint T b b,
      ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have h_enn : ENNReal.ofReal (∑ n ∈ s, ‖T (u n)‖ ^ 2) ≤
        ∑' k : w, ‖ContinuousLinearMap.adjoint T (b k)‖ₑ ^ 2 := by
      rw [hsum_parseval, ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (summable_sum fun n _ ↦ b.summable_norm_sq_inner (T (u n)))]
      refine tsum_le_tsum fun k ↦ ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hbessel k)
    have hfin_adj : (∑' k : w, ‖ContinuousLinearMap.adjoint T (b k)‖ₑ ^ 2) ≠ ⊤ := by
      rw [← ContinuousLinearMap.hilbertSchmidtEnergy_def,
        ContinuousLinearMap.hilbertSchmidtEnergy_adjoint T b b,
        hilbertSchmidtEnergy_lcwtCutoff_comp_proj hB hψ hΩ b]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩ_fin
    exact (ENNReal.ofReal_le_iff_le_toReal hfin_adj).mp h_enn
  calc ∑ n ∈ s, (1 - ‖lcwtCutoffCLM hΩ.compl (u n)‖)
      ≤ ∑ n ∈ s, ‖T (u n)‖ ^ 2 := Finset.sum_le_sum fun n _ ↦ hterm n
    _ ≤ T.hilbertSchmidtNorm ^ 2 := hsum_le_hs
    _ = (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) :=
        hilbertSchmidtNorm_sq_lcwtCutoff_comp_proj hB hψ hΩ hΩ_fin

/-- Theorem 5.2 (infinite-subset `tsum` form): for any `Λ : Set ℕ` and orthonormal sequence
`φ : ℕ → L²(ℝ)`,
`∑' n : Λ, (1 - ‖χ_{Ωᶜ} W^M_ψ(φ_n / √(2π |B| C_{ψ, M}))‖) ≤ |Ω| ‖ψ‖² / (2π |B| C_{ψ, M})`. -/
theorem tsum_one_sub_norm_compl_lcwt_le {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    (hΩ_fin : lcwtMeasure Ω ≠ ⊤) {φ : ℕ → L2R} (hφ : Orthonormal ℂ φ) (Λ : Set ℕ) :
    ∑' n : Λ, (1 - ‖lcwtCutoffCLM hΩ.compl (lcwtNormed M ψ (φ n))‖) ≤
      (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) := by
  have hnonneg : ∀ n : Λ, 0 ≤ 1 - ‖lcwtCutoffCLM hΩ.compl (lcwtNormed M ψ (φ n))‖ := fun n ↦ by
    have hle := norm_lcwtCutoffCLM_apply_le hΩ.compl (lcwtNormed M ψ (φ n))
    rw [norm_lcwtNormed hB hψ (φ n), hφ.1 n] at hle; linarith
  refine Real.tsum_le_of_sum_le hnonneg fun s ↦ ?_
  rw [show ∑ n ∈ s, (1 - ‖lcwtCutoffCLM hΩ.compl (lcwtNormed M ψ (φ n))‖) =
      ∑ k ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩,
        (1 - ‖lcwtCutoffCLM hΩ.compl (lcwtNormed M ψ (φ k))‖) by rw [Finset.sum_map]; rfl]
  exact sum_one_sub_norm_compl_lcwt_le hB hψ hΩ hΩ_fin hφ _

end Theorem52

/-! ### Theorem 5.3 and Corollary 5.1: Finiteness and Cardinality Bounds -/

section CardinalityBounds

/-- Theorem 5.3 (`\label{P3theoCard}`): if `W^M_ψ(φ_n / √(2π |B| C_{ψ, M}))` is
`ε`-concentrated on `G_s = {(a, b) ∈ ℝ⁺ × ℝ | a² + b² ≤ s²}` (`0 < s`, `0 ≤ ε < 1`) for every
`n ∈ Λ`, then `Λ` is finite and `Card(Λ) ≤ s² ‖ψ‖² / (4 |B| C_{ψ, M} (1 - ε))`. -/
theorem finite_and_ncard_le_of_isEpsConcentrated_lcwtHalfDisk {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0)
    {ψ : L2R} (hψ : IsAdmissibleLCWavelet M ψ) {s ε : ℝ} (hs : 0 < s) (_hε0 : 0 ≤ ε)
    (hε1 : ε < 1) {φ : ℕ → L2R} (hφ : Orthonormal ℂ φ) {Λ : Set ℕ}
    (hΛ : ∀ n ∈ Λ,
      IsEpsConcentrated lcwtMeasure ε (lcwtHalfDisk s) (lcwtNormed M ψ (φ n))) :
    Λ.Finite ∧
      (Λ.ncard : ℝ) ≤ s ^ 2 * ‖ψ‖ ^ 2 / (4 * |M 0 1| * lcwtWaveletConst M ψ * (1 - ε)) := by
  set Ω := lcwtHalfDisk s
  have hΩ := measurableSet_lcwtHalfDisk s
  have hmeas : lcwtMeasure Ω = ENNReal.ofReal (Real.pi * s ^ 2 / 2) :=
    lcwtMeasure_lcwtHalfDisk hs.le
  have hΩ_fin : lcwtMeasure Ω ≠ ⊤ := by rw [hmeas]; exact ENNReal.ofReal_ne_top
  have hc_pos : 0 < 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    have := hψ.waveletConst_pos; positivity
  have h1eps : 0 < 1 - ε := sub_pos.mpr hε1
  have hrhs_eq :
      (lcwtMeasure Ω).toReal * ‖ψ‖ ^ 2 / (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ) /
          (1 - ε) =
        s ^ 2 * ‖ψ‖ ^ 2 / (4 * |M 0 1| * lcwtWaveletConst M ψ * (1 - ε)) := by
    rw [hmeas, ENNReal.toReal_ofReal (by positivity)]
    field_simp [Real.pi_ne_zero, hc_pos.ne', h1eps.ne']; ring
  have hfinset : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ Λ →
      (F.card : ℝ) ≤ s ^ 2 * ‖ψ‖ ^ 2 / (4 * |M 0 1| * lcwtWaveletConst M ψ * (1 - ε)) := by
    intro F hF
    have hlow : (F.card : ℝ) * (1 - ε) ≤
        ∑ n ∈ F, (1 - ‖lcwtCutoffCLM hΩ.compl (lcwtNormed M ψ (φ n))‖) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnorm_compl : ‖lcwtCutoffCLM hΩ.compl (lcwtNormed M ψ (φ n))‖ ≤ ε := by
        rw [show ‖lcwtCutoffCLM hΩ.compl (lcwtNormed M ψ (φ n))‖ =
            (∫ x in Ωᶜ, ‖(lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) x‖ ^ 2 ∂lcwtMeasure) ^ (1 / 2 : ℝ) by
          rw [← norm_sq_lcwtCutoffCLM_compl_eq_setIntegral hΩ, ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (norm_nonneg _)]]
        simpa [norm_lcwtNormed hB hψ (φ n), hφ.1 n] using (hΛ n (hF hn)).rpow_integral_compl_le
      linarith
    rw [← hrhs_eq, le_div_iff₀ h1eps]
    exact hlow.trans (sum_one_sub_norm_compl_lcwt_le hB hψ hΩ hΩ_fin hφ F)
  have hfin : Λ.Finite := by
    by_contra hinf; rw [Set.not_finite] at hinf
    obtain ⟨N, hN⟩ := exists_nat_gt
      (s ^ 2 * ‖ψ‖ ^ 2 / (4 * |M 0 1| * lcwtWaveletConst M ψ * (1 - ε)))
    obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq N
    have hle := hfinset F hFsub; rw [hFcard] at hle; linarith
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]; exact hfinset hfin.toFinset (by simp)

/-- Markov/Chebyshev concentration on `lcwtHalfDisk (R * 2 ^ (2 / p))` from a bound on
`lcwtEDispersion p F` for a unit vector `F ∈ L²(ℝ⁺ × ℝ, dadb)`. -/
theorem isEpsConcentrated_halfDisk_of_lcwtEDispersion_le {p R : ℝ} (hp : 0 < p) (hR : 0 < R)
    {F : Lp ℂ 2 lcwtMeasure} (hF_norm : ‖F‖ = 1)
    (hdisp : lcwtEDispersion p (F : ℝ × ℝ → ℂ) ≤ ENNReal.ofReal R) :
    IsEpsConcentrated lcwtMeasure (1 / 2) (lcwtHalfDisk (R * (2 : ℝ) ^ (2 / p))) F := by
  set s := R * (2 : ℝ) ^ (2 / p)
  have hs : 0 < s := mul_pos hR (Real.rpow_pos_of_pos zero_lt_two _)
  rw [isEpsConcentrated_iff_integral_compl_le]; refine ⟨by norm_num, by norm_num, ?_⟩
  rw [hF_norm, one_pow, mul_one]
  have hsp : s ^ p = 4 * R ^ p := by
    dsimp only [s]; rw [Real.mul_rpow hR.le (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul zero_le_two, div_mul_cancel₀ 2 hp.ne', Real.rpow_two]; ring
  have hdisp_p :
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p) *
          ‖(F : ℝ × ℝ → ℂ) z‖ₑ ^ 2 ∂lcwtMeasure ≤
        ENNReal.ofReal (R ^ p) := by
    have h1 := ENNReal.rpow_le_rpow hdisp hp.le
    rw [lcwtEDispersion_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h1
    exact h1.trans_eq (ENNReal.ofReal_rpow_of_nonneg hR.le hp.le)
  have hlint_le :
      ENNReal.ofReal (4 * R ^ p) *
          ∫⁻ z in (lcwtHalfDisk s)ᶜ, ‖(F : ℝ × ℝ → ℂ) z‖ₑ ^ 2 ∂lcwtMeasure ≤
        ENNReal.ofReal (R ^ p) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (measurableSet_lcwtHalfDisk s).compl]
    refine (lintegral_mono_ae ?_).trans hdisp_p
    filter_upwards [ae_pos_fst_lcwtMeasure] with z hz
    by_cases hz_mem : z ∈ (lcwtHalfDisk s)ᶜ
    · simp only [hz_mem, Set.indicator_of_mem]
      have hgt : s ^ 2 < z.1 ^ 2 + z.2 ^ 2 := by
        rw [Set.mem_compl_iff, mem_lcwtHalfDisk, not_and_or, not_le] at hz_mem
        exact hz_mem.resolve_left (not_not.mpr hz)
      have hpow : 4 * R ^ p ≤ Real.sqrt (z.1 ^ 2 + z.2 ^ 2) ^ p := by
        rw [← hsp]; exact Real.rpow_le_rpow hs.le
          (by rw [← Real.sqrt_sq hs.le]; exact Real.sqrt_le_sqrt hgt.le) hp.le
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) zero_le
    · simp [hz_mem]
  have hRp_pos : 0 < R ^ p := Real.rpow_pos_of_pos hR p
  rw [show ENNReal.ofReal (4 * R ^ p) = ENNReal.ofReal (R ^ p) * ENNReal.ofReal 4 by
      rw [← ENNReal.ofReal_mul hRp_pos.le]; congr 1; ring, mul_assoc] at hlint_le
  have hcancel :
      ENNReal.ofReal 4 * ∫⁻ z in (lcwtHalfDisk s)ᶜ, ‖(F : ℝ × ℝ → ℂ) z‖ₑ ^ 2 ∂lcwtMeasure ≤ 1 := by
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hRp_pos).ne'
      ENNReal.ofReal_ne_top).mp ?_
    simpa only [mul_one] using hlint_le
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (((Lp.aestronglyMeasurable F).norm.pow 2).restrict),
    show (∫⁻ z in (lcwtHalfDisk s)ᶜ, ENNReal.ofReal (‖(F : ℝ × ℝ → ℂ) z‖ ^ 2) ∂lcwtMeasure) =
        ∫⁻ z in (lcwtHalfDisk s)ᶜ, ‖(F : ℝ × ℝ → ℂ) z‖ₑ ^ 2 ∂lcwtMeasure by
      refine setLIntegral_congr_fun (measurableSet_lcwtHalfDisk s).compl fun z _ ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]]
  have htoReal := ENNReal.toReal_mono (by norm_num) hcancel
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at htoReal
  linarith

/-- Corollary 5.1 (`ℝ≥0∞` dispersion form): uniform dispersion bound `ρ_p ≤ R` implies `Λ` is
finite with `Card(Λ) ≤ 2^{4/p + 1} R² ‖ψ‖² / (4 |B| C_{ψ, M})`. -/
theorem finite_and_ncard_le_of_lcwtEDispersion_le {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {p R : ℝ} (hp : 0 < p) (hR : 0 < R) {φ : ℕ → L2R}
    (hφ : Orthonormal ℂ φ) {Λ : Set ℕ}
    (hΛ : ∀ n ∈ Λ,
      lcwtEDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ≤ ENNReal.ofReal R) :
    Λ.Finite ∧
      (Λ.ncard : ℝ) ≤ (2 : ℝ) ^ (4 / p + 1) * R ^ 2 * ‖ψ‖ ^ 2 /
        (4 * |M 0 1| * lcwtWaveletConst M ψ) := by
  set s := R * (2 : ℝ) ^ (2 / p)
  have hs : 0 < s := mul_pos hR (Real.rpow_pos_of_pos zero_lt_two _)
  obtain ⟨hfin, hcard⟩ := finite_and_ncard_le_of_isEpsConcentrated_lcwtHalfDisk
    hB hψ hs (by norm_num) (by norm_num) hφ fun n hn ↦
      isEpsConcentrated_halfDisk_of_lcwtEDispersion_le hp hR
        (by rw [norm_lcwtNormed hB hψ, hφ.1 n]) (hΛ n hn)
  refine ⟨hfin, hcard.trans_eq ?_⟩
  have hc_pos : 0 < 4 * |M 0 1| * lcwtWaveletConst M ψ := by
    have := hψ.waveletConst_pos; positivity
  rw [show s ^ 2 = (2 : ℝ) ^ (4 / p) * R ^ 2 by
      dsimp only [s]; rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (2 / p)) 2,
        ← Real.rpow_mul zero_le_two, show (2 / p) * ((2 : ℕ) : ℝ) = 4 / p by push_cast; ring,
        mul_comm],
    Real.rpow_add zero_lt_two, Real.rpow_one]
  field_simp [hc_pos.ne']; ring

/-- Corollary 5.1: if `W^M_ψ(φ_n / √(2π |B| C_{ψ, M}))` has finite `p`-th order dispersion
bounded by `R > 0` for every `n ∈ Λ`, then `Λ` is finite and
`Card(Λ) ≤ 2^{4/p + 1} R² ‖ψ‖² / (4 |B| C_{ψ, M})`. -/
theorem finite_and_ncard_le_of_lcwtDispersion_le {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {p R : ℝ} (hp : 0 < p) (hR : 0 < R) {φ : ℕ → L2R}
    (hφ : Orthonormal ℂ φ) {Λ : Set ℕ}
    (hfin_disp : ∀ n ∈ Λ, HasFiniteLCWTDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ))
    (hΛ : ∀ n ∈ Λ, lcwtDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ≤ R) :
    Λ.Finite ∧
      (Λ.ncard : ℝ) ≤ (2 : ℝ) ^ (4 / p + 1) * R ^ 2 * ‖ψ‖ ^ 2 /
        (4 * |M 0 1| * lcwtWaveletConst M ψ) := by
  refine finite_and_ncard_le_of_lcwtEDispersion_le hB hψ hp hR hφ fun n hn ↦ ?_
  rw [lcwtEDispersion_eq_ofReal_lcwtDispersion hp.le (hfin_disp n hn)]
  exact ENNReal.ofReal_le_ofReal (hΛ n hn)

end CardinalityBounds

/-! ### Lemma 5.1 and Theorem 5.4: Shapiro's Dispersion Theorem -/

section ShapiroDispersion

/-- Lemma 5.1 (`ℝ≥0∞` form): for any orthonormal sequence `{φ_n}` in `L²(ℝ)` and `p > 0`,
there exists `m₀ : ℤ` such that `2^{m₀} ≤ ρ_p(W^M_ψ(φ_n / √(2π |B| C_{ψ, M})))` for all `n`. -/
theorem exists_two_zpow_le_lcwtEDispersion {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {φ : ℕ → L2R} (hφ : Orthonormal ℂ φ) {p : ℝ} (hp : 0 < p) :
    ∃ m₀ : ℤ, ∀ n : ℕ,
      ENNReal.ofReal ((2 : ℝ) ^ m₀) ≤ lcwtEDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) := by
  let P : ℤ → Set ℕ := fun m ↦
    {n : ℕ | lcwtEDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ≤ ENNReal.ofReal ((2 : ℝ) ^ m)}
  set K := (2 : ℝ) ^ (4 / p + 1) * ‖ψ‖ ^ 2 / (4 * |M 0 1| * lcwtWaveletConst M ψ)
  have hlim : Tendsto (fun k : ℕ ↦ K * ((4 : ℝ)⁻¹ ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).const_mul K
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  refine ⟨-(k₀ : ℤ), fun n ↦ ?_⟩
  have hP := finite_and_ncard_le_of_lcwtEDispersion_le hB hψ hp
    (zpow_pos zero_lt_two (-(k₀ : ℤ))) hφ (Λ := P (-(k₀ : ℤ))) (fun _ hm ↦ hm)
  have hbound : ((P (-(k₀ : ℤ))).ncard : ℝ) < 1 := by
    have hk := hk₀ k₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hψ.waveletConst_pos; positivity)] at hk
    have h2 : (2 : ℝ) ^ (4 / p + 1) * ((2 : ℝ) ^ (-(k₀ : ℤ))) ^ 2 * ‖ψ‖ ^ 2 /
        (4 * |M 0 1| * lcwtWaveletConst M ψ) = K * ((4 : ℝ)⁻¹ ^ k₀) := by
      rw [show (((2 : ℝ) ^ (-(k₀ : ℤ))) ^ 2) = (4 : ℝ)⁻¹ ^ k₀ by
        rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k₀ 2, pow_mul,
          show ((2 : ℝ) ^ 2) = 4 by norm_num, inv_pow]]; dsimp only [K]; ring
    linarith [hP.2]
  have hempty : P (-(k₀ : ℤ)) = ∅ :=
    (Set.ncard_eq_zero hP.1).mp (Nat.lt_one_iff.mp (by exact_mod_cast hbound))
  have hnot : n ∉ P (-(k₀ : ℤ)) := by rw [hempty]; exact Set.notMem_empty n
  exact le_of_lt (not_le.mp hnot)

/-- Lemma 5.1 (`\label{P3lemma5.2}`): for any orthonormal sequence `{φ_n}` in `L²(ℝ)` and `p > 0`,
there exists `m₀ : ℤ` such that `2^{m₀} ≤ ρ_p(W^M_ψ(φ_n / √(2π |B| C_{ψ, M})))` whenever the
dispersion is finite. -/
theorem exists_two_zpow_le_lcwtDispersion {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {φ : ℕ → L2R} (hφ : Orthonormal ℂ φ) {p : ℝ} (hp : 0 < p) :
    ∃ m₀ : ℤ, ∀ n : ℕ, HasFiniteLCWTDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) →
      (2 : ℝ) ^ m₀ ≤ lcwtDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) := by
  obtain ⟨m₀, hm₀⟩ := exists_two_zpow_le_lcwtEDispersion hB hψ hφ hp
  refine ⟨m₀, fun n hfin ↦ ?_⟩
  have h1 := hm₀ n; rw [lcwtEDispersion_eq_ofReal_lcwtDispersion hp.le hfin] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (lcwtDispersion_nonneg p _)).mp h1

/-- Theorem 5.4 (`ℝ≥0∞` form of Shapiro's dispersion theorem): for any orthonormal sequence `{φ_n}`
in `L²(ℝ)`, `p > 0`, and nonempty finite `Λ ⊂ ℕ`,
`(Card(Λ)^{p/2 + 1} / 2^{p + 1}) (3 |B| C_{ψ, M} / (2^{4/p + 2} ‖ψ‖²))^{p/2} ≤ ∑_{n ∈ Λ} ρ_p^p`. -/
theorem shapiro_dispersion_lcwt_edispersion {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {φ : ℕ → L2R} (hφ : Orthonormal ℂ φ) {p : ℝ} (hp : 0 < p)
    {Λ : Finset ℕ} (hΛ : Λ.Nonempty) :
    ENNReal.ofReal ((Λ.card : ℝ) ^ (p / 2 + 1) / (2 : ℝ) ^ (p + 1) *
        (3 * |M 0 1| * lcwtWaveletConst M ψ / ((2 : ℝ) ^ (4 / p + 2) * ‖ψ‖ ^ 2)) ^ (p / 2)) ≤
      ∑ n ∈ Λ, lcwtEDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ^ p := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_two_zpow_le_lcwtEDispersion hB hψ hφ hp
  have hψ_sq : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ.ne_zero)
  have h3c_pos : 0 < 3 * |M 0 1| * lcwtWaveletConst M ψ := by
    have := hψ.waveletConst_pos; positivity
  set C := (2 : ℝ) ^ (4 / p + 2) * ‖ψ‖ ^ 2 / (3 * |M 0 1| * lcwtWaveletConst M ψ)
  have hC_pos : 0 < C := div_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hψ_sq) h3c_pos
  have hC_inv : C⁻¹ = 3 * |M 0 1| * lcwtWaveletConst M ψ / ((2 : ℝ) ^ (4 / p + 2) * ‖ψ‖ ^ 2) := by
    dsimp only [C]; rw [inv_div]
  set N : ℝ := (Λ.card : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hΛ.card_pos
  let Q : ℤ → Set ℕ := fun k ↦
    {n : ℕ | lcwtEDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ≤ ENNReal.ofReal ((2 : ℝ) ^ k)}
  have hQ_bound : ∀ k : ℤ,
      (Q k).Finite ∧ ((Q k).ncard : ℝ) ≤ (C / 2) * (2 : ℝ) ^ (2 * k) := fun k ↦ by
    have hcor := finite_and_ncard_le_of_lcwtEDispersion_le hB hψ hp
      (zpow_pos zero_lt_two k) hφ (Λ := Q k) (fun _ hk ↦ hk)
    refine ⟨hcor.1, hcor.2.trans ?_⟩
    rw [show ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) by
        rw [← zpow_natCast ((2 : ℝ) ^ k) 2, ← zpow_mul, mul_comm]; norm_num,
      show C / 2 = (2 : ℝ) ^ (4 / p + 1) * ‖ψ‖ ^ 2 / (3 * |M 0 1| * lcwtWaveletConst M ψ) by
        dsimp only [C]; rw [show 4 / p + 2 = (4 / p + 1) + 1 by ring, Real.rpow_add zero_lt_two,
          Real.rpow_one]; ring,
      div_mul_eq_mul_div, mul_right_comm ((2 : ℝ) ^ (4 / p + 1)) ((2 : ℝ) ^ (2 * k)) (‖ψ‖ ^ 2)]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hψ_sq.le)
        (zpow_nonneg zero_le_two _)) h3c_pos (by linarith)
  have hsplit_N : N ^ (p / 2 + 1) * C⁻¹ ^ (p / 2) = N * (N / C) ^ (p / 2) := by
    rw [add_comm (p / 2) 1, Real.rpow_add hN_pos, Real.rpow_one, mul_assoc,
      ← Real.mul_rpow hN_pos.le (inv_nonneg.mpr hC_pos.le), ← div_eq_mul_inv]
  by_cases hcase : C * (2 : ℝ) ^ (2 * (m₀ + 1)) < N
  · have hlog2_pos : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos one_lt_two)
    set k : ℤ := ⌈Real.log (N / C) / (2 * Real.log 2)⌉
    have hexp_low : (2 : ℝ) ^ (2 * (k - 1)) < N / C := by
      have hk_low : (k : ℝ) - 1 < Real.log (N / C) / (2 * Real.log 2) := by
        linarith [Int.ceil_lt_add_one (Real.log (N / C) / (2 * Real.log 2))]
      have h1 := (lt_div_iff₀ hlog2_pos).mp hk_low
      have hmul : Real.log 2 * ((2 * (k - 1) : ℤ) : ℝ) < Real.log (N / C) := by
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_ofNat]; linarith
      have hexp := Real.exp_lt_exp.mpr hmul
      rwa [Real.exp_log (div_pos hN_pos hC_pos), ← Real.rpow_def_of_pos zero_lt_two,
        Real.rpow_intCast] at hexp
    have hexp_high : N / C ≤ (2 : ℝ) ^ (2 * k) := by
      have h1 := (div_le_iff₀ hlog2_pos).mp (Int.le_ceil (Real.log (N / C) / (2 * Real.log 2)))
      have hmul : Real.log (N / C) ≤ Real.log 2 * ((2 * k : ℤ) : ℝ) := by
        simp only [Int.cast_mul, Int.cast_ofNat]; linarith
      have hexp := Real.exp_le_exp.mpr hmul
      rwa [Real.exp_log (div_pos hN_pos hC_pos), ← Real.rpow_def_of_pos zero_lt_two,
        Real.rpow_intCast] at hexp
    let Λ₁ : Finset ℕ := Λ.filter (fun n : ℕ ↦ n ∉ Q (k - 1))
    let Λ₂ : Finset ℕ := Λ.filter (fun n : ℕ ↦ n ∈ Q (k - 1))
    have hΛ₂_le : (Λ₂.card : ℝ) ≤ N / 2 := by
      have hnc : (Λ₂.card : ℝ) ≤ ((Q (k - 1)).ncard : ℝ) := by
        rw [← Set.ncard_coe_finset Λ₂]
        exact Nat.cast_le.mpr
          (Set.ncard_le_ncard (fun n hn ↦ (Finset.mem_filter.mp hn).2) (hQ_bound (k - 1)).1)
      have hNC_low : C * (2 : ℝ) ^ (2 * (k - 1)) < N := (lt_div_iff₀' hC_pos).mp hexp_low
      linarith [(hQ_bound (k - 1)).2]
    have hΛ₁_ge : N / 2 ≤ (Λ₁.card : ℝ) := by
      have hcard_sum : Λ₁.card + Λ₂.card = Λ.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
        congr 1; ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hcast : (Λ₁.card : ℝ) + (Λ₂.card : ℝ) = N := by dsimp only [N]; exact_mod_cast hcard_sum
      linarith
    have hsum_ge :
        ENNReal.ofReal ((Λ₁.card : ℝ) * ((2 : ℝ) ^ (k - 1)) ^ p) ≤
          ∑ n ∈ Λ, lcwtEDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ^ p := by
      refine le_trans ?_
        (Finset.sum_le_sum_of_subset (Finset.filter_subset (fun n : ℕ ↦ n ∉ Q (k - 1)) Λ))
      rw [← nsmul_eq_mul, ENNReal.ofReal_nsmul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (zpow_nonneg zero_le_two _) hp.le]
      exact ENNReal.rpow_le_rpow (le_of_lt (not_le.mp (Finset.mem_filter.mp hn).2)) hp.le
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsum_ge
    rw [← hC_inv]
    have hrpow_N : (N / C) ^ (p / 2) ≤ (2 : ℝ) ^ ((k : ℝ) * p) := by
      have h1 := Real.rpow_le_rpow (by positivity) hexp_high (by positivity : 0 ≤ p / 2)
      rw [← Real.rpow_intCast (2 : ℝ) (2 * k), ← Real.rpow_mul zero_le_two,
        show ((2 * k : ℤ) : ℝ) * (p / 2) = (k : ℝ) * p by
          simp only [Int.cast_mul, Int.cast_ofNat]; ring] at h1
      exact h1
    have hrpow_km1 : ((2 : ℝ) ^ (k - 1)) ^ p = (2 : ℝ) ^ ((k : ℝ) * p) / (2 : ℝ) ^ p := by
      rw [← Real.rpow_intCast (2 : ℝ) (k - 1), ← Real.rpow_mul zero_le_two,
        show ((k - 1 : ℤ) : ℝ) * p = (k : ℝ) * p - p by
          simp only [Int.cast_sub, Int.cast_one]; ring,
        Real.rpow_sub zero_lt_two]
    calc N ^ (p / 2 + 1) / (2 : ℝ) ^ (p + 1) * C⁻¹ ^ (p / 2)
        = (N * (N / C) ^ (p / 2)) / (2 : ℝ) ^ (p + 1) := by rw [← hsplit_N]; ring
      _ ≤ (N * (2 : ℝ) ^ ((k : ℝ) * p)) / (2 : ℝ) ^ (p + 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_N hN_pos.le) (by positivity)
      _ = (N / 2) * ((2 : ℝ) ^ (k - 1)) ^ p := by
          rw [hrpow_km1, Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      _ ≤ (Λ₁.card : ℝ) * ((2 : ℝ) ^ (k - 1)) ^ p :=
          mul_le_mul_of_nonneg_right hΛ₁_ge (by positivity)
  · push Not at hcase
    have hsum_ge :
        ENNReal.ofReal (N * ((2 : ℝ) ^ m₀) ^ p) ≤
          ∑ n ∈ Λ, lcwtEDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ^ p := by
      dsimp only [N]; rw [← nsmul_eq_mul, ENNReal.ofReal_nsmul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (zpow_nonneg zero_le_two _) hp.le]
      exact ENNReal.rpow_le_rpow (hm₀ n) hp.le
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hsum_ge
    rw [← hC_inv]
    have hrpow_N : (N / C) ^ (p / 2) ≤ ((2 : ℝ) ^ m₀) ^ p * (2 : ℝ) ^ p := by
      have h1 := Real.rpow_le_rpow (by positivity) ((div_le_iff₀' hC_pos).mpr hcase)
        (by positivity : 0 ≤ p / 2)
      rw [← Real.rpow_intCast (2 : ℝ) (2 * (m₀ + 1)), ← Real.rpow_mul zero_le_two,
        show ((2 * (m₀ + 1) : ℤ) : ℝ) * (p / 2) = (m₀ : ℝ) * p + p by
          simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat]; ring,
        Real.rpow_add zero_lt_two, Real.rpow_mul zero_le_two, Real.rpow_intCast] at h1
      exact h1
    have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p + 1) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]; linarith [Real.rpow_pos_of_pos zero_lt_two p]
    calc N ^ (p / 2 + 1) / (2 : ℝ) ^ (p + 1) * C⁻¹ ^ (p / 2)
        ≤ N ^ (p / 2 + 1) / (2 : ℝ) ^ p * C⁻¹ ^ (p / 2) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) h2p) (by positivity)
      _ = N * ((N / C) ^ (p / 2) / (2 : ℝ) ^ p) := by
          rw [div_mul_eq_mul_div, hsplit_N, mul_div_assoc]
      _ ≤ N * (((2 : ℝ) ^ m₀) ^ p * (2 : ℝ) ^ p / (2 : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hrpow_N (by positivity)) hN_pos.le
      _ = N * ((2 : ℝ) ^ m₀) ^ p := by
          rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos zero_lt_two p).ne']

/-- Theorem 5.4 (Shapiro's dispersion theorem): for any orthonormal sequence `{φ_n}` in `L²(ℝ)`,
`p > 0`, and nonempty finite `Λ ⊂ ℕ`,
`(Card(Λ)^{p/2 + 1} / 2^{p + 1}) (3 |B| C_{ψ, M} / (2^{4/p + 2} ‖ψ‖²))^{p/2} ≤ ∑_{n ∈ Λ} ρ_p^p`. -/
theorem shapiro_dispersion_lcwt {M : SL(2, ℝ)} (hB : M 0 1 ≠ 0) {ψ : L2R}
    (hψ : IsAdmissibleLCWavelet M ψ) {φ : ℕ → L2R} (hφ : Orthonormal ℂ φ) {p : ℝ} (hp : 0 < p)
    {Λ : Finset ℕ} (hΛ : Λ.Nonempty)
    (hdisp : ∀ n ∈ Λ, HasFiniteLCWTDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ)) :
    (Λ.card : ℝ) ^ (p / 2 + 1) / (2 : ℝ) ^ (p + 1) *
        (3 * |M 0 1| * lcwtWaveletConst M ψ / ((2 : ℝ) ^ (4 / p + 2) * ‖ψ‖ ^ 2)) ^ (p / 2) ≤
      ∑ n ∈ Λ, lcwtDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ^ p := by
  have h := shapiro_dispersion_lcwt_edispersion hB hψ hφ hp hΛ
  rw [show (∑ n ∈ Λ, lcwtEDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ^ p) =
      ENNReal.ofReal (∑ n ∈ Λ, lcwtDispersion p (lcwtNormed M ψ (φ n) : ℝ × ℝ → ℂ) ^ p) by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ Real.rpow_nonneg (lcwtDispersion_nonneg p _) p]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [lcwtEDispersion_eq_ofReal_lcwtDispersion hp.le (hdisp n hn),
      ENNReal.ofReal_rpow_of_nonneg (lcwtDispersion_nonneg p _) hp.le]] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (lcwtDispersion_nonneg p _) p)).mp h

end ShapiroDispersion

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section NonVacuity

/-- Concrete orthonormal sequence `n ↦ 𝟙_{(n, n + 1)}` in `L²(ℝ)`. -/
def canonicalIndicatorONS (n : ℕ) : L2R :=
  indicatorConstLp 2 (measurableSet_Ioo (a := (n : ℝ)) (b := (n : ℝ) + 1))
    (by simp [Real.volume_Ioo]) (1 : ℂ)

/-- Orthonormality of `canonicalIndicatorONS` in `L²(ℝ)`. -/
theorem orthonormal_canonicalIndicatorONS : Orthonormal ℂ canonicalIndicatorONS := by
  rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
  have hcoe : ∀ k : ℕ, (canonicalIndicatorONS k : ℝ → ℂ) =ᵐ[volume]
      (Set.Ioo (k : ℝ) ((k : ℝ) + 1)).indicator fun _ : ℝ ↦ (1 : ℂ) := fun k ↦
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo (a := (k : ℝ)) (b := (k : ℝ) + 1))
      (hμs := by simp [Real.volume_Ioo]) (c := (1 : ℂ))
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    have hcongr : (fun x : ℝ ↦ inner ℂ ((canonicalIndicatorONS m : ℝ → ℂ) x)
        ((canonicalIndicatorONS m : ℝ → ℂ) x)) =ᵐ[volume]
        (Set.Ioo (m : ℝ) ((m : ℝ) + 1)).indicator fun _ : ℝ ↦ (1 : ℂ) := by
      filter_upwards [hcoe m] with x hx
      rw [hx]; by_cases hxI : x ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1) <;> simp [hxI]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo, setIntegral_const,
      Real.volume_real_Ioo_of_le (by linarith)]; simp
  · simp only [hmn, ↓reduceIte]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hcoe m, hcoe n] with x hxm hxn
    rw [hxm, hxn]; by_cases h1 : x ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1)
    · by_cases h2 : x ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1)
      · exfalso; rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [h1.2, h2.1]
        · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [h2.2, h1.1]
      · simp [h1, h2]
    · simp [h1]

/-- Concrete instantiation of Theorem 5.1 on `canonicalSL2Matrix` and
`canonicalLCWavelet canonicalSL2Matrix`. -/
theorem canonical_lcwt_compl_energy_ge (f : L2R) :
    let M := canonicalSL2Matrix
    let ψ := canonicalLCWavelet M
    let s := (‖ψ‖ + 1)⁻¹
    Real.sqrt (2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ -
        (lcwtMeasure (lcwtHalfDisk s)).toReal * ‖ψ‖ ^ 2) * ‖f‖ ≤
      ‖lcwtCutoffCLM (measurableSet_lcwtHalfDisk s).compl (lcwtLp M ψ f)‖ := by
  dsimp only; set M := canonicalSL2Matrix; set ψ := canonicalLCWavelet M; set s := (‖ψ‖ + 1)⁻¹
  have hs : 0 < s := inv_pos.mpr (by positivity)
  have hmeas : lcwtMeasure (lcwtHalfDisk s) = ENNReal.ofReal (Real.pi * s ^ 2 / 2) :=
    lcwtMeasure_lcwtHalfDisk hs.le
  have hfin : lcwtMeasure (lcwtHalfDisk s) ≠ ⊤ := by rw [hmeas]; exact ENNReal.ofReal_ne_top
  have hsmall : (lcwtMeasure (lcwtHalfDisk s)).toReal * ‖ψ‖ ^ 2 <
      2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ := by
    rw [hmeas, ENNReal.toReal_ofReal (by positivity),
      show 2 * Real.pi * |M 0 1| * lcwtWaveletConst M ψ = Real.pi by
        simp only [M, ψ, canonicalSL2Matrix_zero_one, abs_one, lcwtWaveletConst_canonicalLCWavelet]
        ring]
    have hratio : s ^ 2 * ‖ψ‖ ^ 2 < 1 := by
      have h1 : 0 ≤ s * ‖ψ‖ := by positivity
      have h2 : s * ‖ψ‖ < 1 := by dsimp only [s]; rw [inv_mul_lt_iff₀ (by positivity)]; linarith
      nlinarith
    nlinarith [Real.pi_pos]
  exact lcwt_compl_energy_ge_of_measure_lt canonicalSL2Matrix_zero_one_ne_zero
    (isAdmissibleLCWavelet_canonicalLCWavelet M) (measurableSet_lcwtHalfDisk s) hfin hsmall f

/-- Concrete instantiation of Theorem 5.4 on `canonicalSL2Matrix`,
`canonicalLCWavelet canonicalSL2Matrix`, `canonicalIndicatorONS`, and `Λ = {0}`. -/
theorem canonical_shapiro_dispersion_edispersion {p : ℝ} (hp : 0 < p) :
    let M := canonicalSL2Matrix
    let ψ := canonicalLCWavelet M
    ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ (p + 1) *
        (3 * |M 0 1| * lcwtWaveletConst M ψ / ((2 : ℝ) ^ (4 / p + 2) * ‖ψ‖ ^ 2)) ^ (p / 2)) ≤
      lcwtEDispersion p (lcwtNormed M ψ (canonicalIndicatorONS 0) : ℝ × ℝ → ℂ) ^ p := by
  dsimp only
  simpa using shapiro_dispersion_lcwt_edispersion canonicalSL2Matrix_zero_one_ne_zero
    (isAdmissibleLCWavelet_canonicalLCWavelet canonicalSL2Matrix)
    orthonormal_canonicalIndicatorONS hp (Λ := {0}) (Finset.singleton_nonempty 0)

end NonVacuity

end Papers.arxiv_2202_12244

end
