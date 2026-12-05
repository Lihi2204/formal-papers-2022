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

public import Papers.arxiv_2201_00580.WaveEnergy

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Input-Output Map, Admissible Set, Adjoint System, and Sensitivity Estimates

Defines the affine input-output operator `\Psi` and its linear part `psiLin` (`\eqref{2eq2.3}`),
proves compactness of `\Psi` via one-dimensional Rellich--Kondrachov compactness, defines the closed
convex bounded admissible set `\mathcal{U}_{\mathrm{ad}}`, the cost functional `\mathcal{J}`
(`\eqref{neq2.6}`) and Tikhonov functional `\mathcal{J}_\varepsilon`, the backward adjoint system
`\eqref{eq3.6}`, Lemma `2prop2.6` (`\eqref{equ3.5}`), and Lemma `lemma3.2` (`\eqref{equ3.13}`).

## Main declarations

* `Papers.arxiv_2201_00580.psiLin`, `Papers.arxiv_2201_00580.psiFull`: linear and full
  input-output operators `\Psi \colon \mathbb{L}^2_T \to \mathbb{L}^2`.
* `Papers.arxiv_2201_00580.isCompactOperator_psiLin`,
  `Papers.arxiv_2201_00580.isCompactOperator_psiFull`: compactness of `\Psi`.
* `Papers.arxiv_2201_00580.admissibleSet`, `Papers.arxiv_2201_00580.isClosed_admissibleSet`,
  `Papers.arxiv_2201_00580.convex_admissibleSet`,
  `Papers.arxiv_2201_00580.isBounded_admissibleSet`: closed convex bounded admissible set.
* `Papers.arxiv_2201_00580.costJ`, `Papers.arxiv_2201_00580.costJEps`: cost and Tikhonov
  functionals.
* `Papers.arxiv_2201_00580.adjointState`, `Papers.arxiv_2201_00580.adjointControl`: backward
  mild solution of `\eqref{eq3.6}` and its `\mathbb{L}^2_T` trace-bulk representative.
* `Papers.arxiv_2201_00580.costJ_add_sub_eq_inner_adjoint`: Lemma `2prop2.6` (`\eqref{equ3.5}`).
* `Papers.arxiv_2201_00580.norm_psiLin_sq_le`: Lemma `lemma3.2` (`\eqref{equ3.13}`).

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec3`, L134–L333):
  input-output map `\eqref{2eq2.3}`, `\mathcal{U}_{\mathrm{ad}}`, `\mathcal{J}`,
  `\mathcal{J}_\varepsilon`, sensitivity `\eqref{eq3.4}`, adjoint `\eqref{eq3.6}`,
  Lemma `2prop2.6` (`\eqref{equ3.5}`), and Lemma `lemma3.2` (`\eqref{equ3.13}`).

## Formalization Notes

* In Lemma `lemma3.2` (`L285`–`L302`), the paper divides by `\mathcal{L}(t)` without excluding
  `\mathcal{L}(t) = 0`; the proof here uses `\sqrt{\mathcal{L}^2(t) + \eta^2}` (`\eta > 0`) on
  dense `C^1` forcing and lets `\eta \to 0^+`.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2201_00580

open TauCeti TauCeti.Semigroups SemigroupTheory

/-! ### 1. Input-output operator `Ψ` and its compactness -/

/-- Linear part `W ↦ hEnFst (waveMildState hl 0 (forceHEn hl W) T)` into `ℍ¹`. -/
def psiH1Lin {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) : L2TSpace T l →L[ℝ] H1Space hl :=
  LinearMap.mkContinuous
    { toFun := fun W ↦ hEnFst (waveMildState hl 0 (forceHEn hl W) T)
      map_add' := fun W₁ W₂ ↦ by
        have h1 := integrableOn_Ioc_forceHEn (T := T) hl W₁
        have h2 := integrableOn_Ioc_forceHEn (T := T) hl W₂
        have hae : forceHEn hl (W₁ + W₂) =ᵐ[volume.restrict (Ioo 0 T)]
            forceHEn hl W₁ + forceHEn hl W₂ := forceHEn_add_ae hl W₁ W₂
        rw [waveMildState_congr_ae hl 0 hae (right_mem_Icc.mpr hT)]
        have hadd := waveMildState_add hl h1 h2 (right_mem_Icc.mpr hT) (Y₀₁ := 0) (Y₀₂ := 0)
        rw [zero_add] at hadd
        rw [hadd, hEnFst_add]
      map_smul' := fun c W ↦ by
        have hae : forceHEn hl (c • W) =ᵐ[volume.restrict (Ioo 0 T)]
            c • forceHEn hl W := forceHEn_smul_ae hl c W
        rw [waveMildState_congr_ae hl 0 hae (right_mem_Icc.mpr hT)]
        have hsm := waveMildState_smul hl c 0 (forceHEn hl W) T
        rw [smul_zero] at hsm
        rw [hsm, hEnFst_smul, RingHom.id_apply] }
    (Real.exp T * Real.sqrt T) fun W ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hfst : ‖hEnFst (waveMildState hl 0 (forceHEn hl W) T)‖ ≤
          ‖waveMildState hl 0 (forceHEn hl W) T‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hEn_norm_sq_eq]
        linarith [sq_nonneg ‖hEnSnd (waveMildState hl 0 (forceHEn hl W) T)‖]
      have hle := norm_waveMildState_le hl (0 : HEn hl) W (right_mem_Icc.mpr hT)
      rw [norm_zero, mul_zero, zero_add] at hle
      exact hfst.trans hle

@[simp]
theorem psiH1Lin_apply {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (W : L2TSpace T l) :
    psiH1Lin hT hl W = hEnFst (waveMildState hl 0 (forceHEn hl W) T) := by
  rw [psiH1Lin, LinearMap.mkContinuous_apply]; rfl

/-- Linear input-output operator `Ψ_lin : 𝕃²_T →L[ℝ] 𝕃²` corresponding to zero initial data. -/
def psiLin {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) : L2TSpace T l →L[ℝ] L2Space l :=
  (h1ToL2L hl).comp (psiH1Lin hT hl)

@[simp]
theorem psiLin_apply {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (W : L2TSpace T l) :
    psiLin hT hl W = h1ToL2L hl (hEnFst (waveMildState hl 0 (forceHEn hl W) T)) := by
  rw [psiLin, ContinuousLinearMap.comp_apply, psiH1Lin_apply]

/-- Full affine input-output operator `Ψ(W) = Y(T, ·, W) ∈ 𝕃²` with initial state `Y₀ ∈ ℋ_{en}`. -/
def psiFull (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (W : L2TSpace T l) : L2Space l :=
  h1ToL2L hl (hEnFst (waveMildState hl Y₀ (forceHEn hl W) T))

theorem psiFull_def (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (W : L2TSpace T l) :
    psiFull T hl Y₀ W = h1ToL2L hl (hEnFst (waveMildState hl Y₀ (forceHEn hl W) T)) := by
  rw [psiFull]

theorem psiFull_eq_add_psiLin {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (W : L2TSpace T l) :
    psiFull T hl Y₀ W = h1ToL2L hl (hEnFst (waveGroup hl T Y₀)) + psiLin hT hl W := by
  have hi0 : IntegrableOn (0 : ℝ → HEn hl) (Ioc 0 T) volume := integrableOn_zero
  have hiW : IntegrableOn (forceHEn hl W) (Ioc 0 T) volume := integrableOn_Ioc_forceHEn hl W
  have hadd := waveMildState_add hl hi0 hiW (right_mem_Icc.mpr hT) (Y₀₁ := Y₀) (Y₀₂ := 0)
  rw [add_zero, zero_add] at hadd
  have h0 : waveMildState hl Y₀ 0 T = waveGroup hl T Y₀ := by
    rw [waveMildState_eq_duhamel, StronglyContinuousSemigroup.duhamel_apply]
    simp [(waveGroup hl).toSemigroup_realOperator_of_nonneg hT]
  rw [psiFull, hadd, h0, hEnFst_add, map_add, psiLin_apply]

theorem psiFull_sub_eq_psiLin {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (W₁ W₂ : L2TSpace T l) :
    psiFull T hl Y₀ W₁ - psiFull T hl Y₀ W₂ = psiLin hT hl (W₁ - W₂) := by
  rw [psiFull_eq_add_psiLin hT hl Y₀ W₁, psiFull_eq_add_psiLin hT hl Y₀ W₂,
    add_sub_add_left_eq_sub, ← map_sub]

theorem psiFull_add_sub_eq_psiLin {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (W δW : L2TSpace T l) :
    psiFull T hl Y₀ (W + δW) - psiFull T hl Y₀ W = psiLin hT hl δW := by
  rw [psiFull_sub_eq_psiLin hT hl Y₀ (W + δW) W, add_sub_cancel_left]

theorem continuous_psiFull {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) :
    Continuous (psiFull T hl Y₀) := by
  have heq : psiFull T hl Y₀ = fun W ↦
      h1ToL2L hl (hEnFst (waveGroup hl T Y₀)) + psiLin hT hl W :=
    funext (psiFull_eq_add_psiLin hT hl Y₀)
  rw [heq]
  exact continuous_const.add (psiLin hT hl).continuous

private def bulkToL2CLM (l : ℝ) : SpatialL2 l →L[ℝ] L2Space l :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ mkL2 y 0 0
      map_add' := fun y₁ y₂ ↦ by apply l2Space_ext <;> simp
      map_smul' := fun c y ↦ by apply l2Space_ext <;> simp }
    1 fun y ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, ← Real.sqrt_sq (norm_nonneg (mkL2 y 0 0)), l2Space_norm_sq_eq]
      simp [Real.sqrt_sq (norm_nonneg y)]

private def bdryToL2CLM (l : ℝ) : ℝ × ℝ →L[ℝ] L2Space l :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ mkL2 0 p.1 p.2
      map_add' := fun p₁ p₂ ↦ by apply l2Space_ext <;> simp
      map_smul' := fun c p ↦ by apply l2Space_ext <;> simp }
    2 fun p ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Real.sqrt_sq (norm_nonneg (mkL2 (0 : SpatialL2 l) p.1 p.2)), l2Space_norm_sq_eq]
      simp only [l2Bulk_mkL2, norm_zero, zero_pow two_ne_zero, zero_add, l2Left_mkL2,
        l2Right_mkL2, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 : |p.1| ≤ ‖p‖ := le_max_left _ _
      have h2 : |p.2| ≤ ‖p‖ := le_max_right _ _
      have h1sq : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.1) h1 2
      have h2sq : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p.2) h2 2
      linarith [sq_nonneg ‖p‖]

/-- Rellich--Kondrachov compactness of the canonical inclusion `ℍ¹ →L[ℝ] 𝕃²`. -/
theorem isCompactOperator_h1ToL2L {l : ℝ} (hl : 0 < l) : IsCompactOperator (h1ToL2L hl) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hc1 : IsCompactOperator
      ((bulkToL2CLM l).comp (W1p.valueL.comp (h1ToW1pL hl))) := by
    have hv : IsCompactOperator (W1p.valueL (mu := volume) (Omega := spatialOpens l) (p := 2)) :=
      W1p.isCompactOperator_valueL_interval (by norm_num) hl
    exact (hv.comp_clm (h1ToW1pL hl)).clm_comp (bulkToL2CLM l)
  have hc2 : IsCompactOperator
      ((bdryToL2CLM l).comp ((W1p.intervalTraceL hl).comp (h1ToW1pL hl))) :=
    (isCompactOperator_of_locallyCompactSpace_dom
      ((W1p.intervalTraceL hl).comp (h1ToW1pL hl))).clm_comp (bdryToL2CLM l)
  have hsum : (h1ToL2L hl : H1Space hl → L2Space l) =
      ⇑((bulkToL2CLM l).comp (W1p.valueL.comp (h1ToW1pL hl))) +
        ⇑((bdryToL2CLM l).comp ((W1p.intervalTraceL hl).comp (h1ToW1pL hl))) := by
    funext u
    dsimp only [Pi.add_apply, ContinuousLinearMap.comp_apply, bulkToL2CLM, bdryToL2CLM,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    apply l2Space_ext
    · rw [l2Bulk_h1ToL2L, l2Bulk_add, l2Bulk_mkL2, l2Bulk_mkL2, add_zero, W1p.valueL_apply]
    · simp [h1Left_eq]
    · simp [h1Right_eq]
  rw [hsum]
  exact hc1.add hc2

/-- Compactness of the linear input-output operator `psiLin`. -/
theorem isCompactOperator_psiLin {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) :
    IsCompactOperator (psiLin hT hl) :=
  (isCompactOperator_h1ToL2L hl).comp_clm (psiH1Lin hT hl)

/-- Compactness of the affine input-output operator `Ψ = psiFull`
(ill-posedness of `\eqref{2eq2.3}`). -/
theorem isCompactOperator_psiFull {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) :
    IsCompactOperator (psiFull T hl Y₀) := by
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  have hlin := (isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image
    (psiLin hT hl)).1 (isCompactOperator_psiLin hT hl)
  obtain ⟨V, hV, hK⟩ := hlin
  refine ⟨V, hV, ?_⟩
  let c : L2Space l := h1ToL2L hl (hEnFst (waveGroup hl T Y₀))
  have himg : psiFull T hl Y₀ '' V = (fun y ↦ c + y) '' (psiLin hT hl '' V) := by
    ext z
    simp only [Set.mem_image, psiFull_eq_add_psiLin hT hl Y₀]
    constructor
    · rintro ⟨W, hW, rfl⟩
      exact ⟨psiLin hT hl W, ⟨W, hW, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      exact ⟨W, hW, rfl⟩
  rw [himg]
  have hcl : closure ((fun y ↦ c + y) '' (psiLin hT hl '' V)) =
      (fun y ↦ c + y) '' closure (psiLin hT hl '' V) :=
    (Homeomorph.addLeft c).isClosedEmbedding.closure_image_eq _
  rw [hcl]
  exact hK.image (continuous_const.add continuous_id)

/-! ### 2. Admissible set `𝒰_ad` and cost functionals `𝒥`, `𝒥_ε` -/

/-- Set of admissible source controls
`\mathcal{U}_{\mathrm{ad}} = \{(F, G) \in \mathbb{L}^2_T : F_* \le F \le F^*,
G_* \le G \le G^*\}`. -/
def admissibleSet (T l Fmin Fmax Gmin Gmax : ℝ) : Set (L2TSpace T l) :=
  {W | (∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))),
          Fmin ≤ l2TFst W p ∧ l2TFst W p ≤ Fmax) ∧
       (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          Gmin ≤ l2TSnd W t ∧ l2TSnd W t ≤ Gmax)}

theorem mem_admissibleSet_iff {T l Fmin Fmax Gmin Gmax : ℝ} {W : L2TSpace T l} :
    W ∈ admissibleSet T l Fmin Fmax Gmin Gmax ↔
      (∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))),
        Fmin ≤ l2TFst W p ∧ l2TFst W p ≤ Fmax) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        Gmin ≤ l2TSnd W t ∧ l2TSnd W t ≤ Gmax) := Iff.rfl

private lemma isFiniteMeasure_Ioo_ca (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

theorem nonempty_admissibleSet {T l Fmin Fmax Gmin Gmax : ℝ}
    (hF : Fmin ≤ Fmax) (hG : Gmin ≤ Gmax) :
    (admissibleSet T l Fmin Fmax Gmin Gmax).Nonempty := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo_ca 0 T
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo_ca 0 l
  have hF_mem : MemLp (fun _ : ℝ × ℝ ↦ Fmin) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))) := memLp_const Fmin
  have hG_mem : MemLp (fun _ : ℝ ↦ Gmin) 2 (volume.restrict (Ioo 0 T)) := memLp_const Gmin
  refine ⟨mkL2T (hF_mem.toLp _) (hG_mem.toLp _), ?_, ?_⟩
  · rw [l2TFst_mkL2T]
    filter_upwards [hF_mem.coeFn_toLp] with p hp
    rw [hp]; exact ⟨le_rfl, hF⟩
  · rw [l2TSnd_mkL2T]
    filter_upwards [hG_mem.coeFn_toLp] with t ht
    rw [ht]; exact ⟨le_rfl, hG⟩

theorem convex_admissibleSet (T l Fmin Fmax Gmin Gmax : ℝ) :
    Convex ℝ (admissibleSet T l Fmin Fmax Gmin Gmax) := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · have hadd := Lp.coeFn_add (a • l2TFst W₁) (b • l2TFst W₂)
    have hsm1 := Lp.coeFn_smul a (l2TFst W₁)
    have hsm2 := Lp.coeFn_smul b (l2TFst W₂)
    filter_upwards [hW₁.1, hW₂.1, hadd, hsm1, hsm2] with p hp1 hp2 ha12 hs1 hs2
    rw [l2TFst_add, l2TFst_smul, l2TFst_smul, ha12, Pi.add_apply, hs1, hs2,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc Fmin = a * Fmin + b * Fmin := by rw [← add_mul, hab, one_mul]
        _ ≤ a * l2TFst W₁ p + b * l2TFst W₂ p :=
            add_le_add (mul_le_mul_of_nonneg_left hp1.1 ha) (mul_le_mul_of_nonneg_left hp2.1 hb)
    · calc a * l2TFst W₁ p + b * l2TFst W₂ p
          ≤ a * Fmax + b * Fmax :=
            add_le_add (mul_le_mul_of_nonneg_left hp1.2 ha) (mul_le_mul_of_nonneg_left hp2.2 hb)
        _ = Fmax := by rw [← add_mul, hab, one_mul]
  · have hadd := Lp.coeFn_add (a • l2TSnd W₁) (b • l2TSnd W₂)
    have hsm1 := Lp.coeFn_smul a (l2TSnd W₁)
    have hsm2 := Lp.coeFn_smul b (l2TSnd W₂)
    filter_upwards [hW₁.2, hW₂.2, hadd, hsm1, hsm2] with t ht1 ht2 ha12 hs1 hs2
    rw [l2TSnd_add, l2TSnd_smul, l2TSnd_smul, ha12, Pi.add_apply, hs1, hs2,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc Gmin = a * Gmin + b * Gmin := by rw [← add_mul, hab, one_mul]
        _ ≤ a * l2TSnd W₁ t + b * l2TSnd W₂ t :=
            add_le_add (mul_le_mul_of_nonneg_left ht1.1 ha) (mul_le_mul_of_nonneg_left ht2.1 hb)
    · calc a * l2TSnd W₁ t + b * l2TSnd W₂ t
          ≤ a * Gmax + b * Gmax :=
            add_le_add (mul_le_mul_of_nonneg_left ht1.2 ha) (mul_le_mul_of_nonneg_left ht2.2 hb)
        _ = Gmax := by rw [← add_mul, hab, one_mul]

theorem isClosed_admissibleSet (T l Fmin Fmax Gmin Gmax : ℝ) :
    IsClosed (admissibleSet T l Fmin Fmax Gmin Gmax) := by
  rw [← isSeqClosed_iff_isClosed]
  intro Wₙ W hWₙ hlim
  have h1_lim : Tendsto (fun n ↦ l2TFst (Wₙ n)) atTop (𝓝 (l2TFst W)) := by
    rw [← l2TFstL_apply W]
    exact (((l2TFstL T l).continuous.tendsto W).comp hlim).congr fun n ↦ l2TFstL_apply (Wₙ n)
  have h2_lim : Tendsto (fun n ↦ l2TSnd (Wₙ n)) atTop (𝓝 (l2TSnd W)) := by
    rw [← l2TSndL_apply W]
    exact (((l2TSndL T l).continuous.tendsto W).comp hlim).congr fun n ↦ l2TSndL_apply (Wₙ n)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp h1_lim).exists_seq_tendsto_ae
  have h2_sub : Tendsto (fun k ↦ l2TSnd (Wₙ (φ k))) atTop (𝓝 (l2TSnd W)) :=
    h2_lim.comp hφ_mono.tendsto_atTop
  obtain ⟨ψ, _, hψ_ae⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp h2_sub).exists_seq_tendsto_ae
  have h1_all : ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))),
      ∀ k, Fmin ≤ l2TFst (Wₙ (φ k)) p ∧ l2TFst (Wₙ (φ k)) p ≤ Fmax :=
    ae_all_iff.mpr fun k ↦ (hWₙ (φ k)).1
  have h2_all : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ k, Gmin ≤ l2TSnd (Wₙ (φ (ψ k))) t ∧ l2TSnd (Wₙ (φ (ψ k))) t ≤ Gmax :=
    ae_all_iff.mpr fun k ↦ (hWₙ (φ (ψ k))).2
  refine ⟨?_, ?_⟩
  · filter_upwards [hφ_ae, h1_all] with p hp hpk
    exact isClosed_Icc.mem_of_tendsto hp (Eventually.of_forall hpk)
  · filter_upwards [hψ_ae, h2_all] with t ht htk
    exact isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall htk)

theorem isBounded_admissibleSet {T l Fmin Fmax Gmin Gmax : ℝ} (hT : 0 ≤ T) (hl : 0 ≤ l) :
    Bornology.IsBounded (admissibleSet T l Fmin Fmax Gmin Gmax) := by
  let M : ℝ := max |Fmin| |Fmax|
  let N : ℝ := max |Gmin| |Gmax|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hN : 0 ≤ N := le_max_of_le_left (abs_nonneg _)
  let R : ℝ := Real.sqrt (T * l * M ^ 2 + T * N ^ 2)
  refine (Metric.isBounded_iff_subset_closedBall (0 : L2TSpace T l)).mpr ⟨R, fun W hW ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo_ca 0 T
  have : IsFiniteMeasure (volume.restrict (Ioo 0 l)) := isFiniteMeasure_Ioo_ca 0 l
  let μ₁ := (volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 l))
  have hμ₁ : μ₁ Set.univ = ENNReal.ofReal (T * l) := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero,
      ← ENNReal.ofReal_mul hT]
  have h1 : ‖l2TFst W‖ ^ 2 ≤ T * l * M ^ 2 := by
    have hmem : MemLp (fun p ↦ l2TFst W p) 2 μ₁ := Lp.memLp (l2TFst W)
    have hbd : ∀ᵐ p ∂μ₁, ‖l2TFst W p‖ ≤ M := by
      filter_upwards [hW.1] with p hp
      rw [Real.norm_eq_abs, abs_le]
      have hM1 : -M ≤ Fmin := by
        have := le_max_left |Fmin| |Fmax|
        linarith [neg_abs_le Fmin]
      have hM2 : Fmax ≤ M := (le_abs_self Fmax).trans (le_max_right |Fmin| |Fmax|)
      exact ⟨hM1.trans hp.1, hp.2.trans hM2⟩
    have he := eLpNorm_le_of_ae_bound (p := 2) hmem.aestronglyMeasurable hbd
    have hr : μ₁ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal M ≠ ⊤ := by
      refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    have hle := ENNReal.toReal_mono hr he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hle
    have he_sq := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
    rw [hμ₁, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (mul_nonneg hT hl), mul_pow, ← one_div, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (mul_nonneg hT hl)] at he_sq
    rw [Lp.norm_def]
    simpa [mul_comm, mul_assoc, mul_left_comm] using he_sq
  have h2 : ‖l2TSnd W‖ ^ 2 ≤ T * N ^ 2 := by
    let μ₂ := volume.restrict (Ioo 0 T)
    have hμ₂ : μ₂ Set.univ = ENNReal.ofReal T := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    have hbd : ∀ᵐ t ∂μ₂, ‖l2TSnd W t‖ ≤ N := by
      filter_upwards [hW.2] with t ht
      rw [Real.norm_eq_abs, abs_le]
      have hN1 : -N ≤ Gmin := by
        have := le_max_left |Gmin| |Gmax|
        linarith [neg_abs_le Gmin]
      have hN2 : Gmax ≤ N := (le_abs_self Gmax).trans (le_max_right |Gmin| |Gmax|)
      exact ⟨hN1.trans ht.1, ht.2.trans hN2⟩
    have he := eLpNorm_le_of_ae_bound (p := 2) (Lp.memLp (l2TSnd W)).aestronglyMeasurable hbd
    have hr : μ₂ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal N ≠ ⊤ := by
      refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    have hle := ENNReal.toReal_mono hr he
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN] at hle
    have he_sq := pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
    rw [hμ₂, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT,
      mul_pow, ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt hT] at he_sq
    rw [Lp.norm_def]
    simpa [mul_comm] using he_sq
  rw [← Real.sqrt_sq (norm_nonneg W)]
  apply Real.sqrt_le_sqrt
  rw [l2TSpace_norm_sq_eq]
  linarith

/-- Output-least-squares cost functional `\mathcal{J}(W) = ½ ‖Y(T, ·, W) - Y_T^δ‖²_{𝕃²}`. -/
def costJ (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W : L2TSpace T l) : ℝ :=
  (1 / 2 : ℝ) * ‖psiFull T hl Y₀ W - YTd‖ ^ 2

theorem costJ_def (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W : L2TSpace T l) :
    costJ T hl Y₀ YTd W = (1 / 2 : ℝ) * ‖psiFull T hl Y₀ W - YTd‖ ^ 2 := by
  rw [costJ]

theorem costJ_nonneg (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W : L2TSpace T l) : 0 ≤ costJ T hl Y₀ YTd W := by
  rw [costJ_def]; positivity

theorem continuous_costJ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) : Continuous (costJ T hl Y₀ YTd) :=
  continuous_const.mul (((continuous_psiFull hT hl Y₀).sub continuous_const).norm.pow 2)

/-- Regularized Tikhonov functional
`\mathcal{J}_ε(W) = ½ ‖Y(T, ·, W) - Y_T^δ‖²_{𝕃²} + (ε/2) ‖W‖²_{𝕃²_T}`. -/
def costJEps (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (W : L2TSpace T l) : ℝ :=
  costJ T hl Y₀ YTd W + (ε / 2) * ‖W‖ ^ 2

theorem costJEps_def (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ)
    (W : L2TSpace T l) :
    costJEps T hl Y₀ YTd ε W = costJ T hl Y₀ YTd W + (ε / 2) * ‖W‖ ^ 2 := by
  rw [costJEps]

theorem continuous_costJEps {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) (ε : ℝ) : Continuous (costJEps T hl Y₀ YTd ε) :=
  (continuous_costJ hT hl Y₀ YTd).add (continuous_const.mul (continuous_norm.pow 2))

/-! ### 3. Adjoint system `\eqref{eq3.6}` and Lemma `2prop2.6` (`\eqref{equ3.5}`) -/

/-- Backward mild solution `Φ(t) = e^{(t - T)𝒜} (0, -(Y(T, ·, W) - Y_T^δ))` of the adjoint
system `\eqref{eq3.6}`. -/
def adjointState (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W : L2TSpace T l) (t : ℝ) : HEn hl :=
  waveGroup hl (t - T) (mkHEn 0 (-(psiFull T hl Y₀ W - YTd)))

theorem adjointState_def (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W : L2TSpace T l) (t : ℝ) :
    adjointState T hl Y₀ YTd W t =
      waveGroup hl (t - T) (mkHEn 0 (-(psiFull T hl Y₀ W - YTd))) := by
  rw [adjointState]

@[simp]
theorem adjointState_terminal (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W : L2TSpace T l) :
    adjointState T hl Y₀ YTd W T = mkHEn 0 (-(psiFull T hl Y₀ W - YTd)) := by
  rw [adjointState, sub_self, (waveGroup hl).map_zero_apply]

theorem continuous_adjointState_fst (T : ℝ) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) :
    Continuous fun t ↦ hEnFst (adjointState T hl Y₀ YTd W t) := by
  have h : (fun t ↦ hEnFst (adjointState T hl Y₀ YTd W t)) =
      fun t ↦ hEnFstL hl (waveGroup hl (t - T) (mkHEn 0 (-(psiFull T hl Y₀ W - YTd)))) :=
    funext fun t ↦ (hEnFstL_apply hl _).symm
  rw [h]
  exact (hEnFstL hl).continuous.comp
    (((waveGroup hl).continuous_orbit _).comp (continuous_id.sub continuous_const))

/-- Embeds the adjoint displacement curve `(φ(t, ·), φ(t, 0))` into `𝕃²_T`. -/
def adjointControl {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) : L2TSpace T l :=
  h1CurveToL2T hT hl (fun t ↦ hEnFst (adjointState T hl Y₀ YTd W t))
    (continuous_adjointState_fst T hl Y₀ YTd W).continuousOn

theorem adjointControl_def {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) :
    adjointControl hT hl Y₀ YTd W =
      h1CurveToL2T hT hl (fun t ↦ hEnFst (adjointState T hl Y₀ YTd W t))
        (continuous_adjointState_fst T hl Y₀ YTd W).continuousOn := by
  rw [adjointControl]

theorem inner_adjointControl_eq_setIntegral {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) (W δW : L2TSpace T l) :
    ⟪adjointControl hT hl Y₀ YTd W, δW⟫_ℝ =
      ∫ t in Ioc 0 T,
        ⟪h1ToL2L hl (hEnFst (adjointState T hl Y₀ YTd W t)), forceL2 δW t⟫_ℝ :=
  inner_h1CurveToL2T_Ioc hT hl _ _ δW

/-- Explicit bulk + boundary integral representation of `⟪adjointControl W, δW⟫_{𝕃²_T}`
corresponding to `\eqref{equ3.5}`. -/
theorem inner_adjointControl_eq_bulk_add_bdry {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) (W δW : L2TSpace T l) :
    ⟪adjointControl hT hl Y₀ YTd W, δW⟫_ℝ =
      (∫ t in Ioo 0 T,
        ⟪W1p.value (h1ToW1pL hl (hEnFst (adjointState T hl Y₀ YTd W t))),
          bulkTimeSlice (l2TFst δW) t⟫_ℝ) +
        ∫ t in Ioo 0 T,
          h1Left (hEnFst (adjointState T hl Y₀ YTd W t)) * l2TSnd δW t := by
  let φ := fun t ↦ hEnFst (adjointState T hl Y₀ YTd W t)
  have hφ : ContinuousOn φ (Icc 0 T) :=
    (continuous_adjointState_fst T hl Y₀ YTd W).continuousOn
  have hinner := inner_h1CurveToL2T hT hl φ hφ δW
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo_ca 0 T
  have hφ_mem : MemLp (fun t ↦ W1p.value (h1ToW1pL hl (φ t))) 2 (volume.restrict (Ioo 0 T)) := by
    have hc0 : Continuous fun t : ℝ ↦
        W1p.valueL (h1ToW1pL hl (φ (projIcc 0 T hT t))) :=
      W1p.valueL.continuous.comp ((h1ToW1pL hl).continuous.comp
        (hφ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
          (projIcc 0 T hT t).2))
    have hc : Continuous fun t : ℝ ↦ W1p.value (h1ToW1pL hl (φ (projIcc 0 T hT t))) := by
      simpa only [W1p.valueL_apply] using hc0
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine (MemLp.of_bound hc.aestronglyMeasurable B ?_).ae_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hB t (Ioo_subset_Icc_self ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [projIcc_of_mem hT (Ioo_subset_Icc_self ht)]
  have hleft_mem : MemLp (fun t ↦ h1Left (φ t)) 2 (volume.restrict (Ioo 0 T)) := by
    have hc0 : Continuous fun t : ℝ ↦ h1LeftL hl (φ (projIcc 0 T hT t)) :=
      (h1LeftL hl).continuous.comp
        (hφ.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
          (projIcc 0 T hT t).2)
    have hc : Continuous fun t : ℝ ↦ h1Left (φ (projIcc 0 T hT t)) := by
      simpa only [h1LeftL_apply] using hc0
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine (MemLp.of_bound hc.aestronglyMeasurable B ?_).ae_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hB t (Ioo_subset_Icc_self ht)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [projIcc_of_mem hT (Ioo_subset_Icc_self ht)]
  have hi1 : IntegrableOn (fun t ↦
      ⟪W1p.value (h1ToW1pL hl (φ t)), bulkTimeSlice (l2TFst δW) t⟫_ℝ) (Ioo 0 T) volume := by
    refine (hφ_mem.norm.integrable_mul (memLp_bulkTimeSlice (l2TFst δW)).norm).mono'
      (hφ_mem.aestronglyMeasurable.inner (aestronglyMeasurable_bulkTimeSlice _)) ?_
    filter_upwards with t
    simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _
  have hi2 : IntegrableOn (fun t ↦ h1Left (φ t) * l2TSnd δW t) (Ioo 0 T) volume :=
    hleft_mem.integrable_mul (Lp.memLp (l2TSnd δW))
  rw [adjointControl, hinner, ← integral_add hi1 hi2]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [l2Space_inner_eq, l2Bulk_h1ToL2L, l2Left_h1ToL2L, l2Right_h1ToL2L, l2Bulk_forceL2,
    l2Left_forceL2, l2Right_forceL2, mul_zero, add_zero, real_inner_comm, L2.inner_def]
  congr 1

/-- **Lemma `2prop2.6` (`\eqref{equ3.5}`)**: exact first-plus-second-order increment identity for
`\mathcal{J}` via the adjoint trajectory `\Phi`. -/
theorem costJ_add_sub_eq_inner_adjoint {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) (W δW : L2TSpace T l) :
    costJ T hl Y₀ YTd (W + δW) - costJ T hl Y₀ YTd W =
      ⟪adjointControl hT hl Y₀ YTd W, δW⟫_ℝ + (1 / 2 : ℝ) * ‖psiLin hT hl δW‖ ^ 2 := by
  have hsym := symplecticPairing_waveMildState hT hl T
    (mkHEn 0 (-(psiFull T hl Y₀ W - YTd))) 0 δW (right_mem_Icc.mpr hT)
  have h0 : symplecticPairing (waveGroup hl (-T) (mkHEn 0 (-(psiFull T hl Y₀ W - YTd)))) 0 = 0 := by
    rw [symplecticPairing_def, hEnFst_zero, hEnSnd_zero, map_zero, inner_zero_right,
      inner_zero_right, sub_zero]
  have hT_pair : symplecticPairing
      (waveGroup hl (T - T) (mkHEn 0 (-(psiFull T hl Y₀ W - YTd))))
      (waveMildState hl 0 (forceHEn hl δW) T) =
      -⟪psiFull T hl Y₀ W - YTd, psiLin hT hl δW⟫_ℝ := by
    rw [sub_self, (waveGroup hl).map_zero_apply, symplecticPairing_def, hEnFst_mkHEn,
      hEnSnd_mkHEn, map_zero, inner_zero_left, sub_zero, inner_neg_left, psiLin_apply]
  rw [hT_pair, h0, sub_zero, neg_inj] at hsym
  have hadj : ⟪psiFull T hl Y₀ W - YTd, psiLin hT hl δW⟫_ℝ =
      ⟪adjointControl hT hl Y₀ YTd W, δW⟫_ℝ := by
    rw [hsym, inner_adjointControl_eq_setIntegral]
    rfl
  have hsq : costJ T hl Y₀ YTd (W + δW) - costJ T hl Y₀ YTd W =
      ⟪psiFull T hl Y₀ W - YTd, psiLin hT hl δW⟫_ℝ + (1 / 2 : ℝ) * ‖psiLin hT hl δW‖ ^ 2 := by
    have hdiff : psiFull T hl Y₀ (W + δW) - YTd =
        (psiFull T hl Y₀ W - YTd) + psiLin hT hl δW := by
      calc psiFull T hl Y₀ (W + δW) - YTd
          = (psiFull T hl Y₀ W - YTd) + (psiFull T hl Y₀ (W + δW) - psiFull T hl Y₀ W) := by
              abel_nf
        _ = (psiFull T hl Y₀ W - YTd) + psiLin hT hl δW := by
              rw [psiFull_add_sub_eq_psiLin]
    rw [costJ_def, costJ_def, hdiff, norm_add_sq_real]
    ring
  rw [hsq, hadj]

/-! ### 4. Sensitivity energy estimate: Lemma `lemma3.2` (`\eqref{equ3.13}`) -/

private lemma waveSemiEnergy_c1_sqrt_bound {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    {W : L2TSpace T l} {f₂ : ℝ → L2Space l} (hf_c1 : ContDiff ℝ 1 f₂)
    (hf_ae : f₂ =ᵐ[volume.restrict (Ioo 0 T)] forceL2 W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Real.sqrt (waveSemiEnergy (waveMildState hl 0 (forceHEn hl W) t)) ≤
      (1 / Real.sqrt 2) *
        ∫ τ in Ioc 0 t, (‖l2Bulk (forceL2 W τ)‖ + |l2Left (forceL2 W τ)|) := by
  let δY : ℝ → HEn hl := waveMildState hl 0 (forceHEn hl W)
  let f₀ : ℝ → L2Space l := fun τ ↦ mkL2 (l2Bulk (f₂ τ)) (l2Left (f₂ τ)) 0
  let Lproj : L2Space l →L[ℝ] L2Space l :=
    (bulkToL2CLM l).comp (l2BulkL l) + ((bdryToL2CLM l).comp
      ((l2LeftL l).prod (0 : L2Space l →L[ℝ] ℝ)))
  have hf₀_eq : f₀ = fun τ ↦ Lproj (f₂ τ) := funext fun τ ↦ by
    dsimp only [f₀, Lproj, bulkToL2CLM, bdryToL2CLM]
    apply l2Space_ext <;> simp
  have hf₀_cont : Continuous f₀ := by
    rw [hf₀_eq]
    exact Lproj.continuous.comp hf_c1.continuous
  have hf₀_ae : f₀ =ᵐ[volume.restrict (Ioo 0 T)] forceL2 W := by
    filter_upwards [hf_ae] with τ hτ
    apply l2Space_ext <;> simp [f₀, hτ]
  have hf₀_oc : f₀ =ᵐ[volume.restrict (Ioc 0 T)] forceL2 W := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have he_int : ∀ s ∈ Icc 0 T, waveSemiEnergy (δY s) =
      ∫ τ in (0 : ℝ)..s, ⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ := fun s hs ↦ by
    have he := waveSemiEnergy_waveMildState hT hl 0 W hs
    have hE0 : waveSemiEnergy (0 : HEn hl) = 0 := by rw [waveSemiEnergy_def]; simp
    rw [hE0, sub_zero] at he
    rw [he, intervalIntegral.integral_of_le hs.1]
    refine integral_congr_ae ?_
    have hae_s : f₀ =ᵐ[volume.restrict (Ioc 0 s)] forceL2 W :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hs.2) hf₀_oc
    filter_upwards [hae_s] with τ hτ
    rw [hτ]
  have hδY_cont : ContinuousOn δY (Icc 0 T) :=
    continuousOn_waveMildState hl 0 (integrableOn_Ioc_forceHEn hl W)
  have hSnd_cont : ContinuousOn (fun τ ↦ hEnSnd (δY τ)) (Icc 0 T) :=
    ((hEnSndL hl).continuous.comp_continuousOn hδY_cont).congr fun τ _ ↦
      (hEnSndL_apply hl (δY τ)).symm
  have hg_cont : ContinuousOn (fun τ ↦ ⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ) (Icc 0 T) :=
    hf₀_cont.continuousOn.inner hSnd_cont
  have h_eta : ∀ η : ℝ, 0 < η →
      Real.sqrt (waveSemiEnergy (δY t) + η ^ 2) - η ≤
        (1 / Real.sqrt 2) * ∫ τ in Ioc 0 t, (‖l2Bulk (f₀ τ)‖ + |l2Left (f₀ τ)|) := fun η hη ↦ by
    let Lη : ℝ → ℝ := fun s ↦ Real.sqrt (waveSemiEnergy (δY s) + η ^ 2)
    have hE_deriv : ∀ τ ∈ Icc 0 t, HasDerivWithinAt (fun s ↦ waveSemiEnergy (δY s) + η ^ 2)
        ⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ (Icc 0 t) τ := fun τ hτ ↦ by
      have hτT : τ ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hτ
      have := Fact.mk hτT
      have hi : IntervalIntegrable (fun r ↦ ⟪f₀ r, hEnSnd (δY r)⟫_ℝ) volume 0 τ :=
        (hg_cont.mono (uIcc_of_le hτ.1 ▸ Icc_subset_Icc_right hτT.2)).intervalIntegrable
      have hd : HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, ⟪f₀ r, hEnSnd (δY r)⟫_ℝ)
          ⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ (Icc 0 T) τ :=
        intervalIntegral.integral_hasDerivWithinAt_right hi
          (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hg_cont τ hτT)
      exact ((hd.mono (Icc_subset_Icc_right ht.2)).congr
        (fun s hs ↦ he_int s (Icc_subset_Icc_right ht.2 hs))
        (he_int τ hτT)).add_const (η ^ 2)
    have hLη_deriv : ∀ τ ∈ Icc 0 t,
        HasDerivWithinAt Lη (⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ / (2 * Lη τ)) (Icc 0 t) τ := fun τ hτ ↦ by
      have hpos : waveSemiEnergy (δY τ) + η ^ 2 ≠ 0 :=
        (add_pos_of_nonneg_of_pos (waveSemiEnergy_nonneg (δY τ)) (sq_pos_of_pos hη)).ne'
      exact (hE_deriv τ hτ).sqrt hpos
    have hLη_cont : ContinuousOn Lη (Icc 0 t) := fun τ hτ ↦ (hLη_deriv τ hτ).continuousWithinAt
    have hLη_open : ∀ τ ∈ Ioo 0 t,
        HasDerivAt Lη (⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ / (2 * Lη τ)) τ := fun τ hτ ↦
      (hLη_deriv τ (Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    have hLη'_cont : ContinuousOn (fun τ ↦ ⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ / (2 * Lη τ)) (Icc 0 t) := by
      refine (hg_cont.mono (Icc_subset_Icc_right ht.2)).div (continuousOn_const.mul hLη_cont)
        fun τ _ ↦ ?_
      have hpos : 0 < Lη τ := Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (waveSemiEnergy_nonneg (δY τ)) (sq_pos_of_pos hη))
      exact (mul_pos two_pos hpos).ne'
    have hint1 : IntervalIntegrable (fun τ ↦ ⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ / (2 * Lη τ)) volume 0 t :=
      (hLη'_cont.mono (uIcc_of_le ht.1 ▸ Subset.rfl)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hLη_cont hLη_open hint1
    have hLη0 : Lη 0 = η := by
      have h0 : δY 0 = 0 := waveMildState_zero_right hl 0 (forceHEn hl W)
      have hE0 : waveSemiEnergy (0 : HEn hl) = 0 := by rw [waveSemiEnergy_def]; simp
      dsimp only [Lη]
      rw [h0, hE0, zero_add, Real.sqrt_sq hη.le]
    have hmono : ∫ τ in (0 : ℝ)..t, ⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ / (2 * Lη τ) ≤
        ∫ τ in (0 : ℝ)..t, (1 / Real.sqrt 2) * (‖l2Bulk (f₀ τ)‖ + |l2Left (f₀ τ)|) := by
      have hb_cont : Continuous fun τ ↦ ‖l2Bulk (f₀ τ)‖ := by
        simpa only [Function.comp_def, l2BulkL_apply] using
          ((l2BulkL l).continuous.comp hf₀_cont).norm
      have hl_cont : Continuous fun τ ↦ |l2Left (f₀ τ)| := by
        simpa only [Function.comp_def, l2LeftL_apply] using
          ((l2LeftL l).continuous.comp hf₀_cont).abs
      have hr_cont : Continuous fun τ ↦ (1 / Real.sqrt 2) * (‖l2Bulk (f₀ τ)‖ + |l2Left (f₀ τ)|) :=
        continuous_const.mul (hb_cont.add hl_cont)
      refine intervalIntegral.integral_mono_on ht.1 hint1 (hr_cont.intervalIntegrable 0 t)
        fun τ hτ ↦ ?_
      have hLη_pos : 0 < Lη τ := Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (waveSemiEnergy_nonneg (δY τ)) (sq_pos_of_pos hη))
      have hb_le : ‖l2Bulk (hEnSnd (δY τ))‖ ≤ Real.sqrt 2 * Lη τ := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * Lη τ)]
        apply Real.sqrt_le_sqrt
        rw [mul_pow, Real.sq_sqrt two_pos.le,
          Real.sq_sqrt (by linarith [waveSemiEnergy_nonneg (δY τ), sq_pos_of_pos hη])]
        linarith [norm_l2Bulk_hEnSnd_sq_le (δY τ), sq_pos_of_pos hη]
      have hl_le : |l2Left (hEnSnd (δY τ))| ≤ Real.sqrt 2 * Lη τ := by
        rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * Lη τ)]
        apply Real.sqrt_le_sqrt
        rw [mul_pow, sq_abs, Real.sq_sqrt two_pos.le,
          Real.sq_sqrt (by linarith [waveSemiEnergy_nonneg (δY τ), sq_pos_of_pos hη])]
        linarith [l2Left_hEnSnd_sq_le (δY τ), sq_pos_of_pos hη]
      have hinn : ⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ ≤
          (‖l2Bulk (f₀ τ)‖ + |l2Left (f₀ τ)|) * (Real.sqrt 2 * Lη τ) := by
        rw [l2Space_inner_eq, l2Right_mkL2, zero_mul, add_zero]
        have hc1 : ⟪l2Bulk (f₀ τ), l2Bulk (hEnSnd (δY τ))⟫_ℝ ≤
            ‖l2Bulk (f₀ τ)‖ * (Real.sqrt 2 * Lη τ) := by
          have := real_inner_le_norm (l2Bulk (f₀ τ)) (l2Bulk (hEnSnd (δY τ)))
          exact this.trans (mul_le_mul_of_nonneg_left hb_le (norm_nonneg _))
        have hc2 : l2Left (f₀ τ) * l2Left (hEnSnd (δY τ)) ≤
            |l2Left (f₀ τ)| * (Real.sqrt 2 * Lη τ) := by
          calc l2Left (f₀ τ) * l2Left (hEnSnd (δY τ))
              ≤ |l2Left (f₀ τ)| * |l2Left (hEnSnd (δY τ))| := le_abs_self _ |>.trans (by
                rw [abs_mul])
            _ ≤ |l2Left (f₀ τ)| * (Real.sqrt 2 * Lη τ) :=
                mul_le_mul_of_nonneg_left hl_le (abs_nonneg _)
        rw [L2.inner_def] at hc1
        simp only [RCLike.inner_apply, conj_trivial] at hc1
        have hcomm : ∫ x in Ioo 0 l, l2Bulk (f₀ τ) x * l2Bulk (hEnSnd (δY τ)) x =
            ∫ x in Ioo 0 l, l2Bulk (hEnSnd (δY τ)) x * l2Bulk (f₀ τ) x :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
        rw [← hcomm] at hc1
        linarith
      rw [div_le_iff₀ (by positivity)]
      calc ⟪f₀ τ, hEnSnd (δY τ)⟫_ℝ
          ≤ (‖l2Bulk (f₀ τ)‖ + |l2Left (f₀ τ)|) * (Real.sqrt 2 * Lη τ) := hinn
        _ = (1 / Real.sqrt 2) * (‖l2Bulk (f₀ τ)‖ + |l2Left (f₀ τ)|) * (2 * Lη τ) := by
            field_simp [Real.sqrt_ne_zero'.mpr two_pos]
            rw [Real.sq_sqrt two_pos.le]
    rw [hftc, hLη0, intervalIntegral.integral_of_le ht.1, MeasureTheory.integral_const_mul]
      at hmono
    exact hmono
  have hrhs_eq : ∫ τ in Ioc 0 t, (‖l2Bulk (f₀ τ)‖ + |l2Left (f₀ τ)|) =
      ∫ τ in Ioc 0 t, (‖l2Bulk (forceL2 W τ)‖ + |l2Left (forceL2 W τ)|) := by
    refine integral_congr_ae ?_
    have hae_t : f₀ =ᵐ[volume.restrict (Ioc 0 t)] forceL2 W :=
      ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hf₀_oc
    filter_upwards [hae_t] with τ hτ
    rw [hτ]
  rw [← hrhs_eq]
  by_contra hlt
  push Not at hlt
  let R : ℝ := (1 / Real.sqrt 2) * ∫ τ in Ioc 0 t, (‖l2Bulk (f₀ τ)‖ + |l2Left (f₀ τ)|)
  let η : ℝ := (Real.sqrt (waveSemiEnergy (δY t)) - R) / 2
  have hlt' : R < Real.sqrt (waveSemiEnergy (δY t)) := hlt
  have hη : 0 < η := div_pos (sub_pos.mpr hlt') two_pos
  have hbad : Real.sqrt (waveSemiEnergy (δY t) + η ^ 2) - η ≤ R := h_eta η hη
  have hsq : Real.sqrt (waveSemiEnergy (δY t)) ≤ Real.sqrt (waveSemiEnergy (δY t) + η ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  dsimp only [η] at hbad
  linarith

private lemma exists_seq_tendsto_of_dense_ca {E : Type*} [NormedAddCommGroup E]
    {s : Set E} (hs : Dense s) (x : E) :
    ∃ u : ℕ → E, (∀ n, u n ∈ s) ∧ Tendsto u atTop (𝓝 x) := by
  choose u hu using fun n : ℕ ↦ Metric.dense_iff.mp hs x (1 / (n + 1 : ℝ)) (by positivity)
  refine ⟨u, fun n ↦ (hu n).2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hu n).1.trans ?_⟩
  calc 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    _ < ε := hN

/-- Energy estimate `\eqref{equ3.21}` for arbitrary `W ∈ 𝕃²_T`:
`2 * waveSemiEnergy (δY t) ≤ 2 * t * ‖W‖²`. -/
theorem two_mul_waveSemiEnergy_zero_le {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (W : L2TSpace T l) {t : ℝ} (ht : t ∈ Icc 0 T) :
    2 * waveSemiEnergy (waveMildState hl 0 (forceHEn hl W) t) ≤ 2 * t * ‖W‖ ^ 2 := by
  obtain ⟨Wₙ, hWₙ_mem, hWₙ_lim⟩ :=
    exists_seq_tendsto_of_dense_ca (dense_smoothTensorSubmodule T l) W
  choose fₙ hfₙ_c1 hfₙ_ae using
    fun n ↦ exists_c1_forceL2_of_mem_smoothTensorSubmodule (hWₙ_mem n)
  have hid : ∀ n, 2 * waveSemiEnergy (waveMildState hl 0 (forceHEn hl (Wₙ n)) t) ≤
      2 * t * ‖Wₙ n‖ ^ 2 := fun n ↦ by
    have hsqrt := waveSemiEnergy_c1_sqrt_bound hT hl (hfₙ_c1 n) (hfₙ_ae n) ht
    have : IsFiniteMeasure (volume.restrict (Ioo 0 t)) := isFiniteMeasure_Ioo_ca 0 t
    have hi_bulk : MemLp (fun τ ↦ bulkTimeSlice (l2TFst (Wₙ n)) τ) 2 (volume.restrict (Ioo 0 t)) :=
      (memLp_bulkTimeSlice (l2TFst (Wₙ n))).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    have hi_bdry : MemLp (fun τ ↦ (l2TSnd (Wₙ n) τ : ℝ)) 2 (volume.restrict (Ioo 0 t)) :=
      (Lp.memLp (l2TSnd (Wₙ n))).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
    have hvol : ((volume.restrict (Ioo 0 t)) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
        Real.sqrt t := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofNat,
        one_sub_div two_ne_zero, show (2 : ℝ) - 1 = 1 by norm_num,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal ht.1, Real.sqrt_eq_rpow, one_div]
    have h_e1 : (eLpNorm (fun τ ↦ bulkTimeSlice (l2TFst (Wₙ n)) τ) 2
        (volume.restrict (Ioo 0 t))).toReal ≤ ‖l2TFst (Wₙ n)‖ := by
      have hmono : eLpNorm (bulkTimeSlice (l2TFst (Wₙ n))) 2 (volume.restrict (Ioo 0 t)) ≤
          eLpNorm (bulkTimeSlice (l2TFst (Wₙ n))) 2 (volume.restrict (Ioo 0 T)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      have hn : (eLpNorm (bulkTimeSlice (l2TFst (Wₙ n))) 2 (volume.restrict (Ioo 0 T))).toReal =
          ‖l2TFst (Wₙ n)‖ := by
        have hm := memLp_bulkTimeSlice (l2TFst (Wₙ n))
        have hsq : ((eLpNorm (bulkTimeSlice (l2TFst (Wₙ n))) 2
            (volume.restrict (Ioo 0 T))).toReal) ^ 2 = ‖l2TFst (Wₙ n)‖ ^ 2 := by
          rw [← integral_norm_sq_bulkTimeSlice (l2TFst (Wₙ n)), ← hm.norm_toLp_sq, Lp.norm_def,
            eLpNorm_congr_ae hm.coeFn_toLp]
        exact (sq_eq_sq₀ ENNReal.toReal_nonneg (norm_nonneg _)).mp hsq
      rw [← hn]
      exact ENNReal.toReal_mono (memLp_bulkTimeSlice (l2TFst (Wₙ n))).eLpNorm_ne_top hmono
    have h_e2 : (eLpNorm (fun τ ↦ (l2TSnd (Wₙ n) τ : ℝ)) 2 (volume.restrict (Ioo 0 t))).toReal ≤
        ‖l2TSnd (Wₙ n)‖ := by
      have hmono : eLpNorm (fun τ ↦ (l2TSnd (Wₙ n) τ : ℝ)) 2 (volume.restrict (Ioo 0 t)) ≤
          eLpNorm (fun τ ↦ (l2TSnd (Wₙ n) τ : ℝ)) 2 (volume.restrict (Ioo 0 T)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      have hn : (eLpNorm (fun τ ↦ (l2TSnd (Wₙ n) τ : ℝ)) 2 (volume.restrict (Ioo 0 T))).toReal =
          ‖l2TSnd (Wₙ n)‖ := by
        rw [← Lp.norm_def]
      rw [← hn]
      exact ENNReal.toReal_mono (Lp.memLp (l2TSnd (Wₙ n))).eLpNorm_ne_top hmono
    have hb_le : ∫ τ in Ioc 0 t, ‖l2Bulk (forceL2 (Wₙ n) τ)‖ ≤
        Real.sqrt t * ‖l2TFst (Wₙ n)‖ := by
      rw [integral_Ioc_eq_integral_Ioo]
      have hle := hi_bulk.integral_norm_le_mul_eLpNorm one_le_two
      rw [hvol] at hle
      calc ∫ τ in Ioo 0 t, ‖l2Bulk (forceL2 (Wₙ n) τ)‖
          = ∫ τ in Ioo 0 t, ‖bulkTimeSlice (l2TFst (Wₙ n)) τ‖ := by simp only [l2Bulk_forceL2]
        _ ≤ Real.sqrt t * (eLpNorm (fun τ ↦ bulkTimeSlice (l2TFst (Wₙ n)) τ) 2
              (volume.restrict (Ioo 0 t))).toReal := hle
        _ ≤ Real.sqrt t * ‖l2TFst (Wₙ n)‖ := mul_le_mul_of_nonneg_left h_e1 (Real.sqrt_nonneg _)
    have hl_le : ∫ τ in Ioc 0 t, |l2Left (forceL2 (Wₙ n) τ)| ≤
        Real.sqrt t * ‖l2TSnd (Wₙ n)‖ := by
      rw [integral_Ioc_eq_integral_Ioo]
      have hle := hi_bdry.integral_norm_le_mul_eLpNorm one_le_two
      rw [hvol] at hle
      calc ∫ τ in Ioo 0 t, |l2Left (forceL2 (Wₙ n) τ)|
          = ∫ τ in Ioo 0 t, ‖(l2TSnd (Wₙ n) τ : ℝ)‖ := by simp [Real.norm_eq_abs]
        _ ≤ Real.sqrt t * (eLpNorm (fun τ ↦ (l2TSnd (Wₙ n) τ : ℝ)) 2
              (volume.restrict (Ioo 0 t))).toReal := hle
        _ ≤ Real.sqrt t * ‖l2TSnd (Wₙ n)‖ := mul_le_mul_of_nonneg_left h_e2 (Real.sqrt_nonneg _)
    have hi_b_int : IntegrableOn (fun τ ↦ ‖l2Bulk (forceL2 (Wₙ n) τ)‖) (Ioc 0 t) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo, IntegrableOn]
      simpa only [l2Bulk_forceL2] using (hi_bulk.integrable one_le_two).norm
    have hi_l_int : IntegrableOn (fun τ ↦ |l2Left (forceL2 (Wₙ n) τ)|) (Ioc 0 t) volume := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo, IntegrableOn]
      simpa [Real.norm_eq_abs] using (hi_bdry.integrable one_le_two).norm
    have hsum : ∫ τ in Ioc 0 t, (‖l2Bulk (forceL2 (Wₙ n) τ)‖ + |l2Left (forceL2 (Wₙ n) τ)|) ≤
        Real.sqrt t * (‖l2TFst (Wₙ n)‖ + ‖l2TSnd (Wₙ n)‖) := by
      rw [integral_add hi_b_int hi_l_int]
      linarith
    have hmul :
        Real.sqrt 2 * Real.sqrt (waveSemiEnergy (waveMildState hl 0 (forceHEn hl (Wₙ n)) t)) ≤
          Real.sqrt t * (‖l2TFst (Wₙ n)‖ + ‖l2TSnd (Wₙ n)‖) := by
      calc Real.sqrt 2 * Real.sqrt (waveSemiEnergy (waveMildState hl 0 (forceHEn hl (Wₙ n)) t))
          ≤ Real.sqrt 2 * ((1 / Real.sqrt 2) *
              ∫ τ in Ioc 0 t, (‖l2Bulk (forceL2 (Wₙ n) τ)‖ + |l2Left (forceL2 (Wₙ n) τ)|)) :=
            mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
        _ = ∫ τ in Ioc 0 t, (‖l2Bulk (forceL2 (Wₙ n) τ)‖ + |l2Left (forceL2 (Wₙ n) τ)|) := by
            field_simp [Real.sqrt_ne_zero'.mpr two_pos]
        _ ≤ Real.sqrt t * (‖l2TFst (Wₙ n)‖ + ‖l2TSnd (Wₙ n)‖) := hsum
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, Real.sq_sqrt two_pos.le,
      Real.sq_sqrt (waveSemiEnergy_nonneg _), mul_pow, Real.sq_sqrt ht.1] at hsq
    have h2ab : (‖l2TFst (Wₙ n)‖ + ‖l2TSnd (Wₙ n)‖) ^ 2 ≤
        2 * (‖l2TFst (Wₙ n)‖ ^ 2 + ‖l2TSnd (Wₙ n)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖l2TFst (Wₙ n)‖ - ‖l2TSnd (Wₙ n)‖)]
    rw [← l2TSpace_norm_sq_eq (Wₙ n)] at h2ab
    calc 2 * waveSemiEnergy (waveMildState hl 0 (forceHEn hl (Wₙ n)) t)
        ≤ t * (‖l2TFst (Wₙ n)‖ + ‖l2TSnd (Wₙ n)‖) ^ 2 := hsq
      _ ≤ t * (2 * ‖Wₙ n‖ ^ 2) := mul_le_mul_of_nonneg_left h2ab ht.1
      _ = 2 * t * ‖Wₙ n‖ ^ 2 := by ring
  have hY_lim : Tendsto (fun n ↦ waveMildState hl 0 (forceHEn hl (Wₙ n)) t) atTop
      (𝓝 (waveMildState hl 0 (forceHEn hl W) t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := Real.exp T * Real.sqrt T + 1
    have hK : 0 < K := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hWₙ_lim (ε / K) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := norm_waveMildState_sub_le hl 0 0 (Wₙ n) W ht
    rw [sub_self, norm_zero, mul_zero, zero_add] at h1
    have hd : ‖Wₙ n - W‖ < ε / K := by rw [← dist_eq_norm]; exact hN n hn
    calc ‖waveMildState hl 0 (forceHEn hl (Wₙ n)) t - waveMildState hl 0 (forceHEn hl W) t‖
        ≤ Real.exp T * Real.sqrt T * ‖Wₙ n - W‖ := h1
      _ ≤ K * ‖Wₙ n - W‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hd hK
      _ = ε := by field_simp [hK.ne']
  have hlhs : Tendsto (fun n ↦ 2 * waveSemiEnergy (waveMildState hl 0 (forceHEn hl (Wₙ n)) t))
      atTop (𝓝 (2 * waveSemiEnergy (waveMildState hl 0 (forceHEn hl W) t))) :=
    tendsto_const_nhds.mul (((continuous_waveSemiEnergy hl).tendsto _).comp hY_lim)
  have hrhs : Tendsto (fun n ↦ 2 * t * ‖Wₙ n‖ ^ 2) atTop (𝓝 (2 * t * ‖W‖ ^ 2)) :=
    tendsto_const_nhds.mul ((continuous_norm.pow 2).tendsto W |>.comp hWₙ_lim)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hid)

/-- Velocity estimate `\eqref{equ3.22}`: `‖δY_t(t)‖²_{𝕃²} ≤ 6 t ‖δW‖²_{𝕃²_T}`
(and in fact `≤ 2 t ‖δW‖²_{𝕃²_T}`). -/
theorem norm_hEnSnd_waveMildState_zero_sq_le {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (W : L2TSpace T l) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖hEnSnd (waveMildState hl 0 (forceHEn hl W) t)‖ ^ 2 ≤ 6 * t * ‖W‖ ^ 2 := by
  have h1 := (norm_hEnSnd_sq_le_two_mul_waveSemiEnergy
    (waveMildState hl 0 (forceHEn hl W) t)).trans (two_mul_waveSemiEnergy_zero_le hT hl W ht)
  have hnonneg : 0 ≤ t * ‖W‖ ^ 2 := mul_nonneg ht.1 (sq_nonneg _)
  linarith

/-- Time-derivative regularity of the `𝕃²`-embedded mild displacement:
`t ↦ ι y(t)` has derivative `y_t(t)` within `[0, T]`. -/
theorem hasDerivWithinAt_h1ToL2L_hEnFst_waveMildState {T l : ℝ} (hT : 0 ≤ T) (hl : 0 < l)
    (Y₀ : HEn hl) (W : L2TSpace T l) :
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt
        (fun s ↦ h1ToL2L hl (hEnFst (waveMildState hl Y₀ (forceHEn hl W) s)))
        (hEnSnd (waveMildState hl Y₀ (forceHEn hl W) t)) (Icc 0 T) t := by
  let f : ℝ → HEn hl := forceHEn hl W
  have hf_mem : MemLp f 2 (volume.restrict (Ioo 0 T)) := memLp_forceHEn hl W
  have hf_int : IntegrableOn f (Ioc 0 T) volume := integrableOn_Ioc_forceHEn hl W
  have hzb : IsW1pInterval 2 T (0 : ℝ → Fin 0 → ℝ) 0 := by
    rw [isW1pInterval_iff]
    refine ⟨continuousOn_const, MemLp.zero, MemLp.zero, ?_⟩
    exact hasWeakLineDerivOn_of_hasLineDerivAt locallyIntegrableOn_zero locallyIntegrableOn_zero
      fun t _ ↦ by
        convert (hasDerivAt_const t (0 : Fin 0 → ℝ)).hasFDerivAt.hasLineDerivAt 1
  obtain ⟨hcont_bco, hmild_bco, _⟩ := (waveBCO hl).wellPosed hT one_le_two hf_mem hzb Y₀
  have h_eq : ∀ t, waveMildState hl Y₀ f t = (waveBCO hl).bivpMildSolution f 0 0 Y₀ t :=
    fun t ↦ waveMildState_eq_bivpMildSolution hl Y₀ f t
  have hmild : IsBIVPMildSolution (waveBCO hl) T f 0 0 Y₀ (waveMildState hl Y₀ f) :=
    hmild_bco.congr hT fun t _ ↦ (h_eq t).symm
  have hY_cont : ContinuousOn (waveMildState hl Y₀ f) (Icc 0 T) :=
    hcont_bco.congr fun t _ ↦ h_eq t
  let Y := waveMildState hl Y₀ f
  have hY_cont' : ContinuousOn Y (Icc 0 T) := hY_cont
  have hgen : (waveGroup hl).toSemigroup.generator = aOp hl := by
    rw [← StronglyContinuousGroup.generator_def, waveGroup_generator hl]
  have hGenS : (waveBCO hl).S.generator = aOp hl :=
    (congrArg StronglyContinuousSemigroup.generator (waveBCO_S hl)).trans hgen
  intro t ht
  let L : HEn hl →L[ℝ] L2Space l := (h1ToL2L hl).comp (hEnFstL hl)
  have hL_f : ∀ s, L (f s) = 0 := fun s ↦ by simp [L, f]
  have hId : ∀ r ∈ Icc 0 T,
      h1ToL2L hl (hEnFst (Y r)) =
        h1ToL2L hl (hEnFst Y₀) + ∫ s in (0 : ℝ)..r, hEnSnd (Y s) := fun r hr ↦ by
    have hξr_b := hmild.integral_mem_domain hr
    simp only [waveBCO_S, waveBCO_D₀, Pi.zero_apply, zero_apply,
      sub_zero, hgen, aOp_domain] at hξr_b
    have hξr : (∫ s in Ioc 0 r, Y s) ∈ (aOp hl).domain := (aOp_domain hl).symm ▸ hξr_b
    have hmap := hmild.map_integral_eq hr
    have hAp : L (aOp hl ⟨∫ s in Ioc 0 r, Y s, hξr⟩) =
        L (Y r - Y₀ - ∫ s in Ioc 0 r, f s) := by
      refine congrArg L ?_
      have hlhs : aOp hl ⟨∫ s in Ioc 0 r, Y s, hξr⟩ =
          (waveBCO hl).S.generator
            ⟨∫ s in Ioc 0 r,
              (waveMildState hl Y₀ f s - (waveBCO hl).D₀ ((0 : ℝ → Fin 0 → ℝ) s)),
              hmild.integral_mem_domain hr⟩ :=
        linearPMap_congr_apply hGenS.symm hξr (hmild.integral_mem_domain hr)
          (by simp [Y, waveBCO_D₀])
      refine hlhs.trans ?_
      simpa only [waveBCO_D₀, waveBCO_opD₀, Pi.zero_apply, zero_apply,
        sub_zero, add_zero] using hmap
    have hLH : L (aOp hl ⟨∫ s in Ioc 0 r, Y s, hξr⟩) = ∫ s in Ioc 0 r, hEnSnd (Y s) := by
      dsimp only [L]
      rw [ContinuousLinearMap.comp_apply, hEnFstL_apply, h1ToL2L_hEnFst_aOp hl hξr]
      have hYr : IntegrableOn Y (Ioc 0 r) volume :=
        (hY_cont'.integrableOn_compact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2))
      simpa [hEnSndL_apply] using
        (ContinuousLinearMap.integral_comp_comm (hEnSndL hl) hYr).symm
    have hLf_int : L (∫ s in Ioc 0 r, f s) = 0 := by
      have hfr : IntegrableOn f (Ioc 0 r) volume := hf_int.mono_set (Ioc_subset_Ioc_right hr.2)
      rw [← ContinuousLinearMap.integral_comp_comm L hfr]
      simp [hL_f]
    rw [hLH, map_sub, map_sub, hLf_int, sub_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hEnFstL_apply, hEnFstL_apply] at hAp
    rw [intervalIntegral.integral_of_le hr.1]
    exact eq_add_of_sub_eq' hAp.symm
  have hSnd_cont : ContinuousOn (fun s ↦ hEnSnd (Y s)) (Icc 0 T) :=
    ((hEnSndL hl).continuous.comp_continuousOn hY_cont').congr fun s _ ↦
      (hEnSndL_apply hl (Y s)).symm
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hftc : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, hEnSnd (Y s))
      (hEnSnd (Y t)) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hSnd_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable)
      (hSnd_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hSnd_cont t ht)
  exact (hftc.const_add (h1ToL2L hl (hEnFst Y₀))).congr (fun r hr ↦ hId r hr) (hId t ht)

/-- **Lemma `lemma3.2` (`\eqref{equ3.13}`)**: terminal sensitivity bound
`‖δY(T, ·, W)‖²_{𝕃²} ≤ 3 T³ ‖δW‖²_{𝕃²_T}`. -/
theorem norm_psiLin_sq_le {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (δW : L2TSpace T l) :
    ‖psiLin hT hl δW‖ ^ 2 ≤ 3 * T ^ 3 * ‖δW‖ ^ 2 := by
  let δY := waveMildState hl 0 (forceHEn hl δW)
  have hδY_cont : ContinuousOn δY (Icc 0 T) :=
    continuousOn_waveMildState hl 0 (integrableOn_Ioc_forceHEn hl δW)
  have h_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ h1ToL2L hl (hEnFst (δY s))) (hEnSnd (δY t)) (Icc 0 T) t :=
    hasDerivWithinAt_h1ToL2L_hEnFst_waveMildState hT hl 0 δW
  have h_cont : ContinuousOn (fun s ↦ h1ToL2L hl (hEnFst (δY s))) (Icc 0 T) := fun t ht ↦
    (h_deriv t ht).continuousWithinAt
  have h_open : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ h1ToL2L hl (hEnFst (δY s))) (hEnSnd (δY t)) t := fun t ht ↦
    (h_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hSnd_cont : ContinuousOn (fun s ↦ hEnSnd (δY s)) (Icc 0 T) :=
    ((hEnSndL hl).continuous.comp_continuousOn hδY_cont).congr fun s _ ↦
      (hEnSndL_apply hl (δY s)).symm
  have hint : IntervalIntegrable (fun s ↦ hEnSnd (δY s)) volume 0 T :=
    (hSnd_cont.mono (uIcc_of_le hT ▸ Subset.rfl)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT h_cont h_open hint
  have h0 : h1ToL2L hl (hEnFst (δY 0)) = 0 := by
    rw [show δY 0 = 0 from waveMildState_zero_right hl 0 (forceHEn hl δW),
      hEnFst_zero, map_zero]
  rw [h0, sub_zero, ← psiLin_apply hT hl δW] at hftc
  have hnorm : ‖psiLin hT hl δW‖ ≤ ∫ t in Ioc 0 T, ‖hEnSnd (δY t)‖ := by
    rw [← hftc, ← intervalIntegral.integral_of_le hT]
    exact intervalIntegral.norm_integral_le_integral_norm hT
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := isFiniteMeasure_Ioo_ca 0 T
  have hmem : MemLp (fun t ↦ hEnSnd (δY t)) 2 (volume.restrict (Ioo 0 T)) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hSnd_cont
    refine MemLp.of_bound
      ((hSnd_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hB t (Ioo_subset_Icc_self ht)
  have hcs := hmem.integral_norm_le_mul_eLpNorm one_le_two
  have hvol : ((volume.restrict (Ioo 0 T)) Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt T := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofNat,
      one_sub_div two_ne_zero, show (2 : ℝ) - 1 = 1 by norm_num,
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT, Real.sqrt_eq_rpow, one_div]
  rw [hvol, ← integral_Ioc_eq_integral_Ioo] at hcs
  have hnorm_sq : ‖psiLin hT hl δW‖ ^ 2 ≤
      T * ((eLpNorm (fun t ↦ hEnSnd (δY t)) 2 (volume.restrict (Ioo 0 T))).toReal) ^ 2 := by
    simpa only [mul_pow, Real.sq_sqrt hT] using pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hcs) 2
  have he_sq : ((eLpNorm (fun t ↦ hEnSnd (δY t)) 2 (volume.restrict (Ioo 0 T))).toReal) ^ 2 =
      ∫ t in Ioo 0 T, ‖hEnSnd (δY t)‖ ^ 2 := by
    rw [← eLpNorm_congr_ae hmem.coeFn_toLp, ← Lp.norm_def, hmem.norm_toLp_sq]
  have hi_sq : IntegrableOn (fun t ↦ ‖hEnSnd (δY t)‖ ^ 2) (Ioo 0 T) volume :=
    (hSnd_cont.norm.pow 2).integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hi_rhs : IntegrableOn (fun t : ℝ ↦ 6 * t * ‖δW‖ ^ 2) (Ioo 0 T) volume :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hmono : ∫ t in Ioo 0 T, ‖hEnSnd (δY t)‖ ^ 2 ≤ ∫ t in Ioo 0 T, 6 * t * ‖δW‖ ^ 2 :=
    setIntegral_mono_on hi_sq hi_rhs measurableSet_Ioo fun t ht ↦
      norm_hEnSnd_waveMildState_zero_sq_le hT hl δW (Ioo_subset_Icc_self ht)
  have hcalc : ∫ t in Ioo 0 T, 6 * t * ‖δW‖ ^ 2 = 3 * T ^ 2 * ‖δW‖ ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
    have heq : (fun t : ℝ ↦ 6 * t * ‖δW‖ ^ 2) = fun t ↦ (6 * ‖δW‖ ^ 2) * t := by
      ext t; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
    ring
  rw [he_sq] at hnorm_sq
  calc ‖psiLin hT hl δW‖ ^ 2
      ≤ T * ∫ t in Ioo 0 T, ‖hEnSnd (δY t)‖ ^ 2 := hnorm_sq
    _ ≤ T * ∫ t in Ioo 0 T, 6 * t * ‖δW‖ ^ 2 := mul_le_mul_of_nonneg_left hmono hT
    _ = T * (3 * T ^ 2 * ‖δW‖ ^ 2) := by rw [hcalc]
    _ = 3 * T ^ 3 * ‖δW‖ ^ 2 := by ring

theorem norm_psiLin_le {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (δW : L2TSpace T l) :
    ‖psiLin hT hl δW‖ ≤ Real.sqrt (3 * T ^ 3) * ‖δW‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (3 * T ^ 3) * ‖δW‖)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_psiLin_sq_le hT hl δW

end Papers.arxiv_2201_00580

end

