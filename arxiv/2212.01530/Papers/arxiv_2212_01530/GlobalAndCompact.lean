module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_01530.Defs
public import Papers.arxiv_2212_01530.DomainGeometry
import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2212_01530.MovingPlanes
import Papers.arxiv_2212_01530.SmoothKernelApprox
import Papers.arxiv_2212_01530.SmoothRegularity
import Papers.arxiv_2212_01530.SymmetryToBall

/-!
# Alexandrov Rigidity for Global and Compactly Supported Smooth Decreasing Kernels

Proves Alexandrov-type rigidity for bounded $C^{1,\beta}$ (with $\alpha + \beta > 1$) and $C^1$
(with $\alpha > 1$) domains of constant nonlocal mean curvature under both globally supported
strictly decreasing radial integrable kernels and compactly supported smooth decreasing radial
integrable kernels.

## Main declarations

- `theorem_1_1_global_c1Holder`, `theorem_1_1_global_of_gt_one`
- `theorem_1_2_compact_smooth_c1Holder`, `theorem_1_2_compact_smooth_of_gt_one`
- `theorem_1_2_compact_smooth_equalRadius_c1Holder`,
  `theorem_1_2_compact_smooth_equalRadius_of_gt_one`
- `theorem_1_2_compact_smooth_connected_c1Holder`,
  `theorem_1_2_compact_smooth_connected_of_gt_one`

## Source correspondence

Formalizes Theorem 1.1 (`thm:c2beta_bdd`, Section 2) and Theorem 1.2 (`thm:c2beta_bdd_2`,
Section 3) of `arXiv:2212.01530` using only standard Lean axioms.

## Formalization notes

In `arXiv:2212.01530`, Theorems 1.1–1.2 write $\beta = \min\{\alpha - 1, 0\} \ge 0$ (which is
negative when $\alpha < 1$); we state the intended sharp Hölder condition $\beta > 0$ with
$\alpha + \beta > 1$ (and the separate $C^1$ variant for $\alpha > 1$). For Theorem 1.2 in
dimension $n = 1$, disconnected clusters may have unequal radii, so equal-radius rigidity is
stated for $n \ge 2$ while separated-ball-union and connected single-ball rigidity hold for all
$n \ge 1$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Reflection integrability and zero-measure helpers -/

section ReflectionHelpers

variable {n : ℕ}

private lemma integrable_radial_deriv_of_tail (hn : 1 ≤ n) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (Set.Ici 0)) {R C α₁ : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (hα₁ : 0 < α₁)
    (htail : ∀ t ≥ R, |deriv ψ t| ≤ C / t ^ ((n : ℝ) + α₁)) :
    Integrable (fun z : Euc n ↦ deriv ψ ‖z‖) volume := by
  have hdw_eq : ∀ t > (0 : ℝ), derivWithin ψ (Set.Ici 0) t = deriv ψ t := fun t ht ↦
    derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioi_mem_nhds ht) Set.Ioi_subset_Ici_self)
  have hcont_dw : ContinuousOn (derivWithin ψ (Set.Ici 0)) (Set.Ici 0) :=
    hψ.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hcont_d : ContinuousOn (deriv ψ) (Set.Ioi 0) :=
    (hcont_dw.mono Set.Ioi_subset_Ici_self).congr fun t ht ↦ (hdw_eq t ht).symm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_dw.mono fun t (ht : t ∈ Set.Icc 0 R) ↦ ht.1)
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bdd : ∀ t ∈ Set.Ioc (0 : ℝ) R, |deriv ψ t| ≤ M := by
    intro t ht
    have hnorm : ‖derivWithin ψ (Set.Ici 0) t‖ ≤ M₀ := hM₀ t ⟨ht.1.le, ht.2⟩
    rw [hdw_eq t ht.1, Real.norm_eq_abs] at hnorm
    exact hnorm.trans (le_max_left _ _)
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set K : ℝ := max (M * max (R ^ ((n : ℝ) - 1)) (R ^ ((n : ℝ) + α₁)))
    (max C (C / R ^ (1 + α₁)))
  refine integrable_radial_of_bounds hn zero_lt_one hα₁ hcont_d (C := K) fun t ht ↦ ?_
  by_cases htR : t ≤ R
  · refine le_min ?_ ?_
    · rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
      exact (mul_le_mul (hM_bdd t ⟨ht, htR⟩) (Real.rpow_le_rpow ht.le htR hn1)
        (Real.rpow_nonneg ht.le _) hM_nn).trans
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) hM_nn).trans (le_max_left _ _))
    · rw [le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
      exact (mul_le_mul (hM_bdd t ⟨ht, htR⟩) (Real.rpow_le_rpow ht.le htR (by positivity))
        (Real.rpow_nonneg ht.le _) hM_nn).trans
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) hM_nn).trans (le_max_left _ _))
  · push Not at htR
    have hdt : |deriv ψ t| ≤ C / t ^ ((n : ℝ) + α₁) := htail t htR.le
    refine le_min ?_ ?_
    · have hpow : t ^ ((n : ℝ) - 1) * R ^ (1 + α₁) ≤ t ^ ((n : ℝ) + α₁) := by
        have hsplit : t ^ ((n : ℝ) + α₁) = t ^ ((n : ℝ) - 1) * t ^ (1 + α₁) := by
          rw [← Real.rpow_add ht]; congr 1; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hR.le htR.le (by linarith)) (Real.rpow_nonneg ht.le _)
      have hle1 : C / t ^ ((n : ℝ) + α₁) ≤ (C / R ^ (1 + α₁)) / t ^ ((n : ℝ) - 1) := by
        rw [div_div, mul_comm (R ^ (1 + α₁))]
        exact div_le_div_of_nonneg_left hC (mul_pos (Real.rpow_pos_of_pos ht _)
          (Real.rpow_pos_of_pos hR _)) hpow
      exact hdt.trans (hle1.trans (div_le_div_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg ht.le _)))
    · exact hdt.trans (div_le_div_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg ht.le _))

private lemma integrable_deriv_mul_dir {ψ : ℝ → ℝ}
    (hψ'_int : Integrable (fun z : Euc n ↦ deriv ψ ‖z‖) volume)
    (x₀ : Euc n) {e : Euc n} (he : ‖e‖ = 1) :
    Integrable (fun y : Euc n ↦ deriv ψ ‖x₀ - y‖ * (inner ℝ (x₀ - y) e / ‖x₀ - y‖)) volume := by
  have hshift : Integrable (fun y : Euc n ↦ deriv ψ ‖x₀ - y‖) volume := by
    have h1 : Integrable (fun y : Euc n ↦ deriv ψ ‖-(y - x₀)‖) volume :=
      (hψ'_int.comp_neg).comp_sub_right x₀
    simpa [neg_sub] using h1
  have hdir_meas : Measurable (fun y : Euc n ↦ inner ℝ (x₀ - y) e / ‖x₀ - y‖) :=
    (((continuous_const.sub continuous_id).inner continuous_const).measurable).div
      (continuous_const.sub continuous_id).norm.measurable
  refine hshift.norm.mono' (hshift.aestronglyMeasurable.mul hdir_meas.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have hquot : |inner ℝ (x₀ - y) e / ‖x₀ - y‖| ≤ 1 := by
    by_cases h0 : x₀ - y = 0
    · simp [h0]
    · have hpos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr h0
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      simpa [he] using abs_real_inner_le_norm (x₀ - y) e
  exact mul_le_of_le_one_right (abs_nonneg _) hquot

private lemma integral_signedIndicator_mul_antiSymm_eq {S : Set (Euc n)} (hS : MeasurableSet S)
    {e : Euc n} (he : ‖e‖ = 1) (l : ℝ) {G : Euc n → ℝ} (hG_int : Integrable G volume)
    (hG_anti : ∀ y, G (reflectHyperplane e l y) = -G y) :
    ∫ y, signedIndicator S y * G y = -2 * ∫ y in S \ (reflectHyperplane e l '' S), G y := by
  set R := reflectHyperplane e l
  set RS := R '' S
  have hmp : MeasurePreserving R volume volume := measurePreserving_reflectHyperplane he l
  have hinv : ∀ x, R (R x) = x := reflectHyperplane_involutive he l
  let hEquiv := reflectHyperplaneIsometryEquiv e he l
  have hfun : (hEquiv.toHomeomorph.toMeasurableEquiv : Euc n → Euc n) = R :=
    funext (reflectHyperplaneIsometryEquiv_apply he l)
  have hmp' : MeasurePreserving hEquiv.toHomeomorph.toMeasurableEquiv volume volume := by
    rwa [hfun]
  have hemb : MeasurableEmbedding R := by
    rw [← hfun]
    exact hEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hRS : MeasurableSet RS := by
    have := hEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
    rwa [hfun] at this
  have hG_zero : ∫ y, G y = 0 := by
    have hcomp := hmp'.integral_comp' (g := G) (f := hEquiv.toHomeomorph.toMeasurableEquiv)
    have hneg : ∫ y, G y = -(∫ y, G y) := by
      calc ∫ y, G y = ∫ y, G (R y) := by rw [← hcomp]; simp [hfun]
        _ = ∫ y, -G y := integral_congr_ae (Filter.Eventually.of_forall hG_anti)
        _ = -(∫ y, G y) := integral_neg G
    linarith
  have hR_inter : R '' (S ∩ RS) = S ∩ RS := by
    ext y; constructor
    · rintro ⟨z, ⟨hzS, w, hwS, rfl⟩, rfl⟩
      exact ⟨by simpa [hinv w] using hwS, R w, hzS, rfl⟩
    · rintro ⟨hyS, z, hzS, rfl⟩
      exact ⟨z, ⟨hzS, R z, hyS, hinv z⟩, rfl⟩
  have hinter_zero : ∫ y in S ∩ RS, G y = 0 := by
    have h1 : ∫ y in S ∩ RS, G y = ∫ y in S ∩ RS, G (R y) := by
      conv_lhs => rw [← hR_inter]
      rw [hmp.setIntegral_image_emb hemb]
    have h2 : ∫ y in S ∩ RS, G (R y) = -(∫ y in S ∩ RS, G y) := by
      rw [← integral_neg]
      exact setIntegral_congr_ae (hS.inter hRS)
        (Filter.Eventually.of_forall fun y _ ↦ hG_anti y)
    linarith
  have hS_eq : ∫ y in S, G y = ∫ y in S \ RS, G y := by
    have hsplit : ∫ y in S, G y = (∫ y in S \ RS, G y) + ∫ y in S ∩ RS, G y := by
      rw [← setIntegral_union disjoint_sdiff_inter (hS.inter hRS)
        hG_int.integrableOn hG_int.integrableOn, sdiff_union_inter]
    linarith
  have hpoint : ∀ y, signedIndicator S y * G y = G y - 2 * S.indicator G y := by
    intro y
    rw [signedIndicator_eq_one_sub_two_indicator]
    by_cases hy : y ∈ S <;> simp [hy]
    ring
  have hInd_int : Integrable (fun y ↦ 2 * S.indicator G y) volume :=
    (hG_int.indicator hS).const_mul 2
  calc ∫ y, signedIndicator S y * G y
      = ∫ y, (G y - 2 * S.indicator G y) :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = (∫ y, G y) - ∫ y, 2 * S.indicator G y := integral_sub hG_int hInd_int
    _ = -2 * ∫ y in S, G y := by
        rw [hG_zero, zero_sub, integral_const_mul, integral_indicator hS]; ring
    _ = -2 * ∫ y in S \ RS, G y := by rw [hS_eq]

private lemma volume_sdiff_inter_eq_zero_of_interior_contact
    {S W : Set (Euc n)} (hS : IsC1BoundedOpen n S) (hW : MeasurableSet W)
    {e : Euc n} (he : ‖e‖ = 1) {φ : ℝ → ℝ}
    (hφ_int : Integrable (fun z : Euc n ↦ φ ‖z‖) volume)
    (hφ_anti : AntitoneOn φ (Set.Ioi 0))
    {x₀ : Euc n} (hx₀_fr : x₀ ∈ frontier S)
    (hx₀_lt : inner ℝ x₀ e < criticalMovingParam S e)
    (hφ_strict : ∀ y ∈ (S \ (reflectHyperplane e (criticalMovingParam S e) '' S)) ∩ W,
      φ ‖x₀ - reflectHyperplane e (criticalMovingParam S e) y‖ < φ ‖x₀ - y‖)
    (hcurv : nonlocalCurvature (fun z ↦ φ ‖z‖) S x₀ =
      nonlocalCurvature (fun z ↦ φ ‖z‖) S (reflectHyperplane e (criticalMovingParam S e) x₀)) :
    volume ((S \ (reflectHyperplane e (criticalMovingParam S e) '' S)) ∩ W) = 0 := by
  set l := criticalMovingParam S e
  set R := reflectHyperplane e l
  set RS := R '' S
  have hS_open : IsOpen S := (isC1BoundedOpen_def n S ▸ hS).1
  have hRS_open : IsOpen RS := isOpen_reflectHyperplane_image he l hS_open
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hD_meas : MeasurableSet (S \ RS) := hS_meas.diff hRS_open.measurableSet
  have hdiff_zero : ∫ y in S \ RS, (φ ‖x₀ - y‖ - φ ‖x₀ - R y‖) = 0 := by
    have hrefl := nonlocalCurvature_reflectHyperplane
      (J := fun z : Euc n ↦ φ ‖z‖) (fun _ _ h ↦ by rw [h]) he l S x₀
    have hsub := nonlocalCurvature_sub_reflect hφ_int he l hS_meas x₀
    have h0 : nonlocalCurvature (fun z ↦ φ ‖z‖) S x₀ -
        nonlocalCurvature (fun z ↦ φ ‖z‖) RS x₀ = 0 := by
      rw [← hrefl, hcurv, sub_self]
    have h1 : ∫ y in S \ RS, (φ ‖x₀ - R y‖ - φ ‖x₀ - y‖) = 0 := by linarith
    have hneg : ∫ y in S \ RS, (φ ‖x₀ - y‖ - φ ‖x₀ - R y‖) =
        -(∫ y in S \ RS, (φ ‖x₀ - R y‖ - φ ‖x₀ - y‖)) := by
      rw [← integral_neg]
      exact setIntegral_congr_ae hD_meas (Filter.Eventually.of_forall fun y _ ↦ by ring)
    linarith
  have hφshift : Integrable (fun y : Euc n ↦ φ ‖x₀ - y‖) volume := by
    have h1 : Integrable (fun y : Euc n ↦ φ ‖-(y - x₀)‖) volume :=
      (hφ_int.comp_neg).comp_sub_right x₀
    simpa [neg_sub] using h1
  have hφshiftR : Integrable (fun y : Euc n ↦ φ ‖x₀ - R y‖) volume := by
    let hEquiv := reflectHyperplaneIsometryEquiv e he l
    have hfun : (hEquiv.toHomeomorph.toMeasurableEquiv : Euc n → Euc n) = R :=
      funext (reflectHyperplaneIsometryEquiv_apply he l)
    have hemb : MeasurableEmbedding R := by
      rw [← hfun]; exact hEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    exact ((measurePreserving_reflectHyperplane he l).integrable_comp_emb hemb).mpr hφshift
  have hf_int : Integrable (fun y : Euc n ↦ φ ‖x₀ - y‖ - φ ‖x₀ - R y‖) volume :=
    hφshift.sub hφshiftR
  have hlt_all := (hS.sdiff_reflectHyperplane_subset_lt_critical he).1
  have hf_nn : ∀ y ∈ S \ RS, 0 ≤ φ ‖x₀ - y‖ - φ ‖x₀ - R y‖ := by
    intro y hy
    have hy_ne : x₀ - y ≠ 0 := by
      intro h0
      have hxy : x₀ = y := sub_eq_zero.mp h0
      exact hx₀_fr.2 (hS_open.interior_eq.symm ▸ hxy ▸ hy.1)
    have hpos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr hy_ne
    have hlt_norm : ‖x₀ - y‖ < ‖x₀ - R y‖ :=
      norm_sub_lt_norm_sub_reflectHyperplane he hx₀_lt (hlt_all y hy)
    have hle : φ ‖x₀ - R y‖ ≤ φ ‖x₀ - y‖ :=
      hφ_anti hpos (hpos.trans hlt_norm) hlt_norm.le
    linarith
  have hDW_le : ∫ y in (S \ RS) ∩ W, (φ ‖x₀ - y‖ - φ ‖x₀ - R y‖) ≤
      ∫ y in S \ RS, (φ ‖x₀ - y‖ - φ ‖x₀ - R y‖) :=
    setIntegral_mono_set hf_int.integrableOn
      ((ae_restrict_iff' hD_meas).mpr (Filter.Eventually.of_forall hf_nn))
      (Filter.Eventually.of_forall fun _ hy ↦ hy.1)
  have hDW_nn : 0 ≤ ∫ y in (S \ RS) ∩ W, (φ ‖x₀ - y‖ - φ ‖x₀ - R y‖) :=
    setIntegral_nonneg (hD_meas.inter hW) fun y hy ↦ hf_nn y hy.1
  have hDW_zero : ∫ y in (S \ RS) ∩ W, (φ ‖x₀ - y‖ - φ ‖x₀ - R y‖) = 0 := by linarith
  have hpos_ae : ∀ y ∈ (S \ RS) ∩ W, 0 < φ ‖x₀ - y‖ - φ ‖x₀ - R y‖ := fun y hy ↦
    sub_pos.mpr (hφ_strict y hy)
  have hae_zero : (fun y : Euc n ↦ φ ‖x₀ - y‖ - φ ‖x₀ - R y‖) =ᵐ[volume.restrict ((S \ RS) ∩ W)]
      0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' (hD_meas.inter hW)).mpr
        (Filter.Eventually.of_forall fun y hy ↦ (hpos_ae y hy).le))
      hf_int.integrableOn).mp hDW_zero
  have hsub_null : (S \ RS) ∩ W ⊆ {y : Euc n | φ ‖x₀ - y‖ - φ ‖x₀ - R y‖ ≠ 0} := fun y hy ↦
    ne_of_gt (hpos_ae y hy)
  have hnull : volume.restrict ((S \ RS) ∩ W) {y : Euc n | φ ‖x₀ - y‖ - φ ‖x₀ - R y‖ ≠ 0} = 0 :=
    ae_iff.mp hae_zero
  rw [← Measure.restrict_apply_self]
  exact measure_mono_null hsub_null hnull

private lemma volume_sdiff_inter_eq_zero_of_boundary_contact
    {S W : Set (Euc n)} (hS : IsC1BoundedOpen n S) (hW : MeasurableSet W)
    {e : Euc n} (he : ‖e‖ = 1) {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    {x₀ : Euc n} (hx₀_eq : inner ℝ x₀ e = criticalMovingParam S e)
    (htend : Tendsto (fun ε ↦ inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) S) x₀) e)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hgrad : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) S) x₀) e =
        ∫ y, signedIndicator S y * deriv (φ_eps ε) ‖x₀ - y‖ * (inner ℝ (x₀ - y) e / ‖x₀ - y‖))
    (hint_d : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖) volume)
    (hnonpos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ t ≥ 0, deriv (φ_eps ε) t ≤ 0)
    (hagree : ∀ ε > 0, ∀ t > ε, φ_eps ε t = φ t)
    (hφ_neg : ∀ y ∈ (S \ (reflectHyperplane e (criticalMovingParam S e) '' S)) ∩ W,
      deriv φ ‖x₀ - y‖ < 0) :
    volume ((S \ (reflectHyperplane e (criticalMovingParam S e) '' S)) ∩ W) = 0 := by
  set l := criticalMovingParam S e
  set R := reflectHyperplane e l
  set RS := R '' S
  have hS_open : IsOpen S := (isC1BoundedOpen_def n S ▸ hS).1
  have hRS_open : IsOpen RS := isOpen_reflectHyperplane_image he l hS_open
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hD_meas : MeasurableSet (S \ RS) := hS_meas.diff hRS_open.measurableSet
  have hlt_all := (hS.sdiff_reflectHyperplane_subset_lt_critical he).1
  have hRx₀ : R x₀ = x₀ := (reflectHyperplane_eq_self_iff he l x₀).mpr hx₀_eq
  have hgrad_formula : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) S) x₀) e =
        2 * ∫ y in S \ RS,
          (-deriv (φ_eps ε) ‖x₀ - y‖) * ((l - inner ℝ y e) / ‖x₀ - y‖) := by
    intro ε hε
    rw [hgrad ε hε]
    let G : Euc n → ℝ := fun y ↦ deriv (φ_eps ε) ‖x₀ - y‖ * (inner ℝ (x₀ - y) e / ‖x₀ - y‖)
    have hG_int : Integrable G volume := integrable_deriv_mul_dir (hint_d ε hε) x₀ he
    have hG_anti : ∀ y, G (R y) = -G y := by
      intro y
      dsimp only [G]
      have hsub : x₀ - R y = reflectLinear e (x₀ - y) := by
        conv_lhs => rw [← hRx₀]
        exact reflectHyperplane_sub_eq_reflectLinear e l x₀ y
      rw [hsub, norm_reflectLinear he, inner_reflectLinear he, neg_div, mul_neg]
    have hI := integral_signedIndicator_mul_antiSymm_eq hS_meas he l hG_int hG_anti
    have hmul_assoc : (fun y : Euc n ↦
        signedIndicator S y * deriv (φ_eps ε) ‖x₀ - y‖ * (inner ℝ (x₀ - y) e / ‖x₀ - y‖)) =
        fun y ↦ signedIndicator S y * G y := by
      ext y; dsimp only [G]; ring
    rw [hmul_assoc, hI]
    have hneg_in : ∫ y in S \ RS, G y =
        -(∫ y in S \ RS, (-deriv (φ_eps ε) ‖x₀ - y‖) * ((l - inner ℝ y e) / ‖x₀ - y‖)) := by
      rw [← integral_neg]
      refine setIntegral_congr_ae hD_meas (Filter.Eventually.of_forall fun y _ ↦ ?_)
      dsimp only [G]
      rw [inner_sub_left, hx₀_eq]
      ring
    rw [hneg_in]; ring
  have hderiv_agree : ∀ ε > 0, ∀ t > ε, deriv (φ_eps ε) t = deriv φ t := by
    intro ε hε t ht
    have heq : φ_eps ε =ᶠ[𝓝 t] φ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hagree ε hε s hs
    exact heq.deriv_eq
  have hE_null : ∀ δ ∈ Set.Ioo (0 : ℝ) 1,
      volume (((S \ RS) ∩ W) ∩ {y : Euc n | δ < ‖x₀ - y‖}) = 0 := by
    intro δ hδ
    set E := ((S \ RS) ∩ W) ∩ {y : Euc n | δ < ‖x₀ - y‖}
    have hE_meas : MeasurableSet E :=
      (hD_meas.inter hW).inter
        (isOpen_lt continuous_const (continuous_const.sub continuous_id).norm).measurableSet
    let g0 : Euc n → ℝ := fun y ↦ (-deriv φ ‖x₀ - y‖) * ((l - inner ℝ y e) / ‖x₀ - y‖)
    have hε0 : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hg0_int : IntegrableOn g0 E volume := by
      have hG0 := (integrable_deriv_mul_dir (hint_d (δ / 2) hε0) x₀ he).neg.integrableOn (s := E)
      refine hG0.congr_fun (fun y hy ↦ ?_) hE_meas
      have hy2 : δ < ‖x₀ - y‖ := hy.2
      have ht : δ / 2 < ‖x₀ - y‖ := by linarith [hδ.1, hy2]
      dsimp only [g0, Pi.neg_apply]
      rw [inner_sub_left, hx₀_eq, hderiv_agree (δ / 2) hε0.1 _ ht]
      ring
    have hg0_pos : ∀ y ∈ E, 0 < g0 y := by
      intro y hy
      have h1 : 0 < -deriv φ ‖x₀ - y‖ := neg_pos.mpr (hφ_neg y hy.1)
      have h2 : 0 < l - inner ℝ y e := sub_pos.mpr (hlt_all y hy.1.1)
      have h3 : 0 < ‖x₀ - y‖ := lt_trans hδ.1 hy.2
      exact mul_pos h1 (div_pos h2 h3)
    have hg0_le : ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
        ∫ y in E, g0 y ≤
          (1 / 2 : ℝ) * inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) S) x₀) e := by
      intro ε hε
      have hε1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hδ.2⟩
      rw [hgrad_formula ε hε1, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
      have hge_int : Integrable (fun y : Euc n ↦
          (-deriv (φ_eps ε) ‖x₀ - y‖) * ((l - inner ℝ y e) / ‖x₀ - y‖)) volume := by
        have h1 := (integrable_deriv_mul_dir (hint_d ε hε1) x₀ he).neg
        refine h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [Pi.neg_apply]
        rw [inner_sub_left, hx₀_eq]; ring
      have hge_nn : ∀ y ∈ S \ RS,
          0 ≤ (-deriv (φ_eps ε) ‖x₀ - y‖) * ((l - inner ℝ y e) / ‖x₀ - y‖) := by
        intro y hy
        exact mul_nonneg (neg_nonneg.mpr (hnonpos ε hε1 ‖x₀ - y‖ (norm_nonneg _)))
          (div_nonneg (sub_nonneg.mpr (hlt_all y hy).le) (norm_nonneg _))
      have heq_E : ∫ y in E, g0 y =
          ∫ y in E, (-deriv (φ_eps ε) ‖x₀ - y‖) * ((l - inner ℝ y e) / ‖x₀ - y‖) := by
        refine setIntegral_congr_ae hE_meas (Filter.Eventually.of_forall fun y hy ↦ ?_)
        dsimp only [g0]
        rw [hderiv_agree ε hε.1 _ (hε.2.trans hy.2)]
      rw [heq_E]
      exact setIntegral_mono_set hge_int.integrableOn
        ((ae_restrict_iff' hD_meas).mpr (Filter.Eventually.of_forall hge_nn))
        (Filter.Eventually.of_forall fun _ (hy : _ ∈ E) ↦ hy.1.1)
    have htend_half : Tendsto
        (fun ε ↦ (1 / 2 : ℝ) * inner ℝ (gradient (nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) S) x₀) e)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using htend.const_mul (1 / 2 : ℝ)
    have hle0 : ∫ y in E, g0 y ≤ 0 := by
      refine ge_of_tendsto htend_half ?_
      filter_upwards [Ioo_mem_nhdsGT hδ.1] with ε hε
      exact hg0_le ε hε
    have hge0 : 0 ≤ ∫ y in E, g0 y := setIntegral_nonneg hE_meas fun y hy ↦ (hg0_pos y hy).le
    have hzero : ∫ y in E, g0 y = 0 := le_antisymm hle0 hge0
    have hae_zero : g0 =ᵐ[volume.restrict E] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hE_meas).mpr (Filter.Eventually.of_forall fun y hy ↦ (hg0_pos y hy).le))
        hg0_int).mp hzero
    have hsub_null : E ⊆ {y : Euc n | g0 y ≠ 0} := fun y hy ↦ ne_of_gt (hg0_pos y hy)
    rw [← Measure.restrict_apply_self]
    exact measure_mono_null hsub_null (ae_iff.mp hae_zero)
  have hunion : (S \ RS) ∩ W ⊆
      ⋃ k : ℕ, ((S \ RS) ∩ W) ∩ {y : Euc n | (1 : ℝ) / ((k : ℝ) + 2) < ‖x₀ - y‖} := by
    intro y hy
    have hylt : inner ℝ y e < l := hlt_all y hy.1
    have hne : x₀ - y ≠ 0 := by
      intro h0
      have hxy : x₀ = y := sub_eq_zero.mp h0
      rw [← hxy, hx₀_eq] at hylt
      exact lt_irrefl l hylt
    have hpos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    refine Set.mem_iUnion.mpr ⟨k, hy, ?_⟩
    have hlt2 : (1 : ℝ) / ((k : ℝ) + 2) < (1 : ℝ) / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact hlt2.trans hk
  refine measure_mono_null hunion (measure_iUnion_null fun k ↦ hE_null _ ?_)
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; linarith

private lemma reflectHyperplane_eq_self_of_volume_sdiff_eq_zero
    {S : Set (Euc n)} (hS : IsC1BoundedOpen n S) {e : Euc n} (he : ‖e‖ = 1) (l : ℝ)
    (hvol : volume (S \ (reflectHyperplane e l '' S)) = 0) :
    reflectHyperplane e l '' S = S := by
  set R := reflectHyperplane e l
  set RS := R '' S
  have hmp : MeasurePreserving R volume volume := measurePreserving_reflectHyperplane he l
  have hinv : ∀ x, R (R x) = x := reflectHyperplane_involutive he l
  have hR_sdiff : R '' (S \ RS) = RS \ S := by
    ext y; constructor
    · rintro ⟨z, ⟨hzS, hzRS⟩, rfl⟩
      refine ⟨⟨z, hzS, rfl⟩, fun hRz ↦ hzRS ?_⟩
      exact ⟨R z, hRz, hinv z⟩
    · rintro ⟨⟨z, hzS, rfl⟩, hRz⟩
      refine ⟨z, ⟨hzS, ?_⟩, rfl⟩
      rintro ⟨w, hwS, hwz⟩
      have : R z = w := by rw [← hwz, hinv w]
      exact hRz (this ▸ hwS)
  have hRS_sdiff : volume (RS \ S) = 0 := by
    have hpre : R ⁻¹' (S \ RS) = RS \ S := by
      rw [← hR_sdiff]
      ext y; constructor
      · intro hy; exact ⟨R y, hy, hinv y⟩
      · rintro ⟨z, hz, rfl⟩; simpa [hinv z] using hz
    have hemb : MeasurableEmbedding R := by
      let hEquiv := reflectHyperplaneIsometryEquiv e he l
      have hfun : (hEquiv.toHomeomorph.toMeasurableEquiv : Euc n → Euc n) = R :=
        funext (reflectHyperplaneIsometryEquiv_apply he l)
      rw [← hfun]; exact hEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [← hpre, hmp.measure_preimage_emb hemb]
    exact hvol
  have hsymm : volume ((S \ RS) ∪ (RS \ S)) = 0 :=
    measure_union_null hvol hRS_sdiff
  exact (hS.eq_of_volume_symmDiff_eq_zero (isC1BoundedOpen_reflectHyperplane hS he l) hsymm).symm

private lemma inter_ball_eq_reflect_of_volume_sdiff_eq_zero
    {S : Set (Euc n)} (hS : IsC1BoundedOpen n S) {e : Euc n} (he : ‖e‖ = 1)
    {r : ℝ} {x₀ : Euc n} (hx₀ : inner ℝ x₀ e ≤ criticalMovingParam S e)
    (hvol : volume ((S \ (reflectHyperplane e (criticalMovingParam S e) '' S)) ∩
      Metric.ball x₀ r) = 0) :
    S ∩ Metric.ball x₀ r =
      (reflectHyperplane e (criticalMovingParam S e) '' S) ∩ Metric.ball x₀ r := by
  set l := criticalMovingParam S e
  set R := reflectHyperplane e l
  set RS := R '' S
  have hmp : MeasurePreserving R volume volume := measurePreserving_reflectHyperplane he l
  have hinv : ∀ x, R (R x) = x := reflectHyperplane_involutive he l
  have hemb : MeasurableEmbedding R := by
    let hEquiv := reflectHyperplaneIsometryEquiv e he l
    have hfun : (hEquiv.toHomeomorph.toMeasurableEquiv : Euc n → Euc n) = R :=
      funext (reflectHyperplaneIsometryEquiv_apply he l)
    rw [← hfun]; exact hEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hlt_all := (hS.sdiff_reflectHyperplane_subset_lt_critical he).1
  have hsub : (RS \ S) ∩ Metric.ball x₀ r ⊆ R ⁻¹' ((S \ RS) ∩ Metric.ball x₀ r) := by
    rintro y ⟨⟨⟨z, hzS, rfl⟩, hRz⟩, hyball⟩
    have hz_sdiff : z ∈ S \ RS := by
      refine ⟨hzS, ?_⟩
      rintro ⟨w, hwS, hwz⟩
      have : R z = w := by rw [← hwz, hinv w]
      exact hRz (this ▸ hwS)
    have hRyz : R (R z) = z := hinv z
    rw [Set.mem_preimage, hRyz]
    refine ⟨hz_sdiff, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hyball ⊢
    have hlt_z : inner ℝ z e < l := hlt_all z hz_sdiff
    rcases lt_or_eq_of_le hx₀ with hlt_x | heq_x
    · have hnorm := norm_sub_lt_norm_sub_reflectHyperplane he hlt_x hlt_z
      rw [norm_sub_rev z x₀]
      rw [norm_sub_rev (R z) x₀] at hyball
      exact hnorm.trans hyball
    · have hRx₀ : R x₀ = x₀ := (reflectHyperplane_eq_self_iff he l x₀).mpr heq_x
      have hnorm : ‖z - x₀‖ = ‖R z - x₀‖ := by
        conv_rhs => rw [← hRx₀]
        rw [reflectHyperplane_sub_eq_reflectLinear, norm_reflectLinear he]
      rw [hnorm]; exact hyball
  have hRS_null : volume ((RS \ S) ∩ Metric.ball x₀ r) = 0 := by
    have hpre_null : volume (R ⁻¹' ((S \ RS) ∩ Metric.ball x₀ r)) = 0 := by
      rw [hmp.measure_preimage_emb hemb]; exact hvol
    exact measure_mono_null hsub hpre_null
  have hsymm : volume (((S \ RS) ∪ (RS \ S)) ∩ Metric.ball x₀ r) = 0 := by
    rw [Set.union_inter_distrib_right]
    exact measure_union_null hvol hRS_null
  exact hS.inter_eq_of_volume_symmDiff_eq_zero (isC1BoundedOpen_reflectHyperplane hS he l)
    isOpen_ball hsymm

end ReflectionHelpers

/-! ### 2. Theorem 1.1: Globally supported strictly decreasing radial kernels -/

section GlobalKernel

private lemma isSmoothKernelApprox_integrable_deriv {n : ℕ} (hn : 1 ≤ n) {α α₁ : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ)
    (happrox : IsSmoothKernelApprox n α α₁ φ φ_eps)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖) volume := by
  have hα₁ : 0 < α₁ := (isGlobalDecreasingKernel_def n α α₁ φ ▸ hφ).2.1
  obtain ⟨hcd, hsign, ⟨C, hC, hbound⟩, _, _⟩ := isSmoothKernelApprox_def n α α₁ φ φ_eps ▸ happrox
  have hcd1 : ContDiffOn ℝ 1 (φ_eps ε) (Set.Ici 0) :=
    (hcd ε hε.1).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  refine integrable_radial_deriv_of_tail hn hcd1 zero_lt_one hC.le (α₁ := α₁ + 1)
    (by linarith) fun t ht ↦ ?_
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hb := hbound ε hε t ht0
  have hterm1 : 0 ≤ max (t ^ ((n : ℝ) - α)) (t ^ ((n : ℝ) + α₁)) * φ_eps ε t :=
    mul_nonneg (le_trans (Real.rpow_nonneg ht0.le _) (le_max_left _ _)) (hsign ε hε.1 t ht0.le).1
  have hterm2 : max (t ^ ((n : ℝ) - α + 1)) (t ^ ((n : ℝ) + α₁ + 1)) * |deriv (φ_eps ε) t| ≤ C := by
    linarith
  have hpow : t ^ ((n : ℝ) + (α₁ + 1)) * |deriv (φ_eps ε) t| ≤ C := by
    have hmax : t ^ ((n : ℝ) + (α₁ + 1)) ≤
        max (t ^ ((n : ℝ) - α + 1)) (t ^ ((n : ℝ) + α₁ + 1)) := by
      have : (n : ℝ) + (α₁ + 1) = (n : ℝ) + α₁ + 1 := by ring
      rw [this]; exact le_max_right _ _
    exact (mul_le_mul_of_nonneg_right hmax (abs_nonneg _)).trans hterm2
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)).mpr (by rwa [mul_comm])

private lemma theorem_1_1_global_of_tendstoC1 {n : ℕ} (hn : 1 ≤ n) {α α₁ : ℝ} {φ : ℝ → ℝ}
    {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ)
    (happrox : IsSmoothKernelApprox n α α₁ φ φ_eps)
    {Ω : Set (Euc n)} (hΩ : IsC1BoundedOpen n Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀)
    (hconv : TendstoC1OnFrontier Ω (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) Ω)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) Ω)) :
    ∃ (c : Euc n) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R := by
  obtain ⟨H₀, hH₀⟩ := hconst
  have hφ_def := isGlobalDecreasingKernel_def n α α₁ φ ▸ hφ
  have happrox_def := isSmoothKernelApprox_def n α α₁ φ φ_eps ▸ happrox
  have hΩ_meas : MeasurableSet Ω := (isC1BoundedOpen_def n Ω ▸ hΩ).1.measurableSet
  refine exists_eq_ball_of_all_directions_critical_symmetric hn hΩ fun e he ↦ ?_
  set l := criticalMovingParam Ω e
  set R := reflectHyperplane e l
  rcases hΩ.exists_critical_contact he with ⟨x₀, hcrit, hlt, hRx₀⟩ | ⟨x₀, hcrit⟩
  · have hx₀_fr : x₀ ∈ frontier Ω := (isInteriorCriticalTangency_iff.mp hcrit).1.1
    have hvol := volume_sdiff_inter_eq_zero_of_interior_contact hΩ MeasurableSet.univ he
      (hφ.integrable hn) hφ.strictAntiOn.antitoneOn hx₀_fr hlt
      (fun y hy ↦ by
        have hlt_y := (hΩ.sdiff_reflectHyperplane_subset_lt_critical he).1 y hy.1
        have hne : x₀ - y ≠ 0 := by
          intro h0
          have hxy : x₀ = y := sub_eq_zero.mp h0
          exact hx₀_fr.2 ((isC1BoundedOpen_def n Ω ▸ hΩ).1.interior_eq.symm ▸ hxy ▸ hy.1.1)
        have hpos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr hne
        have hlt_n := norm_sub_lt_norm_sub_reflectHyperplane he hlt hlt_y
        exact hφ.strictAntiOn hpos (hpos.trans hlt_n) hlt_n)
      (by rw [hH₀ x₀ hx₀_fr, hH₀ (R x₀) hRx₀])
    rw [Set.inter_univ] at hvol
    exact reflectHyperplane_eq_self_of_volume_sdiff_eq_zero hΩ he l hvol
  · have hcrit' := isBoundaryCriticalTangency_iff.mp hcrit
    have hx₀_fr : x₀ ∈ frontier Ω := hcrit'.1.1
    have hx₀_eq : inner ℝ x₀ e = l := hcrit'.1.2
    have horth : inner ℝ e (outwardNormal Ω x₀) = 0 := by
      rw [real_inner_comm]; exact hcrit'.2
    have htend := tendsto_tangentialDeriv_zero_of_const hΩ hconv hH₀ hx₀_fr horth
    have hvol := volume_sdiff_inter_eq_zero_of_boundary_contact hΩ MeasurableSet.univ he
      hx₀_eq htend
      (fun ε hε ↦ happrox.inner_gradient_nonlocalCurvature hn hφ hΩ_meas hε x₀ e)
      (fun ε hε ↦ isSmoothKernelApprox_integrable_deriv hn hφ happrox hε)
      (fun ε hε t ht ↦ (happrox_def.2.1 ε hε.1 t ht).2)
      happrox_def.2.2.2.2
      (fun y hy ↦ by
        have hlt_y := (hΩ.sdiff_reflectHyperplane_subset_lt_critical he).1 y hy.1
        have hne : x₀ - y ≠ 0 := by
          intro h0
          have hxy : x₀ = y := sub_eq_zero.mp h0
          rw [← hxy, hx₀_eq] at hlt_y
          exact lt_irrefl l hlt_y
        exact hφ_def.2.2.2.2.1 ‖x₀ - y‖ (norm_pos_iff.mpr hne))
    rw [Set.inter_univ] at hvol
    exact reflectHyperplane_eq_self_of_volume_sdiff_eq_zero hΩ he l hvol

/-- Alexandrov rigidity for globally supported strictly decreasing radial integrable kernels on
bounded $C^{1,\beta}$ domains with $\alpha + \beta > 1$: any such domain of constant nonlocal
mean curvature is a single open Euclidean ball. -/
theorem theorem_1_1_global_c1Holder {n : ℕ} (hn : 1 ≤ n) {α α₁ β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n β Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R := by
  obtain ⟨φ_eps, happrox⟩ := exists_smoothKernelApprox hφ
  exact theorem_1_1_global_of_tendstoC1 hn hφ happrox (IsC1HolderBoundedOpen.isC1BoundedOpen hΩ)
    hconst (lemma_2_1_global_c1_convergence hn hβ hαβ hφ happrox hΩ)

/-- Alexandrov rigidity for globally supported strictly decreasing radial integrable kernels with
$\alpha > 1$ on bounded $C^1$ domains: any such domain of constant nonlocal mean curvature is a
single open Euclidean ball. -/
theorem theorem_1_1_global_of_gt_one {n : ℕ} (hn : 1 ≤ n) {α α₁ : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ}
    (hφ : IsGlobalDecreasingKernel n α α₁ φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R := by
  obtain ⟨φ_eps, happrox⟩ := exists_smoothKernelApprox hφ
  exact theorem_1_1_global_of_tendstoC1 hn hφ happrox hΩ hconst
    (lemma_2_1_global_c1_convergence_of_gt_one hn hα hφ happrox hΩ)

end GlobalKernel

/-! ### 3. Theorem 1.2: Compactly supported smooth decreasing radial kernels -/

section CompactSmoothKernel

private lemma isCompactSmoothKernelApprox_integrable_deriv {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    (happrox : IsCompactSmoothKernelApprox n r α φ φ_eps)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun z : Euc n ↦ deriv (φ_eps ε) ‖z‖) volume := by
  have hr : 0 < r := (isCompactSmoothDecreasingKernel_def n r α φ ▸ hφ).1
  obtain ⟨hcd, _, hsupp, _, _, _⟩ := isCompactSmoothKernelApprox_def n r α φ φ_eps ▸ happrox
  have hcd1 : ContDiffOn ℝ 1 (φ_eps ε) (Set.Ici 0) :=
    (hcd ε hε).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  refine integrable_radial_deriv_of_tail hn hcd1 (R := r + 1) (C := 0) (α₁ := 1)
    (by linarith) le_rfl zero_lt_one fun t ht ↦ ?_
  have heq : φ_eps ε =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (by linarith : r < t)] with s hs
    exact hsupp ε hε s hs.le
  rw [heq.deriv_eq, deriv_const, abs_zero, zero_div]

private lemma rCluster_eq_ball_compact_smooth {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    {φ : ℝ → ℝ} {φ_eps : ℝ → ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    (happrox : IsCompactSmoothKernelApprox n r α φ φ_eps)
    {S : Set (Euc n)} (hS : IsC1BoundedOpen n S) (hchain : IsRChainConnected r S)
    {H₀ : ℝ} (hconst : ∀ x ∈ frontier S, nonlocalCurvature (fun z ↦ φ ‖z‖) S x = H₀)
    (hconv : TendstoC1OnFrontier S (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) S)
      (nonlocalCurvature (fun z ↦ φ ‖z‖) S)) :
    ∃ (c : Euc n) (R : ℝ), 0 < R ∧ S = Metric.ball c R := by
  have hφ_def := isCompactSmoothDecreasingKernel_def n r α φ ▸ hφ
  have hr : 0 < r := hφ_def.1
  have hφ_zero : ∀ t ≥ r, φ t = 0 := hφ_def.2.2.2.2.2.1
  have happrox_def := isCompactSmoothKernelApprox_def n r α φ φ_eps ▸ happrox
  have hS_meas : MeasurableSet S := (isC1BoundedOpen_def n S ▸ hS).1.measurableSet
  refine exists_eq_ball_of_all_directions_critical_symmetric hn hS fun e he ↦ ?_
  set l := criticalMovingParam S e
  set R := reflectHyperplane e l
  have hint : ∀ z ∈ frontier S, inner ℝ z e < l → R z ∈ frontier S →
      S ∩ Metric.ball z r = (R '' S) ∩ Metric.ball z r := by
    intro z hz_fr hz_lt hRz_fr
    have hvol := volume_sdiff_inter_eq_zero_of_interior_contact hS isOpen_ball.measurableSet he
      (hφ.integrable hn) hφ.antitoneOn hz_fr hz_lt
      (fun y hy ↦ by
        have hlt_y := (hS.sdiff_reflectHyperplane_subset_lt_critical he).1 y hy.1
        have hne : z - y ≠ 0 := by
          intro h0
          have hzy : z = y := sub_eq_zero.mp h0
          exact hz_fr.2 ((isC1BoundedOpen_def n S ▸ hS).1.interior_eq.symm ▸ hzy ▸ hy.1.1)
        have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr hne
        have hlt_r : ‖z - y‖ < r := by
          have hb : dist y z < r := hy.2
          rwa [dist_eq_norm, norm_sub_rev] at hb
        have hlt_n : ‖z - y‖ < ‖z - R y‖ :=
          norm_sub_lt_norm_sub_reflectHyperplane he hz_lt hlt_y
        by_cases hle : ‖z - R y‖ ≤ r
        · exact hφ.strictAntiOn ⟨hpos, hlt_r.le⟩ ⟨hpos.trans hlt_n, hle⟩ hlt_n
        · push Not at hle
          rw [hφ_zero ‖z - R y‖ hle.le, ← hφ_zero r le_rfl]
          exact hφ.strictAntiOn ⟨hpos, hlt_r.le⟩ ⟨hr, le_rfl⟩ hlt_r)
      (by rw [hconst z hz_fr, hconst (R z) hRz_fr])
    exact inter_ball_eq_reflect_of_volume_sdiff_eq_zero hS he hz_lt.le hvol
  have hbdry : ∀ z ∈ frontier S, inner ℝ z e = l → inner ℝ (outwardNormal S z) e = 0 →
      S ∩ Metric.ball z r = (R '' S) ∩ Metric.ball z r := by
    intro z hz_fr hz_eq hz_orth
    have horth : inner ℝ e (outwardNormal S z) = 0 := by
      rw [real_inner_comm]; exact hz_orth
    have htend := tendsto_tangentialDeriv_zero_of_const hS hconv hconst hz_fr horth
    have hvol := volume_sdiff_inter_eq_zero_of_boundary_contact hS isOpen_ball.measurableSet he
      hz_eq htend
      (fun ε hε ↦ happrox.inner_gradient_nonlocalCurvature hn hφ hS_meas hε.1 z e)
      (fun ε hε ↦ isCompactSmoothKernelApprox_integrable_deriv hn hφ happrox hε.1)
      (fun ε hε t ht ↦ (happrox_def.2.1 ε hε.1 t ht).2)
      happrox_def.2.2.2.2.2
      (fun y hy ↦ by
        have hlt_y := (hS.sdiff_reflectHyperplane_subset_lt_critical he).1 y hy.1
        have hne : z - y ≠ 0 := by
          intro h0
          have hzy : z = y := sub_eq_zero.mp h0
          rw [← hzy, hz_eq] at hlt_y
          exact lt_irrefl l hlt_y
        have hpos : 0 < ‖z - y‖ := norm_pos_iff.mpr hne
        have hlt_r : ‖z - y‖ < r := by
          have hb : dist y z < r := hy.2
          rwa [dist_eq_norm, norm_sub_rev] at hb
        exact hφ_def.2.2.2.2.1 ‖z - y‖ ⟨hpos, hlt_r⟩)
    exact inter_ball_eq_reflect_of_volume_sdiff_eq_zero hS he hz_eq.le hvol
  have hinit : ∃ z₀ ∈ frontier S, S ∩ Metric.ball z₀ r = (R '' S) ∩ Metric.ball z₀ r := by
    rcases hS.exists_critical_contact he with ⟨z₀, hcrit, hlt, hRz₀⟩ | ⟨z₀, hcrit⟩
    · have hz₀ : z₀ ∈ frontier S := (isInteriorCriticalTangency_iff.mp hcrit).1.1
      exact ⟨z₀, hz₀, hint z₀ hz₀ hlt hRz₀⟩
    · have hcrit' := isBoundaryCriticalTangency_iff.mp hcrit
      exact ⟨z₀, hcrit'.1.1, hbdry z₀ hcrit'.1.1 hcrit'.1.2 hcrit'.2⟩
  exact reflectHyperplane_eq_self_of_rChainConnected hr hS hchain he hinit hint hbdry

private lemma theorem_1_2_compact_smooth_core {n : ℕ} (hn : 1 ≤ n) {r α : ℝ} {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    {Ω : Set (Euc n)} (hΩ : IsC1BoundedOpen n Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀)
    (hcluster_conv : ∀ φ_eps, IsCompactSmoothKernelApprox n r α φ φ_eps →
      ∀ S : Set (Euc n), IsC1BoundedOpen n S → S ⊆ Ω → IsOpen (Ω \ S) →
        TendstoC1OnFrontier S (fun ε ↦ nonlocalCurvature (fun z ↦ φ_eps ε ‖z‖) S)
          (nonlocalCurvature (fun z ↦ φ ‖z‖) S)) :
    IsSeparatedBallUnion r Ω := by
  obtain ⟨H₀, hH₀⟩ := hconst
  obtain ⟨φ_eps, happrox⟩ := exists_compactSmoothKernelApprox hφ
  have hφ_def := isCompactSmoothDecreasingKernel_def n r α φ ▸ hφ
  have hr : 0 < r := hφ_def.1
  have hφ_supp : ∀ z : Euc n, r ≤ ‖z‖ → φ ‖z‖ = 0 := fun z hz ↦ hφ_def.2.2.2.2.2.1 ‖z‖ hz
  obtain ⟨k, hk, S, hS_c1, hS_chain, hS_props, _, hS_sep, hΩ_eq⟩ :=
    exists_rCluster_decomposition hr hΩ
  have hS_const : ∀ i : Fin k, ∀ x ∈ frontier (S i),
      nonlocalCurvature (fun z ↦ φ ‖z‖) (S i) x = H₀ := by
    intro i x hx
    have hsep_x : ∀ y ∈ Ω \ S i, r ≤ dist x y := by
      intro y ⟨hyΩ, hySi⟩
      rw [hΩ_eq, Set.mem_iUnion] at hyΩ
      obtain ⟨j, hySj⟩ := hyΩ
      have hij : i ≠ j := fun h ↦ hySi (h ▸ hySj)
      exact hS_sep i j hij x (frontier_subset_closure hx) y (subset_closure hySj)
    rw [nonlocalCurvature_eq_of_dist_sdiff_ge hφ_supp (hS_props i).1 hsep_x]
    exact hH₀ x ((hS_props i).2.2.1 hx)
  have hS_ball : ∀ i : Fin k, ∃ (c : Euc n) (R : ℝ), 0 < R ∧ S i = Metric.ball c R := by
    intro i
    exact rCluster_eq_ball_compact_smooth hn hφ happrox (hS_c1 i) (hS_chain i) (hS_const i)
      (hcluster_conv φ_eps happrox (S i) (hS_c1 i) (hS_props i).1 (hS_props i).2.1)
  choose c R hR_pos hS_eq using hS_ball
  refine isSeparatedBallUnion_of_rCluster_balls hr hk (c := c) hR_pos ?_ ?_
  · intro i j hij x hx y hy
    rw [← hS_eq i] at hx
    rw [← hS_eq j] at hy
    exact hS_sep i j hij x hx y hy
  · rw [hΩ_eq]
    simp_rw [hS_eq]

private lemma isEqualRadiusSeparatedBallUnion_of_compact_smooth {n : ℕ} (hn : 2 ≤ n)
    {r α : ℝ} {φ : ℝ → ℝ} (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    {Ω : Set (Euc n)} (hsep : IsSeparatedBallUnion r Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀) :
    IsEqualRadiusSeparatedBallUnion r Ω := by
  have hφ_def := isCompactSmoothDecreasingKernel_def n r α φ ▸ hφ
  have hr : 0 < r := hφ_def.1
  have hφ_zero : ∀ t ≥ r, φ t = 0 := hφ_def.2.2.2.2.2.1
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Euc n) := by
    refine ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ ?_⟩
    have := congrArg (fun v : Euc n ↦ v ⟨0, by omega⟩) h
    simp at this
  let J : Euc n → ℝ := fun z ↦ if z = 0 then 0 else φ ‖z‖
  have hJ_ae : J =ᵐ[volume] fun z : Euc n ↦ φ ‖z‖ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n))] with z hz
    have hz' : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    simp [J, hz']
  have hJ_curv : ∀ x : Euc n, nonlocalCurvature J Ω x = nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x := by
    intro x
    rw [nonlocalCurvature_def, nonlocalCurvature_def]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with y hy
    have hxy : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Set.mem_compl_singleton_iff.mp hy))
    simp [J, hxy]
  refine isEqualRadiusSeparatedBallUnion_of_const_nonlocalCurvature hn hr (J := J)
    (fun x y hxy ↦ by
      have h0 : x = 0 ↔ y = 0 := by
        rw [← norm_eq_zero (a := x), ← norm_eq_zero (a := y), hxy]
      by_cases hx : x = 0
      · simp [J, hx, h0.mp hx]
      · simp [J, hx, mt h0.mpr hx, hxy])
    ((hφ.integrable hn1).congr hJ_ae.symm)
    (fun z ↦ by
      by_cases hz : z = 0
      · simp [J, hz]
      · simp only [J, hz, ↓reduceIte]
        exact hφ_def.2.2.2.1 ‖z‖ (norm_pos_iff.mpr hz))
    (fun z hz0 hzr ↦ by
      have hz : z ≠ 0 := norm_pos_iff.mp hz0
      simp only [J, hz, ↓reduceIte]
      rw [← hφ_zero r le_rfl]
      exact hφ.strictAntiOn ⟨hz0, hzr.le⟩ ⟨hr, le_rfl⟩ hzr)
    (fun z hzr ↦ by
      have hz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hzr)
      simp only [J, hz, ↓reduceIte]
      exact hφ_zero ‖z‖ hzr)
    hsep ?_
  obtain ⟨H₀, hH₀⟩ := hconst
  exact ⟨H₀, fun x hx ↦ by rw [hJ_curv x]; exact hH₀ x hx⟩

/-- Rigidity for compactly supported smooth decreasing radial integrable kernels on bounded
$C^{1,\beta}$ domains with $\alpha + \beta > 1$: any such domain of constant nonlocal mean
curvature is a finite union of pairwise $r$-separated open Euclidean balls. -/
theorem theorem_1_2_compact_smooth_c1Holder {n : ℕ} (hn : 1 ≤ n) {r α β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n β Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀) :
    IsSeparatedBallUnion r Ω := by
  refine theorem_1_2_compact_smooth_core hn hφ (IsC1HolderBoundedOpen.isC1BoundedOpen hΩ) hconst
    fun _ happrox S hS hSsub hVo ↦ ?_
  have hS_holder : IsC1HolderBoundedOpen n β S :=
    isC1HolderBoundedOpen_of_clopen_subset hΩ hSsub
      (isC1BoundedOpen_def n S ▸ hS).2.2.1 (isC1BoundedOpen_def n S ▸ hS).1 hVo
  exact section_3_compact_smooth_c1_convergence hn hβ hαβ hφ happrox hS_holder

/-- Rigidity for compactly supported smooth decreasing radial integrable kernels with $\alpha > 1$
on bounded $C^1$ domains: any such domain of constant nonlocal mean curvature is a finite union of
pairwise $r$-separated open Euclidean balls. -/
theorem theorem_1_2_compact_smooth_of_gt_one {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀) :
    IsSeparatedBallUnion r Ω :=
  theorem_1_2_compact_smooth_core hn hφ hΩ hconst fun _ happrox _ hS _ _ ↦
    section_3_compact_smooth_c1_convergence_of_gt_one hn hα hφ happrox hS

/-- Equal-radius rigidity in dimension $n \ge 2$ for compactly supported smooth decreasing radial
integrable kernels on bounded $C^{1,\beta}$ domains with $\alpha + \beta > 1$: any such domain of
constant nonlocal mean curvature is a finite union of pairwise $r$-separated open balls of equal
radius. -/
theorem theorem_1_2_compact_smooth_equalRadius_c1Holder {n : ℕ} (hn : 2 ≤ n) {r α β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n β Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀) :
    IsEqualRadiusSeparatedBallUnion r Ω :=
  isEqualRadiusSeparatedBallUnion_of_compact_smooth hn hφ
    (theorem_1_2_compact_smooth_c1Holder (by omega) hβ hαβ hφ hΩ hconst) hconst

/-- Equal-radius rigidity in dimension $n \ge 2$ for compactly supported smooth decreasing radial
integrable kernels with $\alpha > 1$ on bounded $C^1$ domains: any such domain of constant
nonlocal mean curvature is a finite union of pairwise $r$-separated open balls of equal radius. -/
theorem theorem_1_2_compact_smooth_equalRadius_of_gt_one {n : ℕ} (hn : 2 ≤ n) {r α : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀) :
    IsEqualRadiusSeparatedBallUnion r Ω :=
  isEqualRadiusSeparatedBallUnion_of_compact_smooth hn hφ
    (theorem_1_2_compact_smooth_of_gt_one (by omega) hα hφ hΩ hconst) hconst

/-- Connected single-ball rigidity for compactly supported smooth decreasing radial integrable
kernels on bounded $C^{1,\beta}$ domains with $\alpha + \beta > 1$. -/
theorem theorem_1_2_compact_smooth_connected_c1Holder {n : ℕ} (hn : 1 ≤ n) {r α β : ℝ}
    (hβ : 0 < β) (hαβ : 1 < α + β) {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n β Ω)
    (hconn : IsPreconnected Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R :=
  (theorem_1_2_compact_smooth_c1Holder hn hβ hαβ hφ hΩ hconst).exists_eq_ball_of_isPreconnected
    (isCompactSmoothDecreasingKernel_def n r α φ ▸ hφ).1.le hconn

/-- Connected single-ball rigidity for compactly supported smooth decreasing radial integrable
kernels with $\alpha > 1$ on bounded $C^1$ domains. -/
theorem theorem_1_2_compact_smooth_connected_of_gt_one {n : ℕ} (hn : 1 ≤ n) {r α : ℝ}
    (hα : 1 < α) {φ : ℝ → ℝ}
    (hφ : IsCompactSmoothDecreasingKernel n r α φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    (hconn : IsPreconnected Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, nonlocalCurvature (fun z ↦ φ ‖z‖) Ω x = H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R :=
  (theorem_1_2_compact_smooth_of_gt_one hn hα hφ hΩ hconst).exists_eq_ball_of_isPreconnected
    (isCompactSmoothDecreasingKernel_def n r α φ ▸ hφ).1.le hconn

end CompactSmoothKernel

end Papers.arxiv_2212_01530

end

end
