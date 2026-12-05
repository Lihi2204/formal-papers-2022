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

public import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
public import PaperLib.Geometry.HypersurfaceRigidity.NonlocalPerimeter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2212_01530.Defs
public import Papers.arxiv_2212_01530.DomainGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Alexandrov Moving-Plane Infrastructure and $C^1$ Domain Components

Provides the geometric and topological moving-plane infrastructure for bounded $C^1$ domains
`Ω ⊆ ℝⁿ`:

1. Regularity of $C^1$ domains: `interior (closure Ω) = Ω`, measure-zero symmetric difference
   implies equality, $C^1$ / $C^{1,\beta}$ regularity and finiteness of connected components with
   pairwise disjoint closures, and the 1D ball characterization.
2. Alexandrov moving-plane startup, lower boundedness of admissible parameters, inclusion of the
   reflected cap down to the critical parameter, the segment and exterior-ray properties, and the
   critical contact dichotomy (interior tangency vs. orthogonal boundary tangency).

## Main declarations

- `IsC1BoundedOpen.interior_closure_eq`, `IsC1BoundedOpen.inter_eq_of_volume_symmDiff_eq_zero`,
  `IsC1BoundedOpen.eq_of_volume_symmDiff_eq_zero`
- `IsC1BoundedOpen.frontier_connectedComponent_subset`,
  `IsC1BoundedOpen.isC1BoundedOpen_connectedComponent`,
  `IsC1HolderBoundedOpen.isC1HolderBoundedOpen_connectedComponent`,
  `IsC1BoundedOpen.outwardNormal_connectedComponent`,
  `IsC1BoundedOpen.disjoint_closure_connectedComponent`,
  `IsC1BoundedOpen.exists_pos_dist_closure_connectedComponent`,
  `IsC1BoundedOpen.finite_connectedComponents`,
  `exists_ball_of_isPreconnected_dim_one`,
  `IsC1BoundedOpen.mem_connectedComponent_dim_one`,
  `IsC1BoundedOpen.connectedComponent_eq_ball_dim_one`
- `inner_lt_initialTangentParam_of_mem`,
  `IsC1BoundedOpen.exists_admissibleMovingParam_lt`,
  `IsC1BoundedOpen.bddBelow_admissibleMovingParams`,
  `IsC1BoundedOpen.criticalMovingParam_lt_initialTangentParam`,
  `IsC1BoundedOpen.reflectHyperplane_movingCap_subset_of_ge_critical`,
  `IsC1BoundedOpen.sdiff_reflectHyperplane_subset_lt_critical`,
  `IsC1BoundedOpen.segment_subset_of_mem_movingCap_critical`,
  `IsC1BoundedOpen.ray_disjoint_of_notMem_ge_critical`,
  `IsC1BoundedOpen.exists_critical_contact`

## Source correspondence

Supports the moving-plane proofs of Theorems 1.1, 1.2, 1.3, and 1.4 in Sections 2–5 of
`arXiv:2212.01530`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient NNReal Topology

/-! ### 1. $C^1$ domain regularity, measure-zero equality, and connected components -/

section C1RegularityAndComponents

variable {n : ℕ}

private lemma hasDerivAt_comp_line {U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x v : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hxU : x ∈ U) (hφcd : ContDiffOn ℝ 1 φ U) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (inner ℝ (gradient φ x) v) 0 := by
  have hf : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x)) (x + (0 : ℝ) • v) := by
    simp only [zero_smul, add_zero]
    exact hasGradientAt_iff_hasFDerivAt.mp
      ((hφcd.differentiableOn one_ne_zero x hxU).differentiableAt
        (hU.mem_nhds hxU)).hasGradientAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hf.comp_hasDerivAt 0 hline

private lemma continuousOn_gradient_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hφcd : ContDiffOn ℝ 1 φ U) :
    ContinuousOn (gradient φ) U := by
  have hfd : ContinuousOn (fderiv ℝ φ) U :=
    (hφcd.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun y hy ↦
      (fderivWithin_of_isOpen hU hy).symm
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
    hfd

private lemma exists_pos_step_neg_of_inner_gradient_neg {U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {p v : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hpU : p ∈ U) (hφcd : ContDiffOn ℝ 1 φ U) (hφp : φ p = 0)
    (hv : inner ℝ (gradient φ p) v < 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ U ∧ φ (p + t • v) < 0 := by
  have hd : HasDerivAt (fun t : ℝ ↦ φ (p + t • v)) (inner ℝ (gradient φ p) v) 0 :=
    hasDerivAt_comp_line hU hpU hφcd
  have hIoi_sub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (p + t • v) - φ p)) (𝓝[>] 0)
      (𝓝 (inner ℝ (gradient φ p) v)) := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 hIoi_sub)
  have hcont : Continuous (fun t : ℝ ↦ p + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmemU : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ U := by
    have h0 : p + (0 : ℝ) • v ∈ U := by simpa using hpU
    exact nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds h0))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ U ∧ φ (p + t • v) < 0 ∧ 0 < t := by
    filter_upwards [hmemU, hslope.eventually (gt_mem_nhds hv), self_mem_nhdsWithin]
      with t htU htlt htpos
    refine ⟨htU, ?_, htpos⟩
    rw [hφp, sub_zero] at htlt
    have hinv : 0 < t⁻¹ := inv_pos.mpr htpos
    nlinarith
  obtain ⟨t, htU, htφ, htpos⟩ := hev.exists
  exact ⟨t, htpos, htU, htφ⟩

private lemma antitoneOn_comp_sub_smul {U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {y v : EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hU : IsOpen U) (hφcd : ContDiffOn ℝ 1 φ U)
    (hmem : ∀ t ∈ Set.Icc 0 T, y - t • v ∈ U)
    (hpos : ∀ t ∈ Set.Icc 0 T, 0 < inner ℝ (gradient φ (y - t • v)) v) :
    AntitoneOn (fun t : ℝ ↦ φ (y - t • v)) (Set.Icc 0 T) := by
  have hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s : ℝ ↦ φ (y - s • v)) (-inner ℝ (gradient φ (y - t • v)) v) t := by
    intro t ht
    have hU_t : y - t • v ∈ U := hmem t ht
    have hf : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ (y - t • v)))
        (y - t • v) :=
      hasGradientAt_iff_hasFDerivAt.mp
        ((hφcd.differentiableOn one_ne_zero _ hU_t).differentiableAt
          (hU.mem_nhds hU_t)).hasGradientAt
    have hg : HasDerivAt (fun s : ℝ ↦ y - s • v) (-v) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_sub y
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, inner_neg_right] using
      hf.comp_hasDerivAt t hg
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  rw [(hderiv t (interior_subset ht)).deriv]
  linarith [hpos t (interior_subset ht)]

private lemma tendsto_inv_add_one_atTop :
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k ↦ one_div ((k : ℝ) + 1)

private lemma exists_mem_open_pos_of_defining_fn {U V : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hU : IsOpen U) (hxU : x ∈ U) (hV : IsOpen V) (hxV : x ∈ V)
    (hφcd : ContDiffOn ℝ 1 φ U) (hφx : φ x = 0) (hφne : gradient φ x ≠ 0) :
    ∃ y ∈ V ∩ U, 0 < φ y := by
  set v := gradient φ x
  have hd : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (inner ℝ v v) 0 :=
    hasDerivAt_comp_line hU hxU hφcd
  have hpos_d : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hφne) 2
  have hIoi_sub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (x + t • v) - φ x)) (𝓝[>] 0)
      (𝓝 (inner ℝ v v)) := by
    simpa [smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 hIoi_sub)
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ V ∩ U := by
    have h0 : x + (0 : ℝ) • v ∈ V ∩ U := by simpa using And.intro hxV hxU
    exact nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds ((hV.inter hU).mem_nhds h0))
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (φ (x + t • v) - φ x) :=
    hslope.eventually (lt_mem_nhds hpos_d)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∈ V ∩ U ∧ 0 < φ (x + t • v) := by
    filter_upwards [hmem, hgt, self_mem_nhdsWithin] with t htVU htgt htpos
    refine ⟨htVU, ?_⟩
    rw [hφx, sub_zero] at htgt
    have hinv : 0 < t⁻¹ := inv_pos.mpr htpos
    nlinarith
  obtain ⟨t, ht⟩ := hev.exists
  exact ⟨x + t • v, ht.1, ht.2⟩

/-- For any bounded $C^1$ open set `Ω`, `interior (closure Ω) = Ω`. -/
theorem IsC1BoundedOpen.interior_closure_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) : interior (closure Ω) = Ω := by
  obtain ⟨hopen, _, _, hch⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  refine Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hopen)
  by_contra hxΩ
  have hxfr : x ∈ frontier Ω := ⟨interior_subset hx, by rwa [hopen.interior_eq]⟩
  obtain ⟨U, hU, hxU, φ, hφcd, hφlt, hφeq, hφne⟩ := hch x hxfr
  obtain ⟨y, ⟨hyint, hyU⟩, hypos⟩ :=
    exists_mem_open_pos_of_defining_fn hU hxU isOpen_interior hx hφcd ((hφeq x hxU).mp hxfr) hφne
  have hpos_open : IsOpen (U ∩ φ ⁻¹' Set.Ioi 0) :=
    hφcd.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  have hdisj : Disjoint (U ∩ φ ⁻¹' Set.Ioi 0) Ω :=
    Set.disjoint_left.mpr fun z ⟨hzU, hzpos⟩ hzΩ ↦
      lt_asymm ((hφlt z hzU).mp hzΩ) (Set.mem_Ioi.mp (Set.mem_preimage.mp hzpos))
  have hy_not_cl : y ∉ closure Ω := by
    intro hcl
    obtain ⟨z, hz1, hz2⟩ := _root_.mem_closure_iff.mp hcl _ hpos_open ⟨hyU, hypos⟩
    exact Set.disjoint_left.mp hdisj hz1 hz2
  exact hy_not_cl (interior_subset hyint)

/-- Two bounded $C^1$ open sets whose symmetric difference inside an open set `W` has Lebesgue
measure zero coincide on `W`. -/
theorem IsC1BoundedOpen.inter_eq_of_volume_symmDiff_eq_zero
    {Ω₁ Ω₂ W : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsC1BoundedOpen n Ω₁) (h₂ : IsC1BoundedOpen n Ω₂) (hW : IsOpen W)
    (hvol : volume (((Ω₁ \ Ω₂) ∪ (Ω₂ \ Ω₁)) ∩ W) = 0) :
    Ω₁ ∩ W = Ω₂ ∩ W := by
  have haux : ∀ {A B : Set (EuclideanSpace ℝ (Fin n))},
      IsC1BoundedOpen n A → IsC1BoundedOpen n B →
      volume ((A \ B) ∩ W) = 0 → A ∩ W ⊆ B ∩ W := by
    intro A B hA hB hAB x ⟨hxA, hxW⟩
    obtain ⟨hAopen, _, _, _⟩ := (isC1BoundedOpen_iff n A).mp hA
    refine ⟨?_, hxW⟩
    by_contra hxB
    have hnot_sub : ¬ (A ∩ W ⊆ closure B) := fun hsub ↦ by
      have hxint : x ∈ interior (closure B) :=
        interior_maximal hsub (hAopen.inter hW) ⟨hxA, hxW⟩
      rw [hB.interior_closure_eq] at hxint
      exact hxB hxint
    obtain ⟨y, hyAW, hy_ncl⟩ := Set.not_subset.mp hnot_sub
    have hVopen : IsOpen (A ∩ W ∩ (closure B)ᶜ) :=
      (hAopen.inter hW).inter isClosed_closure.isOpen_compl
    have hVne : (A ∩ W ∩ (closure B)ᶜ).Nonempty := ⟨y, hyAW, hy_ncl⟩
    have hVsub : A ∩ W ∩ (closure B)ᶜ ⊆ (A \ B) ∩ W := fun z ⟨⟨hzA, hzW⟩, hznc⟩ ↦
      ⟨⟨hzA, fun hzB ↦ hznc (subset_closure hzB)⟩, hzW⟩
    have hpos : 0 < volume (A ∩ W ∩ (closure B)ᶜ) := hVopen.measure_pos volume hVne
    have hle : volume (A ∩ W ∩ (closure B)ᶜ) ≤ volume ((A \ B) ∩ W) := measure_mono hVsub
    rw [hAB] at hle
    exact not_lt_of_ge hle hpos
  have h12 : volume ((Ω₁ \ Ω₂) ∩ W) = 0 :=
    measure_mono_null (Set.inter_subset_inter_left W Set.subset_union_left) hvol
  have h21 : volume ((Ω₂ \ Ω₁) ∩ W) = 0 :=
    measure_mono_null (Set.inter_subset_inter_left W Set.subset_union_right) hvol
  exact Subset.antisymm (haux h₁ h₂ h12) (haux h₂ h₁ h21)

/-- Two bounded $C^1$ open sets whose symmetric difference has Lebesgue measure zero are equal. -/
theorem IsC1BoundedOpen.eq_of_volume_symmDiff_eq_zero
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsC1BoundedOpen n Ω₁) (h₂ : IsC1BoundedOpen n Ω₂)
    (hvol : volume ((Ω₁ \ Ω₂) ∪ (Ω₂ \ Ω₁)) = 0) :
    Ω₁ = Ω₂ := by
  have h := h₁.inter_eq_of_volume_symmDiff_eq_zero h₂ isOpen_univ (by simpa using hvol)
  simpa using h

private lemma exists_ball_single_connectedComponent {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U) (hpU : p ∈ U)
    (hφcd : ContDiffOn ℝ 1 φ U) (hφlt : ∀ y ∈ U, y ∈ Ω ↔ φ y < 0)
    (hφp : φ p = 0) (hφne : gradient φ p ≠ 0) :
    ∃ (ε : ℝ) (q : EuclideanSpace ℝ (Fin n)), 0 < ε ∧ Metric.ball p ε ⊆ U ∧ q ∈ Ω ∧
      ∀ y ∈ Metric.ball p ε ∩ Ω, connectedComponentIn Ω y = connectedComponentIn Ω q := by
  set g₀ := gradient φ p
  set c := ‖g₀‖
  have hc : 0 < c := norm_pos_iff.mpr hφne
  set v := c⁻¹ • g₀
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
  have hg₀_eq : g₀ = c • v := by rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hgrad_cont : ContinuousOn (gradient φ) U := continuousOn_gradient_of_contDiffOn hU hφcd
  have hnhds : U ∩ {y | ‖gradient φ y - g₀‖ < c / 4} ∈ 𝓝 p := by
    have hopen : IsOpen (U ∩ {y | ‖gradient φ y - g₀‖ < c / 4}) := by
      have hsub : ContinuousOn (fun y ↦ ‖gradient φ y - g₀‖) U :=
        (hgrad_cont.sub continuousOn_const).norm
      exact hsub.isOpen_inter_preimage hU isOpen_Iio
    exact hopen.mem_nhds ⟨hpU, by change ‖g₀ - g₀‖ < c / 4; rw [sub_self, norm_zero]; linarith⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hballU : Metric.ball p r ⊆ U := fun y hy ↦ (hball hy).1
  have hgrad_err : ∀ y ∈ Metric.ball p r, ‖gradient φ y - g₀‖ < c / 4 := fun y hy ↦ (hball hy).2
  have hgv : inner ℝ g₀ v = c := by
    rw [hg₀_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  have hgrad_inner : ∀ y ∈ Metric.ball p r, 3 * c / 4 < inner ℝ (gradient φ y) v := by
    intro y hy
    have h1 : |inner ℝ (gradient φ y - g₀) v| ≤ ‖gradient φ y - g₀‖ * ‖v‖ :=
      abs_real_inner_le_norm _ _
    rw [hv, mul_one, inner_sub_left, hgv] at h1
    have h2 := hgrad_err y hy
    linarith [neg_abs_le (inner ℝ (gradient φ y) v - c)]
  have hmvt : ∀ z ∈ Metric.ball p r, |φ z - inner ℝ g₀ (z - p)| ≤ (c / 4) * ‖z - p‖ := by
    intro z hz
    set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - inner ℝ g₀ (y - p)
    have hfd : ∀ y ∈ Metric.ball p r,
        HasFDerivWithinAt ψ (InnerProductSpace.toDual ℝ _ (gradient φ y - g₀))
          (Metric.ball p r) y := by
      intro y hy
      have h1 : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ y)) y :=
        hasGradientAt_iff_hasFDerivAt.mp
          ((hφcd.differentiableOn one_ne_zero y (hballU hy)).differentiableAt
            (hU.mem_nhds (hballU hy))).hasGradientAt
      have h2 : HasFDerivAt (fun w ↦ inner ℝ g₀ (w - p))
          (InnerProductSpace.toDual ℝ _ g₀) y := by
        have h := (innerSL ℝ g₀).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const p)
        have hclm : (innerSL ℝ g₀).comp (ContinuousLinearMap.id ℝ _) =
            InnerProductSpace.toDual ℝ _ g₀ := by ext w; simp
        rwa [hclm] at h
      have hsub := (h1.sub h2).hasFDerivWithinAt (s := Metric.ball p r)
      rwa [← map_sub] at hsub
    have hnorm_le : ∀ y ∈ Metric.ball p r,
        ‖InnerProductSpace.toDual ℝ _ (gradient φ y - g₀)‖ ≤ c / 4 := by
      intro y hy
      rw [LinearIsometryEquiv.norm_map]
      exact (hgrad_err y hy).le
    have hlip := (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hnorm_le
      (Metric.mem_ball_self hr) hz
    have hψp : ψ p = 0 := by simp [ψ, hφp]
    simpa [ψ, hψp, Real.norm_eq_abs] using hlip
  set q := p - (r / 2) • v
  have hq_ball : q ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm, show q - p = -(r / 2) • v by simp [q], norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr), hv, mul_one]
    linarith
  have hqΩ : q ∈ Ω := by
    rw [hφlt q (hballU hq_ball)]
    have h1 := hmvt q hq_ball
    have hqp : q - p = -(r / 2) • v := by simp [q]
    have hnorm_qp : ‖q - p‖ = r / 2 := by
      rw [hqp, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr), hv, mul_one]
    have hinn : inner ℝ g₀ (q - p) = -(c * (r / 2)) := by
      rw [hqp, hg₀_eq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv,
        one_pow, mul_one]; ring
    rw [hnorm_qp, hinn] at h1
    nlinarith [le_abs_self (φ q - -(c * (r / 2)))]
  refine ⟨r / 4, q, by linarith, Metric.ball_subset_ball (by linarith) |>.trans hballU, hqΩ, ?_⟩
  intro y ⟨hy_ball, hyΩ⟩
  have hy_norm : ‖y - p‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  set s := inner ℝ (y - p) v
  set w := projTan v (y - p)
  have hs_abs : |s| < r / 4 := by
    have h1 : |s| ≤ ‖y - p‖ * ‖v‖ := abs_real_inner_le_norm (y - p) v
    rw [hv, mul_one] at h1; exact lt_of_le_of_lt h1 hy_norm
  have hw_norm : ‖w‖ < r / 4 := lt_of_le_of_lt (norm_projTan_le hv (y - p)) hy_norm
  have hw_orth : inner ℝ w v = 0 := inner_projTan_self hv (y - p)
  set ty := s + r / 2 with hty_def
  have hty_pos : 0 < ty := by linarith [hty_def, neg_abs_le s]
  set γ₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y - t • v
  have hγ₁_ball : ∀ t ∈ Set.Icc 0 ty, γ₁ t ∈ Metric.ball p r := by
    intro t ht
    have hdecomp : γ₁ t - p = w + (s - t) • v := by
      simp only [γ₁, w, s, projTan_def]; module
    have hst_abs : |s - t| ≤ r / 2 :=
      abs_le.mpr ⟨by linarith [ht.2, hty_def], by linarith [ht.1, le_abs_self s]⟩
    have hnsq : ‖γ₁ t - p‖ ^ 2 = ‖w‖ ^ 2 + (s - t) ^ 2 := by
      rw [hdecomp, norm_add_sq_real, real_inner_smul_right, hw_orth, mul_zero, norm_smul,
        Real.norm_eq_abs, hv, mul_one, sq_abs]; ring
    rw [Metric.mem_ball, dist_eq_norm]
    have hst_sq : (s - t) ^ 2 ≤ (r / 2) ^ 2 := by
      rw [← sq_abs (s - t)]; nlinarith [abs_nonneg (s - t)]
    nlinarith [norm_nonneg (γ₁ t - p), norm_nonneg w]
  have hγ₁_mem : ∀ t ∈ Set.Icc 0 ty, γ₁ t ∈ Ω := by
    have hanti : AntitoneOn (fun t : ℝ ↦ φ (y - t • v)) (Set.Icc 0 ty) :=
      antitoneOn_comp_sub_smul hU hφcd (fun t ht ↦ hballU (hγ₁_ball t ht)) fun t ht ↦ by
        linarith [hgrad_inner (γ₁ t) (hγ₁_ball t ht)]
    intro t ht
    rw [hφlt (γ₁ t) (hballU (hγ₁_ball t ht))]
    have hle := hanti ⟨le_rfl, hty_pos.le⟩ ht ht.1
    have hφy : φ (y - (0 : ℝ) • v) < 0 := by
      simpa using (hφlt y (hballU (Metric.ball_subset_ball (by linarith) hy_ball))).mp hyΩ
    exact lt_of_le_of_lt hle hφy
  set y' := γ₁ ty
  have hy'_cc : connectedComponentIn Ω y = connectedComponentIn Ω y' := by
    have hconn1 : IsPreconnected (γ₁ '' Set.Icc 0 ty) :=
      isPreconnected_Icc.image γ₁
        (continuous_const.sub (continuous_id.smul continuous_const)).continuousOn
    have hsub1 : γ₁ '' Set.Icc 0 ty ⊆ Ω := by
      rintro _ ⟨t, ht, rfl⟩; exact hγ₁_mem t ht
    have hy_in : y ∈ γ₁ '' Set.Icc 0 ty := ⟨0, ⟨le_rfl, hty_pos.le⟩, by simp [γ₁]⟩
    have hy'_in : y' ∈ γ₁ '' Set.Icc 0 ty := ⟨ty, ⟨hty_pos.le, le_rfl⟩, rfl⟩
    exact connectedComponentIn_eq (hconn1.subset_connectedComponentIn hy_in hsub1 hy'_in)
  set γ₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun α ↦ p + α • w - (r / 2) • v
  have hγ₂_mem : ∀ α ∈ Set.Icc (0 : ℝ) 1, γ₂ α ∈ Ω := by
    intro α hα
    have hdecomp : γ₂ α - p = α • w - (r / 2) • v := by simp [γ₂]; abel
    have hnsq : ‖γ₂ α - p‖ ^ 2 = α ^ 2 * ‖w‖ ^ 2 + (r / 2) ^ 2 := by
      rw [hdecomp, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, hw_orth,
        mul_zero, mul_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hv,
        mul_one, mul_pow, sq_abs, sq_abs]
      ring
    have hball_α : γ₂ α ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hα2 : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
      have h1 : α ^ 2 * ‖w‖ ^ 2 ≤ 1 * (r / 4) ^ 2 := by
        nlinarith [sq_nonneg α, sq_nonneg ‖w‖, norm_nonneg w]
      nlinarith [norm_nonneg (γ₂ α - p)]
    rw [hφlt (γ₂ α) (hballU hball_α)]
    have h1 := hmvt (γ₂ α) hball_α
    have hinn : inner ℝ g₀ (γ₂ α - p) = -(c * (r / 2)) := by
      simp only [hdecomp, hg₀_eq, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm w v, hw_orth, real_inner_self_eq_norm_sq, hv, one_pow]
      ring
    have hnorm_lt : ‖γ₂ α - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hball_α
    rw [hinn] at h1
    nlinarith [le_abs_self (φ (γ₂ α) - -(c * (r / 2)))]
  have hγ₂_y' : γ₂ 1 = y' := by
    simp only [γ₂, y', γ₁, ty, one_smul, w, s, projTan_def]; module
  have hγ₂_q : γ₂ 0 = q := by simp [γ₂, q]
  have hq_cc : connectedComponentIn Ω y' = connectedComponentIn Ω q := by
    have hconn2 : IsPreconnected (γ₂ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ₂
        (((continuous_const.add (continuous_id.smul continuous_const)).sub
          continuous_const).continuousOn)
    have hsub2 : γ₂ '' Set.Icc (0 : ℝ) 1 ⊆ Ω := by
      rintro _ ⟨α, hα, rfl⟩; exact hγ₂_mem α hα
    have hy'_in : y' ∈ γ₂ '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ₂_y'⟩
    have hq_in : q ∈ γ₂ '' Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ₂_q⟩
    exact connectedComponentIn_eq (hconn2.subset_connectedComponentIn hy'_in hsub2 hq_in)
  exact hy'_cc.trans hq_cc

private lemma exists_defining_fn_ball_connectedComponent
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x p : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω)
    (hp : p ∈ frontier (connectedComponentIn Ω x)) (hpΩ : p ∈ frontier Ω)
    (hU : IsOpen U) (hpU : p ∈ U) (hφcd : ContDiffOn ℝ 1 φ U)
    (hφlt : ∀ y ∈ U, y ∈ Ω ↔ φ y < 0) (hφeq : ∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0)
    (hφne : gradient φ p ≠ 0) :
    ∃ ε > 0, Metric.ball p ε ⊆ U ∧
      (∀ y ∈ Metric.ball p ε, y ∈ connectedComponentIn Ω x ↔ φ y < 0) ∧
      (∀ y ∈ Metric.ball p ε, y ∈ frontier (connectedComponentIn Ω x) ↔ φ y = 0) := by
  set C := connectedComponentIn Ω x
  have hCopen : IsOpen C := hΩopen.connectedComponentIn
  obtain ⟨ε, q, hε, hballU, _, hcc⟩ :=
    exists_ball_single_connectedComponent hU hpU hφcd hφlt ((hφeq p hpU).mp hpΩ) hφne
  obtain ⟨z, hz_ball, hzC⟩ :=
    _root_.mem_closure_iff.mp hp.1 _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hCq : C = connectedComponentIn Ω q :=
    (connectedComponentIn_eq hzC).trans
      (hcc z ⟨hz_ball, connectedComponentIn_subset Ω x hzC⟩)
  have hmem_iff : ∀ y ∈ Metric.ball p ε, y ∈ C ↔ y ∈ Ω := fun y hy ↦
    ⟨fun hyC ↦ connectedComponentIn_subset Ω x hyC, fun hyΩ ↦ by
      have hyq := hcc y ⟨hy, hyΩ⟩
      rw [hCq, ← hyq]
      exact mem_connectedComponentIn hyΩ⟩
  have hcl_iff : ∀ y ∈ Metric.ball p ε, y ∈ closure C ↔ y ∈ closure Ω := fun y hy ↦ by
    refine ⟨fun h ↦ closure_mono (connectedComponentIn_subset Ω x) h, fun h ↦ ?_⟩
    rw [_root_.mem_closure_iff]
    intro W hW hyW
    obtain ⟨w, ⟨hwW, hwB⟩, hwΩ⟩ :=
      _root_.mem_closure_iff.mp h _ (hW.inter Metric.isOpen_ball) ⟨hyW, hy⟩
    exact ⟨w, hwW, (hmem_iff w hwB).mpr hwΩ⟩
  refine ⟨ε, hε, hballU, fun y hy ↦ (hmem_iff y hy).trans (hφlt y (hballU hy)), fun y hy ↦ ?_⟩
  rw [← hφeq y (hballU hy), frontier, frontier, hCopen.interior_eq, hΩopen.interior_eq]
  exact and_congr (hcl_iff y hy) (not_congr (hmem_iff y hy))

/-- The frontier of any connected component of a bounded $C^1$ open set is contained in the
frontier of the ambient domain. -/
theorem IsC1BoundedOpen.frontier_connectedComponent_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {x : EuclideanSpace ℝ (Fin n)} :
    frontier (connectedComponentIn Ω x) ⊆ frontier Ω := by
  obtain ⟨hopen, _, _, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  intro p hp
  have hCopen : IsOpen (connectedComponentIn Ω x) := hopen.connectedComponentIn
  have hpcl : p ∈ closure Ω := closure_mono (connectedComponentIn_subset Ω x) hp.1
  have hp_not_Ω : p ∉ Ω := by
    intro hpΩ
    have hDopen : IsOpen (connectedComponentIn Ω p) := hopen.connectedComponentIn
    obtain ⟨z, hzD, hzC⟩ :=
      _root_.mem_closure_iff.mp hp.1 _ hDopen (mem_connectedComponentIn hpΩ)
    have hCD : connectedComponentIn Ω x = connectedComponentIn Ω p :=
      (connectedComponentIn_eq hzC).trans (connectedComponentIn_eq hzD).symm
    have hpC : p ∈ connectedComponentIn Ω x := hCD.symm ▸ mem_connectedComponentIn hpΩ
    exact hp.2 (hCopen.interior_eq.symm ▸ hpC)
  exact ⟨hpcl, by rwa [hopen.interior_eq]⟩

/-- Every connected component of a bounded $C^1$ open set is itself a bounded $C^1$ open set. -/
theorem IsC1BoundedOpen.isC1BoundedOpen_connectedComponent {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    IsC1BoundedOpen n (connectedComponentIn Ω x) := by
  obtain ⟨hopen, hbdd, _, hch⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  rw [isC1BoundedOpen_iff]
  refine ⟨hopen.connectedComponentIn, hbdd.subset (connectedComponentIn_subset Ω x),
    ⟨x, mem_connectedComponentIn hx⟩, fun p hp ↦ ?_⟩
  have hpΩ : p ∈ frontier Ω := hΩ.frontier_connectedComponent_subset hp
  obtain ⟨U, hU, hpU, φ, hφcd, hφlt, hφeq, hφne⟩ := hch p hpΩ
  obtain ⟨ε, hε, hballU, hltC, heqC⟩ :=
    exists_defining_fn_ball_connectedComponent hopen hp hpΩ hU hpU hφcd hφlt hφeq hφne
  exact ⟨Metric.ball p ε, Metric.isOpen_ball, Metric.mem_ball_self hε, φ, hφcd.mono hballU,
    hltC, heqC, hφne⟩

/-- Every connected component of a bounded $C^{1,\beta}$ open set is itself a bounded $C^{1,\beta}$
open set. -/
theorem IsC1HolderBoundedOpen.isC1HolderBoundedOpen_connectedComponent {β : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1HolderBoundedOpen n β Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    IsC1HolderBoundedOpen n β (connectedComponentIn Ω x) := by
  have hC1 : IsC1BoundedOpen n Ω := IsC1HolderBoundedOpen.isC1BoundedOpen hΩ
  obtain ⟨hopen, hbdd, _, hch⟩ := (isC1HolderBoundedOpen_iff n β Ω).mp hΩ
  rw [isC1HolderBoundedOpen_iff]
  refine ⟨hopen.connectedComponentIn, hbdd.subset (connectedComponentIn_subset Ω x),
    ⟨x, mem_connectedComponentIn hx⟩, fun p hp ↦ ?_⟩
  have hpΩ : p ∈ frontier Ω := hC1.frontier_connectedComponent_subset hp
  obtain ⟨U, hU, hpU, φ, hφcd, hφlt, hφeq, hφne, M, hM, hhold⟩ := hch p hpΩ
  obtain ⟨ε, hε, hballU, hltC, heqC⟩ :=
    exists_defining_fn_ball_connectedComponent hopen hp hpΩ hU hpU hφcd hφlt hφeq hφne
  exact ⟨Metric.ball p ε, Metric.isOpen_ball, Metric.mem_ball_self hε, φ, hφcd.mono hballU,
    hltC, heqC, hφne, M, hM, fun y hy z hz ↦ hhold y (hballU hy) z (hballU hz)⟩

/-- The outward unit normal to a connected component agrees with the ambient outward unit normal
along its frontier. -/
theorem IsC1BoundedOpen.outwardNormal_connectedComponent {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {x p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ frontier (connectedComponentIn Ω x)) :
    outwardNormal (connectedComponentIn Ω x) p = outwardNormal Ω p := by
  obtain ⟨hopen, _, _, hch⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  have hpΩ : p ∈ frontier Ω := hΩ.frontier_connectedComponent_subset hp
  obtain ⟨U, hU, hpU, φ, hφcd, hφlt, hφeq, hφne⟩ := hch p hpΩ
  obtain ⟨ε, hε, hballU, hltC, heqC⟩ :=
    exists_defining_fn_ball_connectedComponent hopen hp hpΩ hU hpU hφcd hφlt hφeq hφne
  rw [outwardNormal_eq_of_defining_fn hp Metric.isOpen_ball (Metric.mem_ball_self hε)
      (hφcd.mono hballU) hltC heqC hφne,
    outwardNormal_eq_of_defining_fn hpΩ hU hpU hφcd hφlt hφeq hφne]

/-- Distinct connected components of a bounded $C^1$ open set have disjoint closures. -/
theorem IsC1BoundedOpen.disjoint_closure_connectedComponent {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {x y : EuclideanSpace ℝ (Fin n)}
    (hne : connectedComponentIn Ω x ≠ connectedComponentIn Ω y) :
    Disjoint (closure (connectedComponentIn Ω x)) (closure (connectedComponentIn Ω y)) := by
  obtain ⟨hopen, _, _, hch⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  rw [Set.disjoint_left]
  intro p hpx hpy
  apply hne
  by_cases hpΩ : p ∈ Ω
  · have hDopen : IsOpen (connectedComponentIn Ω p) := hopen.connectedComponentIn
    obtain ⟨a, haD, haC⟩ := _root_.mem_closure_iff.mp hpx _ hDopen (mem_connectedComponentIn hpΩ)
    obtain ⟨b, hbD, hbC⟩ := _root_.mem_closure_iff.mp hpy _ hDopen (mem_connectedComponentIn hpΩ)
    have h1 : connectedComponentIn Ω x = connectedComponentIn Ω p :=
      (connectedComponentIn_eq haC).trans (connectedComponentIn_eq haD).symm
    have h2 : connectedComponentIn Ω y = connectedComponentIn Ω p :=
      (connectedComponentIn_eq hbC).trans (connectedComponentIn_eq hbD).symm
    exact h1.trans h2.symm
  · have hpfr : p ∈ frontier Ω :=
      ⟨closure_mono (connectedComponentIn_subset Ω x) hpx, by rwa [hopen.interior_eq]⟩
    obtain ⟨U, hU, hpU, φ, hφcd, hφlt, hφeq, hφne⟩ := hch p hpfr
    obtain ⟨ε, q, hε, _, _, hcc⟩ :=
      exists_ball_single_connectedComponent hU hpU hφcd hφlt ((hφeq p hpU).mp hpfr) hφne
    obtain ⟨a, haB, haC⟩ :=
      _root_.mem_closure_iff.mp hpx _ Metric.isOpen_ball (Metric.mem_ball_self hε)
    obtain ⟨b, hbB, hbC⟩ :=
      _root_.mem_closure_iff.mp hpy _ Metric.isOpen_ball (Metric.mem_ball_self hε)
    have h1 : connectedComponentIn Ω x = connectedComponentIn Ω q :=
      (connectedComponentIn_eq haC).trans (hcc a ⟨haB, connectedComponentIn_subset Ω x haC⟩)
    have h2 : connectedComponentIn Ω y = connectedComponentIn Ω q :=
      (connectedComponentIn_eq hbC).trans (hcc b ⟨hbB, connectedComponentIn_subset Ω y hbC⟩)
    exact h1.trans h2.symm

/-- Closures of distinct connected components of a bounded $C^1$ open set are separated by a
positive distance. -/
theorem IsC1BoundedOpen.exists_pos_dist_closure_connectedComponent
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hne : connectedComponentIn Ω x ≠ connectedComponentIn Ω y) :
    ∃ d > 0, ∀ a ∈ closure (connectedComponentIn Ω x),
      ∀ b ∈ closure (connectedComponentIn Ω y), d ≤ dist a b := by
  obtain ⟨_, hbdd, _, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  set K₁ := closure (connectedComponentIn Ω x)
  set K₂ := closure (connectedComponentIn Ω y)
  have hK₁ : IsCompact K₁ := (hbdd.subset (connectedComponentIn_subset Ω x)).isCompact_closure
  have hne₁ : K₁.Nonempty := ⟨x, subset_closure (mem_connectedComponentIn hx)⟩
  have hne₂ : K₂.Nonempty := ⟨y, subset_closure (mem_connectedComponentIn hy)⟩
  obtain ⟨a₀, ha₀, hmin⟩ :=
    hK₁.exists_isMinOn hne₁ (Metric.continuous_infDist_pt K₂).continuousOn
  have ha₀_not_K₂ : a₀ ∉ K₂ :=
    Set.disjoint_left.mp (hΩ.disjoint_closure_connectedComponent hne) ha₀
  have hpos : 0 < Metric.infDist a₀ K₂ :=
    (isClosed_closure.notMem_iff_infDist_pos hne₂).mp ha₀_not_K₂
  exact ⟨Metric.infDist a₀ K₂, hpos, fun a ha b hb ↦
    (hmin ha).trans (Metric.infDist_le_dist_of_mem hb)⟩

/-- A bounded $C^1$ open set has finitely many connected components. -/
theorem IsC1BoundedOpen.finite_connectedComponents {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) :
    {C : Set (EuclideanSpace ℝ (Fin n)) | ∃ x ∈ Ω, C = connectedComponentIn Ω x}.Finite := by
  obtain ⟨hopen, hbdd, _, hch⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  have hloc : ∀ p ∈ closure Ω, ∃ V : Set (EuclideanSpace ℝ (Fin n)), ∃ q ∈ Ω,
      IsOpen V ∧ p ∈ V ∧ ∀ y ∈ V ∩ Ω, connectedComponentIn Ω y = connectedComponentIn Ω q := by
    intro p hp
    by_cases hpΩ : p ∈ Ω
    · exact ⟨connectedComponentIn Ω p, p, hpΩ, hopen.connectedComponentIn,
        mem_connectedComponentIn hpΩ, fun y ⟨hyP, _⟩ ↦ (connectedComponentIn_eq hyP).symm⟩
    · have hpfr : p ∈ frontier Ω := ⟨hp, by rwa [hopen.interior_eq]⟩
      obtain ⟨U, hU, hpU, φ, hφcd, hφlt, hφeq, hφne⟩ := hch p hpfr
      obtain ⟨ε, q, hε, _, hqΩ, hcc⟩ :=
        exists_ball_single_connectedComponent hU hpU hφcd hφlt ((hφeq p hpU).mp hpfr) hφne
      exact ⟨Metric.ball p ε, q, hqΩ, Metric.isOpen_ball, Metric.mem_ball_self hε, hcc⟩
  choose V q hqΩ hVopen hpV hVcc using hloc
  have hcomp : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hcov : closure Ω ⊆ ⋃ p : closure Ω, V p.1 p.2 := fun p hp ↦
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpV p hp⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun p : closure Ω ↦ V p.1 p.2)
    (fun p ↦ hVopen p.1 p.2) hcov
  refine ((s.finite_toSet).image fun p : closure Ω ↦ connectedComponentIn Ω (q p.1 p.2)).subset ?_
  rintro C ⟨x, hx, rfl⟩
  obtain ⟨p, hp_s, hxV⟩ := Set.mem_iUnion₂.mp (hs (subset_closure hx))
  exact ⟨p, hp_s, (hVcc p.1 p.2 x ⟨hxV, hx⟩).symm⟩

/-- In dimension `1`, any bounded open nonempty preconnected set is an open ball. -/
theorem exists_ball_of_isPreconnected_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (hconn : IsPreconnected Ω) :
    ∃ (c : EuclideanSpace ℝ (Fin 1)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ :=
    { toFun := fun x ↦ x 0
      invFun := fun t ↦ EuclideanSpace.single 0 t
      left_inv := fun x ↦ by ext i; rw [Fin.eq_zero i]; simp
      right_inv := fun t ↦ by simp
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm,
          show x - y = EuclideanSpace.single 0 (x 0 - y 0) by ext i; rw [Fin.eq_zero i]; simp,
          PiLp.norm_single] }
  let I : Set ℝ := e '' Ω
  have hneI : I.Nonempty := hΩne.image e
  have hopenI : IsOpen I := e.toHomeomorph.isOpenMap Ω hΩo
  have hbddI : Bornology.IsBounded I := e.isometry.lipschitzWith.isBounded_image hΩb
  have hconnI : IsPreconnected I := hconn.image e e.continuous.continuousOn
  set a : ℝ := sInf I
  set b : ℝ := sSup I
  have hnot_a : a ∉ I := fun ha ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopenI a ha
    have hmem : a - δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show a - δ / 2 - a = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ)]; linarith)
    linarith [csInf_le hbddI.bddBelow hmem]
  have hnot_b : b ∉ I := fun hb ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopenI b hb
    have hmem : b + δ / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show b + δ / 2 - b = δ / 2 by ring,
        abs_of_pos (half_pos hδ)]; linarith)
    linarith [le_csSup hbddI.bddAbove hmem]
  have hab : a < b := by
    obtain ⟨t₀, ht₀⟩ := hneI
    exact lt_of_lt_of_le (lt_of_le_of_ne (csInf_le hbddI.bddBelow ht₀) (fun h ↦ hnot_a (h ▸ ht₀)))
      (le_csSup hbddI.bddAbove ht₀)
  have hI_eq : I = Set.Ioo a b := by
    ext t
    refine ⟨fun ht ↦ ⟨lt_of_le_of_ne (csInf_le hbddI.bddBelow ht) (fun h ↦ hnot_a (h ▸ ht)),
      lt_of_le_of_ne (le_csSup hbddI.bddAbove ht) (fun h ↦ hnot_b (h ▸ ht))⟩, fun ht ↦ ?_⟩
    obtain ⟨u, huI, hut⟩ := exists_lt_of_csInf_lt hneI ht.1
    obtain ⟨v, hvI, htv⟩ := exists_lt_of_lt_csSup hneI ht.2
    exact hconnI.ordConnected.out huI hvI ⟨hut.le, htv.le⟩
  refine ⟨e.symm ((a + b) / 2), (b - a) / 2, by linarith, ?_⟩
  ext x
  rw [show (x ∈ Ω) ↔ e x ∈ I from (e.injective.mem_set_image).symm, hI_eq, Set.mem_Ioo,
    Metric.mem_ball, ← e.dist_eq, e.apply_symm_apply, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- In dimension `1`, every preconnected bounded $C^1$ open set is an open ball. -/
theorem IsC1BoundedOpen.mem_connectedComponent_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsC1BoundedOpen 1 Ω) (hconn : IsPreconnected Ω) :
    ∃ (c : EuclideanSpace ℝ (Fin 1)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R := by
  obtain ⟨hopen, hbdd, hne, _⟩ := (isC1BoundedOpen_iff 1 Ω).mp hΩ
  exact exists_ball_of_isPreconnected_dim_one hopen hbdd hne hconn

/-- In dimension `1`, every connected component of a bounded $C^1$ open set is an open ball. -/
theorem IsC1BoundedOpen.connectedComponent_eq_ball_dim_one {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsC1BoundedOpen 1 Ω) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ Ω) :
    ∃ (c : EuclideanSpace ℝ (Fin 1)) (R : ℝ), 0 < R ∧
      connectedComponentIn Ω x = Metric.ball c R :=
  (hΩ.isC1BoundedOpen_connectedComponent hx).mem_connectedComponent_dim_one
    isPreconnected_connectedComponentIn

end C1RegularityAndComponents

/-! ### 2. Alexandrov moving-plane startup, segment property, and critical dichotomy -/

section MovingPlaneMethod

variable {n : ℕ}

/-- Every point of a bounded open set `Ω` lies strictly below `initialTangentParam Ω e` in any
unit direction `e`. -/
theorem inner_lt_initialTangentParam_of_mem {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    inner ℝ x e < initialTangentParam Ω e := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩo x hx
  have hmem : x + (δ / 2) • e ∈ Ω := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ), he, mul_one]; linarith)
  have hle := inner_le_initialTangentParam hΩb e hmem
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one] at hle
  linarith

private lemma inner_le_initialTangentParam_of_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded Ω) (e : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    inner ℝ x e ≤ initialTangentParam Ω e := by
  have hcl : IsClosed {y : EuclideanSpace ℝ (Fin n) | inner ℝ y e ≤ initialTangentParam Ω e} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  exact closure_minimal (fun y hy ↦ inner_le_initialTangentParam hΩb e hy) hcl hx

private lemma inner_gradient_pos_at_initial_tangent {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {p : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hpU : p ∈ U)
    (hφcd : ContDiffOn ℝ 1 φ U) (hφlt : ∀ y ∈ U, y ∈ Ω ↔ φ y < 0)
    (hφp : φ p = 0) (hφne : gradient φ p ≠ 0) (hpe : inner ℝ p e = initialTangentParam Ω e) :
    0 < inner ℝ (gradient φ p) e := by
  obtain ⟨_, hbdd, _, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  set g := gradient φ p
  have himp : ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ g v < 0 → inner ℝ v e ≤ 0 := by
    intro v hv
    obtain ⟨t, htpos, htU, htφ⟩ :=
      exists_pos_step_neg_of_inner_gradient_neg hU hpU hφcd hφp hv
    have hΩmem : p + t • v ∈ Ω := (hφlt _ htU).mpr htφ
    have hle := inner_le_initialTangentParam hbdd e hΩmem
    rw [inner_add_left, real_inner_smul_left, hpe] at hle
    nlinarith
  have hge0 : 0 ≤ inner ℝ g e := by
    have hneg : inner ℝ (-g) e ≤ 0 := himp (-g) (by
      rw [inner_neg_right, real_inner_self_eq_norm_sq]
      exact neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr hφne) 2))
    rw [inner_neg_left] at hneg; linarith
  set c := inner ℝ e g / ‖g‖ ^ 2
  set w := e - c • g
  have hgw : inner ℝ g w = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφne)
    dsimp only [c]
    rw [div_mul_cancel₀ _ hg2, sub_self]
  have hwe : inner ℝ w e = ‖w‖ ^ 2 := by
    have he_eq : e = w + c • g := by simp [w]
    conv_lhs => rw [he_eq]
    rw [inner_add_right, real_inner_smul_right, real_inner_comm g w, hgw, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hw_le : ∀ ε : ℝ, 0 < ε → ‖w‖ ^ 2 ≤ ε * inner ℝ g e := by
    intro ε hε
    have h1 : inner ℝ (w - ε • g) e ≤ 0 := himp (w - ε • g) (by
      rw [inner_sub_right, hgw, zero_sub, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hg2 : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.mpr hφne) 2
      nlinarith)
    rw [inner_sub_left, real_inner_smul_left, hwe] at h1
    linarith
  have hw0 : w = 0 := by
    by_contra hne
    have hwpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    have h1 := hw_le (‖w‖ ^ 2 / (2 * (inner ℝ g e + 1))) (by positivity)
    have h2 : ‖w‖ ^ 2 / (2 * (inner ℝ g e + 1)) * inner ℝ g e < ‖w‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have he_eq : e = c • g := sub_eq_zero.mp hw0
  have hne0 : inner ℝ g e ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by dsimp only [c]; rw [real_inner_comm, h0, zero_div]
    rw [hc0, zero_smul] at he_eq
    have : ‖e‖ = 0 := by rw [he_eq, norm_zero]
    linarith
  exact lt_of_le_of_ne hge0 (Ne.symm hne0)

/-- Alexandrov moving-plane startup: for any bounded $C^1$ open set and unit direction `e`, there
exists an admissible moving-plane parameter strictly below `initialTangentParam Ω e`. -/
theorem IsC1BoundedOpen.exists_admissibleMovingParam_lt {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ∃ l < initialTangentParam Ω e, l ∈ admissibleMovingParams Ω e := by
  obtain ⟨hopen, hbdd, hne, hch⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  set μ₀ := initialTangentParam Ω e
  set K := frontier Ω ∩ movingHyperplane e μ₀
  have hK_comp : IsCompact K :=
    hbdd.isCompact_closure.of_isClosed_subset
      (isClosed_frontier.inter (isClosed_movingHyperplane e μ₀))
      (inter_subset_left.trans frontier_subset_closure)
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hK_ne : K.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ :=
      exists_mem_frontier_movingHyperplane_initialTangentParam hbdd hne hopen he_ne
    exact ⟨p, hp1, hp2⟩
  have hloc : ∀ p ∈ K, ∃ δ > 0, ∀ μ, μ₀ - δ / 4 < μ → μ < μ₀ →
      ∀ y ∈ Metric.ball p (δ / 2) ∩ movingCap Ω e μ, reflectHyperplane e μ y ∈ Ω := by
    intro p ⟨hpfr, hphyp⟩
    obtain ⟨U, hU, hpU, φ, hφcd, hφlt, hφeq, hφne⟩ := hch p hpfr
    have hpos : 0 < inner ℝ (gradient φ p) e :=
      inner_gradient_pos_at_initial_tangent hΩ he hU hpU hφcd hφlt ((hφeq p hpU).mp hpfr) hφne
        (mem_movingHyperplane_iff.mp hphyp)
    have hgrad_cont : ContinuousOn (gradient φ) U := continuousOn_gradient_of_contDiffOn hU hφcd
    have hopen_pos : IsOpen (U ∩ {y | 0 < inner ℝ (gradient φ y) e}) := by
      have hcont : ContinuousOn (fun y ↦ inner ℝ (gradient φ y) e) U :=
        hgrad_cont.inner continuousOn_const
      exact hcont.isOpen_inter_preimage hU isOpen_Ioi
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen_pos.mem_nhds ⟨hpU, hpos⟩)
    refine ⟨δ, hδ, fun μ hμlo hμhi y ⟨hyB, hyΩ, hyμ⟩ ↦ ?_⟩
    set T := 2 * (inner ℝ y e - μ) with hT_def
    have hTpos : 0 < T := by linarith [hT_def]
    have hy_le : inner ℝ y e ≤ μ₀ := inner_le_initialTangentParam hbdd e hyΩ
    have hTlt : T < δ / 2 := by linarith [hT_def]
    set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ y - t • e
    have hγ_ball : ∀ t ∈ Set.Icc 0 T, γ t ∈ Metric.ball p δ := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm] at hyB ⊢
      have hsub : γ t - p = (y - p) - t • e := by simp [γ]; abel
      rw [hsub]
      calc ‖(y - p) - t • e‖ ≤ ‖y - p‖ + ‖t • e‖ := norm_sub_le _ _
        _ = ‖y - p‖ + t := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, he, mul_one]
        _ < δ / 2 + δ / 2 := by linarith [ht.2]
        _ = δ := by ring
    have hanti : AntitoneOn (fun t : ℝ ↦ φ (y - t • e)) (Set.Icc 0 T) :=
      antitoneOn_comp_sub_smul hU hφcd
        (fun t ht ↦ (hball (hγ_ball t ht)).1)
        (fun t ht ↦ (hball (hγ_ball t ht)).2)
    have hR_eq : reflectHyperplane e μ y = γ T := by
      simp only [reflectHyperplane_def, γ, T]; module
    rw [hR_eq, hφlt (γ T) (hball (hγ_ball T ⟨hTpos.le, le_rfl⟩)).1]
    have hle := hanti ⟨le_rfl, hTpos.le⟩ ⟨hTpos.le, le_rfl⟩ hTpos.le
    have hφy : φ (y - (0 : ℝ) • e) < 0 := by
      simpa using (hφlt y (hball (Metric.ball_subset_ball (by linarith) hyB)).1).mp hyΩ
    exact lt_of_le_of_lt hle hφy
  choose δ hδ hloc_ref using hloc
  have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (δ p.1 p.2 / 2) := fun p hp ↦
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos (hδ p hp))⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (δ p.1 p.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hK_ne
    obtain ⟨p, hp_s, _⟩ := Set.mem_iUnion₂.mp (hs hp₀)
    exact ⟨p, hp_s⟩
  set δ₀ := s.inf' hs_ne (fun p : K ↦ δ p.1 p.2 / 4)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ by linarith [hδ p.1 p.2]
  set W := ⋃ p ∈ s, Metric.ball p.1 (δ p.1 p.2 / 2)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  set F := closure Ω \ W
  have hF_comp : IsCompact F := hbdd.isCompact_closure.diff hW_open
  have hM_ex : ∃ M < μ₀, ∀ x ∈ F, inner ℝ x e ≤ M := by
    by_cases hFne : F.Nonempty
    · have hcont_inner : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x e) :=
        continuous_id.inner continuous_const
      obtain ⟨x₀, hx₀F, hmax⟩ := hF_comp.exists_isMaxOn hFne hcont_inner.continuousOn
      refine ⟨inner ℝ x₀ e, ?_, fun x hx ↦ hmax hx⟩
      have hle := inner_le_initialTangentParam_of_closure hbdd e hx₀F.1
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hx₀_nΩ : x₀ ∉ Ω := fun h ↦
        ne_of_lt (inner_lt_initialTangentParam_of_mem hopen hbdd he h) heq
      have hx₀K : x₀ ∈ K := ⟨⟨hx₀F.1, by rwa [hopen.interior_eq]⟩, mem_movingHyperplane_iff.mpr heq⟩
      exact hx₀F.2 (hs hx₀K)
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      exact ⟨μ₀ - 1, by linarith, fun x hx ↦ absurd hx (hFne.symm ▸ Set.notMem_empty x)⟩
  obtain ⟨M, hMlt, hMle⟩ := hM_ex
  refine ⟨max M (μ₀ - δ₀), max_lt hMlt (by linarith), ?_⟩
  rw [mem_admissibleMovingParams_iff]
  rintro μ hμlo hμhi _ ⟨y, hycap, rfl⟩
  have hyΩ : y ∈ Ω := hycap.1
  have hyμ : μ < inner ℝ y e := hycap.2
  have hyW : y ∈ W := by
    by_contra hy_nW
    have hyF : y ∈ F := ⟨subset_closure hyΩ, hy_nW⟩
    linarith [hMle y hyF, le_max_left M (μ₀ - δ₀)]
  obtain ⟨p, hp_s, hyB⟩ := Set.mem_iUnion₂.mp hyW
  have hδ_le : δ₀ ≤ δ p.1 p.2 / 4 := Finset.inf'_le (fun p : K ↦ δ p.1 p.2 / 4) hp_s
  exact hloc_ref p.1 p.2 μ (by linarith [le_max_right M (μ₀ - δ₀)]) hμhi y ⟨hyB, hycap⟩

/-- The set of admissible moving-plane parameters is bounded below. -/
theorem IsC1BoundedOpen.bddBelow_admissibleMovingParams {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    BddBelow (admissibleMovingParams Ω e) := by
  obtain ⟨hopen, hbdd, hne, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  have hbdd_img : Bornology.IsBounded ((fun x ↦ inner ℝ x e) '' Ω) := by
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxC : ‖x‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
    have h1 : |inner ℝ x e| ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
    rw [he, mul_one] at h1
    simpa [Metric.mem_closedBall, Real.dist_eq] using h1.trans (hxC.trans (le_max_left C 0))
  set m := sInf ((fun x ↦ inner ℝ x e) '' Ω)
  refine ⟨m, fun l hl ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨x₀, hx₀⟩ := hne
  have hm_le : m ≤ inner ℝ x₀ e := csInf_le hbdd_img.bddBelow ⟨x₀, hx₀, rfl⟩
  have hx₀_lt : inner ℝ x₀ e < initialTangentParam Ω e :=
    inner_lt_initialTangentParam_of_mem hopen hbdd he hx₀
  set μ := (l + m) / 2 with hμ_def
  have hsub :=
    (mem_admissibleMovingParams_iff.mp hl) μ (by linarith [hμ_def]) (by linarith [hμ_def])
  have hx₀cap : x₀ ∈ movingCap Ω e μ := ⟨hx₀, by linarith [hμ_def]⟩
  have hRx₀ : reflectHyperplane e μ x₀ ∈ Ω := hsub ⟨x₀, hx₀cap, rfl⟩
  have hge : m ≤ inner ℝ (reflectHyperplane e μ x₀) e :=
    csInf_le hbdd_img.bddBelow ⟨reflectHyperplane e μ x₀, hRx₀, rfl⟩
  rw [inner_reflectHyperplane he μ x₀] at hge
  linarith [hμ_def]

/-- The critical moving-plane parameter is strictly less than the initial tangent parameter. -/
theorem IsC1BoundedOpen.criticalMovingParam_lt_initialTangentParam
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    criticalMovingParam Ω e < initialTangentParam Ω e := by
  obtain ⟨l, hlt, hmem⟩ := hΩ.exists_admissibleMovingParam_lt he
  rw [criticalMovingParam_def]
  exact lt_of_le_of_lt (csInf_le (hΩ.bddBelow_admissibleMovingParams he) hmem) hlt

/-- For every parameter `l ≥ criticalMovingParam Ω e`, the reflection of `movingCap Ω e l` stays
inside `Ω`. -/
theorem IsC1BoundedOpen.reflectHyperplane_movingCap_subset_of_ge_critical
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) {l : ℝ}
    (hl : criticalMovingParam Ω e ≤ l) :
    reflectHyperplane e l '' movingCap Ω e l ⊆ Ω := by
  obtain ⟨hopen, hbdd, _, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  have hgt : ∀ μ, criticalMovingParam Ω e < μ →
      reflectHyperplane e μ '' movingCap Ω e μ ⊆ Ω := by
    intro μ hμ
    by_cases hμinit : initialTangentParam Ω e ≤ μ
    · rw [movingCap_eq_empty_of_ge_initialTangentParam hbdd e hμinit, Set.image_empty]
      exact empty_subset Ω
    · push Not at hμinit
      obtain ⟨l₀, _, hl₀⟩ := hΩ.exists_admissibleMovingParam_lt he
      obtain ⟨l₁, hl₁mem, hl₁lt⟩ := exists_lt_of_csInf_lt ⟨l₀, hl₀⟩
        (by rwa [← criticalMovingParam_def])
      exact (mem_admissibleMovingParams_iff.mp hl₁mem) μ hl₁lt hμinit
  rcases hl.lt_or_eq with hlt | rfl
  · exact hgt l hlt
  · set l := criticalMovingParam Ω e
    have hopen_cap : IsOpen (reflectHyperplane e l '' movingCap Ω e l) :=
      isOpen_reflectHyperplane_image he l (isOpen_movingCap hopen e l)
    have hsub_cl : reflectHyperplane e l '' movingCap Ω e l ⊆ closure Ω := by
      rintro _ ⟨x, ⟨hxΩ, hxl⟩, rfl⟩
      have htend : Tendsto (fun k : ℕ ↦ reflectHyperplane e (l + (k + 1 : ℝ)⁻¹) x) atTop
          (𝓝 (reflectHyperplane e l x)) := by
        have hcont : Continuous (fun μ : ℝ ↦ reflectHyperplane e μ x) := by
          simp_rw [reflectHyperplane_def]
          exact continuous_const.add
            ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)
        have hμlim : Tendsto (fun k : ℕ ↦ l + (k + 1 : ℝ)⁻¹) atTop (𝓝 l) := by
          simpa using tendsto_const_nhds.add tendsto_inv_add_one_atTop
        exact hcont.continuousAt.tendsto.comp hμlim
      have hev : ∀ᶠ k : ℕ in atTop, reflectHyperplane e (l + (k + 1 : ℝ)⁻¹) x ∈ Ω := by
        filter_upwards [tendsto_inv_add_one_atTop.eventually (gt_mem_nhds (sub_pos.mpr hxl))]
          with k hk
        have hpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
        exact hgt (l + (k + 1 : ℝ)⁻¹) (by linarith) ⟨x, ⟨hxΩ, by linarith⟩, rfl⟩
      exact mem_closure_of_tendsto htend hev
    exact (interior_maximal hsub_cl hopen_cap).trans_eq hΩ.interior_closure_eq

/-- At the critical moving-plane parameter `l`, points in `Ω \ R(Ω)` lie strictly below `l` and
points in `R(Ω) \ Ω` lie strictly above `l`. -/
theorem IsC1BoundedOpen.sdiff_reflectHyperplane_subset_lt_critical
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    (∀ y ∈ Ω \ (reflectHyperplane e (criticalMovingParam Ω e) '' Ω),
      inner ℝ y e < criticalMovingParam Ω e) ∧
    (∀ y ∈ (reflectHyperplane e (criticalMovingParam Ω e) '' Ω) \ Ω,
      criticalMovingParam Ω e < inner ℝ y e) := by
  set l := criticalMovingParam Ω e
  set R := reflectHyperplane e l
  have hinv : ∀ y, R (R y) = y := reflectHyperplane_involutive he l
  have h1 : ∀ y ∈ Ω \ (R '' Ω), inner ℝ y e < l := by
    intro y ⟨hyΩ, hynR⟩
    by_contra hge
    push Not at hge
    rcases hge.lt_or_eq with hlt | heq
    · have hRy : R y ∈ Ω :=
        hΩ.reflectHyperplane_movingCap_subset_of_ge_critical he le_rfl ⟨y, ⟨hyΩ, hlt⟩, rfl⟩
      exact hynR ⟨R y, hRy, hinv y⟩
    · have hRy : R y = y := (reflectHyperplane_eq_self_iff he l y).mpr heq.symm
      exact hynR ⟨y, hyΩ, hRy⟩
  refine ⟨h1, ?_⟩
  rintro _ ⟨⟨x, hxΩ, rfl⟩, hRx_nΩ⟩
  have hx_nR : x ∉ R '' Ω := by
    rintro ⟨z, hzΩ, hzx⟩
    have : R x = z := by rw [← hzx, hinv z]
    exact hRx_nΩ (this ▸ hzΩ)
  have hxl : inner ℝ x e < l := h1 x ⟨hxΩ, hx_nR⟩
  rw [inner_reflectHyperplane he l x]
  linarith

/-- Segment property at the critical moving-plane parameter: if `q ∈ Ω` and
`0 ≤ s ≤ 2 * (inner ℝ q e - criticalMovingParam Ω e)`, then `q - s • e ∈ Ω`. -/
theorem IsC1BoundedOpen.segment_subset_of_mem_movingCap_critical
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2 * (inner ℝ q e - criticalMovingParam Ω e)) :
    q - s • e ∈ Ω := by
  rcases hs0.eq_or_lt with rfl | hspos
  · simpa using hq
  · set μ := inner ℝ q e - s / 2 with hμ_def
    have hμ_ge : criticalMovingParam Ω e ≤ μ := by linarith [hμ_def]
    have hq_cap : q ∈ movingCap Ω e μ := ⟨hq, by linarith [hμ_def]⟩
    have hR : reflectHyperplane e μ q ∈ Ω :=
      hΩ.reflectHyperplane_movingCap_subset_of_ge_critical he hμ_ge ⟨q, hq_cap, rfl⟩
    have heq : reflectHyperplane e μ q = q - s • e := by
      simp only [reflectHyperplane_def, μ]; module
    rwa [heq] at hR

/-- Exterior ray property at the critical parameter: if `x ∉ Ω` and
`criticalMovingParam Ω e ≤ inner ℝ x e`, then `x + t • e ∉ Ω` for every `t > 0`. -/
theorem IsC1BoundedOpen.ray_disjoint_of_notMem_ge_critical
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Ω)
    (hxl : criticalMovingParam Ω e ≤ inner ℝ x e) {t : ℝ} (ht : 0 < t) :
    x + t • e ∉ Ω := by
  intro hq
  have hinner : inner ℝ (x + t • e) e = inner ℝ x e + t := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hmem := hΩ.segment_subset_of_mem_movingCap_critical he hq ht.le (by linarith)
  rw [add_sub_cancel_right] at hmem
  exact hx hmem

/-- Alexandrov critical dichotomy: at the critical moving-plane parameter `l`, either there is an
interior critical tangency `x₀ ∈ frontier Ω` with `inner ℝ x₀ e < l` and `R(x₀) ∈ frontier Ω`, or
there is a boundary critical tangency `x₀ ∈ frontier Ω ∩ movingHyperplane e l` with
`inner ℝ (outwardNormal Ω x₀) e = 0`. -/
theorem IsC1BoundedOpen.exists_critical_contact {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    (∃ x₀, IsInteriorCriticalTangency Ω e (criticalMovingParam Ω e) x₀ ∧
        inner ℝ x₀ e < criticalMovingParam Ω e ∧
        reflectHyperplane e (criticalMovingParam Ω e) x₀ ∈ frontier Ω) ∨
    (∃ x₀, IsBoundaryCriticalTangency Ω e (criticalMovingParam Ω e) (outwardNormal Ω) x₀) := by
  obtain ⟨hopen, hbdd, _, hch⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ
  set l := criticalMovingParam Ω e
  set μ₀ := initialTangentParam Ω e
  have hl_lt : l < μ₀ := hΩ.criticalMovingParam_lt_initialTangentParam he
  have hbb := hΩ.bddBelow_admissibleMovingParams he
  have hnot_adm : ∀ k : ℕ, (l - (k + 1 : ℝ)⁻¹) ∉ admissibleMovingParams Ω e := by
    intro k hk
    have hle : l ≤ l - (k + 1 : ℝ)⁻¹ := csInf_le hbb hk
    have hpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
    linarith
  have hex_seq : ∀ k : ℕ, ∃ (μ : ℝ) (y : EuclideanSpace ℝ (Fin n)),
      l - (k + 1 : ℝ)⁻¹ < μ ∧ μ < l ∧ y ∈ movingCap Ω e μ ∧ reflectHyperplane e μ y ∉ Ω := by
    intro k
    have h := hnot_adm k
    rw [mem_admissibleMovingParams_iff] at h
    push Not at h
    obtain ⟨μ, hμlo, _, hnsub⟩ := h
    obtain ⟨_, ⟨y, hycap, rfl⟩, hRy_nΩ⟩ := Set.not_subset.mp hnsub
    have hμlt : μ < l := by
      by_contra hge
      push Not at hge
      exact hRy_nΩ (hΩ.reflectHyperplane_movingCap_subset_of_ge_critical he hge ⟨y, hycap, rfl⟩)
    exact ⟨μ, y, hμlo, hμlt, hycap, hRy_nΩ⟩
  choose μ y hμlo hμlt hycap hRy_nΩ using hex_seq
  have hμ_tendsto : Tendsto μ atTop (𝓝 l) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k : ℕ ↦ l - (k + 1 : ℝ)⁻¹)
      (h := fun _ ↦ l) ?_ tendsto_const_nhds (fun k ↦ (hμlo k).le) (fun k ↦ (hμlt k).le)
    simpa using tendsto_const_nhds.sub tendsto_inv_add_one_atTop
  obtain ⟨y₀, hy₀_cl, φs, hφs_mono, hy_tendsto⟩ :=
    hbdd.isCompact_closure.tendsto_subseq (fun k ↦ subset_closure (hycap k).1)
  have hμs_tendsto : Tendsto (μ ∘ φs) atTop (𝓝 l) := hμ_tendsto.comp hφs_mono.tendsto_atTop
  set z₀ := reflectHyperplane e l y₀
  have hz_tendsto : Tendsto (fun k ↦ reflectHyperplane e (μ (φs k)) (y (φs k))) atTop (𝓝 z₀) := by
    have hcont :
        Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ reflectHyperplane e p.1 p.2) := by
      simp_rw [reflectHyperplane_def]
      exact continuous_snd.add
        ((continuous_const.mul (continuous_fst.sub
          (continuous_snd.inner continuous_const))).smul continuous_const)
    exact hcont.continuousAt.tendsto.comp (hμs_tendsto.prodMk_nhds hy_tendsto)
  have hz₀_nΩ : z₀ ∉ Ω :=
    (isClosed_compl_iff.mpr hopen).mem_of_tendsto hz_tendsto
      (Eventually.of_forall fun k ↦ hRy_nΩ (φs k))
  have hinner_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ x e) :=
    continuous_id.inner continuous_const
  have hl_le_y₀ : l ≤ inner ℝ y₀ e :=
    le_of_tendsto_of_tendsto hμs_tendsto
      (hinner_cont.continuousAt.tendsto.comp hy_tendsto)
      (Eventually.of_forall fun k ↦ (hycap (φs k)).2.le)
  rcases hl_le_y₀.lt_or_eq with hl_lt_y₀ | hl_eq_y₀
  · left
    have hy₀_nΩ : y₀ ∉ Ω := fun hy₀Ω ↦
      hz₀_nΩ (hΩ.reflectHyperplane_movingCap_subset_of_ge_critical he le_rfl
        ⟨y₀, ⟨hy₀Ω, hl_lt_y₀⟩, rfl⟩)
    have hy₀_fr : y₀ ∈ frontier Ω := ⟨hy₀_cl, by rwa [hopen.interior_eq]⟩
    have hz₀_lt : inner ℝ z₀ e < l := by
      rw [show z₀ = reflectHyperplane e l y₀ from rfl, inner_reflectHyperplane he l y₀]; linarith
    have hz₀_cl_cap : z₀ ∈ closure (reflectHyperplane e l '' movingCap Ω e l) := by
      have hRl_tendsto : Tendsto (fun k ↦ reflectHyperplane e l (y (φs k))) atTop (𝓝 z₀) :=
        ((isometry_reflectHyperplane he l).continuous.continuousAt.tendsto).comp hy_tendsto
      have hev_cap : ∀ᶠ k in atTop, reflectHyperplane e l (y (φs k)) ∈
          reflectHyperplane e l '' movingCap Ω e l := by
        have hinn := hinner_cont.continuousAt.tendsto.comp hy_tendsto
        filter_upwards [hinn.eventually (lt_mem_nhds hl_lt_y₀)] with k hk
        exact ⟨y (φs k), ⟨(hycap (φs k)).1, hk⟩, rfl⟩
      exact mem_closure_of_tendsto hRl_tendsto hev_cap
    have hz₀_fr : z₀ ∈ frontier Ω := by
      have hsub := hΩ.reflectHyperplane_movingCap_subset_of_ge_critical he le_rfl
      exact ⟨closure_mono hsub hz₀_cl_cap, by rwa [hopen.interior_eq]⟩
    have hz₀_fr_cap : z₀ ∈ frontier (reflectHyperplane e l '' movingCap Ω e l) := by
      refine ⟨hz₀_cl_cap, fun hint ↦ hz₀_nΩ ?_⟩
      exact hΩ.reflectHyperplane_movingCap_subset_of_ge_critical he le_rfl (interior_subset hint)
    refine ⟨z₀, isInteriorCriticalTangency_iff.mpr ⟨⟨hz₀_fr, ?_⟩, hz₀_fr_cap⟩, hz₀_lt, ?_⟩
    · rw [mem_movingHyperplane_iff]; exact ne_of_lt hz₀_lt
    · dsimp only [z₀]; rwa [reflectHyperplane_reflectHyperplane he l y₀]
  · right
    have hz₀_eq : z₀ = y₀ := (reflectHyperplane_eq_self_iff he l y₀).mpr hl_eq_y₀.symm
    have hy₀_nΩ : y₀ ∉ Ω := hz₀_eq ▸ hz₀_nΩ
    have hy₀_fr : y₀ ∈ frontier Ω := ⟨hy₀_cl, by rwa [hopen.interior_eq]⟩
    obtain ⟨U, hU, hy₀U, φ, hφcd, hφlt, hφeq, hφne⟩ := hch y₀ hy₀_fr
    have hgrad_eq0 : inner ℝ (gradient φ y₀) e = 0 := by
      rcases lt_trichotomy (inner ℝ (gradient φ y₀) e) 0 with hneg | hzero | hpos
      · exfalso
        obtain ⟨t, htpos, htU, htφ⟩ := exists_pos_step_neg_of_inner_gradient_neg hU hy₀U hφcd
          ((hφeq y₀ hy₀U).mp hy₀_fr) hneg
        exact hΩ.ray_disjoint_of_notMem_ge_critical he hy₀_nΩ hl_eq_y₀.le htpos
          ((hφlt _ htU).mpr htφ)
      · exact hzero
      · exfalso
        have hgrad_cont : ContinuousOn (gradient φ) U :=
          continuousOn_gradient_of_contDiffOn hU hφcd
        have hopen_pos : IsOpen (U ∩ {w | 0 < inner ℝ (gradient φ w) e}) := by
          have hcont : ContinuousOn (fun w ↦ inner ℝ (gradient φ w) e) U :=
            hgrad_cont.inner continuousOn_const
          exact hcont.isOpen_inter_preimage hU isOpen_Ioi
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen_pos.mem_nhds ⟨hy₀U, hpos⟩)
        have hev_y : ∀ᶠ k in atTop, y (φs k) ∈ Metric.ball y₀ δ :=
          hy_tendsto.eventually (Metric.ball_mem_nhds y₀ hδ)
        have hev_z : ∀ᶠ k in atTop,
            reflectHyperplane e (μ (φs k)) (y (φs k)) ∈ Metric.ball y₀ δ :=
          (hz₀_eq ▸ hz_tendsto).eventually (Metric.ball_mem_nhds y₀ hδ)
        obtain ⟨k, hykB, hzkB⟩ := (hev_y.and hev_z).exists
        set yk := y (φs k)
        set μk := μ (φs k)
        set T := 2 * (inner ℝ yk e - μk) with hT_def
        have hTpos : 0 < T := by linarith [hT_def, (hycap (φs k)).2]
        set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ yk - t • e
        have hγT : γ T = reflectHyperplane e μk yk := by
          simp only [reflectHyperplane_def, γ, T]; module
        have hγ_ball : ∀ t ∈ Set.Icc 0 T, γ t ∈ Metric.ball y₀ δ := by
          intro t ht
          have hcomb : γ t = (1 - t / T) • yk + (t / T) • reflectHyperplane e μk yk := by
            rw [← hγT]; simp only [γ]
            have hTne : T ≠ 0 := hTpos.ne'
            rw [smul_sub, sub_smul, one_smul, smul_smul, div_mul_cancel₀ t hTne]; abel
          rw [hcomb]
          exact convex_ball y₀ δ hykB hzkB
            (by rw [sub_nonneg]; exact (div_le_one hTpos).mpr ht.2)
            (div_nonneg ht.1 hTpos.le) (by ring)
        have hanti : AntitoneOn (fun t : ℝ ↦ φ (yk - t • e)) (Set.Icc 0 T) :=
          antitoneOn_comp_sub_smul hU hφcd
            (fun t ht ↦ (hball (hγ_ball t ht)).1)
            (fun t ht ↦ (hball (hγ_ball t ht)).2)
        have hφzk : φ (reflectHyperplane e μk yk) < 0 := by
          rw [← hγT]
          have hle := hanti ⟨le_rfl, hTpos.le⟩ ⟨hTpos.le, le_rfl⟩ hTpos.le
          have hφyk : φ (yk - (0 : ℝ) • e) < 0 := by
            simpa using (hφlt yk (hball hykB).1).mp (hycap (φs k)).1
          exact lt_of_le_of_lt hle hφyk
        exact hRy_nΩ (φs k) ((hφlt _ (hball hzkB).1).mpr hφzk)
    refine ⟨y₀, isBoundaryCriticalTangency_iff.mpr ⟨⟨hy₀_fr, hl_eq_y₀.symm⟩, ?_⟩⟩
    rw [outwardNormal_eq_of_defining_fn hy₀_fr hU hy₀U hφcd hφlt hφeq hφne,
      real_inner_smul_left, hgrad_eq0, mul_zero]

end MovingPlaneMethod

end Papers.arxiv_2212_01530
