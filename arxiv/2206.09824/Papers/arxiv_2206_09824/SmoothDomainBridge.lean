module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainCharts
public import Papers.arxiv_2206_09824.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Smooth-to-Lipschitz Domain and Gauss–Green Bridge in Dimensions `d ≥ 1`

Bridges smooth bounded domains `Ω ⊂ ℝ^d` (`TauCeti.PDE.IsSmoothBoundedDomain Ω`) across all
spatial dimensions `1 ≤ d` to uniform Lipschitz boundaries
(`MeasureTheory.IsBoundedLipschitzDomain`) and establishes surface-measure finiteness, continuous
boundary integrability, and the divergence boundary-norm estimate `|∫_Ω div U| ≤ ∫_{∂Ω} ‖U‖ dσ`:

* `isBoundedLipschitzDomain_of_isSmoothBoundedDomain`: every smooth bounded domain in `ℝ^d`
  (`1 ≤ d`) is a bounded Lipschitz domain.
* `isFiniteMeasure_surfaceMeasure_of_one_le`: finiteness of `(d - 1)`-dimensional boundary
  Hausdorff measure `surfaceMeasure Ω` for `1 ≤ d`.
* `integrable_surface_of_continuousOn_closure_of_one_le`: integrability on `surfaceMeasure Ω` of
  functions continuous on `closure Ω` for `1 ≤ d`.
* `abs_integral_divVec_le_integral_norm_surfaceMeasure` and
  `neg_integral_norm_surfaceMeasure_le_integral_divVec`: Gauss–Green divergence bounds for `C¹`
  vector fields on smooth bounded domains in all dimensions `1 ≤ d`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`):
* Section 1: standing dimension assumption `d ≥ 1`.
* Section 3: smooth bounded domain regularity and divergence-theorem step on
  `Ω ⊂ ℝ^d` used in Corollary 3.2, building on Theorem 3.1 and Corollary 3.1, and Section 4.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.PDE Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Section 1: One-Dimensional Smooth Boundary Geometry -/

private def fin1Equiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single 0 t
  invFun x := x 0
  map_add' a b := by ext i; rw [Subsingleton.elim i 0]; simp
  map_smul' c a := by ext i; rw [Subsingleton.elim i 0]; simp
  left_inv t := by simp
  right_inv x := by ext i; rw [Subsingleton.elim i 0]; simp
  norm_map' t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
    Real.norm_eq_abs]

private lemma isolated_and_local_halfline_fin1 {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsSmoothBoundedDomain Ω) {z : EuclideanSpace ℝ (Fin 1)} (hz : z ∈ frontier Ω) :
    ∃ (δ : ℝ) (Q : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)),
      0 < δ ∧ frontier Ω ∩ ball z δ = {z} ∧
      Ω ∩ ball z δ = {x ∈ ball z δ | 0 < Q (x - z) 0} := by
  classical
  obtain ⟨V, φ, hV, hzV, hφ, hφ0, hgrad, hchart⟩ := (isSmoothBoundedDomain_iff.mp hΩ).2.2 z hz
  obtain ⟨rV, hrV, hrV_sub⟩ := Metric.isOpen_iff.mp hV z hzV
  have hgrad0 : gradient φ z 0 ≠ 0 := fun h0 ↦
    hgrad (by ext i; rw [Subsingleton.elim i 0]; simpa using h0)
  let Q : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    if gradient φ z 0 < 0 then LinearIsometryEquiv.refl ℝ _ else LinearIsometryEquiv.neg ℝ
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ z + Q.symm (fin1Equiv t)
  let f : ℝ → ℝ := φ ∘ γ
  have hf_cd : ContDiff ℝ ∞ f :=
    hφ.comp (contDiff_const.add (Q.symm.contDiff.comp fin1Equiv.contDiff))
  have hf0 : f 0 = 0 := by simp [f, γ, hφ0]
  have hdf0_neg : deriv f 0 < 0 := by
    have hφd : HasFDerivAt φ (toDual ℝ _ (gradient φ z)) z :=
      hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable (by simp) z).hasGradientAt
    have hγd : HasDerivAt γ (Q.symm (fin1Equiv 1)) 0 := by
      simpa [γ] using
        (Q.symm.toContinuousLinearMap.comp fin1Equiv.toContinuousLinearMap).hasDerivAt.const_add z
    have hγ0 : γ 0 = z := by simp [γ]
    have hcomp := (hγ0 ▸ hφd).comp_hasDerivAt 0 hγd
    rw [hcomp.deriv, hγ0, toDual_apply_apply]
    have he1 : ⟪gradient φ z, fin1Equiv 1⟫_ℝ = gradient φ z 0 := by
      change ⟪gradient φ z, EuclideanSpace.single 0 1⟫_ℝ = _
      rw [EuclideanSpace.inner_single_right]; simp
    dsimp only [Q]
    split_ifs with hlt
    · have hrefl : (LinearIsometryEquiv.refl ℝ _).symm (fin1Equiv 1) = fin1Equiv 1 := rfl
      rw [hrefl, he1]; exact hlt
    · have hgt : 0 < gradient φ z 0 := lt_of_le_of_ne (not_lt.mp hlt) hgrad0.symm
      have hsymm : (LinearIsometryEquiv.neg ℝ).symm (fin1Equiv 1) = -(fin1Equiv 1) := rfl
      rw [hsymm, inner_neg_right, he1]; linarith
  obtain ⟨rd, hrd, hrd_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt (hf_cd.continuous_deriv (by simp)) continuous_const) 0 hdf0_neg
  let δ := min rV rd
  have hδ : 0 < δ := lt_min hrV hrd
  have hanti : StrictAntiOn f (Ioo (-δ) δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo (-δ) δ) hf_cd.continuous.continuousOn
      fun t ht ↦ hrd_sub ?_
    rw [interior_Ioo, mem_Ioo] at ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.mpr ht).trans_le (min_le_right _ _)
  have hγ_inv : ∀ x, γ (Q (x - z) 0) = x := fun x ↦ by
    change z + Q.symm (fin1Equiv (fin1Equiv.symm (Q (x - z)))) = x
    simp
  have hΩ_loc : Ω ∩ ball z δ = {x ∈ ball z δ | 0 < Q (x - z) 0} := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq]
    have ht_iff : x ∈ ball z δ → Q (x - z) 0 ∈ Ioo (-δ) δ := fun hxb ↦ by
      rw [mem_ball, dist_eq_norm, ← Q.norm_map (x - z), norm_fin1_eq_abs] at hxb
      exact abs_lt.mp hxb
    refine ⟨fun ⟨hxΩ, hxb⟩ ↦ ⟨hxb, ?_⟩, fun ⟨hxb, hpos⟩ ↦ ⟨?_, hxb⟩⟩
    · have hxV : x ∈ V := hrV_sub (ball_subset_ball (min_le_left _ _) hxb)
      have hφx : φ x < 0 := (Set.ext_iff.mp hchart x |>.mp ⟨hxV, hxΩ⟩).2
      have hft : f (Q (x - z) 0) < f 0 := by
        rw [hf0]; change φ (γ (Q (x - z) 0)) < 0; rwa [hγ_inv x]
      by_contra hle; push Not at hle
      exact lt_irrefl _ (hft.trans_le (hanti.antitoneOn (ht_iff hxb) ⟨by linarith, by linarith⟩
        hle))
    · have hxV : x ∈ V := hrV_sub (ball_subset_ball (min_le_left _ _) hxb)
      have hft : f (Q (x - z) 0) < 0 := by
        rw [← hf0]; exact hanti ⟨by linarith, by linarith⟩ (ht_iff hxb) hpos
      have hφx : φ x < 0 := by rw [← hγ_inv x]; exact hft
      exact (Set.ext_iff.mp hchart x |>.mpr ⟨hxV, hφx⟩).2
  refine ⟨δ, Q, hδ, ?_, hΩ_loc⟩
  ext x; simp only [mem_inter_iff, mem_singleton_iff]
  refine ⟨fun ⟨hxfr, hxb⟩ ↦ ?_, fun hxz ↦ ?_⟩
  · rcases lt_trichotomy (Q (x - z) 0) 0 with hlt | heq | hgt
    · have hcontQ : Continuous (fun y ↦ Q (y - z) 0) :=
        fin1Equiv.symm.continuous.comp (Q.continuous.comp (continuous_id.sub continuous_const))
      obtain ⟨y, ⟨hyb, hyneg⟩, hyΩ⟩ := mem_closure_iff.mp hxfr.1 _
        (isOpen_ball.inter (isOpen_lt hcontQ continuous_const)) ⟨hxb, hlt⟩
      have hypos : 0 < Q (y - z) 0 := (Set.ext_iff.mp hΩ_loc y |>.mp ⟨hyΩ, hyb⟩).2
      exact False.elim (lt_asymm hypos hyneg)
    · have h0 : Q (x - z) = 0 := by ext i; rw [Subsingleton.elim i 0]; simpa using heq
      exact sub_eq_zero.mp (Q.map_eq_zero_iff.mp h0)
    · have hxΩ : x ∈ Ω := (Set.ext_iff.mp hΩ_loc x |>.mpr ⟨hxb, hgt⟩).1
      exact False.elim (hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ hxΩ))
  · subst hxz; exact ⟨hz, mem_ball_self hδ⟩

private lemma finite_frontier_fin1 {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsSmoothBoundedDomain Ω) : (frontier Ω).Finite := by
  classical
  have hcpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose δ _ hδ hfr _ using fun z : frontier Ω ↦ isolated_and_local_halfline_fin1 hΩ z.2
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun z : frontier Ω ↦ ball z.1 (δ z))
    (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ ⟨x, hx⟩)⟩
  refine (t.image Subtype.val).finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht hx)
  have hxeq : x = z.1 := mem_singleton_iff.mp (Set.ext_iff.mp (hfr z) x |>.mp ⟨hx, hxz⟩)
  exact Finset.mem_coe.mpr (hxeq ▸ Finset.mem_image_of_mem Subtype.val hzt)

private lemma surfaceMeasure_fin1_eq_count_restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))) :
    surfaceMeasure Ω = Measure.count.restrict (frontier Ω) := by
  rw [surfaceMeasure_def, Nat.sub_self, Measure.euclideanHausdorffMeasure_zero,
    TauCeti.hausdorffMeasure_zero_eq_count]

/-! ### Section 2: Smooth-to-Lipschitz Domain Bridge (`d ≥ 1`) -/

private lemma isBoundedLipschitzDomain_fin1 {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsSmoothBoundedDomain Ω) : MeasureTheory.IsBoundedLipschitzDomain Ω := by
  classical
  have hfin : (frontier Ω).Finite := finite_frontier_fin1 hΩ
  let δfn : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦
    if hz : z ∈ frontier Ω then (isolated_and_local_halfline_fin1 hΩ hz).choose else 1
  have hδfn_pos : ∀ z, 0 < δfn z := fun z ↦ by
    dsimp only [δfn]; split_ifs with hz
    · exact (isolated_and_local_halfline_fin1 hΩ hz).choose_spec.choose_spec.1
    · exact zero_lt_one
  let r₀ : ℝ :=
    if hne : hfin.toFinset.Nonempty then (hfin.toFinset.inf' hne δfn) / 5 else 1
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]; split_ifs with hne
    · have hinf : 0 < hfin.toFinset.inf' hne δfn :=
        (Finset.lt_inf'_iff hne).mpr fun z _ ↦ hδfn_pos z
      linarith
    · exact zero_lt_one
  rw [isBoundedLipschitzDomain_iff]
  refine ⟨hΩ.isBounded, r₀, 1, hasLipschitzBoundary_iff.mpr
    ⟨zero_lt_one, hr₀, zero_lt_one, hΩ.isOpen, fun z hz ↦ ?_⟩⟩
  let spec := isolated_and_local_halfline_fin1 hΩ hz
  let δ := spec.choose
  let Q := spec.choose_spec.choose
  have hspec : 0 < δ ∧ frontier Ω ∩ ball z δ = {z} ∧
      Ω ∩ ball z δ = {x ∈ ball z δ | 0 < Q (x - z) 0} := spec.choose_spec.choose_spec
  obtain ⟨_, hfr_eq, hΩ_loc⟩ := hspec
  have h4r₀ : 4 * r₀ < δ := by
    have hz_mem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr hz
    have hne : hfin.toFinset.Nonempty := ⟨z, hz_mem⟩
    have hle : hfin.toFinset.inf' hne δfn ≤ δ := by
      have := Finset.inf'_le δfn hz_mem
      simpa only [δfn, hz, ↓reduceDIte] using this
    have hr₀_eq : r₀ = (hfin.toFinset.inf' hne δfn) / 5 := by simp [r₀, hne]
    linarith
  let C : BoundaryGraphChart 1 := ⟨z, Q, fun _ ↦ 0⟩
  refine ⟨C, rfl, rfl, fun _ _ ↦ by simp [C], BoundaryGraphChart.matchesCylinder_iff.mpr ?_⟩
  have hball : ∀ y ∈ boundaryCylinder 1 r₀ 1, C.fromCoord y ∈ ball z δ := fun y hy ↦ by
    have hv : |y 0| < 4 * r₀ := by
      have hy2 := (mem_boundaryCylinder.mp hy).2
      rw [verticalCoord_apply_of_pos zero_lt_one] at hy2
      change |y 0| < (2 * 1 + 2) * r₀ at hy2
      linarith
    rw [BoundaryGraphChart.fromCoord_apply, mem_ball, dist_eq_norm, add_sub_cancel_left,
      Q.symm.norm_map, norm_fin1_eq_abs]
    exact hv.trans h4r₀
  constructor
  · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
    refine ⟨fun ⟨hyΩ, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hyv⟩ ↦ ⟨?_, hyc⟩⟩
    · have hpos := (Set.ext_iff.mp hΩ_loc _ |>.mp ⟨hyΩ, hball y hyc⟩).2
      simpa [C, BoundaryGraphChart.fromCoord_apply, verticalCoord_apply_of_pos zero_lt_one]
        using hpos
    · refine (Set.ext_iff.mp hΩ_loc _ |>.mpr ⟨hball y hyc, ?_⟩).1
      simpa [C, BoundaryGraphChart.fromCoord_apply, verticalCoord_apply_of_pos zero_lt_one]
        using hyv
  · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
    refine ⟨fun ⟨hyfr, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hyv⟩ ↦ ⟨?_, hyc⟩⟩
    · have heq : C.fromCoord y = z :=
        mem_singleton_iff.mp (Set.ext_iff.mp hfr_eq _ |>.mp ⟨hyfr, hball y hyc⟩)
      have hy0 : y = 0 := by simpa [C, BoundaryGraphChart.fromCoord_apply] using heq
      simp [C, hy0]
    · have hy0 : y = 0 := by
        ext i; rw [Subsingleton.elim i 0]
        simpa [C, verticalCoord_apply_of_pos zero_lt_one] using hyv
      simpa [C, BoundaryGraphChart.fromCoord_apply, hy0] using hz

private def swapSplit {d : ℕ} (hd2 : 2 ≤ d) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun w ↦ euclideanSplitJoin (WithLp.ofLp w).2 (WithLp.ofLp w).1
      invFun := fun y ↦ WithLp.toLp 2 (verticalCoord y, tangentialCoord y)
      map_add' := fun _ _ ↦ by
        ext i; simp only [PiLp.add_apply, euclideanSplitJoin_apply]; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by
        ext i; simp only [PiLp.smul_apply, euclideanSplitJoin_apply, RingHom.id_apply]
        split_ifs <;> rfl
      left_inv := fun w ↦ by
        rcases w with ⟨⟨s, y'⟩⟩
        exact WithLp.ofLp_injective 2 (Prod.ext
          (verticalCoord_euclideanSplitJoin (by omega) y' s)
          (tangentialCoord_euclideanSplitJoin y' s))
      right_inv := euclideanSplitJoin_tangentialCoord_verticalCoord }
    (fun w ↦ by
      rcases w with ⟨⟨s, y'⟩⟩
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      change ‖@euclideanSplitJoin d y' s‖ ^ 2 ≤ _
      rw [norm_sq_euclideanSplitJoin (by omega), Real.norm_eq_abs, sq_abs, add_comm]
      simp)
    (fun y ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      have hsq :=
        norm_sq_euclideanSplitJoin (by omega : 0 < d) (tangentialCoord y) (verticalCoord y)
      rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
      change ‖(WithLp.toLp 2 (verticalCoord y, tangentialCoord y)).fst‖ ^ 2 +
        ‖(WithLp.toLp 2 (verticalCoord y, tangentialCoord y)).snd‖ ^ 2 ≤ ‖y‖ ^ 2
      simp [Real.norm_eq_abs, sq_abs, hsq, add_comm])

private lemma isBoundedLipschitzDomain_of_two_le {d : ℕ} (hd2 : 2 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsSmoothBoundedDomain Ω) :
    MeasureTheory.IsBoundedLipschitzDomain Ω := by
  classical
  have hd_pos : 0 < d := by omega
  have hcpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hloc : ∀ p : frontier Ω,
      ∃ (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
        (g : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (a b Mp : ℝ),
        0 < a ∧ 0 < b ∧ 0 < Mp ∧ (∀ y₁ y₂, |g y₁ - g y₂| ≤ Mp * ‖y₁ - y₂‖) ∧
        (∀ u : EuclideanSpace ℝ (Fin d), |verticalCoord u| < a → ‖tangentialCoord u‖ < b →
          ((p.1 + Q.symm u ∈ Ω ↔ g (tangentialCoord u) < verticalCoord u) ∧
           (p.1 + Q.symm u ∈ frontier Ω ↔ verticalCoord u = g (tangentialCoord u)))) := by
    intro p
    obtain ⟨V, φ, hV, hpV, hφ, hφ0, hgrad, hchart⟩ :=
      (isSmoothBoundedDomain_iff.mp hΩ).2.2 p.1 p.2
    obtain ⟨e, g, a, b, hep, -, ha, hb, hg_cd, hg_cs, -, -, -, -, hmem_Ω, hmem_fr, -⟩ :=
      exists_smoothGraphChart_of_definingFunction hd2 hΩ.isOpen hV hpV hφ hφ0 hgrad hchart
    obtain ⟨K, hK⟩ :=
      (hg_cs.fderiv ℝ).exists_bound_of_continuous (hg_cd.continuous_fderiv (by simp))
    let Mp : ℝ := max K 0 + 1
    have hglip : ∀ y₁ y₂, |g y₁ - g y₂| ≤ Mp * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
      have hd : ∀ y, DifferentiableAt ℝ g y := hg_cd.differentiable (by simp)
      have hbd : ∀ y, ‖fderiv ℝ g y‖ ≤ Mp := fun y ↦
        (hK y).trans ((le_max_left K 0).trans (by linarith))
      simpa only [Real.norm_eq_abs] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hd y) (fun y _ ↦ hbd y)
          (mem_univ y₂) (mem_univ y₁)
    let Q := e.linearIsometryEquiv.trans (swapSplit hd2)
    refine ⟨Q, g, a, b, Mp, ha, hb, by positivity, hglip, fun u hua hub ↦ ?_⟩
    let w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) := (swapSplit hd2).symm u
    have hw_cyl : w ∈ normalCylinder a b :=
      mem_normalCylinder.mpr ⟨(abs_lt.mp hua).1, (abs_lt.mp hua).2, hub⟩
    have he_eq : e.symm w = p.1 + Q.symm u := e.injective <| by
      have hvsub := e.map_vsub (p.1 + Q.symm u) p.1
      rw [vsub_eq_sub, vsub_eq_sub, hep, sub_zero, add_sub_cancel_left] at hvsub
      rw [e.apply_symm_apply, ← hvsub]; simp [Q, w]
    rw [← he_eq]
    exact ⟨hmem_Ω w hw_cyl, hmem_fr w hw_cyl⟩
  choose Q g a b Mp ha hb hMp hglip hchart_u using hloc
  let U : frontier Ω → Set (EuclideanSpace ℝ (Fin d)) := fun p ↦
    {x | ‖tangentialCoord (Q p (x - p.1))‖ < b p / 2 ∧
         |verticalCoord (Q p (x - p.1))| < a p / 2}
  have hU_open : ∀ p : frontier Ω, IsOpen (U p) := fun p ↦ by
    have hct : Continuous (fun x ↦ ‖tangentialCoord (Q p (x - p.1))‖) :=
      continuous_norm.comp <| (WithLp.sndL 2 ℝ ℝ _).continuous.comp <|
        (swapSplit hd2).symm.continuous.comp <| (Q p).continuous.comp
          (continuous_id.sub continuous_const)
    have hcv : Continuous (fun x ↦ |verticalCoord (Q p (x - p.1))|) :=
      continuous_abs.comp <| (continuous_verticalCoord d).comp <|
        (Q p).continuous.comp (continuous_id.sub continuous_const)
    exact (isOpen_lt hct continuous_const).inter (isOpen_lt hcv continuous_const)
  have hpU : ∀ p : frontier Ω, p.1 ∈ U p := fun p ↦ by
    have ht0 : tangentialCoord (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp
    simp [U, ht0, verticalCoord_apply_of_pos hd_pos, ha p, hb p]
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover U hU_open
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hpU ⟨x, hx⟩⟩
  let M : ℝ := 1 + ∑ p ∈ t, Mp p
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun p _ ↦ (hMp p).le)
  let ρ : frontier Ω → ℝ := fun p ↦ min (b p / 2) ((a p / 2) / (2 * M + 2))
  have hρ_pos : ∀ p, 0 < ρ p := fun p ↦ lt_min (half_pos (hb p)) (div_pos (half_pos (ha p))
    (by linarith))
  let r₀ : ℝ := if hne : t.Nonempty then t.inf' hne ρ else 1
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hρ_pos p
    · exact zero_lt_one
  rw [isBoundedLipschitzDomain_iff]
  refine ⟨hΩ.isBounded, r₀, M, hasLipschitzBoundary_iff.mpr
    ⟨hd_pos, hr₀_pos, hM_pos, hΩ.isOpen, fun z hz ↦ ?_⟩⟩
  obtain ⟨p, hpt, hzp⟩ := mem_iUnion₂.mp (ht hz)
  have ht_ne : t.Nonempty := ⟨p, hpt⟩
  have hr₀_le_ρ : r₀ ≤ ρ p := by simpa only [r₀, ht_ne, ↓reduceDIte] using Finset.inf'_le ρ hpt
  have hr₀_b : r₀ ≤ b p / 2 := hr₀_le_ρ.trans (min_le_left _ _)
  have hr₀_a : (2 * M + 2) * r₀ ≤ a p / 2 := by
    have hpos : 0 < 2 * M + 2 := by linarith
    calc (2 * M + 2) * r₀ ≤ (2 * M + 2) * ((a p / 2) / (2 * M + 2)) :=
          mul_le_mul_of_nonneg_left (hr₀_le_ρ.trans (min_le_right _ _)) hpos.le
      _ = a p / 2 := mul_div_cancel₀ _ hpos.ne'
  have hMp_le_M : Mp p ≤ M := by
    linarith [Finset.single_le_sum (fun q _ ↦ (hMp q).le) hpt]
  let w₀ := Q p (z - p.1)
  have hs₀_eq : verticalCoord w₀ = g p (tangentialCoord w₀) := by
    have hz_eq : p.1 + (Q p).symm w₀ = z := by simp [w₀]
    exact (hchart_u p w₀ (hzp.2.trans (half_lt_self (ha p)))
      (hzp.1.trans (half_lt_self (hb p)))).2.mp (hz_eq.symm ▸ hz)
  let C : BoundaryGraphChart d :=
    ⟨z, Q p, fun y' ↦ g p (y' + tangentialCoord w₀) - g p (tangentialCoord w₀)⟩
  refine ⟨C, rfl, by simp [C], fun y₁ y₂ ↦ ?_, BoundaryGraphChart.matchesCylinder_iff.mpr ?_⟩
  · calc |C.profile y₁ - C.profile y₂|
        = |g p (y₁ + tangentialCoord w₀) - g p (y₂ + tangentialCoord w₀)| := by simp [C]
      _ ≤ Mp p * ‖(y₁ + tangentialCoord w₀) - (y₂ + tangentialCoord w₀)‖ := hglip p _ _
      _ = Mp p * ‖y₁ - y₂‖ := by rw [add_sub_add_right_eq_sub]
      _ ≤ M * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_right hMp_le_M (norm_nonneg _)
  · have hu_in : ∀ y ∈ boundaryCylinder d r₀ M,
        |verticalCoord (y + w₀)| < a p ∧ ‖tangentialCoord (y + w₀)‖ < b p ∧
        C.fromCoord y = p.1 + (Q p).symm (y + w₀) := fun y hy ↦ by
      rw [mem_boundaryCylinder] at hy
      refine ⟨(verticalCoord_add y w₀).symm ▸ (abs_add_le _ _).trans_lt
          (by linarith [hy.2, hzp.2, hr₀_a]),
        (tangentialCoord_add y w₀).symm ▸ (norm_add_le _ _).trans_lt
          (by linarith [hy.1, hzp.1, hr₀_b]), ?_⟩
      simp only [C, BoundaryGraphChart.fromCoord_apply, w₀, map_add,
        LinearIsometryEquiv.symm_apply_apply]; abel
    constructor
    · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      refine ⟨fun ⟨hyΩ, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hyv⟩ ↦ ⟨?_, hyc⟩⟩
      · obtain ⟨hua, hub, hfeq⟩ := hu_in y hyc
        have hlt := (hchart_u p (y + w₀) hua hub).1.mp (hfeq ▸ hyΩ)
        rw [tangentialCoord_add, verticalCoord_add, hs₀_eq] at hlt; dsimp only [C]; linarith
      · obtain ⟨hua, hub, hfeq⟩ := hu_in y hyc
        rw [hfeq]; refine (hchart_u p (y + w₀) hua hub).1.mpr ?_
        rw [tangentialCoord_add, verticalCoord_add, hs₀_eq]; dsimp only [C] at hyv; linarith
    · ext y; simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
      refine ⟨fun ⟨hyfr, hyc⟩ ↦ ⟨hyc, ?_⟩, fun ⟨hyc, hyv⟩ ↦ ⟨?_, hyc⟩⟩
      · obtain ⟨hua, hub, hfeq⟩ := hu_in y hyc
        have heq := (hchart_u p (y + w₀) hua hub).2.mp (hfeq ▸ hyfr)
        rw [tangentialCoord_add, verticalCoord_add, hs₀_eq] at heq; dsimp only [C]; linarith
      · obtain ⟨hua, hub, hfeq⟩ := hu_in y hyc
        rw [hfeq]; refine (hchart_u p (y + w₀) hua hub).2.mpr ?_
        rw [tangentialCoord_add, verticalCoord_add, hs₀_eq]; dsimp only [C] at hyv; linarith

/-- Every smooth bounded domain `Ω ⊂ ℝ^d` (`1 ≤ d`) is a bounded Lipschitz domain. -/
theorem isBoundedLipschitzDomain_of_isSmoothBoundedDomain {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    MeasureTheory.IsBoundedLipschitzDomain Ω := by
  rcases eq_or_lt_of_le hd with h1 | hd2
  · subst h1; exact isBoundedLipschitzDomain_fin1 hΩ
  · exact isBoundedLipschitzDomain_of_two_le hd2 hΩ

/-! ### Section 3: Surface Measure Finiteness and Boundary Integrability (`d ≥ 1`) -/

/-- The `(d - 1)`-dimensional boundary Hausdorff measure `surfaceMeasure Ω` of any smooth bounded
domain `Ω ⊂ ℝ^d` (`1 ≤ d`) is a finite measure. -/
theorem isFiniteMeasure_surfaceMeasure_of_one_le {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) :
    MeasureTheory.IsFiniteMeasure (TauCeti.PDE.surfaceMeasure Ω) := by
  rcases eq_or_lt_of_le hd with h1 | hd2
  · subst h1
    rw [surfaceMeasure_fin1_eq_count_restrict]
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Measure.count_apply_lt_top]
    exact finite_frontier_fin1 hΩ
  · exact TauCeti.PDE.isFiniteMeasure_surfaceMeasure hd2 hΩ

/-- Any real-valued function continuous on `closure Ω` is integrable with respect to
`surfaceMeasure Ω` on a smooth bounded domain `Ω ⊂ ℝ^d` (`1 ≤ d`). -/
theorem integrable_surface_of_continuousOn_closure_of_one_le {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g (closure Ω)) :
    MeasureTheory.Integrable g (TauCeti.PDE.surfaceMeasure Ω) := by
  have _ : IsFiniteMeasure (surfaceMeasure Ω) := isFiniteMeasure_surfaceMeasure_of_one_le hd hΩ
  have hfr_cpt : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hg_fr : ContinuousOn g (frontier Ω) := hg.mono frontier_subset_closure
  obtain ⟨C, hC⟩ := hfr_cpt.exists_bound_of_continuousOn hg_fr
  have haesm : AEStronglyMeasurable g (surfaceMeasure Ω) := by
    rw [surfaceMeasure_def]
    exact hg_fr.aestronglyMeasurable isClosed_frontier.measurableSet
  refine Integrable.of_bound haesm C ?_
  filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
  exact hC x hx

/-! ### Section 4: Divergence Boundary-Norm Estimate (`d ≥ 1`) -/

private lemma abs_integral_divVec_le_fin1 {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsSmoothBoundedDomain Ω)
    {U : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} (hU : ContDiff ℝ 1 U) :
    |∫ x in Ω, divVec U x| ≤ ∫ x, ‖U x‖ ∂(surfaceMeasure Ω) := by
  classical
  let g : ℝ → ℝ := fin1Equiv.symm ∘ U ∘ fin1Equiv
  have hg_cd : ContDiff ℝ 1 g := fin1Equiv.symm.contDiff.comp (hU.comp fin1Equiv.contDiff)
  have hdiv_eq : ∀ t : ℝ, divVec U (fin1Equiv t) = deriv g t := fun t ↦ by
    have hUd : DifferentiableAt ℝ U (fin1Equiv t) := hU.differentiable one_ne_zero (fin1Equiv t)
    rw [divVec_eq_sum_single hUd, Fin.sum_univ_one]
    have hU0 : DifferentiableAt ℝ (fin1Equiv.symm ∘ U) (fin1Equiv t) :=
      fin1Equiv.symm.differentiableAt.comp (fin1Equiv t) hUd
    have hι : HasDerivAt fin1Equiv (EuclideanSpace.single 0 1) t :=
      fin1Equiv.toContinuousLinearMap.hasDerivAt
    exact (hU0.hasFDerivAt.comp_hasDerivAt t hι).deriv.symm
  let S : Set ℝ := fin1Equiv ⁻¹' Ω
  have hS_open : IsOpen S := hΩ.isOpen.preimage fin1Equiv.continuous
  have h_int_chg : ∫ x in Ω, divVec U x = ∫ t in S, deriv g t := by
    rw [← fin1Equiv.measurePreserving.setIntegral_preimage_emb
      fin1Equiv.toHomeomorph.isClosedEmbedding.measurableEmbedding (divVec U) Ω]
    exact setIntegral_congr_fun hS_open.measurableSet fun t _ ↦ hdiv_eq t
  have hS_bdd : Bornology.IsBounded S := by
    have heq : S = fin1Equiv.symm '' Ω := by ext t; simp [S, LinearIsometryEquiv.symm_apply_eq]
    rw [heq]; exact fin1Equiv.symm.lipschitzWith.isBounded_image hΩ.isBounded
  have hfr_S : frontier S = fin1Equiv ⁻¹' frontier Ω :=
    (fin1Equiv.toHomeomorph.preimage_frontier Ω).symm
  have hΩ_fin : (frontier Ω).Finite := finite_frontier_fin1 hΩ
  have hS_fin : (frontier S).Finite := hfr_S ▸ hΩ_fin.preimage fin1Equiv.injective.injOn
  obtain ⟨R, hR⟩ := hS_bdd.closure.subset_closedBall (0 : ℝ)
  let M₀ : ℝ := max R 0 + 1
  let a₀ : ℝ := -M₀
  let b₀ : ℝ := M₀
  have hab₀ : a₀ < b₀ := by dsimp [a₀, b₀, M₀]; linarith [le_max_right R 0]
  have hcl_sub : closure S ⊆ Ioo a₀ b₀ := fun t ht ↦ by
    have htR : |t| ≤ R := by simpa [Real.dist_eq] using hR ht
    exact abs_lt.mp (htR.trans_lt (lt_of_le_of_lt (le_max_left R 0) (by dsimp [M₀]; linarith)))
  have ha₀_not : a₀ ∉ closure S := fun h ↦ (hcl_sub h).1.false
  have hb₀_not : b₀ ∉ closure S := fun h ↦ (hcl_sub h).2.false
  let P : Finset ℝ := insert a₀ (insert b₀ hS_fin.toFinset)
  have ha₀P : a₀ ∈ P := Finset.mem_insert_self _ _
  have hb₀P : b₀ ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hP_bounds : ∀ p ∈ P, a₀ ≤ p ∧ p ≤ b₀ := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with heq | hp'
    · exact ⟨heq.symm.le, heq ▸ hab₀.le⟩
    · rcases Finset.mem_insert.mp hp' with heq | hp''
      · exact ⟨heq ▸ hab₀.le, heq.le⟩
      · have hm := hcl_sub (frontier_subset_closure (hS_fin.mem_toFinset.mp hp''))
        exact ⟨hm.1.le, hm.2.le⟩
  have hcard2 : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨a₀, ha₀P, b₀, hb₀P, hab₀.ne⟩
  let m : ℕ := P.card - 1
  have hm : 1 ≤ m := by omega
  have hPcard : P.card = m + 1 := by omega
  let τ : Fin (m + 1) ↪o ℝ := P.orderEmbOfFin hPcard
  have hτ_mem : ∀ k, τ k ∈ P := fun k ↦ P.orderEmbOfFin_mem hPcard k
  have hτ_surj : ∀ p ∈ P, ∃ k, τ k = p := fun p hp ↦ by
    have : p ∈ range τ := by rwa [Finset.range_orderEmbOfFin]
    exact this
  have hτ0 : τ 0 = a₀ := by
    obtain ⟨k, hk⟩ := hτ_surj a₀ ha₀P
    exact le_antisymm (hk ▸ τ.monotone (Fin.zero_le k)) (hP_bounds (τ 0) (hτ_mem 0)).1
  have hτ_last : τ (Fin.last m) = b₀ := by
    obtain ⟨k, hk⟩ := hτ_surj b₀ hb₀P
    exact le_antisymm (hP_bounds (τ (Fin.last m)) (hτ_mem _)).2 (hk ▸ τ.monotone (Fin.le_last k))
  have hτ_int : ∀ k : Fin (m + 1), k ≠ 0 → k ≠ Fin.last m → τ k ∈ hS_fin.toFinset :=
    fun k hk0 hkl ↦ by
      have hgt : a₀ < τ k := hτ0 ▸ τ.lt_iff_lt.mpr (Fin.pos_iff_ne_zero.mpr hk0)
      have hlt : τ k < b₀ := hτ_last ▸ τ.lt_iff_lt.mpr (lt_of_le_of_ne (Fin.le_last k) hkl)
      rcases Finset.mem_insert.mp (hτ_mem k) with heq | hp'
      · linarith
      · rcases Finset.mem_insert.mp hp' with heq | hp''
        · linarith
        · exact hp''
  let I : Fin m → Set ℝ := fun j ↦ Ioo (τ j.castSucc) (τ j.succ)
  have hI_lt : ∀ j : Fin m, τ j.castSucc < τ j.succ := fun j ↦
    τ.lt_iff_lt.mpr j.castSucc_lt_succ
  have hI_disj_fr : ∀ j : Fin m, Disjoint (I j) (frontier S) := fun j ↦
    Set.disjoint_left.mpr fun x hxI hxfr ↦ by
      obtain ⟨k, rfl⟩ := hτ_surj x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hS_fin.mem_toFinset.mpr hxfr)))
      have h1 : j.1 < k.1 := Fin.lt_def.mp (τ.lt_iff_lt.mp hxI.1)
      have h2 : k.1 < j.1 + 1 := Fin.lt_def.mp (τ.lt_iff_lt.mp hxI.2)
      omega
  have hI_dichot : ∀ j : Fin m, I j ⊆ S ∨ Disjoint (I j) S := fun j ↦ by
    by_cases hdisj : Disjoint (I j) S
    · exact Or.inr hdisj
    · refine Or.inl fun x hxI ↦ ?_
      by_contra hxS
      obtain ⟨y, hyI, hyS⟩ := Set.not_disjoint_iff.mp hdisj
      have hcov : I j ⊆ S ∪ (closure S)ᶜ := fun z hz ↦ by
        by_cases hzS : z ∈ S
        · exact Or.inl hzS
        · exact Or.inr fun hzcl ↦
            Set.disjoint_left.mp (hI_disj_fr j) hz ⟨hzcl, by rwa [hS_open.interior_eq]⟩
      have hxcl : x ∈ (closure S)ᶜ := fun hxcl ↦
        Set.disjoint_left.mp (hI_disj_fr j) hxI ⟨hxcl, by rwa [hS_open.interior_eq]⟩
      obtain ⟨w, _, hwS, hwcl⟩ := isPreconnected_Ioo S (closure S)ᶜ hS_open
        isClosed_closure.isOpen_compl hcov ⟨y, hyI, hyS⟩ ⟨x, hxI, hxcl⟩
      exact hwcl (subset_closure hwS)
  let J : Finset (Fin m) := Finset.univ.filter fun j ↦ I j ⊆ S
  let j₀ : Fin m := ⟨0, by omega⟩
  let jₘ : Fin m := ⟨m - 1, by omega⟩
  have h0_not_J : j₀ ∉ J := fun hmem ↦ by
    have hcl := closure_mono (Finset.mem_filter.mp hmem).2
    rw [closure_Ioo (hI_lt j₀).ne] at hcl
    exact ha₀_not (hτ0 ▸ hcl ⟨le_rfl, (hI_lt j₀).le⟩)
  have hlast_not_J : jₘ ∉ J := fun hmem ↦ by
    have hcl := closure_mono (Finset.mem_filter.mp hmem).2
    rw [closure_Ioo (hI_lt jₘ).ne] at hcl
    have hsucc_eq : jₘ.succ = Fin.last m := by ext; simp [jₘ]; omega
    exact hb₀_not (hτ_last ▸ hcl ⟨hsucc_eq ▸ (hI_lt jₘ).le, le_of_eq (congrArg τ hsucc_eq.symm)⟩)
  have hS_ae : S =ᵐ[volume] ⋃ j ∈ J, I j := by
    have hsub1 : (⋃ j ∈ J, I j) ⊆ S := iUnion₂_subset fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hdiff_sub : S \ (⋃ j ∈ J, I j) ⊆ (P : Set ℝ) := fun x ⟨hxS, hxnot⟩ ↦ by
      by_contra hxP
      have hx_ab : x ∈ Ioo a₀ b₀ := hcl_sub (subset_closure hxS)
      let K : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ τ k < x
      have h0K : (0 : Fin (m + 1)) ∈ K :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ0.symm ▸ hx_ab.1⟩
      let k₀ := K.max' ⟨0, h0K⟩
      have hk₀_lt : τ k₀ < x := (Finset.mem_filter.mp (K.max'_mem ⟨0, h0K⟩)).2
      have hk₀_ne : k₀ ≠ Fin.last m := fun heq ↦ by
        rw [heq, hτ_last] at hk₀_lt; exact lt_asymm hk₀_lt hx_ab.2
      have hk₀_lt_m : k₀.1 < m :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k₀.isLt) (Fin.val_ne_of_ne hk₀_ne)
      let j : Fin m := ⟨k₀.1, hk₀_lt_m⟩
      have hj_cast : j.castSucc = k₀ := by ext; rfl
      have hjsucc_not : j.succ ∉ K := fun hmem ↦
        lt_irrefl _ ((hj_cast ▸ j.castSucc_lt_succ).trans_le (K.le_max' j.succ hmem))
      have hx_le : x ≤ τ j.succ := not_lt.mp fun hlt ↦
        hjsucc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hxI : x ∈ I j :=
        ⟨hj_cast.symm ▸ hk₀_lt, lt_of_le_of_ne hx_le fun heq ↦ hxP (heq ▸ hτ_mem j.succ)⟩
      have hj_sub : I j ⊆ S := (hI_dichot j).resolve_right (Set.not_disjoint_iff.mpr ⟨x, hxI, hxS⟩)
      exact hxnot (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_sub⟩, hxI⟩)
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff_sub (P.finite_toSet.measure_zero volume),
      by rw [sdiff_eq_empty.mpr hsub1, measure_empty]⟩
  have hI_pair : (J : Set (Fin m)).Pairwise (Function.onFun Disjoint I) := fun j₁ _ j₂ _ hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hle : τ j₁.succ ≤ τ j₂.castSucc := τ.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith [hx1.2, hx2.1]
    · refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      have hle : τ j₂.succ ≤ τ j₁.castSucc := τ.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith [hx2.2, hx1.1]
  have hd_cont : Continuous (deriv g) := hg_cd.continuous_deriv le_rfl
  have hI_int : ∀ j ∈ J, IntegrableOn (deriv g) (I j) volume := fun j _ ↦
    (hd_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set fun x hx ↦
      ⟨(hP_bounds _ (hτ_mem _)).1.trans hx.1.le, hx.2.le.trans (hP_bounds _ (hτ_mem _)).2⟩
  have h_sum_ftc : ∫ t in S, deriv g t = ∑ j ∈ J, (g (τ j.succ) - g (τ j.castSucc)) := by
    rw [setIntegral_congr_set hS_ae,
      integral_biUnion_finset J (fun _ _ ↦ measurableSet_Ioo) hI_pair hI_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hI_lt j).le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hg_cd.differentiable one_ne_zero t).hasDerivAt) (hd_cont.intervalIntegrable _ _)
  let χ : Fin m → ℝ := fun j ↦ if j ∈ J then 1 else 0
  let α : Fin (m + 1) → ℝ := Fin.cases 0 χ
  let β : Fin (m + 1) → ℝ := Fin.snoc χ 0
  have h_rearr : ∑ j ∈ J, (g (τ j.succ) - g (τ j.castSucc)) =
      ∑ k : Fin (m + 1), (α k - β k) * g (τ k) := by
    have h1 : ∑ j ∈ J, (g (τ j.succ) - g (τ j.castSucc)) =
        ∑ j : Fin m, (χ j * g (τ j.succ) - χ j * g (τ j.castSucc)) := by
      rw [show J = Finset.univ.filter (· ∈ J) by ext; simp, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [χ]; split_ifs <;> ring
    have hα : ∑ k : Fin (m + 1), α k * g (τ k) = ∑ j : Fin m, χ j * g (τ j.succ) := by
      rw [Fin.sum_univ_succ]; simp [α]
    have hβ : ∑ k : Fin (m + 1), β k * g (τ k) = ∑ j : Fin m, χ j * g (τ j.castSucc) := by
      rw [Fin.sum_univ_castSucc]; simp [β]
    rw [h1, Finset.sum_sub_distrib, ← hα, ← hβ, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hχ_01 : ∀ j, 0 ≤ χ j ∧ χ j ≤ 1 := fun j ↦ by dsimp [χ]; split_ifs <;> norm_num
  have hα_01 : ∀ k, 0 ≤ α k ∧ α k ≤ 1 := Fin.cases ⟨le_rfl, zero_le_one⟩ hχ_01
  have hβ_01 : ∀ k, 0 ≤ β k ∧ β k ≤ 1 :=
    Fin.lastCases (by simp [β]) fun j ↦ by simpa [β] using hχ_01 j
  have hcoeff_0 : α 0 - β 0 = 0 := by
    have hj₀0 : j₀.castSucc = 0 := rfl
    have hβ0 : β j₀.castSucc = χ j₀ := by simp [β]
    rw [← hj₀0, hβ0, hj₀0]
    simp [α, χ, h0_not_J]
  have hcoeff_last : α (Fin.last m) - β (Fin.last m) = 0 := by
    have hlast_eq : Fin.last m = jₘ.succ := by ext; simp [jₘ]; omega
    have hαl : α (Fin.last m) = χ jₘ := by rw [hlast_eq]; simp [α]
    simp [hαl, β, χ, hlast_not_J]
  let Kint : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ k ≠ 0 ∧ k ≠ Fin.last m
  have habs_le : |∑ k : Fin (m + 1), (α k - β k) * g (τ k)| ≤ ∑ s ∈ hS_fin.toFinset, |g s| := by
    have htrim : ∑ k : Fin (m + 1), (α k - β k) * g (τ k) =
        ∑ k ∈ Kint, (α k - β k) * g (τ k) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
      simp only [Kint, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hk
      rcases hk with rfl | rfl <;> simp [hcoeff_0, hcoeff_last]
    rw [htrim]
    calc |∑ k ∈ Kint, (α k - β k) * g (τ k)|
        ≤ ∑ k ∈ Kint, |(α k - β k) * g (τ k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Kint, |g (τ k)| := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          have h1 : |α k - β k| ≤ 1 := abs_le.mpr
            ⟨by linarith [(hα_01 k).1, (hβ_01 k).2], by linarith [(hα_01 k).2, (hβ_01 k).1]⟩
          nlinarith [abs_nonneg (g (τ k))]
      _ = ∑ s ∈ Kint.image τ, |g s| :=
          (Finset.sum_image (f := fun s ↦ |g s|) fun _ _ _ _ h ↦ τ.injective h).symm
      _ ≤ ∑ s ∈ hS_fin.toFinset, |g s| := Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs ↦ by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
            exact hτ_int k (Finset.mem_filter.mp hk).2.1 (Finset.mem_filter.mp hk).2.2)
          fun _ _ _ ↦ abs_nonneg _
  have hsum_surf : ∑ s ∈ hS_fin.toFinset, |g s| = ∫ x, ‖U x‖ ∂(surfaceMeasure Ω) := by
    have himg : hS_fin.toFinset.image fin1Equiv = hΩ_fin.toFinset := by
      ext x; simp only [Finset.mem_image, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨s, hs, hse⟩ ↦ ?_,
        fun hx ↦ ⟨fin1Equiv.symm x, ?_, fin1Equiv.apply_symm_apply x⟩⟩
      · subst hse; rw [hfr_S] at hs; exact hs
      · rw [hfr_S, mem_preimage, fin1Equiv.apply_symm_apply]; exact hx
    have hsum_eq : ∑ s ∈ hS_fin.toFinset, |g s| = ∑ x ∈ hΩ_fin.toFinset, ‖U x‖ := by
      rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ fin1Equiv.injective h]
      exact Finset.sum_congr rfl fun s _ ↦ (norm_fin1_eq_abs (U (fin1Equiv s))).symm
    have hset : frontier Ω = (hΩ_fin.toFinset : Set (EuclideanSpace ℝ (Fin 1))) :=
      hΩ_fin.coe_toFinset.symm
    have h_int : Integrable (fun x ↦ ‖U x‖) (surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le le_rfl hΩ hU.continuous.norm.continuousOn
    rw [surfaceMeasure_fin1_eq_count_restrict, hset] at h_int ⊢
    rw [hsum_eq, setIntegral_finset _ h_int]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [Measure.real]
  rw [h_int_chg, h_sum_ftc, h_rearr, ← hsum_surf]
  exact habs_le

/-- Divergence boundary-norm bound on smooth bounded domains in all spatial dimensions `1 ≤ d`:
`|∫_Ω div U| ≤ ∫_{∂Ω} ‖U‖ dσ` for every `C¹` vector field `U : ℝ^d → ℝ^d`. -/
theorem abs_integral_divVec_le_integral_norm_surfaceMeasure {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hU : ContDiff ℝ 1 U) :
    |∫ x in Ω, TauCeti.PDE.divVec U x| ≤ ∫ x, ‖U x‖ ∂(TauCeti.PDE.surfaceMeasure Ω) := by
  rcases eq_or_lt_of_le hd with h1 | hd2
  · subst h1; exact abs_integral_divVec_le_fin1 hΩ hU
  · obtain ⟨ρ, hρ_cd, hρ_pos, hρ_zero, _, hρ_norm_all⟩ :=
      TauCeti.PDE.exists_globalSmoothDefiningFunction hd2 hΩ
    have hgg := TauCeti.PDE.gaussGreen_smoothDomain hd2 hΩ hρ_cd hρ_pos hρ_zero
      (fun x hx ↦ (hρ_norm_all x hx).1) hU
    rw [hgg, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hgrad_cont : Continuous (gradient ρ) :=
      (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
        (hρ_cd.continuous_fderiv (by simp))
    have hint_lhs : Integrable (fun x ↦ ‖⟪U x, gradient ρ x⟫_ℝ‖) (surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ
        (continuous_norm.comp (hU.continuous.inner hgrad_cont)).continuousOn
    have hint_rhs : Integrable (fun x ↦ ‖U x‖) (surfaceMeasure Ω) :=
      integrable_surface_of_continuousOn_closure_of_one_le hd hΩ hU.continuous.norm.continuousOn
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [ae_surfaceMeasure_frontier Ω] with x hx
    calc ‖⟪U x, gradient ρ x⟫_ℝ‖ ≤ ‖U x‖ * ‖gradient ρ x‖ := norm_inner_le_norm _ _
      _ = ‖U x‖ := by rw [(hρ_norm_all x hx).1, mul_one]

/-- Lower divergence bound `-(∫_{∂Ω} ‖U‖ dσ) ≤ ∫_Ω div U` on smooth bounded domains (`1 ≤ d`). -/
theorem neg_integral_norm_surfaceMeasure_le_integral_divVec {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hU : ContDiff ℝ 1 U) :
    -(∫ x, ‖U x‖ ∂(TauCeti.PDE.surfaceMeasure Ω)) ≤ ∫ x in Ω, TauCeti.PDE.divVec U x :=
  (abs_le.mp (abs_integral_divVec_le_integral_norm_surfaceMeasure hd hΩ hU)).1

end Papers.arxiv_2206_09824
