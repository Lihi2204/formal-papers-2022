module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Pointwise optimal
   multivariate spline method for recovery of twice differentiable functions on a simplex",
   arXiv:2212.11070, https://arxiv.org/abs/2212.11070v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2212_11070.Partition

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Quadratic Structure and Normal Derivatives of the Error Function

This module formalizes the remaining results of Section 5 and Section 10 of Borodachov
(`arXiv:2212.11070`, `main.tex:421-446`, `1112-1197`), using standard Lean axioms only:

- Theorem `E` (`main.tex:424-433`, eqs. `E1` and `E2`): quadratic polynomial representation of
  `errorFn T` on each closed cell `closure (φ⁻¹(G_I))` and isometry of `∇E` on each cell
  (`thm_errorFn_on_cell`).
- Special-case Remarks (`main.tex:439`): explicit formulas for `I = Σ` (`errorFn_on_halfSimplexSet`)
  and `I = {i}` (`errorFn_on_vertex_cell`).
- Lemma `phi_x` (`main.tex:1175-1184`): directional derivative of `errorFn T` along a facet unit
  normal vanishes iff `φ(x) ∈ closure (G_I)` (`lemma_phi_x`).
- Theorem `nd` (`main.tex:442-445`): vanishing normal derivative of `errorFn T` on the relative
  interior of every facet of `T` (`thm_normal_deriv_zero`).
-/

namespace Papers.arxiv_2212_11070

public section

open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Theorem `E` (`main.tex:424-433`, `1112-1168`) and Special-Case Remarks (`main.tex:439`) -/

/-- Helper: if `z ∈ S` minimizes `‖x - v‖` over `v ∈ S`, then `Metric.infDist x S = ‖x - z‖`. -/
private lemma infDist_eq_norm_sub_of_mem_of_le {S : Set (E d)} {x z : E d} (hz : z ∈ S)
    (hmin : ∀ v ∈ S, ‖x - z‖ ≤ ‖x - v‖) :
    Metric.infDist x S = ‖x - z‖ := by
  apply le_antisymm
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hz
  · rw [Metric.le_infDist ⟨z, hz⟩]
    intro v hv
    rw [dist_eq_norm]
    exact hmin v hv

/-- Helper: if `x ∈ projU T ⁻¹' openFaceU T I`, then `x - projU T x` is orthogonal to
`(faceAffineSpan T I).direction` (`main.tex:1118-1121`, eq. `5w`). -/
private lemma sub_projU_mem_direction_orthogonal (T : SimplexD d) {I : Finset (Fin (d + 1))}
    (hI : I.Nonempty) {x : E d} (hx : x ∈ projU T ⁻¹' openFaceU T I) :
    x - projU T x ∈ (faceAffineSpan T I).directionᗮ := by
  have hp2 := (prop_partition T hI).2.2.2.1
  have hx_img := hp2 ▸ hx
  rcases hx_img with ⟨u, hu, _, ⟨y, hyF, rfl⟩, hsum⟩
  change u + (1 / 2 : ℝ) • (y - T.circumcenter) = x at hsum
  have hdiff : x - u = (1 / 2 : ℝ) • (y - T.circumcenter) := by rw [← hsum]; abel
  have hyH : y ∈ equidistantSubspace T hI := by
    rw [← SetLike.mem_coe, coe_equidistantSubspace, mem_equidistantSet_iff]
    intro i hi j hj
    exact le_antisymm
      ((mem_voronoiCellV_iff T i y).1 ((mem_voronoiFace_iff T I y).1 hyF i hi) j)
      ((mem_voronoiCellV_iff T j y).1 ((mem_voronoiFace_iff T I y).1 hyF j hj) i)
  have hcH : T.circumcenter ∈ equidistantSubspace T hI := by
    rw [← SetLike.mem_coe, coe_equidistantSubspace, mem_equidistantSet_iff]
    intro i _ j _
    rw [dist_eq_norm, dist_eq_norm, norm_circumcenter_sub_vertex, norm_circumcenter_sub_vertex]
  have hxu_orth : x - u ∈ (faceAffineSpan T I).directionᗮ := by
    rw [hdiff]
    have hdir := AffineSubspace.vsub_mem_direction hyH hcH
    rw [vsub_eq_sub, direction_equidistantSubspace] at hdir
    exact Submodule.smul_mem _ _ hdir
  have hu_eq : projU T x = u := by
    have hpu_dir : projU T x - u ∈ (faceAffineSpan T I).direction := by
      rw [← direction_halfFaceAffineSpan]
      have h1 := openFaceU_subset_halfFaceAffineSpan T I hx
      have h2 := openFaceU_subset_halfFaceAffineSpan T I hu
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 h2
    have hinner1 : ⟪x - projU T x, u - projU T x⟫ ≤ 0 :=
      projU_inner_le_zero T x (openFaceU_subset_halfSimplexSet T I hu)
    have hdecomp : x - projU T x = (x - u) + (u - projU T x) := by abel
    rw [hdecomp, inner_add_left, real_inner_self_eq_norm_sq] at hinner1
    have horth0 : ⟪x - u, u - projU T x⟫ = 0 := by
      have hneg : u - projU T x ∈ (faceAffineSpan T I).direction := by
        simpa [neg_sub] using Submodule.neg_mem _ hpu_dir
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hxu_orth _ hneg
    rw [horth0, zero_add] at hinner1
    have hnorm0 : ‖u - projU T x‖ = 0 := by nlinarith [norm_nonneg (u - projU T x)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm
  rw [hu_eq]
  exact hxu_orth

/-- Theorem `E` (`main.tex:424-433`, eqs. `E1` and `E2`, proved at `main.tex:1112-1168`):
on the closure of each cell `φ⁻¹(G_I)`, the error function `errorFn T` equals
`R_I² / 4 - (1 / 2) dist(x, H_I)² + (1 / 2) dist(x, Q_I)²`, and the restriction of `∇E` to
`closure (φ⁻¹(G_I))` is an isometry. -/
theorem thm_errorFn_on_cell (T : SimplexD d) {I : Finset (Fin (d + 1))} (hI : I.Nonempty) :
    (∀ x ∈ closure (projU T ⁻¹' openFaceU T I),
      errorFn T x = (faceCircumradius T hI) ^ 2 / 4 -
        (1 / 2 : ℝ) * (Metric.infDist x (equidistantSet T I)) ^ 2 +
        (1 / 2 : ℝ) * (Metric.infDist x (faceAffineSpan T I : Set (E d))) ^ 2) ∧
    (∀ x ∈ closure (projU T ⁻¹' openFaceU T I), ∀ y ∈ closure (projU T ⁻¹' openFaceU T I),
      ‖gradient (errorFn T) x - gradient (errorFn T) y‖ = ‖x - y‖) := by
  set S : Submodule ℝ (E d) := (faceAffineSpan T I).direction
  set cI : E d := faceCircumcenter T hI
  set cItilde : E d := (1 / 2 : ℝ) • (T.circumcenter + cI)
  have hcI_Q : cI ∈ faceAffineSpan T I := faceCircumcenter_mem_faceAffineSpan T hI
  have hcI_H : cI ∈ equidistantSubspace T hI := by
    rw [equidistantSubspace_def]
    exact AffineSubspace.self_mem_mk' cI Sᗮ
  have hc_H : T.circumcenter ∈ equidistantSubspace T hI := by
    rw [← SetLike.mem_coe, coe_equidistantSubspace, mem_equidistantSet_iff]
    intro i _ j _
    rw [dist_eq_norm, dist_eq_norm, norm_circumcenter_sub_vertex, norm_circumcenter_sub_vertex]
  have hc_sub_cI_orth : T.circumcenter - cI ∈ Sᗮ := by
    have := AffineSubspace.vsub_mem_direction hc_H hcI_H
    simpa [vsub_eq_sub, direction_equidistantSubspace] using this
  have hcItilde_H : cItilde ∈ equidistantSubspace T hI := by
    have hdiff : cItilde - cI = (1 / 2 : ℝ) • (T.circumcenter - cI) := by
      simp only [cItilde, smul_add, smul_sub]
      ext k; simp; ring
    rw [equidistantSubspace_def, AffineSubspace.mem_mk', vsub_eq_sub]
    change cItilde - cI ∈ Sᗮ
    rw [hdiff]
    exact Submodule.smul_mem _ _ hc_sub_cI_orth
  have hcItilde_Qtilde : cItilde ∈ halfFaceAffineSpan T I := by
    rw [mem_halfFaceAffineSpan_iff]
    intro i hi
    have hmap : cItilde = halfMap T.circumcenter cI := (halfMap_apply T.circumcenter cI).symm
    rw [hmap, halfBaryCoord_halfMap]
    exact (mem_faceAffineSpan_iff T I cI).1 hcI_Q i hi
  have hR_pyth : T.circumradius ^ 2 =
      (faceCircumradius T hI) ^ 2 + 4 * ‖T.circumcenter - cItilde‖ ^ 2 := by
    have ⟨i, hi⟩ := hI
    have hci_dir : cI - T.points i ∈ S := by
      have hiQ : T.points i ∈ faceAffineSpan T I := by
        rw [faceAffineSpan_def]; exact mem_affineSpan ℝ ⟨i, hi, rfl⟩
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hcI_Q hiQ
    have horth : ⟪T.circumcenter - cI, cI - T.points i⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S _).1 hc_sub_cI_orth _ hci_dir
    have hsub : T.circumcenter - T.points i = (T.circumcenter - cI) + (cI - T.points i) := by abel
    have hhalf : T.circumcenter - cI = (2 : ℝ) • (T.circumcenter - cItilde) := by
      simp only [cItilde, smul_add, smul_sub]
      ext k; simp; ring
    rw [← norm_circumcenter_sub_vertex T i, hsub, norm_add_sq_real, horth,
      norm_faceCircumcenter_sub_vertex T hI hi, hhalf, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hE1_cell : ∀ x ∈ projU T ⁻¹' openFaceU T I,
      errorFn T x = (faceCircumradius T hI) ^ 2 / 4 -
        (1 / 2 : ℝ) * (Metric.infDist x (equidistantSet T I)) ^ 2 +
        (1 / 2 : ℝ) * (Metric.infDist x (faceAffineSpan T I : Set (E d))) ^ 2 := by
    intro x hx
    set a : E d := x - projU T x
    set b : E d := projU T x - cItilde
    set u : E d := T.circumcenter - cItilde
    have ha_orth : a ∈ Sᗮ := sub_projU_mem_direction_orthogonal T hI hx
    have hb_dir : b ∈ S := by
      change b ∈ (faceAffineSpan T I).direction
      rw [← direction_halfFaceAffineSpan]
      have h1 := openFaceU_subset_halfFaceAffineSpan T I hx
      simpa [b, vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 hcItilde_Qtilde
    have hu_orth : u ∈ Sᗮ := by
      have hu_eq : u = (1 / 2 : ℝ) • (T.circumcenter - cI) := by
        simp only [u, cItilde, smul_add, smul_sub]
        ext k; simp; ring
      rw [hu_eq]
      exact Submodule.smul_mem _ _ hc_sub_cI_orth
    have hab : ⟪a, b⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal S _).1 ha_orth _ hb_dir
    have hub : ⟪u, b⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal S _).1 hu_orth _ hb_dir
    set z : E d := cItilde + a
    have hzH : z ∈ equidistantSet T I := by
      rw [← coe_equidistantSubspace T hI]
      have hdir : a ∈ (equidistantSubspace T hI).direction := by
        rw [direction_equidistantSubspace]; exact ha_orth
      simpa [z, vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hdir hcItilde_H
    have hdist_H : Metric.infDist x (equidistantSet T I) = ‖b‖ := by
      have hxz : x - z = b := by simp only [z, a, b]; abel
      rw [← hxz]
      refine infDist_eq_norm_sub_of_mem_of_le hzH fun v hv ↦ ?_
      have hvz_orth : v - z ∈ Sᗮ := by
        rw [← coe_equidistantSubspace T hI] at hv hzH
        have := AffineSubspace.vsub_mem_direction hv hzH
        simpa [vsub_eq_sub, direction_equidistantSubspace] using this
      have horth_vz : ⟪x - z, z - v⟫ = 0 := by
        have hneg : z - v ∈ Sᗮ := by simpa [neg_sub] using Submodule.neg_mem Sᗮ hvz_orth
        exact (Submodule.mem_orthogonal S _).1 hneg _ (hxz ▸ hb_dir)
      have hsq : ‖x - v‖ ^ 2 = ‖x - z‖ ^ 2 + ‖z - v‖ ^ 2 := by
        have hde : x - v = (x - z) + (z - v) := by abel
        rw [hde, norm_add_sq_real, horth_vz]; ring
      nlinarith [norm_nonneg (x - z), norm_nonneg (x - v), sq_nonneg ‖z - v‖]
    set q : E d := projU T x - T.circumcenter + cItilde
    have hqQ : q ∈ (faceAffineSpan T I : Set (E d)) := by
      have hqc : q - cI = b := by
        simp only [q, b, cItilde, smul_add]
        ext k; simp; ring
      have hmem : cI + b ∈ faceAffineSpan T I := by
        simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hb_dir hcI_Q
      have hq_eq : q = cI + b := by rw [← hqc]; abel
      rwa [hq_eq]
    have hdist_Q : Metric.infDist x (faceAffineSpan T I : Set (E d)) = ‖a + u‖ := by
      have hxq : x - q = a + u := by simp only [q, a, u]; abel
      rw [← hxq]
      refine infDist_eq_norm_sub_of_mem_of_le hqQ fun w hw ↦ ?_
      have hwq_dir : q - w ∈ S := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hqQ hw
      have hxq_orth : x - q ∈ Sᗮ := hxq ▸ Submodule.add_mem Sᗮ ha_orth hu_orth
      have horth_qw : ⟪x - q, q - w⟫ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S _).1 hxq_orth _ hwq_dir
      have hsq : ‖x - w‖ ^ 2 = ‖x - q‖ ^ 2 + ‖q - w‖ ^ 2 := by
        have hde : x - w = (x - q) + (q - w) := by abel
        rw [hde, norm_add_sq_real, horth_qw]; ring
      nlinarith [norm_nonneg (x - q), norm_nonneg (x - w), sq_nonneg ‖q - w‖]
    have hxc : x - T.circumcenter = (a - u) + b := by simp only [a, b, u]; abel
    have hxc_sq : ‖x - T.circumcenter‖ ^ 2 =
        ‖a‖ ^ 2 - 2 * ⟪a, u⟫ + ‖u‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [hxc, norm_add_sq_real, norm_sub_sq_real, inner_sub_left a u b, hab, hub]
      ring
    have hau_sq : ‖a + u‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, u⟫ + ‖u‖ ^ 2 := norm_add_sq_real a u
    rw [errorFn_def, hR_pyth, hdist_H, hdist_Q, hxc_sq, hau_sq]
    change (faceCircumradius T hI ^ 2 + 4 * ‖u‖ ^ 2) / 4 + ‖a‖ ^ 2 -
        1 / 2 * (‖a‖ ^ 2 - 2 * ⟪a, u⟫ + ‖u‖ ^ 2 + ‖b‖ ^ 2) =
        faceCircumradius T hI ^ 2 / 4 - 1 / 2 * ‖b‖ ^ 2 +
        1 / 2 * (‖a‖ ^ 2 + 2 * ⟪a, u⟫ + ‖u‖ ^ 2)
    ring
  have hE1 : ∀ x ∈ closure (projU T ⁻¹' openFaceU T I),
      errorFn T x = (faceCircumradius T hI) ^ 2 / 4 -
        (1 / 2 : ℝ) * (Metric.infDist x (equidistantSet T I)) ^ 2 +
        (1 / 2 : ℝ) * (Metric.infDist x (faceAffineSpan T I : Set (E d))) ^ 2 := by
    have hclosed : IsClosed {x : E d |
        errorFn T x = (faceCircumradius T hI) ^ 2 / 4 -
          (1 / 2 : ℝ) * (Metric.infDist x (equidistantSet T I)) ^ 2 +
          (1 / 2 : ℝ) * (Metric.infDist x (faceAffineSpan T I : Set (E d))) ^ 2} := by
      refine isClosed_eq (contDiff_errorFn T).continuous ?_
      exact (continuous_const.sub (continuous_const.mul
        ((Metric.continuous_infDist_pt (equidistantSet T I)).pow 2))).add
        (continuous_const.mul
          ((Metric.continuous_infDist_pt (faceAffineSpan T I : Set (E d))).pow 2))
    exact closure_minimal (fun x hx ↦ hE1_cell x hx) hclosed
  have hE2_cell : ∀ x ∈ projU T ⁻¹' openFaceU T I, ∀ y ∈ projU T ⁻¹' openFaceU T I,
      ‖gradient (errorFn T) x - gradient (errorFn T) y‖ = ‖x - y‖ := by
    intro x hx y hy
    rw [gradient_errorFn, gradient_errorFn]
    set v : E d := (x - projU T x) - (y - projU T y)
    set w : E d := projU T x - projU T y
    have hv : v ∈ Sᗮ := Submodule.sub_mem Sᗮ
      (sub_projU_mem_direction_orthogonal T hI hx)
      (sub_projU_mem_direction_orthogonal T hI hy)
    have hw : w ∈ S := by
      change w ∈ (faceAffineSpan T I).direction
      rw [← direction_halfFaceAffineSpan]
      have h1 := openFaceU_subset_halfFaceAffineSpan T I hx
      have h2 := openFaceU_subset_halfFaceAffineSpan T I hy
      simpa [w, vsub_eq_sub] using AffineSubspace.vsub_mem_direction h1 h2
    have hvw : ⟪v, w⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal S _).1 hv _ hw
    have hxy : x - y = v + w := by simp only [v, w]; abel
    have hgrad : (x + T.circumcenter - (2 : ℝ) • projU T x) -
        (y + T.circumcenter - (2 : ℝ) • projU T y) = v - w := by
      simp only [v, w, two_smul]; abel
    rw [hgrad, hxy]
    have hsq : ‖v - w‖ ^ 2 = ‖v + w‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real, hvw]; ring
    nlinarith [norm_nonneg (v - w), norm_nonneg (v + w)]
  have hcont_grad : Continuous (gradient (errorFn T)) := by
    have hfun : gradient (errorFn T) =
        fun x ↦ x + T.circumcenter - (2 : ℝ) • projU T x :=
      funext fun x ↦ gradient_errorFn T x
    rw [hfun]
    exact (continuous_id.add continuous_const).sub ((continuous_projU T).const_smul (2 : ℝ))
  have hE2_half : ∀ x ∈ projU T ⁻¹' openFaceU T I, ∀ y ∈ closure (projU T ⁻¹' openFaceU T I),
      ‖gradient (errorFn T) x - gradient (errorFn T) y‖ = ‖x - y‖ := by
    intro x hx
    have hclosed : IsClosed {y : E d |
        ‖gradient (errorFn T) x - gradient (errorFn T) y‖ = ‖x - y‖} :=
      isClosed_eq ((continuous_const.sub hcont_grad).norm)
        ((continuous_const.sub continuous_id).norm)
    exact closure_minimal (fun y hy ↦ hE2_cell x hx y hy) hclosed
  have hE2 : ∀ x ∈ closure (projU T ⁻¹' openFaceU T I), ∀ y ∈ closure (projU T ⁻¹' openFaceU T I),
      ‖gradient (errorFn T) x - gradient (errorFn T) y‖ = ‖x - y‖ := by
    intro x hx y hy
    have hclosed : IsClosed {z : E d |
        ‖gradient (errorFn T) z - gradient (errorFn T) y‖ = ‖z - y‖} :=
      isClosed_eq ((hcont_grad.sub continuous_const).norm)
        ((continuous_id.sub continuous_const).norm)
    exact closure_minimal (fun z hz ↦ hE2_half z hz y hy) hclosed hx
  exact ⟨hE1, hE2⟩

/-- Special-case Remark (`main.tex:439`, `I = Σ`): on the half-simplex `U`,
`E(x) = R² / 4 - (1 / 2) ‖x - c‖²`. -/
theorem errorFn_on_halfSimplexSet (T : SimplexD d) {x : E d} (hx : x ∈ halfSimplexSet T) :
    errorFn T x = T.circumradius ^ 2 / 4 - (1 / 2 : ℝ) * ‖x - T.circumcenter‖ ^ 2 := by
  rw [errorFn_def, projU_eq_self_of_mem T hx, sub_self, norm_zero]
  ring

/-- Special-case Remark (`main.tex:439`, `I = {i}`): on the closure of the vertex cell
`φ⁻¹({u_i})`, `E(x) = (1 / 2) ‖x - v_i‖²`. -/
theorem errorFn_on_vertex_cell (T : SimplexD d) (i : Fin (d + 1)) {x : E d}
    (hx : x ∈ closure (projU T ⁻¹' openFaceU T {i})) :
    errorFn T x = (1 / 2 : ℝ) * ‖x - T.points i‖ ^ 2 := by
  have hI : ({i} : Finset (Fin (d + 1))).Nonempty := Finset.singleton_nonempty i
  have hE1 := (thm_errorFn_on_cell T hI).1 x hx
  have hQ : (faceAffineSpan T {i} : Set (E d)) = {T.points i} := by
    rw [faceAffineSpan_def, Finset.coe_singleton, Set.image_singleton]
    ext y
    simp only [SetLike.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro hy
      have hsub : affineSpan ℝ ({T.points i} : Set (E d)) ≤
          AffineSubspace.mk' (T.points i) (⊥ : Submodule ℝ (E d)) :=
        affineSpan_le.2 (Set.singleton_subset_iff.2 (AffineSubspace.self_mem_mk' _ _))
      simpa [AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero] using hsub hy
    · rintro rfl
      exact mem_affineSpan ℝ (Set.mem_singleton _)
  have hcI : faceCircumcenter T hI = T.points i := by
    have hmem : faceCircumcenter T hI ∈ (faceAffineSpan T {i} : Set (E d)) :=
      faceCircumcenter_mem_faceAffineSpan T hI
    rw [hQ] at hmem
    exact Set.mem_singleton_iff.1 hmem
  have hRI : faceCircumradius T hI = 0 := by
    have hd := dist_faceCircumcenter_vertex T hI (Finset.mem_singleton_self i)
    rw [hcI, dist_self] at hd
    exact hd.symm
  have hH : equidistantSet T {i} = Set.univ := by
    ext y
    simp only [mem_equidistantSet_iff, Finset.mem_singleton, Set.mem_univ, iff_true]
    rintro j rfl k rfl
    rfl
  rw [hE1, hRI, hH, hQ, Metric.infDist_zero_of_mem (Set.mem_univ x), Metric.infDist_singleton,
    dist_eq_norm]
  ring

/-! ### Lemma `phi_x` (`main.tex:1175-1184`) and Theorem `nd` (`main.tex:442-445`, `1186-1196`) -/

/-- Helper: `Finset.univ.erase i` is nonempty whenever `1 ≤ d`. -/
private lemma nonempty_erase_univ (hd : 1 ≤ d) (i : Fin (d + 1)) :
    (Finset.univ.erase i).Nonempty := by
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  omega

/-- Helper: for a facet `I = Σ \ {i}` with unit normal `n`, `(faceAffineSpan T I).direction`
equals `{v | ⟪v, n⟫ = 0}`. -/
private lemma mem_facet_direction_iff_inner_eq_zero (T : SimplexD d) (hd : 1 ≤ d)
    (i : Fin (d + 1)) {n : E d} (hn_norm : ‖n‖ = 1)
    (hn_orth : ∀ v ∈ (faceAffineSpan T (Finset.univ.erase i)).direction, ⟪v, n⟫ = 0) (v : E d) :
    v ∈ (faceAffineSpan T (Finset.univ.erase i)).direction ↔ ⟪v, n⟫ = 0 := by
  set I : Finset (Fin (d + 1)) := Finset.univ.erase i
  set S : Submodule ℝ (E d) := (faceAffineSpan T I).direction
  have hI : I.Nonempty := nonempty_erase_univ hd i
  have hdim_orth : Module.finrank ℝ Sᗮ = 1 := by
    have h := (lemma_L10a T hI).2.2.1
    rw [direction_equidistantSubspace] at h
    change Module.finrank ℝ Sᗮ = d + 1 - I.card at h
    have hcard : I.card = d := by simp [I, Finset.card_erase_of_mem]
    omega
  have hn_mem : n ∈ Sᗮ := (Submodule.mem_orthogonal S n).2 hn_orth
  have hn_ne : n ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn_norm; norm_num at hn_norm
  have hspan_eq : Submodule.span ℝ {n} = Sᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hn_ne, hdim_orth]
  constructor
  · exact hn_orth v
  · intro hv0
    have hv_orth : v ∈ Sᗮᗮ := by
      rw [← hspan_eq, Submodule.mem_orthogonal]
      intro u hu
      rcases Submodule.mem_span_singleton.1 hu with ⟨r, rfl⟩
      rw [inner_smul_left, real_inner_comm, hv0, mul_zero]
    rwa [Submodule.orthogonal_orthogonal] at hv_orth

/-- Lemma `phi_x` (`main.tex:1175-1184`): for `1 ≤ d`, a facet `I = Σ \ {i}`, a unit normal `n`
to `faceAffineSpan T I`, and any `x ∈ openFaceT T I`, the directional derivative of `errorFn T` at
`x` along `n` equals `⟪∇E(x), n⟫`, and vanishes iff `projU T x ∈ closure (openFaceU T I)`.

Note: the paper statement at `main.tex:1176` includes an additional hypothesis that `c` and `v_i`
lie in the same closed half-space relative to `Q_I`, which is never used in the proof
(`main.tex:1178-1184`); we prove the strictly stronger version without that hypothesis. -/
theorem lemma_phi_x (T : SimplexD d) (hd : 1 ≤ d) (i : Fin (d + 1)) {n : E d}
    (hn_norm : ‖n‖ = 1)
    (hn_orth : ∀ v ∈ (faceAffineSpan T (Finset.univ.erase i)).direction, ⟪v, n⟫ = 0)
    {x : E d} (hx : x ∈ openFaceT T (Finset.univ.erase i)) :
    deriv (fun t : ℝ ↦ errorFn T (x + t • n)) 0 = ⟪gradient (errorFn T) x, n⟫ ∧
    (⟪gradient (errorFn T) x, n⟫ = 0 ↔
      projU T x ∈ closure (openFaceU T (Finset.univ.erase i))) := by
  set I : Finset (Fin (d + 1)) := Finset.univ.erase i
  have hI : I.Nonempty := nonempty_erase_univ hd i
  have hderiv : deriv (fun t : ℝ ↦ errorFn T (x + t • n)) 0 = ⟪gradient (errorFn T) x, n⟫ := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • n) n 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const n |>.const_add x
    have hgrad : HasFDerivAt (errorFn T)
        ((InnerProductSpace.toDual ℝ (E d)) (gradient (errorFn T) x)) (x + (0 : ℝ) • n) := by
      simpa [gradient_errorFn] using (hasGradientAt_errorFn T x).hasFDerivAt
    have hcomp := hgrad.comp_hasDerivAt (0 : ℝ) hline
    have hfun : (fun t : ℝ ↦ errorFn T (x + t • n)) = errorFn T ∘ (fun t : ℝ ↦ x + t • n) := rfl
    rw [hfun]
    simpa [InnerProductSpace.toDual_apply_apply] using hcomp.deriv
  refine ⟨hderiv, ?_⟩
  set xtilde : E d := halfMap T.circumcenter x
  have hxtilde_G : xtilde ∈ openFaceU T I := by
    rw [openFaceU_eq_image_halfMap]
    exact ⟨x, hx, rfl⟩
  have hxtilde_Q : xtilde ∈ halfFaceAffineSpan T I :=
    openFaceU_subset_halfFaceAffineSpan T I hxtilde_G
  have hgrad_eq : gradient (errorFn T) x = (2 : ℝ) • (xtilde - projU T x) := by
    rw [gradient_errorFn]
    simp only [xtilde, halfMap_apply, smul_sub, smul_add]
    ext k; simp; ring
  rw [closure_openFaceU_eq T hI]
  constructor
  · intro h0
    refine ⟨projU_mem T x, ?_⟩
    rw [hgrad_eq, inner_smul_left] at h0
    simp only [conj_trivial] at h0
    have hinner0 : ⟪projU T x - xtilde, n⟫ = 0 := by
      have hneg : projU T x - xtilde = -(xtilde - projU T x) := by abel
      rw [hneg, inner_neg_left]
      linarith
    have hdir : projU T x - xtilde ∈ (halfFaceAffineSpan T I).direction := by
      rw [direction_halfFaceAffineSpan]
      exact (mem_facet_direction_iff_inner_eq_zero T hd i hn_norm hn_orth _).2 hinner0
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir hxtilde_Q
    simpa [vadd_eq_add] using hmem
  · rintro ⟨_, hmemQ⟩
    have hdir : xtilde - projU T x ∈ (faceAffineSpan T I).direction := by
      rw [← direction_halfFaceAffineSpan]
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxtilde_Q hmemQ
    rw [hgrad_eq, inner_smul_left]
    simp only [conj_trivial]
    rw [hn_orth _ hdir, mul_zero]

/-- Characterization of the orthogonal projection of a point `v` onto `faceAffineSpan T I`
belonging to the closed face `(faceSimplex T hI).closedInterior`: equivalently, the unique point
`c_I + S.starProjection (v - c_I)` lies in the closed face, or there exists `p` in the closed face
with `v - p ∈ Sᗮ`. -/
theorem mem_closedInterior_face_starProjection_iff (T : SimplexD d) {I : Finset (Fin (d + 1))}
    (hI : I.Nonempty) (v : E d) :
    (faceCircumcenter T hI +
      (faceAffineSpan T I).direction.starProjection (v - faceCircumcenter T hI) ∈
        (faceSimplex T hI).closedInterior) ↔
    ∃ p ∈ (faceSimplex T hI).closedInterior, v - p ∈ (faceAffineSpan T I).directionᗮ := by
  set S : Submodule ℝ (E d) := (faceAffineSpan T I).direction
  set cI : E d := faceCircumcenter T hI
  set q : E d := cI + S.starProjection (v - cI)
  constructor
  · intro hq
    refine ⟨q, hq, ?_⟩
    have hdiff : v - q = (v - cI) - S.starProjection (v - cI) := by simp only [q]; abel
    rw [hdiff]
    exact Submodule.sub_starProjection_mem_orthogonal (v - cI)
  · rintro ⟨p, hp_ci, hp_orth⟩
    have hp_Q : p ∈ faceAffineSpan T I := by
      rw [faceAffineSpan_eq_affineSpan_faceSimplex T hI]
      exact Affine.Simplex.closedInterior_subset_affineSpan hp_ci
    have hq_Q : q ∈ faceAffineSpan T I := by
      have hmem := Submodule.starProjection_apply_mem S (v - cI)
      simpa [q, vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hmem (faceCircumcenter_mem_faceAffineSpan T hI)
    have hqp_dir : q - p ∈ S := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hq_Q hp_Q
    have hqv_orth : v - q ∈ Sᗮ := by
      have hdiff : v - q = (v - cI) - S.starProjection (v - cI) := by simp only [q]; abel
      rw [hdiff]
      exact Submodule.sub_starProjection_mem_orthogonal (v - cI)
    have hqp_orth : q - p ∈ Sᗮ := by
      have hdiff : q - p = (v - p) - (v - q) := by abel
      rw [hdiff]
      exact Submodule.sub_mem Sᗮ hp_orth hqv_orth
    have h0 : ⟪q - p, q - p⟫ = 0 := (Submodule.mem_orthogonal S _).1 hqp_orth _ hqp_dir
    have hqp : q = p := sub_eq_zero.1 (inner_self_eq_zero.1 h0)
    rwa [hqp]

/-- Theorem `nd` (`main.tex:442-445`, proved at `main.tex:1186-1196`): if `1 ≤ d`, `T` contains its
circumcenter, and every facet of `T` contains the orthogonal projection of the opposite vertex
(expressed equivalently via `v_i - p ∈ Q_I.directionᗮ`, cf.
`mem_closedInterior_face_starProjection_iff`), then the normal derivative of `errorFn T` vanishes
at every point in the relative interior of every facet of `T`. -/
theorem thm_normal_deriv_zero (T : SimplexD d) (hd : 1 ≤ d)
    (hc : T.circumcenter ∈ simplexSet T)
    (hproj : ∀ (i : Fin (d + 1)) (hI : (Finset.univ.erase i).Nonempty),
      ∃ p ∈ (faceSimplex T hI).closedInterior,
        T.points i - p ∈ (faceAffineSpan T (Finset.univ.erase i)).directionᗮ)
    (i : Fin (d + 1)) {x : E d} (hx : x ∈ openFaceT T (Finset.univ.erase i))
    {n : E d} (hn_norm : ‖n‖ = 1)
    (hn_orth : ∀ v ∈ (faceAffineSpan T (Finset.univ.erase i)).direction, ⟪v, n⟫ = 0) :
    deriv (fun t : ℝ ↦ errorFn T (x + t • n)) 0 = 0 ∧ ⟪gradient (errorFn T) x, n⟫ = 0 := by
  set I : Finset (Fin (d + 1)) := Finset.univ.erase i
  have hI : I.Nonempty := nonempty_erase_univ hd i
  have hphi := lemma_phi_x T hd i hn_norm hn_orth hx
  suffices hmem : projU T x ∈ closure (openFaceU T I) by
    have hgrad0 : ⟪gradient (errorFn T) x, n⟫ = 0 := hphi.2.2 hmem
    exact ⟨hphi.1.trans hgrad0, hgrad0⟩
  by_contra hnot
  rcases hproj i hI with ⟨p_i, hp_ci, hp_orth⟩
  have hp_T : p_i ∈ simplexSet T := by
    rw [simplexSet_def]
    rw [faceSimplex_def] at hp_ci
    exact Affine.Simplex.closedInterior_face_subset_closedInterior T
      (Nat.sub_add_cancel hI.card_pos).symm hp_ci
  have hp_Q : p_i ∈ faceAffineSpan T I := by
    rw [faceAffineSpan_eq_affineSpan_faceSimplex T hI]
    exact Affine.Simplex.closedInterior_subset_affineSpan hp_ci
  set ui_tilde : E d := halfMap T.circumcenter p_i
  have hui_tilde_cl : ui_tilde ∈ closure (openFaceU T I) := by
    rw [closure_openFaceU_eq T hI]
    refine ⟨?_, ?_⟩
    · rw [halfSimplexSet_eq_image_halfMap]
      exact ⟨p_i, hp_T, rfl⟩
    · rw [SetLike.mem_coe, mem_halfFaceAffineSpan_iff]
      intro j hj
      rw [halfBaryCoord_halfMap]
      exact (mem_faceAffineSpan_iff T I p_i).1 hp_Q j hj
  have hui_orth : (halfSimplex T).points i - ui_tilde ∈ (faceAffineSpan T I).directionᗮ := by
    have hdiff : (halfSimplex T).points i - ui_tilde = (1 / 2 : ℝ) • (T.points i - p_i) := by
      simp only [halfSimplex_points, ui_tilde, halfMap_apply, smul_add, smul_sub]
      abel
    rw [hdiff]
    exact Submodule.smul_mem _ _ hp_orth
  set b : ℝ := halfBaryCoord T i (projU T x)
  have hb_nn : 0 ≤ b := (mem_halfSimplexSet_iff T).1 (projU_mem T x) i
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
    · exfalso
      apply hnot
      rw [closure_openFaceU_eq T hI]
      refine ⟨projU_mem T x, (mem_halfFaceAffineSpan_iff T I _).2 fun j hj ↦ ?_⟩
      have hji : j = i := by
        by_contra hne
        exact hj (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩)
      subst hji
      exact hb0.symm
    · exact hb_pos
  have hb_le : b ≤ 1 := by
    rw [← sum_halfBaryCoord T (projU T x)]
    exact Finset.single_le_sum (fun j _ ↦ (mem_halfSimplexSet_iff T).1 (projU_mem T x) j)
      (Finset.mem_univ i)
  have hz_exists : ∃ z ∈ closure (openFaceU T I),
      projU T x - z ∈ (faceAffineSpan T I).directionᗮ := by
    rcases eq_or_lt_of_le hb_le with hb1 | hb_lt
    · have hproj_eq : projU T x = (halfSimplex T).points i := by
        have hzero_other : ∀ j : Fin (d + 1), j ≠ i → halfBaryCoord T j (projU T x) = 0 := by
          intro j hji
          have hsum_erase : ∑ k ∈ I, halfBaryCoord T k (projU T x) = 0 := by
            have htot := sum_halfBaryCoord T (projU T x)
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot
            linarith
          have hnonneg : ∀ k ∈ I, 0 ≤ halfBaryCoord T k (projU T x) := fun k _ ↦
            (mem_halfSimplexSet_iff T).1 (projU_mem T x) k
          exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_erase j
            (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
        rw [← sum_halfBaryCoord_smul T (projU T x),
          Finset.sum_eq_single i (fun j _ hji ↦ by rw [hzero_other j hji, zero_smul])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        change b • (halfSimplex T).points i = (halfSimplex T).points i
        rw [hb1, one_smul]
      exact ⟨ui_tilde, hui_tilde_cl, hproj_eq ▸ hui_orth⟩
    · have h1b_pos : 0 < 1 - b := sub_pos.2 hb_lt
      let t₀ : ℝ := (1 - b)⁻¹
      let y₀ : E d := AffineMap.lineMap ((halfSimplex T).points i) (projU T x) t₀
      have hy₀_cl : y₀ ∈ closure (openFaceU T I) := by
        rw [closure_openFaceU_eq T hI]
        have hy₀_coord : ∀ j, halfBaryCoord T j y₀ =
            (1 - t₀) * halfBaryCoord T j ((halfSimplex T).points i) +
            t₀ * halfBaryCoord T j (projU T x) := by
          intro j
          rw [(halfBaryCoord T j).apply_lineMap, AffineMap.lineMap_apply_module]
          simp only [smul_eq_mul]
        refine ⟨(mem_halfSimplexSet_iff T).2 fun j ↦ ?_,
          (mem_halfFaceAffineSpan_iff T I y₀).2 fun j hj ↦ ?_⟩
        · rw [hy₀_coord j]
          by_cases hji : j = i
          · subst hji
            rw [halfBaryCoord_apply_self]
            have h0 : (1 - t₀) * 1 + t₀ * b = 0 := by
              simp only [t₀]; field_simp [h1b_pos.ne']; ring
            linarith
          · rw [halfBaryCoord_apply_ne T hji, mul_zero, zero_add]
            exact mul_nonneg (inv_nonneg.2 h1b_pos.le)
              ((mem_halfSimplexSet_iff T).1 (projU_mem T x) j)
        · have hji : j = i := by
            by_contra hne
            exact hj (Finset.mem_erase.2 ⟨hne, Finset.mem_univ j⟩)
          subst hji
          rw [hy₀_coord j, halfBaryCoord_apply_self]
          simp only [t₀]; field_simp [h1b_pos.ne']; ring
      let z : E d := (1 - b) • y₀ + b • ui_tilde
      have hz_cl : z ∈ closure (openFaceU T I) := by
        rw [closure_openFaceU_eq T hI] at hy₀_cl hui_tilde_cl ⊢
        have hconv_cl : Convex ℝ (halfSimplexSet T ∩ (halfFaceAffineSpan T I : Set (E d))) :=
          (convex_halfSimplexSet T).inter (halfFaceAffineSpan T I).convex
        exact hconv_cl hy₀_cl hui_tilde_cl h1b_pos.le hb_pos.le (by ring)
      have hproj_comb : projU T x = (1 - b) • y₀ + b • (halfSimplex T).points i := by
        simp only [y₀, AffineMap.lineMap_apply_module, smul_add, smul_smul, t₀]
        have h1 : (1 - b) * (1 - (1 - b)⁻¹) = -b := by field_simp [h1b_pos.ne']; ring
        have h2 : (1 - b) * (1 - b)⁻¹ = 1 := mul_inv_cancel₀ h1b_pos.ne'
        rw [h1, h2, one_smul, neg_smul]
        abel
      have hdiff_z : projU T x - z = b • ((halfSimplex T).points i - ui_tilde) := by
        rw [hproj_comb]
        simp only [z, smul_sub]
        abel
      exact ⟨z, hz_cl, hdiff_z ▸ Submodule.smul_mem _ _ hui_orth⟩
  rcases hz_exists with ⟨z, hz_cl, hz_orth⟩
  have hz_mem : z ∈ halfSimplexSet T := ((closure_openFaceU_eq T hI ▸ hz_cl).1)
  have hz_Qtilde : z ∈ halfFaceAffineSpan T I := ((closure_openFaceU_eq T hI ▸ hz_cl).2)
  have hne_z : projU T x ≠ z := fun heq ↦ hnot (heq ▸ hz_cl)
  have hdim_orth : Module.finrank ℝ (faceAffineSpan T I).directionᗮ = 1 := by
    have h := (lemma_L10a T hI).2.2.1
    rw [direction_equidistantSubspace] at h
    have hcard : I.card = d := by simp [I, Finset.card_erase_of_mem]
    omega
  have hn_mem : n ∈ (faceAffineSpan T I).directionᗮ :=
    (Submodule.mem_orthogonal _ n).2 hn_orth
  have hn_ne : n ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn_norm; norm_num at hn_norm
  have hspan_eq : Submodule.span ℝ {n} = (faceAffineSpan T I).directionᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton hn_ne, hdim_orth]
  rcases Submodule.mem_span_singleton.1 (hspan_eq.symm ▸ hz_orth) with ⟨s, hs⟩
  have hs_val : s = ⟪projU T x - z, n⟫ := by
    rw [← hs, inner_smul_left, real_inner_self_eq_norm_sq, hn_norm]
    simp
  have hinner_prod : ⟪z - x, projU T x - z⟫ = ⟪projU T x - z, n⟫ * ⟪z - x, n⟫ := by
    conv_lhs => rw [← hs]
    rw [inner_smul_right, hs_val]
  have hx_Q : x ∈ faceAffineSpan T I := openFaceT_subset_faceAffineSpan T I hx
  have hconst_Q : ∀ j ∈ I, ⟪T.points j, n⟫ = ⟪x, n⟫ := by
    intro j hj
    have hjQ : T.points j ∈ faceAffineSpan T I := by
      rw [faceAffineSpan_def]; exact mem_affineSpan ℝ ⟨j, hj, rfl⟩
    have hdir : T.points j - x ∈ (faceAffineSpan T I).direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hjQ hx_Q
    have h0 := hn_orth _ hdir
    rw [inner_sub_left] at h0
    linarith
  have hconst_Qtilde : ∀ j ∈ I, ⟪(halfSimplex T).points j, n⟫ = ⟪z, n⟫ := by
    intro j hj
    have hjQ : (halfSimplex T).points j ∈ halfFaceAffineSpan T I := by
      rw [halfFaceAffineSpan_def]; exact mem_affineSpan ℝ ⟨j, hj, rfl⟩
    have hdir : (halfSimplex T).points j - z ∈ (faceAffineSpan T I).direction := by
      rw [← direction_halfFaceAffineSpan]
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hjQ hz_Qtilde
    have h0 := hn_orth _ hdir
    rw [inner_sub_left] at h0
    linarith
  set α : ℝ := ⟪x, n⟫
  set γ : ℝ := ⟪T.points i, n⟫
  have hzx_n : ⟪z - x, n⟫ = (1 / 2 : ℝ) * baryCoord T i T.circumcenter * (γ - α) := by
    rcases hI with ⟨j, hj⟩
    have hzj : ⟪z, n⟫ = (1 / 2 : ℝ) * (⟪T.circumcenter, n⟫ + α) := by
      rw [← hconst_Qtilde j hj, halfSimplex_points, inner_smul_left, inner_add_left,
        hconst_Q j hj]
      simp [α]
    have hc_n : ⟪T.circumcenter, n⟫ - α = baryCoord T i T.circumcenter * (γ - α) := by
      have hdecomp : T.circumcenter - x =
          ∑ k : Fin (d + 1), baryCoord T k T.circumcenter • (T.points k - x) := by
        simp only [smul_sub, Finset.sum_sub_distrib, sum_baryCoord_smul, ← Finset.sum_smul,
          sum_baryCoord, one_smul]
      rw [← inner_sub_left, hdecomp, sum_inner]
      rw [Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_sub_left]; simp [γ, α]
      · intro k _ hki
        have hkI : k ∈ I := Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
        rw [inner_smul_left, inner_sub_left, hconst_Q k hkI, sub_self, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [inner_sub_left, hzj]
    linarith
  have hpz_n : ⟪projU T x - z, n⟫ = (1 / 2 : ℝ) * b * (γ - α) := by
    rcases hI with ⟨j, hj⟩
    have hdecomp : projU T x - z =
        ∑ k : Fin (d + 1), halfBaryCoord T k (projU T x) • ((halfSimplex T).points k - z) := by
      simp only [smul_sub, Finset.sum_sub_distrib, sum_halfBaryCoord_smul, ← Finset.sum_smul,
        sum_halfBaryCoord, one_smul]
    rw [hdecomp, sum_inner, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_sub_left, ← hconst_Qtilde j hj, ← inner_sub_left,
        halfSimplex_points_sub, inner_smul_left, inner_sub_left, hconst_Q j hj]
      simp [b, γ, α]
      ring
    · intro k _ hki
      have hkI : k ∈ I := Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩
      rw [inner_smul_left, inner_sub_left, hconst_Qtilde k hkI, sub_self, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hprod_nn : 0 ≤ ⟪z - x, projU T x - z⟫ := by
    rw [hinner_prod, hpz_n, hzx_n]
    have hbc_nn : 0 ≤ baryCoord T i T.circumcenter := (mem_simplexSet_iff T).1 hc i
    have hfact :
        (1 / 2 : ℝ) * b * (γ - α) * ((1 / 2 : ℝ) * baryCoord T i T.circumcenter * (γ - α)) =
        (1 / 4 : ℝ) * b * baryCoord T i T.circumcenter * (γ - α) ^ 2 := by ring
    rw [hfact]
    positivity
  have hvar : ⟪x - projU T x, z - projU T x⟫ ≤ 0 := projU_inner_le_zero T x hz_mem
  have hexpand : ⟪x - projU T x, z - projU T x⟫ =
      ⟪z - x, projU T x - z⟫ + ‖projU T x - z‖ ^ 2 := by
    have h1 : x - projU T x = (x - z) + (z - projU T x) := by abel
    have h2 : ⟪x - z, z - projU T x⟫ = ⟪z - x, projU T x - z⟫ := by
      have ha : x - z = -(z - x) := by abel
      have hb : z - projU T x = -(projU T x - z) := by abel
      rw [ha, hb, inner_neg_left, inner_neg_right, neg_neg]
    rw [h1, inner_add_left, h2, real_inner_self_eq_norm_sq, norm_sub_rev]
  have hnorm_pos : 0 < ‖projU T x - z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne_z))
  linarith

end

end Papers.arxiv_2212_11070
