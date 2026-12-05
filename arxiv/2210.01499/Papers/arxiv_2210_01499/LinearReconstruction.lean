module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Karjoun, A. Beljadid, "A numerical model
   preserving nontrivial steady-state solutions for predicting waves run-up on coastal areas",
   arXiv:2210.01499 (v1), https://arxiv.org/abs/2210.01499. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.TriangularMesh.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Triangle Quadrature, Piecewise Linear Reconstruction, and Jawahar–Kamath Gradients

This module formalizes the triangular cell geometry, exact Lebesgue cell averages, piecewise
linear reconstructions, unlimited three-centroid plane gradients, and Jawahar–Kamath weighted
limited gradients used in the central-upwind shallow water scheme on unstructured planar
triangular grids.

## Main declarations

* Edge midpoints and normal closure: `edgeMidpoint`, `edgeMidpoint_eq_midpoint`,
  `affine_edgeMidpoint_eq_avg`, `affine_centroid_eq_avg_vertices`,
  `affine_centroid_eq_avg_midpoints`, `sum_edgeLength_mul_normal_x`,
  `sum_edgeLength_mul_normal_y`, `sq_normal_x_add_sq_normal_y`.
* Exact Lebesgue triangle quadrature: `cellAverage`, `abs_det_simplexChart_planarTriangle`,
  `setIntegral_affine_closedSimplex`, `cellAverage_affine_eq_centroid`,
  `cellAverage_affine_eq_avg_vertices`, `cellAverage_affine_eq_sum_vertices`,
  `cellAverage_affine_eq_avg_midpoints`.
* Vertex-interpolating affine functions: `affineFromVertices`, `affineFromVertices_apply`,
  `affineFromVertices_apply_point`, `affineFromVertices_apply_edgeMidpoint`,
  `affineFromVertices_apply_centroid`, `cellAverage_affineFromVertices`,
  `affineFromVertices_eq_self`.
* Piecewise linear reconstructions: `linearReconstructScalar`, `linearReconstructScalar_apply`,
  `linearReconstructScalar_centroid`, `cellAverage_linearReconstructScalar`,
  `linearReconstructScalar_of_affine`, `linearReconstruct`, `linearReconstruct_apply`.
* Unlimited three-centroid gradients and Jawahar–Kamath limited gradients: `centroidDet`,
  `unlimitedGradX`, `unlimitedGradY`, `unlimitedGrad`, `unlimitedGradX_of_affine`,
  `unlimitedGradY_of_affine`, `unlimitedGrad_of_affine`, `unlimitedGrad_of_const`, `gradNormSq`,
  `jkDenom`, `jkWeight`, `limitedGradX`, `limitedGradY`, `limitedGrad`, `jkDenom_pos`,
  `jkWeight_nonneg`, `sum_jkWeight_le_one`, `jkWeight_eq_third_of_eq`,
  `sum_jkWeight_eq_one_of_eq`, `limitedGradX_of_eq`, `limitedGradY_of_eq`, `limitedGrad_of_eq`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2210_01499

open MeasureTheory Set

/-! ### 1. Planar Triangle Edge Midpoints and Outward Normal Closure -/

section EdgeMidpointsAndNormals

/-- The midpoint of the edge of a planar triangle `T` opposite vertex `k`. -/
noncomputable def edgeMidpoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  FiniteElement.crFaceBarycenter T k

/-- Definitional unfolding of `edgeMidpoint`. -/
theorem edgeMidpoint_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3) :
    edgeMidpoint T k = FiniteElement.crFaceBarycenter T k := by rfl

/-- The edge midpoint opposite vertex `k` equals `midpoint ℝ (T.points (k + 1)) (T.points (k + 2))`.
-/
theorem edgeMidpoint_eq_midpoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (k : Fin 3) :
    edgeMidpoint T k = midpoint ℝ (T.points (k + 1)) (T.points (k + 2)) := by
  rw [edgeMidpoint_def, FiniteElement.crFaceBarycenter_eq_sum, midpoint_eq_smul_add,
    invOf_eq_inv]
  congr 1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
  · rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    rfl
  · rw [show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
      Finset.sum_pair (by decide), add_comm]
    rfl
  · rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide,
      Finset.sum_pair (by decide)]
    rfl

/-- An affine scalar function evaluated at an edge midpoint equals the average of its values at the
two endpoints of that edge. -/
theorem affine_edgeMidpoint_eq_avg (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (k : Fin 3) :
    f (edgeMidpoint T k) = (f (T.points (k + 1)) + f (T.points (k + 2))) / 2 := by
  rw [edgeMidpoint_eq_midpoint, AffineMap.map_midpoint, midpoint_eq_smul_add, invOf_eq_inv,
    smul_eq_mul]
  ring

/-- An affine scalar function evaluated at the triangle centroid equals the average of its three
vertex values. -/
theorem affine_centroid_eq_avg_vertices (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    f T.centroid = (f (T.points 0) + f (T.points 1) + f (T.points 2)) / 3 := by
  have hw : ∑ _i : Fin 3, (((2 : ℕ) : ℝ) + 1)⁻¹ = 1 := by
    rw [Fin.sum_univ_three]
    norm_num
  rw [← FiniteElement.simplexBarycenter_def, FiniteElement.simplexBarycenter_eq_affineCombination,
    Finset.univ.map_affineCombination T.points _ hw f,
    Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
  simp only [Function.comp_apply, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- An affine scalar function evaluated at the triangle centroid equals the average of its three
edge-midpoint values. -/
theorem affine_centroid_eq_avg_midpoints (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    f T.centroid =
      (f (edgeMidpoint T 0) + f (edgeMidpoint T 1) + f (edgeMidpoint T 2)) / 3 := by
  rw [affine_centroid_eq_avg_vertices, affine_edgeMidpoint_eq_avg T f 0,
    affine_edgeMidpoint_eq_avg T f 1, affine_edgeMidpoint_eq_avg T f 2,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

/-- The horizontal components of the edge-length-weighted unit outward normals of a planar triangle
sum to zero. -/
theorem sum_edgeLength_mul_normal_x (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ k : Fin 3,
      FiniteElement.oppositeEdgeLength T k * FiniteElement.oppositeUnitOutwardNormal T k 0 = 0 := by
  have hzero := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    (FiniteElement.sum_oppositeOutwardNormalVec_eq_zero T)
  rw [Fin.sum_univ_three] at hzero ⊢
  simp only [PiLp.add_apply, PiLp.zero_apply] at hzero
  simp_rw [← FiniteElement.oppositeEdgeLength_smul_oppositeUnitOutwardNormal, PiLp.smul_apply,
    smul_eq_mul] at hzero
  exact hzero

/-- The vertical components of the edge-length-weighted unit outward normals of a planar triangle
sum to zero. -/
theorem sum_edgeLength_mul_normal_y (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∑ k : Fin 3,
      FiniteElement.oppositeEdgeLength T k * FiniteElement.oppositeUnitOutwardNormal T k 1 = 0 := by
  have hzero := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1)
    (FiniteElement.sum_oppositeOutwardNormalVec_eq_zero T)
  rw [Fin.sum_univ_three] at hzero ⊢
  simp only [PiLp.add_apply, PiLp.zero_apply] at hzero
  simp_rw [← FiniteElement.oppositeEdgeLength_smul_oppositeUnitOutwardNormal, PiLp.smul_apply,
    smul_eq_mul] at hzero
  exact hzero

/-- Each unit outward edge normal of a planar triangle has unit Euclidean norm squared. -/
theorem sq_normal_x_add_sq_normal_y (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (k : Fin 3) :
    (FiniteElement.oppositeUnitOutwardNormal T k 0) ^ 2 +
      (FiniteElement.oppositeUnitOutwardNormal T k 1) ^ 2 = 1 := by
  have hnorm : ‖FiniteElement.oppositeUnitOutwardNormal T k‖ ^ 2 = 1 := by
    rw [FiniteElement.norm_oppositeUnitOutwardNormal, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm
  simpa only [Real.norm_eq_abs, sq_abs] using hnorm

end EdgeMidpointsAndNormals

/-! ### 2. Exact Lebesgue Cell Average and Quadrature on Planar Triangles -/

section TriangleQuadrature

/-- The exact Lebesgue cell average of a scalar field `f` over a planar triangle `T`. -/
noncomputable def cellAverage (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (FiniteElement.triangleArea T)⁻¹ * ∫ x in T.closedSimplex, f x

/-- Definitional unfolding of `cellAverage`. -/
theorem cellAverage_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    cellAverage T f = (FiniteElement.triangleArea T)⁻¹ * ∫ x in T.closedSimplex, f x := by rfl

private lemma simplexChart_apply_zero (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    FiniteElement.simplexChart T 0 = T.points 0 := by
  have h := FiniteElement.simplexChart_apply_vertex T 0
  rwa [FiniteElement.refSimplex_points_zero] at h

private lemma simplexChart_linear_single (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (j : Fin 2) :
    (FiniteElement.simplexChart T).linear (EuclideanSpace.single j (1 : ℝ)) =
      T.points j.succ - T.points 0 := by
  have h0 : FiniteElement.simplexChart T 0 = T.points 0 := simplexChart_apply_zero T
  have hj : FiniteElement.simplexChart T (EuclideanSpace.single j (1 : ℝ)) = T.points j.succ := by
    have h := FiniteElement.simplexChart_apply_vertex T j.succ
    rwa [FiniteElement.refSimplex_points_succ] at h
  have hlin := (FiniteElement.simplexChart T).map_vadd 0 (EuclideanSpace.single j (1 : ℝ))
  simp only [vadd_eq_add, add_zero, h0, hj] at hlin
  exact eq_sub_of_add_eq hlin.symm

/-- The absolute Jacobian determinant of `FiniteElement.simplexChart T` equals twice the Euclidean
area of `T`. -/
theorem abs_det_simplexChart_planarTriangle
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    |LinearMap.det (FiniteElement.simplexChart T).linear.toLinearMap| =
      2 * FiniteElement.triangleArea T := by
  rw [FiniteElement.two_mul_triangleArea, FiniteElement.orientationDet_planarTriangle_eq]
  congr 1
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hentry : ∀ (r c : Fin 2),
      LinearMap.toMatrix b b (FiniteElement.simplexChart T).linear.toLinearMap r c =
        T.points c.succ r - T.points 0 r := fun r c ↦ by
    have hbc : b c = EuclideanSpace.single c (1 : ℝ) := by
      simp [b, EuclideanSpace.basisFun_apply]
    have hrepr : ∀ v : EuclideanSpace ℝ (Fin 2), b.repr v r = v r := fun v ↦ by
      simp [b, EuclideanSpace.basisFun_repr]
    rw [LinearMap.toMatrix_apply, hbc, hrepr]
    change ((FiniteElement.simplexChart T).linear (EuclideanSpace.single c (1 : ℝ))) r = _
    rw [simplexChart_linear_single, PiLp.sub_apply]
  rw [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
  rw [show (0 : Fin 2).succ = 1 from rfl, show (1 : Fin 2).succ = 2 from rfl]
  ring

private lemma setIntegral_refSimplex2_linear (a b c : ℝ) :
    ∫ u in (FiniteElement.refSimplex 2).closedInterior, (a + b * u 0 + c * u 1) =
      a / 2 + b / 6 + c / 6 := by
  let Δ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' Δ = (FiniteElement.refSimplex 2).closedInterior := by
    ext u
    rw [FiniteElement.refSimplex_two_eq_refTriangle2D,
      FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg]
    have hbc := FiniteElement.barycentricCoord_refTriangle2D u
    simp only [mem_preimage, Δ, mem_ofPred_eq, e, MeasurableEquiv.trans_apply,
      MeasurableEquiv.toLp_symm_apply, MeasurableEquiv.finTwoArrow_apply]
    constructor
    · intro ⟨h0, h1, h01⟩ i
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
      · rw [hbc.1]; linarith
      · rw [hbc.2.1]; exact h0
      · rw [hbc.2.2]; exact h1
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      rw [hbc.1] at h0; rw [hbc.2.1] at h1; rw [hbc.2.2] at h2
      exact ⟨h1, h2, by linarith⟩
  let g : ℝ × ℝ → ℝ := fun p ↦ a + b * p.1 + c * p.2
  have hchg :
      ∫ u in (FiniteElement.refSimplex 2).closedInterior, (a + b * u 0 + c * u 1) =
        ∫ p in Δ, g p := by
    rw [← hpre]
    exact he_mp.setIntegral_preimage_emb e.measurableEmbedding g Δ
  rw [hchg]
  have hΔ_eq : Δ =
      ({p : ℝ × ℝ | (0 : ℝ) ≤ p.1} ∩ {p : ℝ × ℝ | (0 : ℝ) ≤ p.2}) ∩
        {p : ℝ × ℝ | p.1 + p.2 ≤ (1 : ℝ)} := by
    ext p; simp [Δ, and_assoc]
  have hΔ_closed : IsClosed Δ := by
    rw [hΔ_eq]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  have hΔ_meas : MeasurableSet Δ := hΔ_closed.measurableSet
  have hΔ_compact : IsCompact Δ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hΔ_closed
      (fun p ⟨hp1, hp2, hp12⟩ ↦ ⟨⟨hp1, by linarith⟩, ⟨hp2, by linarith⟩⟩)
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_int : Integrable (Δ.indicator g) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, integrable_indicator_iff hΔ_meas]
    exact hg_cont.continuousOn.integrableOn_compact hΔ_compact
  rw [← integral_indicator hΔ_meas, Measure.volume_eq_prod, integral_prod _ hg_int]
  have hinner : ∀ s : ℝ,
      ∫ t : ℝ, Δ.indicator g (s, t) =
        (Icc (0 : ℝ) 1).indicator
          (fun s ↦ (a + b * s) * (1 - s) + c * (1 - s) ^ 2 / 2) s := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      have hslice : ∀ t : ℝ, Δ.indicator g (s, t) =
          (Icc (0 : ℝ) (1 - s)).indicator (fun t ↦ (a + b * s) + c * t ^ 1) t := by
        intro t
        by_cases ht : t ∈ Icc (0 : ℝ) (1 - s)
        · have hmem : (s, t) ∈ Δ := ⟨hs.1, ht.1, by linarith [ht.2]⟩
          rw [indicator_of_mem hmem, indicator_of_mem ht]
          simp [g, pow_one]
        · have hnmem : (s, t) ∉ Δ := fun ⟨_, ht1, ht2⟩ ↦ ht ⟨ht1, by linarith⟩
          rw [indicator_of_notMem hnmem, indicator_of_notMem ht]
      simp_rw [hslice]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hs.2]),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      simp only [smul_eq_mul]
      ring
    · rw [indicator_of_notMem hs]
      have hzero : ∀ t : ℝ, Δ.indicator g (s, t) = 0 := fun t ↦ by
        have hnmem : (s, t) ∉ Δ := fun ⟨hs0, ht0, hst⟩ ↦ hs ⟨hs0, by linarith⟩
        exact indicator_of_notMem hnmem _
      simp_rw [hzero, integral_zero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hexpand : ∀ s : ℝ,
      (a + b * s) * (1 - s) + c * (1 - s) ^ 2 / 2 =
        ((a + c / 2) + (b - a - c) * s ^ 1) + (c / 2 - b) * s ^ 2 := fun s ↦ by ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [smul_eq_mul]
  ring

/-- The Lebesgue integral of an affine scalar function over a planar triangle equals the area of
the triangle times its value at the centroid. -/
theorem setIntegral_affine_closedSimplex (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    ∫ x in T.closedSimplex, f x = FiniteElement.triangleArea T * f T.centroid := by
  rw [T.closedSimplex_eq_closedInterior,
    FiniteElement.setIntegral_closedInterior_eq_det_simplexChart_mul T f,
    abs_det_simplexChart_planarTriangle T]
  let g : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ := f.comp (FiniteElement.simplexChart T).toAffineMap
  have hg_eval : ∀ u : EuclideanSpace ℝ (Fin 2),
      f (FiniteElement.simplexChart T u) =
        f (T.points 0) + (f (T.points 1) - f (T.points 0)) * u 0 +
          (f (T.points 2) - f (T.points 0)) * u 1 := by
    intro u
    have hu : u = u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext m; fin_cases m <;> simp
    have hg0 : g 0 = f (T.points 0) := by
      change f (FiniteElement.simplexChart T 0) = f (T.points 0)
      rw [simplexChart_apply_zero]
    have hgj : ∀ j : Fin 2,
        g.linear (EuclideanSpace.single j (1 : ℝ)) = f (T.points j.succ) - f (T.points 0) := by
      intro j
      change f.linear ((FiniteElement.simplexChart T).linear (EuclideanSpace.single j (1 : ℝ))) = _
      rw [simplexChart_linear_single, ← vsub_eq_sub, f.linear_apply_vsub, vsub_eq_sub]
    have hgu : g u = g.linear u + g 0 := by
      simpa only [vadd_eq_add, add_zero] using g.map_vadd 0 u
    calc
      f (FiniteElement.simplexChart T u) = g u := rfl
      _ = g.linear u + g 0 := hgu
      _ = g.linear (u 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) + g 0 := by rw [← hu]
      _ = u 0 * (f (T.points 1) - f (T.points 0)) +
            u 1 * (f (T.points 2) - f (T.points 0)) + f (T.points 0) := by
        rw [map_add, map_smul, map_smul, hgj 0, hgj 1, hg0]
        simp only [smul_eq_mul, show (0 : Fin 2).succ = 1 from rfl,
          show (1 : Fin 2).succ = 2 from rfl]
      _ = f (T.points 0) + (f (T.points 1) - f (T.points 0)) * u 0 +
            (f (T.points 2) - f (T.points 0)) * u 1 := by ring
  simp_rw [hg_eval]
  rw [setIntegral_refSimplex2_linear, affine_centroid_eq_avg_vertices]
  ring

/-- The Lebesgue cell average of an affine scalar function over a planar triangle equals its value
at the triangle centroid. -/
theorem cellAverage_affine_eq_centroid (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    cellAverage T f = f T.centroid := by
  rw [cellAverage_def, setIntegral_affine_closedSimplex,
    inv_mul_cancel_left₀ (FiniteElement.triangleArea_pos T).ne']

/-- The Lebesgue cell average of an affine scalar function over a planar triangle equals the
arithmetic mean of its three vertex values. -/
theorem cellAverage_affine_eq_avg_vertices (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    cellAverage T f = (f (T.points 0) + f (T.points 1) + f (T.points 2)) / 3 := by
  rw [cellAverage_affine_eq_centroid, affine_centroid_eq_avg_vertices]

/-- The Lebesgue cell average of an affine scalar function over a planar triangle written as a
finite sum over its three vertices. -/
theorem cellAverage_affine_eq_sum_vertices (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    cellAverage T f = (1 / 3 : ℝ) * ∑ k : Fin 3, f (T.points k) := by
  rw [cellAverage_affine_eq_avg_vertices, Fin.sum_univ_three]
  ring

/-- The Lebesgue cell average of an affine scalar function over a planar triangle equals the
arithmetic mean of its three edge-midpoint values. -/
theorem cellAverage_affine_eq_avg_midpoints (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    cellAverage T f =
      (f (edgeMidpoint T 0) + f (edgeMidpoint T 1) + f (edgeMidpoint T 2)) / 3 := by
  rw [cellAverage_affine_eq_centroid, affine_centroid_eq_avg_midpoints]

end TriangleQuadrature

/-! ### 3. Vertex-Interpolating Affine Function on a Triangle -/

section VertexInterpolation

/-- The unique affine scalar function on a planar triangle `T` interpolating vertex values `vals`.
-/
noncomputable def affineFromVertices (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (vals : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  ∑ k : Fin 3, vals k • FiniteElement.barycentricCoord T k

/-- Definitional unfolding of `affineFromVertices`. -/
theorem affineFromVertices_def (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (vals : Fin 3 → ℝ) :
    affineFromVertices T vals = ∑ k : Fin 3, vals k • FiniteElement.barycentricCoord T k := by rfl

/-- Pointwise evaluation of `affineFromVertices` as a barycentric linear combination. -/
theorem affineFromVertices_apply (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (vals : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    affineFromVertices T vals x = ∑ k : Fin 3, vals k * FiniteElement.barycentricCoord T k x := by
  rw [affineFromVertices_def, Fin.sum_univ_three, Fin.sum_univ_three]
  rfl

/-- Evaluating `affineFromVertices T vals` at vertex `T.points j` recovers `vals j`. -/
@[simp]
theorem affineFromVertices_apply_point (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (vals : Fin 3 → ℝ) (j : Fin 3) :
    affineFromVertices T vals (T.points j) = vals j := by
  rw [affineFromVertices_apply, Fin.sum_univ_three]
  simp only [FiniteElement.barycentricCoord_apply_vertex]
  fin_cases j <;> simp

/-- Evaluating `affineFromVertices T vals` at an edge midpoint yields the average of the two
endpoint vertex values. -/
theorem affineFromVertices_apply_edgeMidpoint (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (vals : Fin 3 → ℝ) (k : Fin 3) :
    affineFromVertices T vals (edgeMidpoint T k) = (vals (k + 1) + vals (k + 2)) / 2 := by
  rw [affine_edgeMidpoint_eq_avg, affineFromVertices_apply_point, affineFromVertices_apply_point]

/-- Evaluating `affineFromVertices T vals` at the triangle centroid yields the arithmetic mean of
the three vertex values. -/
theorem affineFromVertices_apply_centroid (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (vals : Fin 3 → ℝ) :
    affineFromVertices T vals T.centroid = (vals 0 + vals 1 + vals 2) / 3 := by
  rw [affine_centroid_eq_avg_vertices, affineFromVertices_apply_point,
    affineFromVertices_apply_point, affineFromVertices_apply_point]

/-- The Lebesgue cell average of `affineFromVertices T vals` equals one third of the sum of its
vertex values. -/
theorem cellAverage_affineFromVertices (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (vals : Fin 3 → ℝ) :
    cellAverage T (affineFromVertices T vals) = (1 / 3 : ℝ) * ∑ k : Fin 3, vals k := by
  rw [cellAverage_affine_eq_sum_vertices]
  simp only [affineFromVertices_apply_point]

/-- Any affine scalar function on the plane is uniquely reconstructed from its values at the three
vertices of a nondegenerate triangle `T`. -/
theorem affineFromVertices_eq_self (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    affineFromVertices T (fun k ↦ f (T.points k)) = f := by
  ext x
  have hx := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
  have hw := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x
  have hf := Finset.univ.map_affineCombination (FiniteElement.simplexAffineBasis T)
    (fun k ↦ (FiniteElement.simplexAffineBasis T).coord k x) hw f
  rw [hx] at hf
  rw [affineFromVertices_apply, hf, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply, FiniteElement.simplexAffineBasis_apply,
    FiniteElement.barycentricCoord_def, smul_eq_mul, mul_comm]

end VertexInterpolation

/-! ### 4. Piecewise Linear Reconstruction -/

section PiecewiseLinearReconstruction

/-- Scalar piecewise linear reconstruction centered at `center` with cell average `uBar` and
gradient components `(gx, gy)`. -/
noncomputable def linearReconstructScalar (center : EuclideanSpace ℝ (Fin 2))
    (uBar gx gy : ℝ) : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ where
  toFun x := uBar + gx * (x 0 - center 0) + gy * (x 1 - center 1)
  linear :=
    { toFun := fun v ↦ gx * v 0 + gy * v 1
      map_add' := fun v w ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' x v := by
    simp only [vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    ring

/-- Pointwise evaluation formula for `linearReconstructScalar`. -/
@[simp]
theorem linearReconstructScalar_apply (center : EuclideanSpace ℝ (Fin 2)) (uBar gx gy : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    linearReconstructScalar center uBar gx gy x =
      uBar + gx * (x 0 - center 0) + gy * (x 1 - center 1) := by rfl

/-- Evaluating `linearReconstructScalar` at its center point returns the cell average `uBar`. -/
theorem linearReconstructScalar_centroid (center : EuclideanSpace ℝ (Fin 2)) (uBar gx gy : ℝ) :
    linearReconstructScalar center uBar gx gy center = uBar := by
  simp

/-- The Lebesgue cell average of a centroid-centered scalar linear reconstruction over `T` is
conserved and equals `uBar`. -/
theorem cellAverage_linearReconstructScalar (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (uBar gx gy : ℝ) :
    cellAverage T (linearReconstructScalar T.centroid uBar gx gy) = uBar := by
  rw [cellAverage_affine_eq_centroid, linearReconstructScalar_centroid]

/-- A scalar linear reconstruction whose cell average and slope match an exact planar affine
function `a + α * x + β * y` reproduces that affine function everywhere. -/
theorem linearReconstructScalar_of_affine (center : EuclideanSpace ℝ (Fin 2))
    {a α β uBar : ℝ} (hu : uBar = a + α * center 0 + β * center 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    linearReconstructScalar center uBar α β x = a + α * x 0 + β * x 1 := by
  rw [linearReconstructScalar_apply, hu]
  ring

/-- Componentwise piecewise linear reconstruction for the three conservative shallow water state
variables centered at `center`. -/
noncomputable def linearReconstruct (center : EuclideanSpace ℝ (Fin 2))
    (UBar gx gy : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  fun i ↦ linearReconstructScalar center (UBar i) (gx i) (gy i) x

/-- Definitional unfolding of `linearReconstruct`. -/
theorem linearReconstruct_def (center : EuclideanSpace ℝ (Fin 2)) (UBar gx gy : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    linearReconstruct center UBar gx gy x =
      fun i ↦ linearReconstructScalar center (UBar i) (gx i) (gy i) x := by rfl

/-- Componentwise evaluation formula for `linearReconstruct`. -/
@[simp]
theorem linearReconstruct_apply (center : EuclideanSpace ℝ (Fin 2)) (UBar gx gy : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    linearReconstruct center UBar gx gy x i =
      UBar i + gx i * (x 0 - center 0) + gy i * (x 1 - center 1) := by rfl

end PiecewiseLinearReconstruction

/-! ### 5. Unlimited Three-Centroid Plane Gradient -/

section UnlimitedGradient

/-- Signed twice-area determinant formed by three neighboring cell centroids `c 0`, `c 1`, `c 2`.
-/
noncomputable def centroidDet (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (c 1 0 - c 0 0) * (c 2 1 - c 0 1) - (c 2 0 - c 0 0) * (c 1 1 - c 0 1)

/-- Definitional unfolding of `centroidDet`. -/
theorem centroidDet_def (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    centroidDet c =
      (c 1 0 - c 0 0) * (c 2 1 - c 0 1) - (c 2 0 - c 0 0) * (c 1 1 - c 0 1) := by rfl

/-- The `x`-component of the unlimited gradient of the plane interpolating `(c k, u k)` for
`k = 0, 1, 2`. -/
noncomputable def unlimitedGradX (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ) : ℝ :=
  ((c 2 1 - c 0 1) * (u 1 - u 0) - (c 1 1 - c 0 1) * (u 2 - u 0)) / centroidDet c

/-- Definitional unfolding of `unlimitedGradX`. -/
theorem unlimitedGradX_def (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ) :
    unlimitedGradX c u =
      ((c 2 1 - c 0 1) * (u 1 - u 0) - (c 1 1 - c 0 1) * (u 2 - u 0)) / centroidDet c := by rfl

/-- The `y`-component of the unlimited gradient of the plane interpolating `(c k, u k)` for
`k = 0, 1, 2`. -/
noncomputable def unlimitedGradY (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ) : ℝ :=
  ((c 1 0 - c 0 0) * (u 2 - u 0) - (c 2 0 - c 0 0) * (u 1 - u 0)) / centroidDet c

/-- Definitional unfolding of `unlimitedGradY`. -/
theorem unlimitedGradY_def (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ) :
    unlimitedGradY c u =
      ((c 1 0 - c 0 0) * (u 2 - u 0) - (c 2 0 - c 0 0) * (u 1 - u 0)) / centroidDet c := by rfl

/-- The pair `(unlimitedGradX c u, unlimitedGradY c u)` giving the unlimited plane gradient from
three cell-centroid values. -/
noncomputable def unlimitedGrad (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ) : ℝ × ℝ :=
  (unlimitedGradX c u, unlimitedGradY c u)

/-- Definitional unfolding of `unlimitedGrad`. -/
theorem unlimitedGrad_def (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ) :
    unlimitedGrad c u = (unlimitedGradX c u, unlimitedGradY c u) := by rfl

/-- The first projection of `unlimitedGrad` is `unlimitedGradX`. -/
@[simp]
theorem unlimitedGrad_fst (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ) :
    (unlimitedGrad c u).1 = unlimitedGradX c u := by rfl

/-- The second projection of `unlimitedGrad` is `unlimitedGradY`. -/
@[simp]
theorem unlimitedGrad_snd (c : Fin 3 → EuclideanSpace ℝ (Fin 2)) (u : Fin 3 → ℝ) :
    (unlimitedGrad c u).2 = unlimitedGradY c u := by rfl

/-- Exactness of `unlimitedGradX` on affine data over non-collinear centroids. -/
theorem unlimitedGradX_of_affine {c : Fin 3 → EuclideanSpace ℝ (Fin 2)} {u : Fin 3 → ℝ}
    {a α β : ℝ} (hdet : centroidDet c ≠ 0)
    (hu : ∀ k : Fin 3, u k = a + α * c k 0 + β * c k 1) :
    unlimitedGradX c u = α := by
  rw [unlimitedGradX_def, hu 0, hu 1, hu 2]
  have hnum :
      (c 2 1 - c 0 1) * ((a + α * c 1 0 + β * c 1 1) - (a + α * c 0 0 + β * c 0 1)) -
        (c 1 1 - c 0 1) * ((a + α * c 2 0 + β * c 2 1) - (a + α * c 0 0 + β * c 0 1)) =
      α * centroidDet c := by
    rw [centroidDet_def]
    ring
  rw [hnum, mul_div_cancel_right₀ _ hdet]

/-- Exactness of `unlimitedGradY` on affine data over non-collinear centroids. -/
theorem unlimitedGradY_of_affine {c : Fin 3 → EuclideanSpace ℝ (Fin 2)} {u : Fin 3 → ℝ}
    {a α β : ℝ} (hdet : centroidDet c ≠ 0)
    (hu : ∀ k : Fin 3, u k = a + α * c k 0 + β * c k 1) :
    unlimitedGradY c u = β := by
  rw [unlimitedGradY_def, hu 0, hu 1, hu 2]
  have hnum :
      (c 1 0 - c 0 0) * ((a + α * c 2 0 + β * c 2 1) - (a + α * c 0 0 + β * c 0 1)) -
        (c 2 0 - c 0 0) * ((a + α * c 1 0 + β * c 1 1) - (a + α * c 0 0 + β * c 0 1)) =
      β * centroidDet c := by
    rw [centroidDet_def]
    ring
  rw [hnum, mul_div_cancel_right₀ _ hdet]

/-- Exactness of `unlimitedGrad` on affine data over non-collinear centroids. -/
theorem unlimitedGrad_of_affine {c : Fin 3 → EuclideanSpace ℝ (Fin 2)} {u : Fin 3 → ℝ}
    {a α β : ℝ} (hdet : centroidDet c ≠ 0)
    (hu : ∀ k : Fin 3, u k = a + α * c k 0 + β * c k 1) :
    unlimitedGrad c u = (α, β) :=
  Prod.ext (unlimitedGradX_of_affine hdet hu) (unlimitedGradY_of_affine hdet hu)

/-- The unlimited plane gradient vanishes identically on constant data over non-collinear
centroids. -/
theorem unlimitedGrad_of_const {c : Fin 3 → EuclideanSpace ℝ (Fin 2)} {u : Fin 3 → ℝ}
    {a : ℝ} (hdet : centroidDet c ≠ 0) (hu : ∀ k : Fin 3, u k = a) :
    unlimitedGrad c u = (0, 0) :=
  unlimitedGrad_of_affine (a := a) (α := 0) (β := 0) hdet (fun k ↦ by simp [hu k])

end UnlimitedGradient

/-! ### 6. Jawahar–Kamath Weights and Limited Numerical Gradient -/

section JawaharKamathLimiter

/-- Squared Euclidean norm `g.1 ^ 2 + g.2 ^ 2` of a planar gradient vector `g : ℝ × ℝ`. -/
def gradNormSq (g : ℝ × ℝ) : ℝ :=
  g.1 ^ 2 + g.2 ^ 2

/-- Definitional unfolding of `gradNormSq`. -/
theorem gradNormSq_def (g : ℝ × ℝ) : gradNormSq g = g.1 ^ 2 + g.2 ^ 2 := by rfl

/-- The squared Euclidean norm `gradNormSq g` is always nonnegative. -/
theorem gradNormSq_nonneg (g : ℝ × ℝ) : 0 ≤ gradNormSq g := by
  rw [gradNormSq_def]
  positivity

/-- Common denominator of the three symmetric Jawahar–Kamath limiter weights with regularization
parameter `ξ`. -/
def jkDenom (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) : ℝ :=
  (gradNormSq (g 0)) ^ 2 + (gradNormSq (g 1)) ^ 2 + (gradNormSq (g 2)) ^ 2 + 3 * ξ ^ 2

/-- Definitional unfolding of `jkDenom`. -/
theorem jkDenom_def (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) :
    jkDenom ξ g =
      (gradNormSq (g 0)) ^ 2 + (gradNormSq (g 1)) ^ 2 + (gradNormSq (g 2)) ^ 2 + 3 * ξ ^ 2 := by
  rfl

/-- Symmetric Jawahar–Kamath weight associated with the `k`-th neighboring cell gradient. -/
noncomputable def jkWeight (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) (k : Fin 3) : ℝ :=
  (gradNormSq (g (k + 1)) * gradNormSq (g (k + 2)) + ξ ^ 2) / jkDenom ξ g

/-- Definitional unfolding of `jkWeight`. -/
theorem jkWeight_def (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) (k : Fin 3) :
    jkWeight ξ g k =
      (gradNormSq (g (k + 1)) * gradNormSq (g (k + 2)) + ξ ^ 2) / jkDenom ξ g := by rfl

/-- The `x`-component of the Jawahar–Kamath weighted limited gradient. -/
noncomputable def limitedGradX (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) : ℝ :=
  ∑ k : Fin 3, jkWeight ξ g k * (g k).1

/-- Definitional unfolding of `limitedGradX`. -/
theorem limitedGradX_def (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) :
    limitedGradX ξ g = ∑ k : Fin 3, jkWeight ξ g k * (g k).1 := by rfl

/-- The `y`-component of the Jawahar–Kamath weighted limited gradient. -/
noncomputable def limitedGradY (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) : ℝ :=
  ∑ k : Fin 3, jkWeight ξ g k * (g k).2

/-- Definitional unfolding of `limitedGradY`. -/
theorem limitedGradY_def (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) :
    limitedGradY ξ g = ∑ k : Fin 3, jkWeight ξ g k * (g k).2 := by rfl

/-- The Jawahar–Kamath weighted limited gradient vector `(limitedGradX ξ g, limitedGradY ξ g)`. -/
noncomputable def limitedGrad (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) : ℝ × ℝ :=
  (limitedGradX ξ g, limitedGradY ξ g)

/-- Definitional unfolding of `limitedGrad`. -/
theorem limitedGrad_def (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) :
    limitedGrad ξ g = (limitedGradX ξ g, limitedGradY ξ g) := by rfl

/-- The first projection of `limitedGrad` is `limitedGradX`. -/
@[simp]
theorem limitedGrad_fst (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) :
    (limitedGrad ξ g).1 = limitedGradX ξ g := by rfl

/-- The second projection of `limitedGrad` is `limitedGradY`. -/
@[simp]
theorem limitedGrad_snd (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) :
    (limitedGrad ξ g).2 = limitedGradY ξ g := by rfl

/-- For nonzero regularization parameter `ξ`, the Jawahar–Kamath denominator is strictly positive.
-/
theorem jkDenom_pos {ξ : ℝ} (hξ : ξ ≠ 0) (g : Fin 3 → ℝ × ℝ) : 0 < jkDenom ξ g := by
  rw [jkDenom_def]
  have hξ2 : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  positivity

/-- Every Jawahar–Kamath weight is nonnegative. -/
theorem jkWeight_nonneg (ξ : ℝ) (g : Fin 3 → ℝ × ℝ) (k : Fin 3) : 0 ≤ jkWeight ξ g k := by
  rw [jkWeight_def]
  refine div_nonneg ?_ ?_
  · exact add_nonneg (mul_nonneg (gradNormSq_nonneg _) (gradNormSq_nonneg _)) (sq_nonneg _)
  · rw [jkDenom_def]; positivity

/-- The three Jawahar–Kamath weights sum to at most `1` whenever `ξ ≠ 0`. -/
theorem sum_jkWeight_le_one {ξ : ℝ} (hξ : ξ ≠ 0) (g : Fin 3 → ℝ × ℝ) :
    ∑ k : Fin 3, jkWeight ξ g k ≤ 1 := by
  have hden : 0 < jkDenom ξ g := jkDenom_pos hξ g
  rw [Fin.sum_univ_three, jkWeight_def, jkWeight_def, jkWeight_def,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    ← add_div, ← add_div, div_le_one hden, jkDenom_def]
  set a := gradNormSq (g 0)
  set b := gradNormSq (g 1)
  set c := gradNormSq (g 2)
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- When all three neighboring gradients agree (`g k = g₀`), each Jawahar–Kamath weight equals
`1 / 3`. -/
theorem jkWeight_eq_third_of_eq {ξ : ℝ} (hξ : ξ ≠ 0) {g : Fin 3 → ℝ × ℝ} {g₀ : ℝ × ℝ}
    (hg : ∀ k : Fin 3, g k = g₀) (k : Fin 3) :
    jkWeight ξ g k = 1 / 3 := by
  have hden : jkDenom ξ g ≠ 0 := (jkDenom_pos hξ g).ne'
  rw [jkDenom_def, hg 0, hg 1, hg 2] at hden
  rw [jkWeight_def, jkDenom_def, hg 0, hg 1, hg 2, hg (k + 1), hg (k + 2)]
  field_simp [hden]
  ring

/-- When all three neighboring gradients agree (`g k = g₀`), the three Jawahar–Kamath weights sum
to `1`. -/
theorem sum_jkWeight_eq_one_of_eq {ξ : ℝ} (hξ : ξ ≠ 0) {g : Fin 3 → ℝ × ℝ} {g₀ : ℝ × ℝ}
    (hg : ∀ k : Fin 3, g k = g₀) :
    ∑ k : Fin 3, jkWeight ξ g k = 1 := by
  rw [Fin.sum_univ_three, jkWeight_eq_third_of_eq hξ hg 0, jkWeight_eq_third_of_eq hξ hg 1,
    jkWeight_eq_third_of_eq hξ hg 2]
  norm_num

/-- Consistency of `limitedGradX` on equal neighboring gradients. -/
theorem limitedGradX_of_eq {ξ : ℝ} (hξ : ξ ≠ 0) {g : Fin 3 → ℝ × ℝ} {g₀ : ℝ × ℝ}
    (hg : ∀ k : Fin 3, g k = g₀) :
    limitedGradX ξ g = g₀.1 := by
  rw [limitedGradX_def, Fin.sum_univ_three, jkWeight_eq_third_of_eq hξ hg 0,
    jkWeight_eq_third_of_eq hξ hg 1, jkWeight_eq_third_of_eq hξ hg 2, hg 0, hg 1, hg 2]
  ring

/-- Consistency of `limitedGradY` on equal neighboring gradients. -/
theorem limitedGradY_of_eq {ξ : ℝ} (hξ : ξ ≠ 0) {g : Fin 3 → ℝ × ℝ} {g₀ : ℝ × ℝ}
    (hg : ∀ k : Fin 3, g k = g₀) :
    limitedGradY ξ g = g₀.2 := by
  rw [limitedGradY_def, Fin.sum_univ_three, jkWeight_eq_third_of_eq hξ hg 0,
    jkWeight_eq_third_of_eq hξ hg 1, jkWeight_eq_third_of_eq hξ hg 2, hg 0, hg 1, hg 2]
  ring

/-- Consistency of `limitedGrad` on equal neighboring gradients. -/
theorem limitedGrad_of_eq {ξ : ℝ} (hξ : ξ ≠ 0) {g : Fin 3 → ℝ × ℝ} {g₀ : ℝ × ℝ}
    (hg : ∀ k : Fin 3, g k = g₀) :
    limitedGrad ξ g = g₀ :=
  Prod.ext (limitedGradX_of_eq hξ hg) (limitedGradY_of_eq hξ hg)

end JawaharKamathLimiter

end Papers.arxiv_2210_01499
