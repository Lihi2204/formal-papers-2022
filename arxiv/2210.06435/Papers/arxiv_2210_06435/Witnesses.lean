module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparna M P, P Paramanathan, "Bivariate
   fractal interpolation functions on triangular domain for numerical integration and
   approximation", arXiv:2210.06435 (v1), https://arxiv.org/abs/2210.06435. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06435.ErrataCounterexamples

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Witnesses and Section 7 Test Function Examples

This module provides non-degenerate intended-domain instantiations for Sections 3, 5, 6, and 7 of
Aparna M P and P Paramanathan, `arXiv:2210.06435v1`:
1. Measure-zero pairwise subtriangle intersections (`fourSubVertsOf_pairwise_inter_volume_zero`)
   for the 4-subtriangle midpoint subdivision `fourSubVertsOf T` of any non-degenerate triangle
   `T : Triangle2`, instantiating Section 3 (`bfif_double_integral_formula`,
   `sum_abs_det_baseLinearMatrix_eq_one`, `abs_double_integral_factor_lt_one`) on
   `strictFourSubtriangleIFS` (`strictFourSubtriangleIFS_double_integral_formula`).
2. Non-planar 4-subtriangle witness `strictNonPlanarFourSubtriangleIFS` on `strictTriangle`, proving
   non-vacuity of Section 5's least-squares scaling factor optimization
   (`subTriangle_leastSquares_alpha7_minimizes` and `subTriangle_abs_leastSquares_alpha7_le`) with
   strictly positive denominator $\sum_l u_{nl}^2 > 0$ and feasible minimizer in $[-0.9, 0.9]$
   (`strictNonPlanarFourSubtriangleIFS_leastSquares_witness`).
3. Section 7 test functions (`matyasFun` on `[-10, 10]^2` and `threeHumpCamelFun` on `[-5, 5]^2`)
   restricted to genuine non-degenerate triangular domains `matyasTriangle` and
   `threeHumpCamelTriangle`, verified as continuous functions in `C(T.domain, ℝ)`.
4. Section 6 convergence witness (`gridTriangulationIFS`, `gridTriangulationIFS_valid`,
   `gridTriangulationIFS_mesh_le`, `matyasGridIFS_alpha7_pos`, `matyas_bfif_tendsto_uniform`,
   `matyas_double_integral_tendsto`): a refining uniform $(m + 1)$-grid 3-colored valid
   triangulation sequence on any non-degenerate triangle $T$ with mesh $\delta_m \to 0^+$
   and vertical scaling $\alpha_{m, n} = \min(1/2, w_f(\delta_m))$, instantiating uniform BFIF
   convergence and Theorem 6.1 double-integral convergence on `matyasContinuousMap` with strictly
   positive vertical scaling factors.
-/

namespace Papers.arxiv_2210_06435

public section

section DisjointnessAndIntegrationWitness

theorem continuous_xCoord' : Continuous xCoord :=
  (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)

theorem continuous_yCoord' : Continuous yCoord :=
  (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)

theorem baryCoord_midpoint (T : Triangle2) (i j k : Fin 3) :
    baryCoord T i (((1 : ℝ) / 2) • (T.vertex j + T.vertex k)) =
      (if i = j then (1 : ℝ) / 2 else 0) + (if i = k then (1 : ℝ) / 2 else 0) := by
  rw [smul_add, baryCoord_combo T i (by norm_num),
    baryCoord_apply_vertex, baryCoord_apply_vertex]
  split_ifs <;> ring

theorem volume_affineSpan_pair_eq_zero (a b : Point2) :
    MeasureTheory.volume (affineSpan ℝ ({a, b} : Set Point2) : Set Point2) = 0 := by
  refine MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _ ?_
  intro htop
  have hdir : (affineSpan ℝ ({a, b} : Set Point2)).direction = ⊤ := by
    rw [htop, AffineSubspace.direction_top]
  rw [direction_affineSpan, vectorSpan_pair] at hdir
  let v : Point2 := a -ᵥ b
  by_cases hv : v = 0
  · have hmem : mkPoint2 1 0 ∈ (ℝ ∙ v) := hdir ▸ Submodule.mem_top
    rw [hv, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h0 := congrArg xCoord hc
    rw [smul_zero, xCoord_mkPoint2] at h0
    have hz : xCoord (0 : Point2) = 0 := rfl
    linarith
  · let w : Point2 := mkPoint2 (-yCoord v) (xCoord v)
    have hmem : w ∈ (ℝ ∙ v) := hdir ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hx : c * xCoord v = -yCoord v := by
      have h := congrArg xCoord hc
      rw [xCoord_mkPoint2] at h
      exact h
    have hy : c * yCoord v = xCoord v := by
      have h := congrArg yCoord hc
      rw [yCoord_mkPoint2] at h
      exact h
    have hprod : (c ^ 2 + 1) * yCoord v = 0 := by linear_combination c * hy + hx
    have hyv : yCoord v = 0 := (mul_eq_zero.mp hprod).resolve_left (by positivity)
    have hxv : xCoord v = 0 := by nlinarith
    apply hv
    apply point2_ext
    · simpa [xCoord_def] using hxv
    · simpa [yCoord_def] using hyv

private theorem fourSubVertsOf_exists_ne (T : Triangle2) {n m : Fin 4} (hnm : n ≠ m) :
    ∃ j₀ : Fin 3, fourSubVertsOf T n j₀ ≠ fourSubVertsOf T m j₀ := by
  have hb0_v1 : baryCoord T 0 T.v₁ = 1 := by
    simpa [Triangle2.vertex_zero] using baryCoord_apply_vertex T 0 0
  have hb0_m23 : baryCoord T 0 (((1 : ℝ) / 2) • (T.v₂ + T.v₃)) = 0 := by
    simpa [Triangle2.vertex_one, Triangle2.vertex_two] using baryCoord_midpoint T 0 1 2
  have hb1_v2 : baryCoord T 1 T.v₂ = 1 := by
    simpa [Triangle2.vertex_one] using baryCoord_apply_vertex T 1 1
  have hb1_m13 : baryCoord T 1 (((1 : ℝ) / 2) • (T.v₁ + T.v₃)) = 0 := by
    simpa [Triangle2.vertex_zero, Triangle2.vertex_two] using baryCoord_midpoint T 1 0 2
  have hb2_v3 : baryCoord T 2 T.v₃ = 1 := by
    simpa [Triangle2.vertex_two] using baryCoord_apply_vertex T 2 2
  have hb2_m12 : baryCoord T 2 (((1 : ℝ) / 2) • (T.v₁ + T.v₂)) = 0 := by
    simpa [Triangle2.vertex_zero, Triangle2.vertex_one] using baryCoord_midpoint T 2 0 1
  have h00 : fourSubVertsOf T 0 0 = T.v₁ := rfl
  have h10 : fourSubVertsOf T 1 0 = ((1 : ℝ) / 2) • (T.v₂ + T.v₃) := rfl
  have h20 : fourSubVertsOf T 2 0 = ((1 : ℝ) / 2) • (T.v₂ + T.v₃) := rfl
  have h30 : fourSubVertsOf T 3 0 = ((1 : ℝ) / 2) • (T.v₂ + T.v₃) := rfl
  have h12 : fourSubVertsOf T 1 2 = T.v₂ := rfl
  have h22 : fourSubVertsOf T 2 2 = ((1 : ℝ) / 2) • (T.v₁ + T.v₃) := rfl
  have h32 : fourSubVertsOf T 3 2 = ((1 : ℝ) / 2) • (T.v₁ + T.v₃) := rfl
  have h21 : fourSubVertsOf T 2 1 = T.v₃ := rfl
  have h31 : fourSubVertsOf T 3 1 = ((1 : ℝ) / 2) • (T.v₁ + T.v₂) := rfl
  fin_cases n <;> fin_cases m
  all_goals solve
    | exact absurd rfl hnm
    | (refine ⟨0, fun h => ?_⟩
       have h' := congrArg (baryCoord T 0) h
       simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
         h00, h10, h20, h30, hb0_v1, hb0_m23] at h'
       norm_num at h')
    | (refine ⟨2, fun h => ?_⟩
       have h' := congrArg (baryCoord T 1) h
       simp only [Fin.mk_one, Fin.reduceFinMk,
         h12, h22, h32, hb1_v2, hb1_m13] at h'
       norm_num at h')
    | (refine ⟨1, fun h => ?_⟩
       have h' := congrArg (baryCoord T 2) h
       simp only [Fin.reduceFinMk,
         h21, h31, hb2_v3, hb2_m12] at h'
       norm_num at h')

/-- Distinct subtriangles in the 4-subtriangle midpoint subdivision `fourSubVertsOf T` of any
non-degenerate triangle `T` intersect in a set of Lebesgue measure zero. -/
theorem fourSubVertsOf_pairwise_inter_volume_zero (T : Triangle2) (n m : Fin 4) (hnm : n ≠ m) :
    MeasureTheory.volume
      (convexHull ℝ (Set.range (fourSubVertsOf T n)) ∩
        convexHull ℝ (Set.range (fourSubVertsOf T m))) = 0 := by
  obtain ⟨j₀, hj₀⟩ := fourSubVertsOf_exists_ne T hnm
  obtain ⟨j₁, j₂, hcov⟩ : ∃ j₁ j₂ : Fin 3, ∀ j : Fin 3, j ≠ j₀ → j = j₁ ∨ j = j₂ := by
    fin_cases j₀
    · exact ⟨1, 2, fun j hj => by fin_cases j <;> simp at hj ⊢⟩
    · exact ⟨0, 2, fun j hj => by fin_cases j <;> simp at hj ⊢⟩
    · exact ⟨0, 1, fun j hj => by fin_cases j <;> simp at hj ⊢⟩
  refine MeasureTheory.measure_mono_null ?_
    (volume_affineSpan_pair_eq_zero (fourSubVertsOf T n j₁) (fourSubVertsOf T n j₂))
  intro p ⟨hn, hm⟩
  have hgeom := fourSubVertsOf_valid_geom T n m p hn hm
  refine convexHull_subset_affineSpan _ (convexHull_mono ?_ hgeom)
  rintro q ⟨j, rfl, hmj⟩
  have hjne : j ≠ j₀ := fun h => hj₀ (h ▸ hmj.symm)
  rcases hcov j hjne with rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

/-- Distinct subtriangles of `strictFourSubtriangleIFS` have pairwise measure-zero intersections.
-/
theorem strictFourSubtriangleIFS_pairwise_disjoint :
    ∀ n m : strictFourSubtriangleIFS.ι, n ≠ m →
      MeasureTheory.volume
        (strictFourSubtriangleIFS.subDomain n ∩ strictFourSubtriangleIFS.subDomain m) = 0 :=
  fun n m hnm => fourSubVertsOf_pairwise_inter_volume_zero strictTriangle n m hnm

/-- Joint intended-domain instantiation of Section 3 (`sum_abs_det_baseLinearMatrix_eq_one`,
`abs_double_integral_factor_lt_one`, and `bfif_double_integral_formula`, Equation (8)) on
`strictFourSubtriangleIFS`. -/
theorem strictFourSubtriangleIFS_double_integral_formula :
    let M : ℝ := ∫ p in strictFourSubtriangleIFS.base.domain,
      strictFourSubtriangleIFS.bfifExt strictFourSubtriangleIFS_valid p
    let A : ℝ := ∑ n : Fin 4,
      strictFourSubtriangleIFS.alpha7 n *
        |(strictFourSubtriangleIFS.baseLinearMatrix n).det|
    let B : ℝ := ∑ n : Fin 4,
      |(strictFourSubtriangleIFS.baseLinearMatrix n).det| *
        ∫ u in strictFourSubtriangleIFS.base.domain,
          strictFourSubtriangleIFS.planarPart n u
    (∑ n : Fin 4, |(strictFourSubtriangleIFS.baseLinearMatrix n).det|) = 1 ∧
      |A| < 1 ∧ M = B / (1 - A) :=
  ⟨strictFourSubtriangleIFS.sum_abs_det_baseLinearMatrix_eq_one
      strictFourSubtriangleIFS_pairwise_disjoint,
   strictFourSubtriangleIFS.abs_double_integral_factor_lt_one
      strictFourSubtriangleIFS_pairwise_disjoint,
   strictFourSubtriangleIFS.bfif_double_integral_formula
      strictFourSubtriangleIFS_valid strictFourSubtriangleIFS_pairwise_disjoint⟩

end DisjointnessAndIntegrationWitness

section LeastSquaresWitness

/-- Barycentric quadratic bubble $q \mapsto 4(\lambda_0 \lambda_1 + \lambda_1 \lambda_2 +
\lambda_2 \lambda_0)$ on `strictTriangle`, vanishing at all outer vertices and equal to $1$ at
all three edge midpoints. -/
@[expose] noncomputable def strictBubbleHeight (q : Point2) : ℝ :=
  4 * (baryCoord strictTriangle 0 q * baryCoord strictTriangle 1 q +
    baryCoord strictTriangle 1 q * baryCoord strictTriangle 2 q +
    baryCoord strictTriangle 2 q * baryCoord strictTriangle 0 q)

theorem strictBubbleHeight_def (q : Point2) :
    strictBubbleHeight q =
      4 * (baryCoord strictTriangle 0 q * baryCoord strictTriangle 1 q +
        baryCoord strictTriangle 1 q * baryCoord strictTriangle 2 q +
        baryCoord strictTriangle 2 q * baryCoord strictTriangle 0 q) := rfl

/-- Non-planar 4-subtriangle `TriangulationIFSData` on `strictTriangle` with zero outer vertex
heights $z_j = 0$, unit midpoint heights $z = 1$ (sampled from `strictBubbleHeight`), and uniform
vertical scaling $\alpha_{n7} = 1/3$. On the central subtriangle $D_3$, $h_3 \equiv 1$ and
$b \equiv 0$, so $(h_3 - b)(L_3^{-1}(p)) = 1$ identically, providing a non-degenerate witness for
Section 5's least-squares estimator. -/
@[expose] noncomputable def strictNonPlanarFourSubtriangleIFS : TriangulationIFSData where
  base := strictTriangle
  zBase j := strictBubbleHeight (strictTriangle.vertex j)
  ι := Fin 4
  subVerts := fourSubVertsOf strictTriangle
  subVerts_nondeg := fourSubVertsOf_nondeg strictTriangle
  subVerts_mem_domain := fourSubVertsOf_mem_domain strictTriangle
  zSub n j := strictBubbleHeight (fourSubVertsOf strictTriangle n j)
  zSub_consistent := fun _ _ _ _ h => congrArg strictBubbleHeight h
  zSub_base_consistent := fun _ _ _ h => congrArg strictBubbleHeight h
  alpha7 := fun _ => 1 / 3
  abs_alpha7_lt_one := fun _ => by norm_num
  cover_domain := fourSubVertsOf_cover strictTriangle

/-- `strictNonPlanarFourSubtriangleIFS` satisfies `ValidTriangulation`. -/
theorem strictNonPlanarFourSubtriangleIFS_valid :
    strictNonPlanarFourSubtriangleIFS.ValidTriangulation :=
  ⟨fun n m p hn hm => fourSubVertsOf_valid_geom strictTriangle n m p hn hm,
   fun _ _ _ _ _ _ => rfl⟩

/-- Non-degenerate intended-domain witness for Section 5
(`subTriangle_leastSquares_alpha7_minimizes` and `subTriangle_abs_leastSquares_alpha7_le`,
Equations (13)–(14)) on the central subtriangle $D_3$ of `strictNonPlanarFourSubtriangleIFS`: with
$u_{3,0} = (h_3 - b)(L_3^{-1}(c_3)) = 1$, $\sum_l u_{3,l}^2 = 1 > 0$,
$\alpha_{3,7}^* = 1/2 \in [-0.9, 0.9]$, global and constrained optimality hold, and the
Cauchy–Schwarz upper bound is attained. -/
theorem strictNonPlanarFourSubtriangleIFS_leastSquares_witness :
    let D := strictNonPlanarFourSubtriangleIFS
    let n : D.ι := (3 : Fin 4)
    let pts : Fin 1 → Point2 := fun _ => (D.subTriangle n).centroid
    let zVals : Fin 1 → ℝ := fun _ => 3 / 2
    let uSum : ℝ := ∑ l : Fin 1, ((D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l))) ^ 2
    0 < uSum ∧
      D.subTriangleLeastSquaresAlpha7 n pts zVals = 1 / 2 ∧
      (∀ α : ℝ,
        D.subTriangleLeastSquaresObj n pts zVals (D.subTriangleLeastSquaresAlpha7 n pts zVals) ≤
          D.subTriangleLeastSquaresObj n pts zVals α) ∧
      (∃ α₀ ∈ Set.Icc (-9 / 10 : ℝ) (9 / 10),
        α₀ = D.subTriangleLeastSquaresAlpha7 n pts zVals ∧
        ∀ α ∈ Set.Icc (-9 / 10 : ℝ) (9 / 10),
          D.subTriangleLeastSquaresObj n pts zVals α₀ ≤
            D.subTriangleLeastSquaresObj n pts zVals α) ∧
      |D.subTriangleLeastSquaresAlpha7 n pts zVals| ≤
        Real.sqrt (∑ l : Fin 1, (zVals l - D.subPlane n (pts l)) ^ 2) / Real.sqrt uSum := by
  dsimp only
  let D := strictNonPlanarFourSubtriangleIFS
  let n : D.ι := (3 : Fin 4)
  let pts : Fin 1 → Point2 := fun _ => (D.subTriangle n).centroid
  let zVals : Fin 1 → ℝ := fun _ => 3 / 2
  have hzBase : ∀ j : Fin 3, D.zBase j = 0 := by
    intro j
    change strictBubbleHeight (strictTriangle.vertex j) = 0
    simp only [strictBubbleHeight, baryCoord_apply_vertex]
    fin_cases j <;> norm_num
  have hzSub3 : ∀ j : Fin 3, D.zSub n j = 1 := by
    intro j
    fin_cases j
    · change strictBubbleHeight (((1 : ℝ) / 2) • (strictTriangle.v₂ + strictTriangle.v₃)) = 1
      simp only [strictBubbleHeight,
        ← Triangle2.vertex_one, ← Triangle2.vertex_two, baryCoord_midpoint]
      norm_num
    · change strictBubbleHeight (((1 : ℝ) / 2) • (strictTriangle.v₁ + strictTriangle.v₂)) = 1
      simp only [strictBubbleHeight,
        ← Triangle2.vertex_zero, ← Triangle2.vertex_one, baryCoord_midpoint]
      norm_num
    · change strictBubbleHeight (((1 : ℝ) / 2) • (strictTriangle.v₁ + strictTriangle.v₃)) = 1
      simp only [strictBubbleHeight,
        ← Triangle2.vertex_zero, ← Triangle2.vertex_two, baryCoord_midpoint]
      norm_num
  have hsub3 : ∀ p : Point2, D.subPlane n p = 1 := fun p => by
    rw [D.subPlane_eq_bary_sum n p, hzSub3 0, hzSub3 1, hzSub3 2,
      mul_one, mul_one, mul_one, baryCoord_sum_one (D.subTriangle n) p]
  have hbase0 : ∀ p : Point2, D.basePlane p = 0 := fun p => by
    rw [D.basePlane_eq_bary_sum p, hzBase 0, hzBase 1, hzBase 2]
    ring
  have hu_one : ∀ l : Fin 1, (D.subPlane n - D.basePlane) (D.baseAffineInv n (pts l)) = 1 := by
    intro l
    change D.subPlane n (D.baseAffineInv n (pts l)) - D.basePlane (D.baseAffineInv n (pts l)) = 1
    rw [hsub3, hbase0]; ring
  have hu_pos : 0 < ∑ l : Fin 1, ((D.subPlane n -
    D.basePlane) (D.baseAffineInv n (pts l))) ^ 2 := by
    simp [hu_one]
  have hα_val : D.subTriangleLeastSquaresAlpha7 n pts zVals = 1 / 2 := by
    rw [D.subTriangleLeastSquaresAlpha7_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hu_one, hsub3, zVals]
    norm_num
  have hmin := D.subTriangle_leastSquares_alpha7_minimizes n pts zVals hu_pos
  have hmem : D.subTriangleLeastSquaresAlpha7 n pts zVals ∈ Set.Icc (-9 / 10 : ℝ) (9 / 10) := by
    rw [hα_val]; constructor <;> norm_num
  exact ⟨hu_pos, hα_val, hmin.1, hmin.2 hmem,
    D.subTriangle_abs_leastSquares_alpha7_le n pts zVals hu_pos⟩

end LeastSquaresWitness

section Section7Examples

/-- Section 7, Example 1: Matyas test function
$f(x, y) = 0.26 (x^2 + y^2) - 0.48 x y$. -/
@[expose] noncomputable def matyasFun (p : Point2) : ℝ :=
  (26 / 100 : ℝ) * (xCoord p ^ 2 + yCoord p ^ 2) - (48 / 100 : ℝ) * xCoord p * yCoord p

/-- Section 7, Example 2: Three-hump Camel test function
$f(x, y) = 2 x^2 - 1.05 x^4 + \frac{x^6}{6} + x y + y^2$. -/
@[expose] noncomputable def threeHumpCamelFun (p : Point2) : ℝ :=
  2 * xCoord p ^ 2 - (105 / 100 : ℝ) * xCoord p ^ 4 + xCoord p ^ 6 / 6 +
    xCoord p * yCoord p + yCoord p ^ 2

/-- Continuity of `matyasFun` on $\mathbb{R}^2$. -/
theorem continuous_matyasFun : Continuous matyasFun := by
  unfold matyasFun
  exact (continuous_const.mul ((continuous_xCoord'.pow 2).add (continuous_yCoord'.pow 2))).sub
    ((continuous_const.mul continuous_xCoord').mul continuous_yCoord')

/-- Continuity of `threeHumpCamelFun` on $\mathbb{R}^2$. -/
theorem continuous_threeHumpCamelFun : Continuous threeHumpCamelFun := by
  unfold threeHumpCamelFun
  exact ((((continuous_const.mul (continuous_xCoord'.pow 2)).sub
      (continuous_const.mul (continuous_xCoord'.pow 4))).add
      ((continuous_xCoord'.pow 6).div_const 6)).add
      (continuous_xCoord'.mul continuous_yCoord')).add
      (continuous_yCoord'.pow 2)

/-- Non-degenerate triangular domain $\mathrm{conv}\{(-10, -10), (10, -10), (-10, 10)\}
\subseteq [-10, 10]^2$ for Section 7, Example 1 (Matyas function). -/
@[expose] noncomputable def matyasTriangle : Triangle2 where
  v₁ := mkPoint2 (-10) (-10)
  v₂ := mkPoint2 10 (-10)
  v₃ := mkPoint2 (-10) 10
  area_ne_zero := by
    simp only [twiceSignedArea_def, xCoord_mkPoint2, yCoord_mkPoint2]
    norm_num

/-- Non-degenerate triangular domain $\mathrm{conv}\{(-5, -5), (5, -5), (-5, 5)\}
\subseteq [-5, 5]^2$ for Section 7, Example 2 (Three-hump Camel function). -/
@[expose] noncomputable def threeHumpCamelTriangle : Triangle2 where
  v₁ := mkPoint2 (-5) (-5)
  v₂ := mkPoint2 5 (-5)
  v₃ := mkPoint2 (-5) 5
  area_ne_zero := by
    simp only [twiceSignedArea_def, xCoord_mkPoint2, yCoord_mkPoint2]
    norm_num

/-- `matyasTriangle.domain` is contained in the box $[-10, 10] \times [-10, 10]$. -/
theorem matyasTriangle_subset_box :
    ∀ p ∈ matyasTriangle.domain,
      xCoord p ∈ Set.Icc (-10 : ℝ) 10 ∧ yCoord p ∈ Set.Icc (-10 : ℝ) 10 := by
  intro p hp
  refine convexHull_min
    (t := {q : Point2 | xCoord q ∈ Set.Icc (-10 : ℝ) 10 ∧ yCoord q ∈ Set.Icc (-10 : ℝ) 10})
    ?_ (fun x hx y hy a b ha hb hab => ?_) hp
  · rintro q (rfl | rfl | rfl) <;>
      simp [matyasTriangle, xCoord_mkPoint2, yCoord_mkPoint2]
  · simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx hy ⊢
    change (-10 ≤ a * xCoord x + b * xCoord y ∧ a * xCoord x + b * xCoord y ≤ 10) ∧
      (-10 ≤ a * yCoord x + b * yCoord y ∧ a * yCoord x + b * yCoord y ≤ 10)
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- `threeHumpCamelTriangle.domain` is contained in the box $[-5, 5] \times [-5, 5]$. -/
theorem threeHumpCamelTriangle_subset_box :
    ∀ p ∈ threeHumpCamelTriangle.domain,
      xCoord p ∈ Set.Icc (-5 : ℝ) 5 ∧ yCoord p ∈ Set.Icc (-5 : ℝ) 5 := by
  intro p hp
  refine convexHull_min
    (t := {q : Point2 | xCoord q ∈ Set.Icc (-5 : ℝ) 5 ∧ yCoord q ∈ Set.Icc (-5 : ℝ) 5})
    ?_ (fun x hx y hy a b ha hb hab => ?_) hp
  · rintro q (rfl | rfl | rfl) <;>
      simp [threeHumpCamelTriangle, xCoord_mkPoint2, yCoord_mkPoint2]
  · simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx hy ⊢
    change (-5 ≤ a * xCoord x + b * xCoord y ∧ a * xCoord x + b * xCoord y ≤ 5) ∧
      (-5 ≤ a * yCoord x + b * yCoord y ∧ a * yCoord x + b * yCoord y ≤ 5)
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Continuous restriction of the Matyas function to `matyasTriangle.domain`. -/
noncomputable def matyasContinuousMap : C(matyasTriangle.domain, ℝ) :=
  ⟨fun p => matyasFun p.1, continuous_matyasFun.comp continuous_subtype_val⟩

/-- Continuous restriction of the Three-hump Camel function to `threeHumpCamelTriangle.domain`. -/
noncomputable def threeHumpCamelContinuousMap : C(threeHumpCamelTriangle.domain, ℝ) :=
  ⟨fun p => threeHumpCamelFun p.1, continuous_threeHumpCamelFun.comp continuous_subtype_val⟩

end Section7Examples

section Section6ConvergenceWitness

/-- Subtriangles in the $(m + 1)$-grid: upward `inl` ($a + b \le m$) and downward `inr`. -/
abbrev GridSubIdx (m : ℕ) :=
  { p : Fin (m + 1) × Fin (m + 1) // p.1.1 + p.2.1 ≤ m } ⊕
  { p : Fin (m + 1) × Fin (m + 1) // p.1.1 + p.2.1 + 1 ≤ m }

/-- Integer grid coordinates $(a, b)$ of the unit cell containing subtriangle `idx`. -/
@[expose] def gridCell {m : ℕ} : GridSubIdx m → ℕ × ℕ
  | Sum.inl ⟨(a, b), _⟩ => (a.1, b.1) | Sum.inr ⟨(a, b), _⟩ => (a.1, b.1)

theorem gridCell_inl {m : ℕ} (a b : Fin (m + 1)) (h : a.1 + b.1 ≤ m) :
    gridCell (Sum.inl ⟨(a, b), h⟩) = (a.1, b.1) := rfl

theorem gridCell_inr {m : ℕ} (a b : Fin (m + 1)) (h : a.1 + b.1 + 1 ≤ m) :
    gridCell (Sum.inr ⟨(a, b), h⟩) = (a.1, b.1) := rfl

/-- Lower diagonal index $a + b$ (upward) or $a + b + 1$ (downward) of subtriangle `idx`. -/
@[expose] def gridDiagLow {m : ℕ} : GridSubIdx m → ℕ
  | Sum.inl ⟨(a, b), _⟩ => a.1 + b.1 | Sum.inr ⟨(a, b), _⟩ => a.1 + b.1 + 1

theorem gridDiagLow_inl {m : ℕ} (a b : Fin (m + 1)) (h : a.1 + b.1 ≤ m) :
    gridDiagLow (Sum.inl ⟨(a, b), h⟩) = a.1 + b.1 := rfl

theorem gridDiagLow_inr {m : ℕ} (a b : Fin (m + 1)) (h : a.1 + b.1 + 1 ≤ m) :
    gridDiagLow (Sum.inr ⟨(a, b), h⟩) = a.1 + b.1 + 1 := rfl

/-- Integer lattice vertex $(u, v)$ for color `j : Fin 3` of grid subtriangle `idx`. -/
@[expose] def gridVertexCoord (m : ℕ) (idx : GridSubIdx m) (j : Fin 3) : ℕ × ℕ :=
  match idx with
  | Sum.inl ⟨(a, b), _⟩ => match (j.1 + 3 - (a.1 + 2 * b.1) % 3) % 3 with
      | 0 => (a.1, b.1) | 1 => (a.1 + 1, b.1) | _ => (a.1, b.1 + 1)
  | Sum.inr ⟨(a, b), _⟩ => match (j.1 + 3 - (a.1 + 2 * b.1) % 3) % 3 with
      | 0 => (a.1 + 1, b.1 + 1) | 1 => (a.1 + 1, b.1) | _ => (a.1, b.1 + 1)

/-- Planar point on `T` at barycentric lattice coordinates `(a / (m + 1), b / (m + 1))`. -/
@[expose] noncomputable def gridPoint (T : Triangle2) (m a b : ℕ) : Point2 :=
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  (1 - (a : ℝ) / N - (b : ℝ) / N) • T.v₁ + ((a : ℝ) / N) • T.v₂ + ((b : ℝ) / N) • T.v₃

theorem gridPoint_def (T : Triangle2) (m a b : ℕ) :
    gridPoint T m a b =
      (1 - (a : ℝ) / ((m + 1 : ℕ) : ℝ) - (b : ℝ) / ((m + 1 : ℕ) : ℝ)) • T.v₁ +
        ((a : ℝ) / ((m + 1 : ℕ) : ℝ)) • T.v₂ +
        ((b : ℝ) / ((m + 1 : ℕ) : ℝ)) • T.v₃ := rfl

/-- Properly 3-colored vertices of `idx`, coloring $(a, b)$ with $(a + 2b) \bmod 3$. -/
@[expose] noncomputable def gridSubVerts (T : Triangle2) (m : ℕ) (idx : GridSubIdx m)
    (j : Fin 3) : Point2 :=
  gridPoint T m (gridVertexCoord m idx j).1 (gridVertexCoord m idx j).2

theorem gridSubVerts_def (T : Triangle2) (m : ℕ) (idx : GridSubIdx m) (j : Fin 3) :
    gridSubVerts T m idx j =
      gridPoint T m (gridVertexCoord m idx j).1 (gridVertexCoord m idx j).2 := rfl

/-- Explicit $O(1 / (m + 1))$ mesh diameter bound for the $(m + 1)$-grid triangulation of `T`. -/
@[expose] noncomputable def gridMeshBound (T : Triangle2) (m : ℕ) : ℝ :=
  (‖T.v₂ - T.v₁‖ + ‖T.v₃ - T.v₁‖) / ((m + 1 : ℕ) : ℝ)

private theorem baryCoord_combo3 (T : Triangle2) (j : Fin 3) {w₀ w₁ w₂ : ℝ}
    (hw : w₀ + w₁ + w₂ = 1) (p₀ p₁ p₂ : Point2) : baryCoord T j (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) =
      w₀ * baryCoord T j p₀ + w₁ * baryCoord T j p₁ + w₂ * baryCoord T j p₂ := by
  have hdet := T.area_ne_zero; have hw₂ : w₂ = 1 - w₀ - w₁ := by linarith
  subst hw₂; fin_cases j <;> simp only [baryCoord_def, twiceSignedArea_def, xCoord_def, yCoord_def,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> (field_simp [hdet]; ring)

private theorem baryCoord_gridPoint (T : Triangle2) (m a b : ℕ) :
    baryCoord T 1 (gridPoint T m a b) = (a : ℝ) / ((m + 1 : ℕ) : ℝ) ∧
      baryCoord T 2 (gridPoint T m a b) = (b : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  constructor <;> · rw [gridPoint, baryCoord_combo3 T _ (by ring), ← Triangle2.vertex_zero,
    ← Triangle2.vertex_one, ← Triangle2.vertex_two, baryCoord_apply_vertex,
    baryCoord_apply_vertex, baryCoord_apply_vertex]; norm_num

private theorem twiceSignedArea_gridPoint (T : Triangle2) (m a₀ b₀ a₁ b₁ a₂ b₂ : ℕ) :
    twiceSignedArea (gridPoint T m a₀ b₀) (gridPoint T m a₁ b₁) (gridPoint T m a₂ b₂) =
      ((((a₀ : ℝ) - a₁) * ((b₀ : ℝ) - b₂) - ((a₀ : ℝ) - a₂) * ((b₀ : ℝ) - b₁)) /
        ((m + 1 : ℕ) : ℝ) ^ 2) * twiceSignedArea T.v₁ T.v₂ T.v₃ := by
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [gridPoint, twiceSignedArea_def, xCoord_def, yCoord_def,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hN]; ring

private theorem gridVertexCoord_color (m : ℕ) (idx : GridSubIdx m) (j : Fin 3) :
    ((gridVertexCoord m idx j).1 + 2 * (gridVertexCoord m idx j).2) % 3 = j.1 := by
  rcases idx with ⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩ <;> rcases (by omega : (a.1 + 2 * b.1) % 3 = 0 ∨
    (a.1 + 2 * b.1) % 3 = 1 ∨ (a.1 + 2 * b.1) % 3 = 2) with hc | hc | hc <;>
    fin_cases j <;> simp [gridVertexCoord, hc] <;> omega

theorem gridVertexCoord_bounds {m : ℕ} (idx : GridSubIdx m) (j : Fin 3) :
    let u := (gridVertexCoord m idx j).1; let v := (gridVertexCoord m idx j).2
    (gridCell idx).1 ≤ u ∧ u ≤ (gridCell idx).1 + 1 ∧ (gridCell idx).2 ≤ v ∧
      v ≤ (gridCell idx).2 + 1 ∧ gridDiagLow idx ≤ u + v ∧ u + v ≤ gridDiagLow idx + 1 := by
  rcases idx with ⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩ <;> rcases (by omega : (a.1 + 2 * b.1) % 3 = 0 ∨
    (a.1 + 2 * b.1) % 3 = 1 ∨ (a.1 + 2 * b.1) % 3 = 2) with hc | hc | hc <;>
    fin_cases j <;> simp [gridVertexCoord, gridCell, gridDiagLow, hc] <;> omega

private theorem exists_gridVertexCoord {m : ℕ} (idx : GridSubIdx m) {u v : ℕ}
    (h1 : (gridCell idx).1 ≤ u) (h2 : u ≤ (gridCell idx).1 + 1) (h3 : (gridCell idx).2 ≤ v)
    (h4 : v ≤ (gridCell idx).2 + 1) (h5 : gridDiagLow idx ≤ u + v)
    (h6 : u + v ≤ gridDiagLow idx + 1) : ∃ k : Fin 3, gridVertexCoord m idx k = (u, v) := by
  refine ⟨⟨(u + 2 * v) % 3, Nat.mod_lt _ (by omega)⟩, ?_⟩
  rcases idx with ⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩ <;>
    simp only [gridCell, gridDiagLow] at h1 h2 h3 h4 h5 h6
  all_goals
    rcases (by omega : ((u + 2 * v) % 3 + 3 - (a.1 + 2 * b.1) % 3) % 3 = 0 ∨
      ((u + 2 * v) % 3 + 3 - (a.1 + 2 * b.1) % 3) % 3 = 1 ∨
      ((u + 2 * v) % 3 + 3 - (a.1 + 2 * b.1) % 3) % 3 = 2) with h0 | h0 | h0 <;>
      simp only [gridVertexCoord, h0] <;> (ext <;> dsimp <;> omega)

/-- Every subtriangle in the uniform $(m + 1)$-grid triangulation of `T` is non-degenerate. -/
theorem gridSubVerts_nondeg (T : Triangle2) (m : ℕ) (idx : GridSubIdx m) :
    twiceSignedArea (gridSubVerts T m idx 0) (gridSubVerts T m idx 1)
      (gridSubVerts T m idx 2) ≠ 0 := by
  rcases idx with ⟨⟨a, b⟩, _⟩ | ⟨⟨a, b⟩, _⟩ <;> rcases (by omega : (a.1 + 2 * b.1) % 3 = 0 ∨
    (a.1 + 2 * b.1) % 3 = 1 ∨ (a.1 + 2 * b.1) % 3 = 2) with hc | hc | hc <;>
    · simp only [gridSubVerts, gridVertexCoord, Fin.val_zero, Fin.val_one, Fin.val_two, hc]
      rw [twiceSignedArea_gridPoint]
      exact mul_ne_zero (div_ne_zero (by push_cast; ring_nf; norm_num) (by positivity))
        T.area_ne_zero

/-- Every vertex of the uniform $(m + 1)$-grid triangulation of `T` lies in `T.domain`. -/
theorem gridSubVerts_mem_domain (T : Triangle2) (m : ℕ) (idx : GridSubIdx m) (j : Fin 3) :
    gridSubVerts T m idx j ∈ T.domain := by
  have hb := (gridVertexCoord_bounds idx j).2.2.2.2.2
  have hsum : (gridVertexCoord m idx j).1 + (gridVertexCoord m idx j).2 ≤ m + 1 := by
    rcases idx with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩ <;> dsimp [gridDiagLow] at hb hab <;> omega
  dsimp [gridSubVerts]; rcases hgc : gridVertexCoord m idx j with ⟨u, v⟩; rw [hgc] at hsum
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hw0 : 0 ≤ 1 - (u : ℝ) / ((m + 1 : ℕ) : ℝ) - (v : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    linarith [(div_le_one hN).mpr (by exact_mod_cast hsum : (u : ℝ) + v ≤ ((m + 1 : ℕ) : ℝ)),
      add_div (u : ℝ) (v : ℝ) ((m + 1 : ℕ) : ℝ)]
  simpa [gridPoint, Fin.sum_univ_three, Triangle2.domain_def, add_assoc] using
    (convex_convexHull ℝ ({T.v₁, T.v₂, T.v₃} : Set Point2)).sum_mem (t := Finset.univ)
      (w := ![1 - (u : ℝ) / ((m + 1 : ℕ) : ℝ) - (v : ℝ) / ((m + 1 : ℕ) : ℝ),
        (u : ℝ) / ((m + 1 : ℕ) : ℝ), (v : ℝ) / ((m + 1 : ℕ) : ℝ)]) (z := T.vertex)
      (fun i _ => by fin_cases i <;> dsimp <;> [exact hw0; positivity; positivity])
      (by simp [Fin.sum_univ_three]; ring) (fun i _ => T.vertex_mem_domain i)

/-- Barycentric bounding cell enclosing the grid subtriangle `idx`. -/
@[expose] def gridBox (T : Triangle2) (m : ℕ) (idx : GridSubIdx m) : Set Point2 :=
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  {q | ((gridCell idx).1 : ℝ) ≤ N * baryCoord T 1 q ∧
    N * baryCoord T 1 q ≤ ((gridCell idx).1 : ℝ) + 1 ∧
    ((gridCell idx).2 : ℝ) ≤ N * baryCoord T 2 q ∧
    N * baryCoord T 2 q ≤ ((gridCell idx).2 : ℝ) + 1 ∧
    (gridDiagLow idx : ℝ) ≤ N * (baryCoord T 1 q + baryCoord T 2 q) ∧
    N * (baryCoord T 1 q + baryCoord T 2 q) ≤ (gridDiagLow idx : ℝ) + 1}

theorem gridSubDomain_subset_gridBox (T : Triangle2) {m : ℕ} (idx : GridSubIdx m) :
    convexHull ℝ (Set.range (gridSubVerts T m idx)) ⊆ gridBox T m idx := by
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine convexHull_min ?_ fun x hx y hy r s hr hs hrs => ?_
  · rintro _ ⟨j, rfl⟩; have hb := gridVertexCoord_bounds idx j
    simp only [gridBox, Set.mem_ofPred_eq, gridSubVerts, (baryCoord_gridPoint T m _ _).1,
      (baryCoord_gridPoint T m _ _).2, mul_add, mul_div_cancel₀ _ hN]
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2.1, by exact_mod_cast hb.2.2.1,
      by exact_mod_cast hb.2.2.2.1, by exact_mod_cast hb.2.2.2.2.1, by exact_mod_cast hb.2.2.2.2.2⟩
  · simp only [gridBox, Set.mem_ofPred_eq, baryCoord_combo T 1 hrs,
      baryCoord_combo T 2 hrs] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem gridPoint_mem_subDomain (T : Triangle2) {m : ℕ} (idx : GridSubIdx m) {u v : ℕ}
    (h : (gridCell idx).1 ≤ u ∧ u ≤ (gridCell idx).1 + 1 ∧ (gridCell idx).2 ≤ v ∧
      v ≤ (gridCell idx).2 + 1 ∧ gridDiagLow idx ≤ u + v ∧ u + v ≤ gridDiagLow idx + 1) :
    gridPoint T m u v ∈ convexHull ℝ (Set.range (gridSubVerts T m idx)) :=
  let ⟨k, hk⟩ := exists_gridVertexCoord idx h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  subset_convexHull ℝ _ ⟨k, by simp [gridSubVerts, hk]⟩

private theorem mem_subDomain_of_combo (T : Triangle2) {m : ℕ} (idx : GridSubIdx m)
    {p : Point2} (a₀ b₀ a₁ b₁ a₂ b₂ : ℕ) (w₀ w₁ w₂ : ℝ) (hw0 : 0 ≤ w₀) (hw1 : 0 ≤ w₁)
    (hw2 : 0 ≤ w₂) (hwsum : w₀ + w₁ + w₂ = 1)
    (hm0 : gridPoint T m a₀ b₀ ∈ convexHull ℝ (Set.range (gridSubVerts T m idx)))
    (hm1 : gridPoint T m a₁ b₁ ∈ convexHull ℝ (Set.range (gridSubVerts T m idx)))
    (hm2 : gridPoint T m a₂ b₂ ∈ convexHull ℝ (Set.range (gridSubVerts T m idx)))
    (hx : ((m + 1 : ℕ) : ℝ) * baryCoord T 1 p = w₀ * a₀ + w₁ * a₁ + w₂ * a₂)
    (hy : ((m + 1 : ℕ) : ℝ) * baryCoord T 2 p = w₀ * b₀ + w₁ * b₁ + w₂ * b₂) :
    p ∈ convexHull ℝ (Set.range (gridSubVerts T m idx)) := by
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrec : w₀ • gridPoint T m a₀ b₀ + w₁ • gridPoint T m a₁ b₁ +
      w₂ • gridPoint T m a₂ b₂ = p := by
    rw [← baryCoord_reconstruct T p, show baryCoord T 0 p = 1 - baryCoord T 1 p - baryCoord T 2 p
        by linarith [baryCoord_sum_one T p], show baryCoord T 1 p =
        (w₀ * a₀ + w₁ * a₁ + w₂ * a₂) / ((m + 1 : ℕ) : ℝ) by rw [eq_div_iff hN]; linarith,
      show baryCoord T 2 p = (w₀ * b₀ + w₁ * b₁ + w₂ * b₂) / ((m + 1 : ℕ) : ℝ) by
        rw [eq_div_iff hN]; linarith, show w₀ = 1 - w₁ - w₂ by linarith]
    apply point2_ext <;> · simp only [gridPoint, xCoord_def, yCoord_def, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; field_simp [hN]; ring
  simpa [hrec, Fin.sum_univ_three, add_assoc] using
    (convex_convexHull ℝ (Set.range (gridSubVerts T m idx))).sum_mem (t := Finset.univ)
      (w := ![w₀, w₁, w₂]) (z := ![gridPoint T m a₀ b₀, gridPoint T m a₁ b₁,
        gridPoint T m a₂ b₂]) (fun i _ => by fin_cases i <;> assumption)
      (by simpa [Fin.sum_univ_three, add_assoc] using hwsum)
      (fun i _ => by fin_cases i <;> assumption)

/-- The $(m + 1)^2$ subtriangles of the uniform $(m + 1)$-grid triangulation cover `T.domain`. -/
theorem gridSubVerts_cover (T : Triangle2) (m : ℕ) :
    T.domain = ⋃ idx : GridSubIdx m, convexHull ℝ (Set.range (gridSubVerts T m idx)) := by
  refine Set.Subset.antisymm (fun p hp => Set.mem_iUnion.mpr ?_)
    (Set.iUnion_subset fun idx => convexHull_min (by
      rintro _ ⟨j, rfl⟩; exact gridSubVerts_mem_domain T m idx j) (convex_convexHull ℝ _))
  set X := ((m + 1 : ℕ) : ℝ) * baryCoord T 1 p; set Y := ((m + 1 : ℕ) : ℝ) * baryCoord T 2 p
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hXY : X + Y ≤ (m : ℝ) + 1 := by
    have := baryCoord_sum_one T p; have := baryCoord_nonneg_of_mem_domain T hp 0
    nlinarith [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl]
  let a0 := ⌊X⌋₊; let b0 := ⌊Y⌋₊
  have ha_le := Nat.floor_le (mul_nonneg hN.le (baryCoord_nonneg_of_mem_domain T hp 1))
  have hb_le := Nat.floor_le (mul_nonneg hN.le (baryCoord_nonneg_of_mem_domain T hp 2))
  have ha_lt := Nat.lt_floor_add_one X; have hb_lt := Nat.lt_floor_add_one Y
  have hab_le : a0 + b0 ≤ m + 1 := Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
  by_cases hsum : a0 + b0 ≤ m
  · by_cases hdiag : X + Y ≤ (a0 : ℝ) + b0 + 1
    · exact ⟨Sum.inl ⟨(⟨a0, by omega⟩, ⟨b0, by omega⟩), hsum⟩, mem_subDomain_of_combo T _ a0 b0
        (a0 + 1) b0 a0 (b0 + 1) ((a0 : ℝ) + b0 + 1 - X - Y) (X - a0) (Y - b0)
        (by linarith) (by linarith) (by linarith) (by ring)
        (gridPoint_mem_subDomain T _ (by simp [gridCell, gridDiagLow]))
        (gridPoint_mem_subDomain T _ (by simp [gridCell, gridDiagLow]; omega))
        (gridPoint_mem_subDomain T _ (by simp [gridCell, gridDiagLow]; omega))
        (by dsimp only [X]; push_cast; ring) (by dsimp only [Y]; push_cast; ring)⟩
    · have hsum2 : a0 + b0 + 1 ≤ m :=
        Nat.lt_succ_iff.mp (Nat.cast_lt (α := ℝ).mp (by push_cast; linarith))
      exact ⟨Sum.inr ⟨(⟨a0, by omega⟩, ⟨b0, by omega⟩), hsum2⟩, mem_subDomain_of_combo T _
        (a0 + 1) (b0 + 1) (a0 + 1) b0 a0 (b0 + 1) (X + Y - a0 - b0 - 1) (b0 + 1 - Y) (a0 + 1 - X)
        (by linarith) (by linarith) (by linarith) (by ring)
        (gridPoint_mem_subDomain T _ (by simp [gridCell, gridDiagLow]; omega))
        (gridPoint_mem_subDomain T _ (by simp [gridCell, gridDiagLow]; omega))
        (gridPoint_mem_subDomain T _ (by simp [gridCell, gridDiagLow]; omega))
        (by dsimp only [X]; push_cast; ring) (by dsimp only [Y]; push_cast; ring)⟩
  · have hsumR : (a0 : ℝ) + b0 = (m : ℝ) + 1 := by exact_mod_cast (by omega : a0 + b0 = m + 1)
    rw [show p = gridPoint T m a0 b0 by
      rw [← baryCoord_reconstruct T p, show baryCoord T 0 p = 1 - baryCoord T 1 p - baryCoord T 2 p
          by linarith [baryCoord_sum_one T p],
        show baryCoord T 1 p = (a0 : ℝ) / ((m + 1 : ℕ) : ℝ) by rw [eq_div_iff hN.ne']; linarith,
        show baryCoord T 2 p = (b0 : ℝ) / ((m + 1 : ℕ) : ℝ) by rw [eq_div_iff hN.ne']; linarith]
      rfl]
    by_cases ha0 : 0 < a0
    · exact ⟨Sum.inl ⟨(⟨a0 - 1, by omega⟩, ⟨b0, by omega⟩), by simp; omega⟩,
        gridPoint_mem_subDomain T _ (by simp [gridCell, gridDiagLow]; omega)⟩
    · exact ⟨Sum.inl ⟨(⟨0, Nat.zero_lt_succ m⟩, ⟨m, Nat.lt_succ_self m⟩), by simp⟩,
        gridPoint_mem_subDomain T _ (by simp [gridCell, gridDiagLow]; omega)⟩

private theorem nat_mem_Icc_of_combo {f : Fin 3 → ℕ} {w : Fin 3 → ℝ} {i : Fin 3} (lo hi : ℕ)
    (hw0 : ∀ k, 0 ≤ w k) (hwsum : w 0 + w 1 + w 2 = 1) (hwi : 0 < w i)
    (hdiam : ∀ j k, f j ≤ f k + 1) (hlo : (lo : ℝ) ≤ w 0 * f 0 + w 1 * f 1 + w 2 * f 2)
    (hhi : w 0 * f 0 + w 1 * f 1 + w 2 * f 2 ≤ (hi : ℝ)) : lo ≤ f i ∧ f i ≤ hi := by
  have h1 : ∑ k : Fin 3, w k * (f k : ℝ) < ∑ k : Fin 3, w k * ((f i : ℝ) + 1) :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (by exact_mod_cast hdiam k i) (hw0 k))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (lt_add_one _) hwi⟩
  have h2 : ∑ k : Fin 3, w k * ((f i : ℝ) - 1) < ∑ k : Fin 3, w k * (f k : ℝ) :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr (by exact_mod_cast hdiam i k)) (hw0 k))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (sub_one_lt _) hwi⟩
  simp only [← Finset.sum_mul, Fin.sum_univ_three, hwsum, one_mul] at h1 h2
  exact ⟨Nat.lt_succ_iff.mp (Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)),
    Nat.lt_succ_iff.mp (Nat.cast_lt (α := ℝ).mp (by push_cast; linarith))⟩

theorem gridSubVerts_valid_geom (T : Triangle2) (m : ℕ) (n s : GridSubIdx m) (p : Point2)
    (hn : p ∈ convexHull ℝ (Set.range (gridSubVerts T m n)))
    (hs : p ∈ convexHull ℝ (Set.range (gridSubVerts T m s))) :
    p ∈ convexHull ℝ {q : Point2 | ∃ j : Fin 3,
      gridSubVerts T m n j = q ∧ gridSubVerts T m s j = q} := by
  let Sn : Triangle2 := ⟨_, _, _, gridSubVerts_nondeg T m n⟩
  have hSn : p ∈ Sn.domain := convexHull_mono (by rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [Sn]) hn
  let w : Fin 3 → ℝ := fun j => baryCoord Sn j p
  have hw0 := fun j => baryCoord_nonneg_of_mem_domain Sn hSn j; have hwsum : w 0 + w 1 + w 2 = 1 :=
    baryCoord_sum_one Sn p
  have hrec : w 0 • gridSubVerts T m n 0 + w 1 • gridSubVerts T m n 1 +
      w 2 • gridSubVerts T m n 2 = p := baryCoord_reconstruct Sn p
  let u := fun k => (gridVertexCoord m n k).1; let v := fun k => (gridVertexCoord m n k).2
  let uv := fun k => u k + v k; have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hX : ((m + 1 : ℕ) : ℝ) * baryCoord T 1 p = w 0 * u 0 + w 1 * u 1 + w 2 * u 2 := by
    rw [← hrec, baryCoord_combo3 T 1 hwsum]; simp only [gridSubVerts,
      (baryCoord_gridPoint T m _ _).1, u]; field_simp [hN]
  have hY : ((m + 1 : ℕ) : ℝ) * baryCoord T 2 p = w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
    rw [← hrec, baryCoord_combo3 T 2 hwsum]; simp only [gridSubVerts,
      (baryCoord_gridPoint T m _ _).2, v]; field_simp [hN]
  have hXY : ((m + 1 : ℕ) : ℝ) * (baryCoord T 1 p + baryCoord T 2 p) = w 0 * uv 0 + w 1 * uv 1 +
      w 2 * uv 2 := by rw [mul_add, hX, hY]; simp only [uv, Nat.cast_add]; ring
  have hdiam : ∀ j k : Fin 3, u j ≤ u k + 1 ∧ v j ≤ v k + 1 ∧ uv j ≤ uv k + 1 := fun j k => by
    have := gridVertexCoord_bounds n j; have := gridVertexCoord_bounds n k; dsimp [u, v, uv]; omega
  have hb := gridSubDomain_subset_gridBox T s hs
  have hshared : ∀ i : Fin 3, 0 < w i → gridSubVerts T m s i = gridSubVerts T m n i :=
    fun i hwi => by
    have hu := nat_mem_Icc_of_combo (gridCell s).1 ((gridCell s).1 + 1) hw0 hwsum hwi
      (fun j k => (hdiam j k).1) (by linarith [hb.1]) (by push_cast; linarith [hb.2.1])
    have hv := nat_mem_Icc_of_combo (gridCell s).2 ((gridCell s).2 + 1) hw0 hwsum hwi
      (fun j k => (hdiam j k).2.1) (by linarith [hb.2.2.1]) (by push_cast; linarith [hb.2.2.2.1])
    have huv := nat_mem_Icc_of_combo (f := uv) (gridDiagLow s) (gridDiagLow s + 1) hw0 hwsum hwi
      (fun j k => (hdiam j k).2.2) (by linarith [hb.2.2.2.2.1])
      (by push_cast; linarith [hb.2.2.2.2.2])
    obtain ⟨k, hk⟩ := exists_gridVertexCoord s hu.1 hu.2 hv.1 hv.2 huv.1 huv.2
    obtain rfl : k = i := Fin.ext <| by
      have hc := gridVertexCoord_color m s k; rw [hk] at hc
      exact hc.symm.trans (gridVertexCoord_color m n i)
    simpa only [gridSubVerts, u, v] using congrArg (fun q : ℕ × ℕ => gridPoint T m q.1 q.2) hk
  let Q := {q : Point2 | ∃ j : Fin 3, gridSubVerts T m n j = q ∧ gridSubVerts T m s j = q}
  let t := Finset.univ.filter (fun i : Fin 3 => 0 < w i)
  have h0 : ∀ i ∉ t, w i = 0 := fun i hi => le_antisymm (not_lt.mp (by simpa [t] using hi)) (hw0 i)
  have hs1 : ∑ i ∈ t, w i = 1 := (Finset.sum_subset (Finset.subset_univ t)
    fun i _ hi => h0 i hi).trans (by simpa [Fin.sum_univ_three] using hwsum)
  have hsp : ∑ i ∈ t, w i • gridSubVerts T m n i = p := (Finset.sum_subset (Finset.subset_univ t)
    fun i _ hi => by rw [h0 i hi, zero_smul]).trans (by simpa [Fin.sum_univ_three] using hrec)
  exact hsp ▸ (convex_convexHull ℝ Q).sum_mem (fun i _ => hw0 i) hs1 fun i hi =>
    subset_convexHull ℝ Q ⟨i, rfl, hshared i (by simpa [t] using hi)⟩

/-- Uniform $(m + 1)$-grid `TriangulationIFSData` for `T`, `f`, $\alpha = \min(1/2, w_f)$. -/
@[expose] noncomputable def gridTriangulationIFS (T : Triangle2) (f : C(T.domain, ℝ)) (m : ℕ) :
    TriangulationIFSData where
  base := T; zBase j := f ⟨T.vertex j, T.vertex_mem_domain j⟩; ι := GridSubIdx m
  nonempty := ⟨Sum.inl ⟨(0, 0), by simp⟩⟩
  subVerts := gridSubVerts T m; subVerts_nondeg := gridSubVerts_nondeg T m
  subVerts_mem_domain := gridSubVerts_mem_domain T m
  zSub n j := f ⟨gridSubVerts T m n j, gridSubVerts_mem_domain T m n j⟩
  zSub_consistent := fun _ _ _ _ h => congrArg f (Subtype.ext h)
  zSub_base_consistent := fun _ _ _ h => congrArg f (Subtype.ext h)
  alpha7 := fun _ => min (1 / 2 : ℝ) (f.modulusOfContinuity (gridMeshBound T m))
  abs_alpha7_lt_one := fun _ => by rw [abs_of_nonneg (le_min (by norm_num)
    (f.modulusOfContinuity_nonneg _))]; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  cover_domain := gridSubVerts_cover T m

/-- Every uniform $(m + 1)$-grid triangulation `gridTriangulationIFS T f m` is valid. -/
theorem gridTriangulationIFS_valid (T : Triangle2) (f : C(T.domain, ℝ)) (m : ℕ) :
    (gridTriangulationIFS T f m).ValidTriangulation :=
  TriangulationIFSData.ValidTriangulation.of_const_alpha7 _
    (gridSubVerts_valid_geom T m) (fun _ _ => rfl)

/-- Every subtriangle of `gridTriangulationIFS T f m` has diameter at most `gridMeshBound T m`. -/
theorem gridTriangulationIFS_mesh_le (T : Triangle2) (f : C(T.domain, ℝ)) (m : ℕ)
    (n : (gridTriangulationIFS T f m).ι) (p q : (gridTriangulationIFS T f m).subDomain n) :
    dist p.1 q.1 ≤ gridMeshBound T m := by
  have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsub : p.1 - q.1 = (baryCoord T 1 p.1 - baryCoord T 1 q.1) • (T.v₂ - T.v₁) +
      (baryCoord T 2 p.1 - baryCoord T 2 q.1) • (T.v₃ - T.v₁) := by
    conv_lhs => rw [← baryCoord_reconstruct T p.1, ← baryCoord_reconstruct T q.1,
      show baryCoord T 0 p.1 = 1 - baryCoord T 1 p.1 - baryCoord T 2 p.1 by
        linarith [baryCoord_sum_one T p.1], show baryCoord T 0 q.1 =
        1 - baryCoord T 1 q.1 - baryCoord T 2 q.1 by linarith [baryCoord_sum_one T q.1]]
    apply point2_ext <;> · simp only [xCoord_def, yCoord_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hpB := gridSubDomain_subset_gridBox T n p.2; have hqB := gridSubDomain_subset_gridBox T n q.2
  have hc1 : |baryCoord T 1 p.1 - baryCoord T 1 q.1| ≤ 1 / ((m + 1 : ℕ) : ℝ) := abs_le.mpr
    ⟨by rw [← neg_div, div_le_iff₀ hN]; linarith [hpB.1, hqB.2.1],
     by rw [le_div_iff₀ hN]; linarith [hpB.2.1, hqB.1]⟩
  have hc2 : |baryCoord T 2 p.1 - baryCoord T 2 q.1| ≤ 1 / ((m + 1 : ℕ) : ℝ) := abs_le.mpr
    ⟨by rw [← neg_div, div_le_iff₀ hN]; linarith [hpB.2.2.1, hqB.2.2.2.1],
     by rw [le_div_iff₀ hN]; linarith [hpB.2.2.2.1, hqB.2.2.1]⟩
  rw [dist_eq_norm, hsub]; refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [norm_nonneg (T.v₂ - T.v₁), norm_nonneg (T.v₃ - T.v₁),
    show (1 / ((m + 1 : ℕ) : ℝ)) * (‖T.v₂ - T.v₁‖ + ‖T.v₃ - T.v₁‖) = gridMeshBound T m by
      dsimp [gridMeshBound]; ring]

theorem gridMeshBound_pos (T : Triangle2) (m : ℕ) : 0 < gridMeshBound T m :=
  div_pos (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
    T.area_ne_zero (by rw [h, twiceSignedArea_def]; ring))) (norm_nonneg _)) (by positivity)

private theorem matyas_alpha7_le (m : ℕ)
    (n : (gridTriangulationIFS matyasTriangle matyasContinuousMap m).ι) :
    |(gridTriangulationIFS matyasTriangle matyasContinuousMap m).alpha7 n| ≤
      matyasContinuousMap.modulusOfContinuity (gridMeshBound matyasTriangle m) * 1 := by
  change |min (1 / 2 : ℝ) _| ≤ _
  rw [abs_of_nonneg (le_min (by norm_num) (matyasContinuousMap.modulusOfContinuity_nonneg _)),
    mul_one]; exact min_le_right _ _

/-- $\alpha_{m, n} = \min(1/2, w_f(\delta_m))$ for `matyasContinuousMap` is strictly positive. -/
theorem matyasGridIFS_alpha7_pos (m : ℕ)
    (n : (gridTriangulationIFS matyasTriangle matyasContinuousMap m).ι) :
    0 < (gridTriangulationIFS matyasTriangle matyasContinuousMap m).alpha7 n := by
  refine lt_min (by norm_num) ?_
  let δ := gridMeshBound matyasTriangle m; have hδ := gridMeshBound_pos matyasTriangle m
  let t := min 1 δ; have ht0 : 0 < t := lt_min zero_lt_one hδ; have ht1 : t ≤ 1 := min_le_left _ _
  let q := (1 - t / 20) • matyasTriangle.v₁ + (t / 20) • matyasTriangle.v₂
  have hp := matyasTriangle.vertex_mem_domain 0; have hq : q ∈ matyasTriangle.domain :=
    convex_convexHull ℝ _ hp (matyasTriangle.vertex_mem_domain 1) (by linarith) (by linarith)
      (by ring)
  have hdist : dist (⟨matyasTriangle.v₁, hp⟩ : matyasTriangle.domain) ⟨q, hq⟩ ≤ δ := by
    change dist matyasTriangle.v₁ q ≤ δ; rw [dist_eq_norm, EuclideanSpace.norm_eq,
      show matyasTriangle.v₁ - q = mkPoint2 (-t) 0 by apply point2_ext <;> (simp only [q,
        matyasTriangle, xCoord_def, yCoord_def, mkPoint2_def, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)]
    simp only [Fin.sum_univ_two, mkPoint2_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, neg_sq, zero_pow (by norm_num : 2 ≠ 0), add_zero,
      Real.sqrt_sq ht0.le]; exact min_le_right _ _
  have hval : 0 < dist (matyasContinuousMap ⟨_, hp⟩) (matyasContinuousMap ⟨_, hq⟩) := by
    change 0 < |matyasFun matyasTriangle.v₁ - matyasFun q|
    rw [show matyasFun matyasTriangle.v₁ = 4 by simp [matyasFun, matyasTriangle]; norm_num,
      show matyasFun q = 4 + (26 / 100 : ℝ) * t ^ 2 - (40 / 100 : ℝ) * t by
        simp only [matyasFun, q, matyasTriangle, xCoord_def, yCoord_def, mkPoint2_def,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]; ring,
      show 4 - (4 + (26 / 100 : ℝ) * t ^ 2 - (40 / 100 : ℝ) * t) =
        t * ((40 / 100 : ℝ) - (26 / 100 : ℝ) * t) by ring, abs_of_pos (mul_pos ht0 (by linarith))]
    exact mul_pos ht0 (by linarith)
  exact lt_of_lt_of_le hval (ContinuousMap.dist_le_modulusOfContinuity hδ.le hdist)

/-- Section 6 uniform convergence witness on `matyasTriangle` for `matyasContinuousMap`. -/
theorem matyas_bfif_tendsto_uniform :
    Filter.Tendsto (fun m => dist matyasContinuousMap
      ((gridTriangulationIFS matyasTriangle matyasContinuousMap m).rbFixedPoint
        (gridTriangulationIFS_valid matyasTriangle matyasContinuousMap m)).toContinuousMap)
      Filter.atTop (nhds 0) := by
  have h := bfif_tendsto_uniform matyasTriangle matyasContinuousMap
    (gridTriangulationIFS matyasTriangle matyasContinuousMap) (fun _ => rfl)
    (gridTriangulationIFS_valid matyasTriangle matyasContinuousMap) (fun _ _ _ => rfl)
    (gridMeshBound matyasTriangle) (gridMeshBound_pos matyasTriangle)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_add_atTop_nat 1)))
    (gridTriangulationIFS_mesh_le matyasTriangle matyasContinuousMap) zero_le_one matyas_alpha7_le
  convert h using 1; ext m; congr 1

/-- Section 6 double-integral convergence witness (Theorem 6.1) on `matyasTriangle`. -/
theorem matyas_double_integral_tendsto :
    Filter.Tendsto (fun m => ∫ p in matyasTriangle.domain,
      (gridTriangulationIFS matyasTriangle matyasContinuousMap m).bfifExt
        (gridTriangulationIFS_valid matyasTriangle matyasContinuousMap m) p)
      Filter.atTop (nhds (∫ p in matyasTriangle.domain, matyasFun p)) := by
  have h := double_integral_tendsto matyasTriangle matyasContinuousMap
    (gridTriangulationIFS matyasTriangle matyasContinuousMap) (fun _ => rfl)
    (gridTriangulationIFS_valid matyasTriangle matyasContinuousMap) (fun _ _ _ => rfl)
    (gridMeshBound matyasTriangle) (gridMeshBound_pos matyasTriangle)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_add_atTop_nat 1)))
    (gridTriangulationIFS_mesh_le matyasTriangle matyasContinuousMap) zero_le_one matyas_alpha7_le
  dsimp only at h
  exact Filter.Tendsto.mono_right h <| le_of_eq <| congrArg nhds <|
    MeasureTheory.setIntegral_congr_fun matyasTriangle.isCompact_domain.measurableSet
      fun p hp => by simp [hp, matyasContinuousMap]

end Section6ConvergenceWitness

end

end Papers.arxiv_2210_06435
