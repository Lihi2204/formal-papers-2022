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

public import Papers.arxiv_2210_06435.Witnesses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Additional Counterexamples and Least-Squares Convergence Witness

This module supplements `ErrataCounterexamples.lean` and `Witnesses.lean` with:
1. Direct attractor non-graph counterexample (`erratum1AttractorIFS`,
   `erratum1Strict_attractor_not_graph`): under `hbase` and `WeightedR3`-hyperbolicity, unequal
   shared-edge scaling $\alpha_{0,7} = 1/2 \neq -1/2 = \alpha_{3,7}$ with nonzero midpoint data
   produces an attractor $G$ containing two distinct heights over the same base point, directly
   refuting Theorem 2.1 (`main.tex`, lines 231–276) without `ValidTriangulation`.
2. Unconstrained-$\alpha_{n7}$ counterexample for Theorem 6.1
   (`erratum4_theorem6_1_unconstrained_alpha7_counterexample`): taking $\alpha_{n7} = 1/2$ constant
   across refinements causes $\iint_D g_m$ to diverge from $\iint_D f$, showing that the
   scaling-decay hypothesis `halpha_le` in `double_integral_tendsto` (`main.tex`, lines 499–531)
   is essential.
3. Concrete least-squares Theorem 6.1 witness (`leastSquares_double_integral_tendsto_witness`)
   jointly instantiating all hypotheses of `double_integral_tendsto_of_leastSquares` on the
   non-affine quadratic function $f(x, y) = x^2 + y^2$ over the unit right triangle with vertex
   samples ($S = 3$), $k' = 1$, and $k_h = 1 / 18 > 0$.
-/

namespace Papers.arxiv_2210_06435

public section

section AttractorCounterexample

private theorem strictBubbleHeight_vertex (k : Fin 3) :
    strictBubbleHeight (strictTriangle.vertex k) = 0 := by
  rw [strictBubbleHeight_def, baryCoord_apply_vertex, baryCoord_apply_vertex,
    baryCoord_apply_vertex]
  fin_cases k <;> norm_num

/-- Non-planar variant of `erratum1StrictIFS` with zero outer vertex heights and unit midpoint
heights (`strictBubbleHeight`), satisfying `hbase` and `WeightedR3`-hyperbolicity while having
unequal vertical scaling factors $\alpha_{0,7} = 1/2 \neq -1/2 = \alpha_{3,7}$ across the shared
edge $D_0 \cap D_3$. -/
@[expose] noncomputable def erratum1AttractorIFS : TriangulationIFSData where
  base := strictTriangle
  zBase := fun _ => 0
  ι := Fin 4
  subVerts := fourSubVertsOf strictTriangle
  subVerts_nondeg := fourSubVertsOf_nondeg strictTriangle
  subVerts_mem_domain := fourSubVertsOf_mem_domain strictTriangle
  zSub n j := strictBubbleHeight (fourSubVertsOf strictTriangle n j)
  zSub_consistent := fun _ _ _ _ h => congrArg strictBubbleHeight h
  zSub_base_consistent := fun _ _ k h => by
    rw [h, strictBubbleHeight_def, baryCoord_apply_vertex, baryCoord_apply_vertex,
      baryCoord_apply_vertex]
    fin_cases k <;> norm_num
  alpha7 := ![1 / 2, 0, 0, -1 / 2]
  abs_alpha7_lt_one := fun n => by fin_cases n <;> norm_num
  cover_domain := fourSubVertsOf_cover strictTriangle

/-- `erratum1AttractorIFS` satisfies the strict horizontal $\ell_1$-contraction condition `hbase`.
-/
theorem erratum1Attractor_hbase :
    ∀ n : Fin 4,
      max (|erratum1AttractorIFS.alpha1 n| + |erratum1AttractorIFS.alpha3 n|)
        (|erratum1AttractorIFS.alpha2 n| + |erratum1AttractorIFS.alpha4 n|) < 1 := by
  intro n
  let n₀ : erratum1AttractorIFS.ι := n
  let n₁ : strictFourSubtriangleIFS.ι := n
  have h1 : erratum1AttractorIFS.alpha1 n₀ = strictFourSubtriangleIFS.alpha1 n₁ := by
    rw [TriangulationIFSData.alpha1_def erratum1AttractorIFS n₀,
      TriangulationIFSData.alpha1_def strictFourSubtriangleIFS n₁,
      TriangulationIFSData.baseDet_def, TriangulationIFSData.baseDet_def]
    rfl
  have h2 : erratum1AttractorIFS.alpha2 n₀ = strictFourSubtriangleIFS.alpha2 n₁ := by
    rw [TriangulationIFSData.alpha2_def erratum1AttractorIFS n₀,
      TriangulationIFSData.alpha2_def strictFourSubtriangleIFS n₁,
      TriangulationIFSData.baseDet_def, TriangulationIFSData.baseDet_def]
    rfl
  have h3 : erratum1AttractorIFS.alpha3 n₀ = strictFourSubtriangleIFS.alpha3 n₁ := by
    rw [TriangulationIFSData.alpha3_def erratum1AttractorIFS n₀,
      TriangulationIFSData.alpha3_def strictFourSubtriangleIFS n₁,
      TriangulationIFSData.baseDet_def, TriangulationIFSData.baseDet_def]
    rfl
  have h4 : erratum1AttractorIFS.alpha4 n₀ = strictFourSubtriangleIFS.alpha4 n₁ := by
    rw [TriangulationIFSData.alpha4_def erratum1AttractorIFS n₀,
      TriangulationIFSData.alpha4_def strictFourSubtriangleIFS n₁,
      TriangulationIFSData.baseDet_def, TriangulationIFSData.baseDet_def]
    rfl
  change max (|erratum1AttractorIFS.alpha1 n₀| + |erratum1AttractorIFS.alpha3 n₀|)
      (|erratum1AttractorIFS.alpha2 n₀| + |erratum1AttractorIFS.alpha4 n₀|) < 1
  rw [h1, h2, h3, h4]
  exact strictFourSubtriangleIFS_strict_contraction n

private theorem strictBubbleHeight_midpoint (j k : Fin 3) (hjk : j ≠ k) :
    strictBubbleHeight
      (((1 : ℝ) / 2) • (strictTriangle.vertex j + strictTriangle.vertex k)) = 1 := by
  rw [strictBubbleHeight_def, baryCoord_midpoint, baryCoord_midpoint, baryCoord_midpoint]
  fin_cases j <;> fin_cases k <;> simp_all <;> norm_num

/-- **Theorem 2.1 Attractor Counterexample** (`main.tex`, Section 2.2, lines 231–276):
Even when `erratum1AttractorIFS` satisfies strict horizontal contraction (`erratum1Attractor_hbase`)
and is hyperbolic on `WeightedR3 θ`, unequal shared-edge scaling factors
$\alpha_{0,7} = 1/2 \neq -1/2 = \alpha_{3,7}$ produce two distinct heights $3/2 \neq 1/2$ in the
attractor $G$ over the same planar point $p = \frac{1}{2}(m_{12} + m_{13})$, so $G$ is not the
graph of any function $D \to \mathbb{R}$. -/
theorem erratum1Strict_attractor_not_graph :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (G : TopologicalSpace.NonemptyCompacts (WeightedR3 θ)),
      Dynamics.IsHyperbolicIFS (erratum1AttractorIFS.weightedIfsMap θ) ∧
      (G : Set (WeightedR3 θ)) =
        ⋃ n, erratum1AttractorIFS.weightedIfsMap θ n '' (G : Set (WeightedR3 θ)) ∧
      ¬ ∃ f : Point2 → ℝ, ∀ q ∈ (G : Set (WeightedR3 θ)), q.height = f q.point := by
  obtain ⟨θ, hθ, _, _, hc_ifs, G, hG, _⟩ :=
    exists_hyperbolic_metric_and_attractor erratum1AttractorIFS erratum1Attractor_hbase
  have hw := hc_ifs.isHyperbolicIFS
  refine ⟨θ, hθ, G, hw, hG, ?_⟩
  let i0 : erratum1AttractorIFS.ι := (0 : Fin 4)
  let i1 : erratum1AttractorIFS.ι := (1 : Fin 4)
  let i3 : erratum1AttractorIFS.ι := (3 : Fin 4)
  have hbase : erratum1AttractorIFS.base = strictTriangle := rfl
  let v1Pt : WeightedR3 θ := WeightedR3.ofCoords strictTriangle.v₁ 0
  have hv1_fix : erratum1AttractorIFS.weightedIfsMap θ i0 v1Pt = v1Pt := by
    apply WeightedR3.ext
    · rw [TriangulationIFSData.point_weightedIfsMap, WeightedR3.point_ofCoords]
      have ha := erratum1AttractorIFS.baseAffineMap_apply_vertex i0 0
      have hsub : erratum1AttractorIFS.subVerts i0 0 = strictTriangle.v₁ :=
        fourSubVertsOf_0_0 strictTriangle
      rw [hsub, hbase, Triangle2.vertex_zero] at ha
      exact ha
    · rw [TriangulationIFSData.height_weightedIfsMap, TriangulationIFSData.verticalMap_def,
        WeightedR3.point_ofCoords, WeightedR3.height_ofCoords]
      have hvert := erratum1AttractorIFS.verticalMap_apply_vertex i0 0
      have hzb : erratum1AttractorIFS.zBase 0 = 0 := rfl
      have hz0 : erratum1AttractorIFS.zSub i0 0 = 0 := by
        change strictBubbleHeight (fourSubVertsOf strictTriangle 0 0) = 0
        rw [fourSubVertsOf_0_0]
        exact strictBubbleHeight_vertex 0
      rw [TriangulationIFSData.verticalMap_def, hzb, mul_zero, add_zero, hz0, hbase] at hvert
      rw [mul_zero, add_zero, ← Triangle2.vertex_zero]
      exact hvert
  have hv1_mem : v1Pt ∈ G :=
    erratum1AttractorIFS.mem_attractor_of_fixedPt hw hG i0 hv1_fix
  let m23 : Point2 := ((1 : ℝ) / 2) • (strictTriangle.v₂ + strictTriangle.v₃)
  have hm23_mem : WeightedR3.ofCoords m23 1 ∈ G := by
    have hstep :
        erratum1AttractorIFS.weightedIfsMap θ i1 v1Pt = WeightedR3.ofCoords m23 1 := by
      apply WeightedR3.ext
      · rw [TriangulationIFSData.point_weightedIfsMap, WeightedR3.point_ofCoords,
          WeightedR3.point_ofCoords]
        have ha := erratum1AttractorIFS.baseAffineMap_apply_vertex i1 0
        have hsub : erratum1AttractorIFS.subVerts i1 0 = m23 := fourSubVertsOf_1_0 strictTriangle
        rw [hsub, hbase, Triangle2.vertex_zero] at ha
        exact ha
      · rw [TriangulationIFSData.height_weightedIfsMap, TriangulationIFSData.verticalMap_def,
          WeightedR3.point_ofCoords, WeightedR3.height_ofCoords, WeightedR3.height_ofCoords]
        have hvert := erratum1AttractorIFS.verticalMap_apply_vertex i1 0
        have hzb : erratum1AttractorIFS.zBase 0 = 0 := rfl
        have hz0 : erratum1AttractorIFS.zSub i1 0 = 1 := by
          change strictBubbleHeight (fourSubVertsOf strictTriangle 1 0) = 1
          rw [fourSubVertsOf_1_0]
          exact strictBubbleHeight_midpoint 1 2 (by decide)
        rw [TriangulationIFSData.verticalMap_def, hzb, mul_zero, add_zero, hz0, hbase] at hvert
        rw [mul_zero, add_zero, ← Triangle2.vertex_zero]
        exact hvert
    rw [← hstep, ← SetLike.mem_coe, hG]
    exact Set.mem_iUnion.mpr ⟨i1, v1Pt, hv1_mem, rfl⟩
  let m12 : Point2 := ((1 : ℝ) / 2) • (strictTriangle.v₁ + strictTriangle.v₂)
  let m13 : Point2 := ((1 : ℝ) / 2) • (strictTriangle.v₁ + strictTriangle.v₃)
  let pMid : Point2 := ((1 : ℝ) / 2) • (m12 + m13)
  have hm23_lm : m23 = AffineMap.lineMap strictTriangle.v₂ strictTriangle.v₃ ((1 : ℝ) / 2) := by
    rw [AffineMap.lineMap_apply_module]
    dsimp [m23]
    module
  have hbase_map (n : erratum1AttractorIFS.ι)
      (h1 : erratum1AttractorIFS.subVerts n 1 = m12)
      (h2 : erratum1AttractorIFS.subVerts n 2 = m13) :
      erratum1AttractorIFS.baseAffineMap n m23 = pMid := by
    rw [hm23_lm, AffineMap.apply_lineMap]
    have ha1 := erratum1AttractorIFS.baseAffineMap_apply_vertex n 1
    have ha2 := erratum1AttractorIFS.baseAffineMap_apply_vertex n 2
    rw [h1] at ha1
    rw [h2] at ha2
    simp only [Triangle2.vertex_one, Triangle2.vertex_two] at ha1 ha2
    change (erratum1AttractorIFS.baseAffineMap n) strictTriangle.v₂ = m12 at ha1
    change (erratum1AttractorIFS.baseAffineMap n) strictTriangle.v₃ = m13 at ha2
    rw [ha1, ha2, AffineMap.lineMap_apply_module]
    dsimp [pMid]
    module
  have hplanar_val (n : erratum1AttractorIFS.ι)
      (hz1 : erratum1AttractorIFS.zSub n 1 = 1)
      (hz2 : erratum1AttractorIFS.zSub n 2 = 1) :
      erratum1AttractorIFS.planarPart n m23 = 1 := by
    rw [hm23_lm, AffineMap.apply_lineMap]
    have hv1 := erratum1AttractorIFS.verticalMap_apply_vertex n 1
    have hv2 := erratum1AttractorIFS.verticalMap_apply_vertex n 2
    have hzb1 : erratum1AttractorIFS.zBase 1 = 0 := rfl
    have hzb2 : erratum1AttractorIFS.zBase 2 = 0 := rfl
    rw [TriangulationIFSData.verticalMap_def, hzb1, mul_zero, add_zero] at hv1
    rw [TriangulationIFSData.verticalMap_def, hzb2, mul_zero, add_zero] at hv2
    change erratum1AttractorIFS.planarPart n strictTriangle.v₂ =
      erratum1AttractorIFS.zSub n 1 at hv1
    change erratum1AttractorIFS.planarPart n strictTriangle.v₃ =
      erratum1AttractorIFS.zSub n 2 at hv2
    rw [hv1, hv2, hz1, hz2, AffineMap.lineMap_apply_module]
    norm_num
  have hp_hi : WeightedR3.ofCoords pMid (3 / 2 : ℝ) ∈ G := by
    have hstep : erratum1AttractorIFS.weightedIfsMap θ i0 (WeightedR3.ofCoords m23 1) =
        WeightedR3.ofCoords pMid (3 / 2 : ℝ) := by
      apply WeightedR3.ext
      · rw [TriangulationIFSData.point_weightedIfsMap, WeightedR3.point_ofCoords,
          WeightedR3.point_ofCoords]
        exact hbase_map i0 (fourSubVertsOf_0_1 strictTriangle) (fourSubVertsOf_0_2 strictTriangle)
      · rw [TriangulationIFSData.height_weightedIfsMap, TriangulationIFSData.verticalMap_def,
          WeightedR3.point_ofCoords, WeightedR3.height_ofCoords, WeightedR3.height_ofCoords]
        have h1 := strictBubbleHeight_midpoint 0 1 (by decide)
        have h2 := strictBubbleHeight_midpoint 0 2 (by decide)
        have hz1 : erratum1AttractorIFS.zSub i0 1 = 1 := by
          change strictBubbleHeight (fourSubVertsOf strictTriangle 0 1) = 1
          rw [fourSubVertsOf_0_1]; exact h1
        have hz2 : erratum1AttractorIFS.zSub i0 2 = 1 := by
          change strictBubbleHeight (fourSubVertsOf strictTriangle 0 2) = 1
          rw [fourSubVertsOf_0_2]; exact h2
        rw [hplanar_val i0 hz1 hz2]
        have ha0 : erratum1AttractorIFS.alpha7 i0 = 1 / 2 := rfl
        rw [ha0]
        norm_num
    rw [← hstep, ← SetLike.mem_coe, hG]
    exact Set.mem_iUnion.mpr ⟨i0, WeightedR3.ofCoords m23 1, hm23_mem, rfl⟩
  have hp_lo : WeightedR3.ofCoords pMid (1 / 2 : ℝ) ∈ G := by
    have hstep : erratum1AttractorIFS.weightedIfsMap θ i3 (WeightedR3.ofCoords m23 1) =
        WeightedR3.ofCoords pMid (1 / 2 : ℝ) := by
      apply WeightedR3.ext
      · rw [TriangulationIFSData.point_weightedIfsMap, WeightedR3.point_ofCoords,
          WeightedR3.point_ofCoords]
        exact hbase_map i3 (fourSubVertsOf_3_1 strictTriangle) (fourSubVertsOf_3_2 strictTriangle)
      · rw [TriangulationIFSData.height_weightedIfsMap, TriangulationIFSData.verticalMap_def,
          WeightedR3.point_ofCoords, WeightedR3.height_ofCoords, WeightedR3.height_ofCoords]
        have h1 := strictBubbleHeight_midpoint 0 1 (by decide)
        have h2 := strictBubbleHeight_midpoint 0 2 (by decide)
        have hz1 : erratum1AttractorIFS.zSub i3 1 = 1 := by
          change strictBubbleHeight (fourSubVertsOf strictTriangle 3 1) = 1
          rw [fourSubVertsOf_3_1]; exact h1
        have hz2 : erratum1AttractorIFS.zSub i3 2 = 1 := by
          change strictBubbleHeight (fourSubVertsOf strictTriangle 3 2) = 1
          rw [fourSubVertsOf_3_2]; exact h2
        rw [hplanar_val i3 hz1 hz2]
        have ha3 : erratum1AttractorIFS.alpha7 i3 = -1 / 2 := rfl
        rw [ha3]
        norm_num
    rw [← hstep, ← SetLike.mem_coe, hG]
    exact Set.mem_iUnion.mpr ⟨i3, WeightedR3.ofCoords m23 1, hm23_mem, rfl⟩
  rintro ⟨f, hf⟩
  have h1 := hf _ hp_hi
  have h2 := hf _ hp_lo
  simp only [WeightedR3.height_ofCoords, WeightedR3.point_ofCoords] at h1 h2
  linarith

end AttractorCounterexample

section Theorem61Counterexample

private theorem volume_baryCoord1_eq_zero (T : Triangle2) (c : ℝ) :
    MeasureTheory.volume {p : Point2 | baryCoord T 1 p = c} = 0 := by
  let q₁ : Point2 := (1 - c) • T.v₁ + c • T.v₂
  let q₂ : Point2 := q₁ + (T.v₃ - T.v₁)
  refine MeasureTheory.measure_mono_null (fun p (hp : baryCoord T 1 p = c) => ?_)
    (volume_affineSpan_pair_eq_zero q₁ q₂)
  have hrec : AffineMap.lineMap q₁ q₂ (baryCoord T 2 p) = p := by
    have hsum : baryCoord T 0 p = 1 - c - baryCoord T 2 p := by
      linarith [baryCoord_sum_one T p]
    rw [AffineMap.lineMap_apply_module]
    conv_rhs => rw [← baryCoord_reconstruct T p, hsum, hp]
    simp only [q₁, q₂]
    module
  rw [← hrec]
  exact AffineMap.lineMap_mem (baryCoord T 2 p)
    (subset_affineSpan ℝ _ (Set.mem_insert q₁ {q₂}))
    (subset_affineSpan ℝ _ (Set.mem_insert_of_mem q₁ (Set.mem_singleton q₂)))

private theorem volume_baryCoord2_eq_zero (T : Triangle2) (c : ℝ) :
    MeasureTheory.volume {p : Point2 | baryCoord T 2 p = c} = 0 := by
  let q₁ : Point2 := (1 - c) • T.v₁ + c • T.v₃
  let q₂ : Point2 := q₁ + (T.v₂ - T.v₁)
  refine MeasureTheory.measure_mono_null (fun p (hp : baryCoord T 2 p = c) => ?_)
    (volume_affineSpan_pair_eq_zero q₁ q₂)
  have hrec : AffineMap.lineMap q₁ q₂ (baryCoord T 1 p) = p := by
    have hsum : baryCoord T 0 p = 1 - baryCoord T 1 p - c := by
      linarith [baryCoord_sum_one T p]
    rw [AffineMap.lineMap_apply_module]
    conv_rhs => rw [← baryCoord_reconstruct T p, hsum, hp]
    simp only [q₁, q₂]
    module
  rw [← hrec]
  exact AffineMap.lineMap_mem (baryCoord T 1 p)
    (subset_affineSpan ℝ _ (Set.mem_insert q₁ {q₂}))
    (subset_affineSpan ℝ _ (Set.mem_insert_of_mem q₁ (Set.mem_singleton q₂)))

private theorem volume_baryCoord12_eq_zero (T : Triangle2) (c : ℝ) :
    MeasureTheory.volume {p : Point2 | baryCoord T 1 p + baryCoord T 2 p = c} = 0 := by
  let q₁ : Point2 := (1 - c) • T.v₁ + c • T.v₂
  let q₂ : Point2 := q₁ + (T.v₃ - T.v₂)
  refine MeasureTheory.measure_mono_null
    (fun p (hp : baryCoord T 1 p + baryCoord T 2 p = c) => ?_)
    (volume_affineSpan_pair_eq_zero q₁ q₂)
  have hrec : AffineMap.lineMap q₁ q₂ (baryCoord T 2 p) = p := by
    have hsum : baryCoord T 0 p = 1 - c := by linarith [baryCoord_sum_one T p]
    have hb1 : baryCoord T 1 p = c - baryCoord T 2 p := by linarith
    rw [AffineMap.lineMap_apply_module]
    conv_rhs => rw [← baryCoord_reconstruct T p, hsum, hb1]
    simp only [q₁, q₂]
    module
  rw [← hrec]
  exact AffineMap.lineMap_mem (baryCoord T 2 p)
    (subset_affineSpan ℝ _ (Set.mem_insert q₁ {q₂}))
    (subset_affineSpan ℝ _ (Set.mem_insert_of_mem q₁ (Set.mem_singleton q₂)))

/-- Distinct subtriangles of the uniform $(m + 1)$-grid triangulation `gridSubVerts T m` intersect
in a set of Lebesgue measure zero. -/
theorem gridSubVerts_pairwise_inter_volume_zero (T : Triangle2) (m : ℕ) (n s : GridSubIdx m)
    (hns : n ≠ s) :
    MeasureTheory.volume
      (convexHull ℝ (Set.range (gridSubVerts T m n)) ∩
        convexHull ℝ (Set.range (gridSubVerts T m s))) = 0 := by
  let N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN : N ≠ 0 := by positivity
  by_cases ha : (gridCell n).1 ≠ (gridCell s).1
  · rcases lt_or_gt_of_ne ha with hlt | hlt
    · refine MeasureTheory.measure_mono_null (fun p hp => ?_)
        (volume_baryCoord1_eq_zero T (((gridCell s).1 : ℝ) / N))
      have hn := gridSubDomain_subset_gridBox T n hp.1
      have hs := gridSubDomain_subset_gridBox T s hp.2
      have hle : ((gridCell n).1 : ℝ) + 1 ≤ ((gridCell s).1 : ℝ) := by exact_mod_cast hlt
      change baryCoord T 1 p = ((gridCell s).1 : ℝ) / N
      rw [eq_div_iff hN]; linarith [hn.2.1, hs.1]
    · refine MeasureTheory.measure_mono_null (fun p hp => ?_)
        (volume_baryCoord1_eq_zero T (((gridCell n).1 : ℝ) / N))
      have hn := gridSubDomain_subset_gridBox T n hp.1
      have hs := gridSubDomain_subset_gridBox T s hp.2
      have hle : ((gridCell s).1 : ℝ) + 1 ≤ ((gridCell n).1 : ℝ) := by exact_mod_cast hlt
      change baryCoord T 1 p = ((gridCell n).1 : ℝ) / N
      rw [eq_div_iff hN]; linarith [hs.2.1, hn.1]
  · by_cases hb : (gridCell n).2 ≠ (gridCell s).2
    · rcases lt_or_gt_of_ne hb with hlt | hlt
      · refine MeasureTheory.measure_mono_null (fun p hp => ?_)
          (volume_baryCoord2_eq_zero T (((gridCell s).2 : ℝ) / N))
        have hn := gridSubDomain_subset_gridBox T n hp.1
        have hs := gridSubDomain_subset_gridBox T s hp.2
        have hle : ((gridCell n).2 : ℝ) + 1 ≤ ((gridCell s).2 : ℝ) := by exact_mod_cast hlt
        change baryCoord T 2 p = ((gridCell s).2 : ℝ) / N
        rw [eq_div_iff hN]; linarith [hn.2.2.2.1, hs.2.2.1]
      · refine MeasureTheory.measure_mono_null (fun p hp => ?_)
          (volume_baryCoord2_eq_zero T (((gridCell n).2 : ℝ) / N))
        have hn := gridSubDomain_subset_gridBox T n hp.1
        have hs := gridSubDomain_subset_gridBox T s hp.2
        have hle : ((gridCell s).2 : ℝ) + 1 ≤ ((gridCell n).2 : ℝ) := by exact_mod_cast hlt
        change baryCoord T 2 p = ((gridCell n).2 : ℝ) / N
        rw [eq_div_iff hN]; linarith [hs.2.2.2.1, hn.2.2.1]
    · push Not at ha hb
      have hdiag : (gridDiagLow n : ℝ) + 1 = (gridDiagLow s : ℝ) ∨
          (gridDiagLow s : ℝ) + 1 = (gridDiagLow n : ℝ) := by
        rcases n with ⟨⟨a₁, b₁⟩, h₁⟩ | ⟨⟨a₁, b₁⟩, h₁⟩ <;>
          rcases s with ⟨⟨a₂, b₂⟩, h₂⟩ | ⟨⟨a₂, b₂⟩, h₂⟩ <;>
          simp only [gridCell_inl, gridCell_inr, gridDiagLow_inl, gridDiagLow_inr] at ha hb ⊢
        · exfalso; apply hns; congr 1; ext <;> simp [ha, hb]
        · left; push_cast; linarith [show (a₁ : ℝ) = a₂ by exact_mod_cast ha,
            show (b₁ : ℝ) = b₂ by exact_mod_cast hb]
        · right; push_cast; linarith [show (a₁ : ℝ) = a₂ by exact_mod_cast ha,
            show (b₁ : ℝ) = b₂ by exact_mod_cast hb]
        · exfalso; apply hns; congr 1; ext <;> simp [ha, hb]
      rcases hdiag with h | h
      · refine MeasureTheory.measure_mono_null (fun p hp => ?_)
          (volume_baryCoord12_eq_zero T ((gridDiagLow s : ℝ) / N))
        have hn := gridSubDomain_subset_gridBox T n hp.1
        have hs := gridSubDomain_subset_gridBox T s hp.2
        change baryCoord T 1 p + baryCoord T 2 p = (gridDiagLow s : ℝ) / N
        rw [eq_div_iff hN]; linarith [hn.2.2.2.2.2, hs.2.2.2.2.1]
      · refine MeasureTheory.measure_mono_null (fun p hp => ?_)
          (volume_baryCoord12_eq_zero T ((gridDiagLow n : ℝ) / N))
        have hn := gridSubDomain_subset_gridBox T n hp.1
        have hs := gridSubDomain_subset_gridBox T s hp.2
        change baryCoord T 1 p + baryCoord T 2 p = (gridDiagLow n : ℝ) / N
        rw [eq_div_iff hN]; linarith [hs.2.2.2.2.2, hn.2.2.2.2.1]

private theorem continuous_baryCoord (T : Triangle2) (j : Fin 3) : Continuous (baryCoord T j) := by
  have h : (baryCoord T j : Point2 → ℝ) = T.affineBasis.coord j :=
    funext (baryCoord_eq_simplex_coord T j)
  rw [h]
  exact (T.affineBasis.coord j).continuous_of_finiteDimensional

private theorem continuous_strictBubbleHeight : Continuous strictBubbleHeight := by
  have hfn : strictBubbleHeight = fun q =>
      4 * (baryCoord strictTriangle 0 q * baryCoord strictTriangle 1 q +
        baryCoord strictTriangle 1 q * baryCoord strictTriangle 2 q +
        baryCoord strictTriangle 2 q * baryCoord strictTriangle 0 q) :=
    funext strictBubbleHeight_def
  rw [hfn]
  have hc0 := continuous_baryCoord strictTriangle 0
  have hc1 := continuous_baryCoord strictTriangle 1
  have hc2 := continuous_baryCoord strictTriangle 2
  exact Continuous.mul continuous_const
    (Continuous.add (Continuous.add (Continuous.mul hc0 hc1) (Continuous.mul hc1 hc2))
      (Continuous.mul hc2 hc0))

/-- Continuous restriction of `strictBubbleHeight` to `strictTriangle.domain`. -/
noncomputable def strictBubbleHeightMap : C(strictTriangle.domain, ℝ) where
  toFun p := strictBubbleHeight p.1
  continuous_toFun := continuous_strictBubbleHeight.comp continuous_subtype_val

/-- Refining $(m + 1)$-grid `TriangulationIFSData` on `strictTriangle` sampling
`strictBubbleHeightMap` with constant vertical scaling $\alpha_{n7} = 1 / 2$ (violating scaling
decay). -/
@[expose] noncomputable def constAlphaGridIFS (m : ℕ) : TriangulationIFSData where
  base := strictTriangle
  zBase j := strictBubbleHeightMap ⟨strictTriangle.vertex j, strictTriangle.vertex_mem_domain j⟩
  ι := GridSubIdx m
  nonempty := ⟨Sum.inl ⟨(0, 0), by simp⟩⟩
  subVerts := gridSubVerts strictTriangle m
  subVerts_nondeg := gridSubVerts_nondeg strictTriangle m
  subVerts_mem_domain := gridSubVerts_mem_domain strictTriangle m
  zSub n j := strictBubbleHeightMap
    ⟨gridSubVerts strictTriangle m n j, gridSubVerts_mem_domain strictTriangle m n j⟩
  zSub_consistent := fun _ _ _ _ h => congrArg strictBubbleHeightMap (Subtype.ext h)
  zSub_base_consistent := fun _ _ _ h => congrArg strictBubbleHeightMap (Subtype.ext h)
  alpha7 := fun _ => 1 / 2
  abs_alpha7_lt_one := fun _ => by norm_num
  cover_domain := gridSubVerts_cover strictTriangle m

/-- `constAlphaGridIFS m` satisfies `ValidTriangulation` for every $m$. -/
theorem constAlphaGridIFS_valid (m : ℕ) : (constAlphaGridIFS m).ValidTriangulation :=
  TriangulationIFSData.ValidTriangulation.of_const_alpha7 _
    (gridSubVerts_valid_geom strictTriangle m) (fun _ _ => rfl)

/-- **Theorem 6.1 Counterexample** (`main.tex`, Section 6, lines 499–531):
Leaving the vertical scaling factors unconstrained (constant $\alpha_{n7} = 1/2$ across refinements)
causes $\iint_D g_m$ to converge to $2 \iint_D f > \iint_D f$ rather than $\iint_D f$ for
$f = \mathrm{strictBubbleHeightMap}$, showing that the scaling-decay hypothesis `halpha_le` in
`double_integral_tendsto` is essential. -/
theorem erratum4_theorem6_1_unconstrained_alpha7_counterexample :
    let fExt : Point2 → ℝ := fun p => by
      classical
      exact if hp : p ∈ strictTriangle.domain then strictBubbleHeightMap ⟨p, hp⟩ else 0
    ¬ Filter.Tendsto
        (fun m => ∫ p in strictTriangle.domain,
          (constAlphaGridIFS m).bfifExt (constAlphaGridIFS_valid m) p)
        Filter.atTop (nhds (∫ p in strictTriangle.domain, fExt p)) := by
  classical
  intro fExt htend
  have hfExt_eq : ∀ p (hp : p ∈ strictTriangle.domain), fExt p = strictBubbleHeightMap ⟨p, hp⟩ :=
    fun p hp => by dsimp [fExt]; split_ifs; rfl
  have hfExt_out : ∀ p, p ∉ strictTriangle.domain → fExt p = 0 := fun p hp => by
    dsimp [fExt]; split_ifs; rfl
  have hint_f : MeasureTheory.IntegrableOn fExt strictTriangle.domain := by
    refine ContinuousOn.integrableOn_compact strictTriangle.isCompact_domain ?_
    rw [continuousOn_iff_continuous_domRestrict]
    convert strictBubbleHeightMap.continuous using 1
    ext p; exact hfExt_eq p.1 p.2
  have hI_pos : 0 < ∫ p in strictTriangle.domain, fExt p := by
    have hc_val : strictBubbleHeight strictTriangle.centroid = 4 / 3 := by
      have hb : ∀ j : Fin 3, baryCoord strictTriangle j strictTriangle.centroid = 1 / 3 := by
        intro j
        have hcomb : strictTriangle.centroid =
            ((1 : ℝ) / 3) • strictTriangle.vertex 0 + ((2 : ℝ) / 3) •
              (((1 : ℝ) / 2) • strictTriangle.vertex 1 +
                ((1 : ℝ) / 2) • strictTriangle.vertex 2) := by
          rw [Triangle2.centroid_def, Triangle2.vertex_zero, Triangle2.vertex_one,
            Triangle2.vertex_two]
          module
        rw [hcomb, baryCoord_combo strictTriangle j (by norm_num),
          baryCoord_combo strictTriangle j (by norm_num), baryCoord_apply_vertex,
          baryCoord_apply_vertex, baryCoord_apply_vertex]
        fin_cases j <;> norm_num
      rw [strictBubbleHeight_def]; simp [hb]; norm_num
    obtain ⟨U₀, hU₀_pos, hU₀_val⟩ :=
      Metric.isOpen_iff.mp
        (isOpen_lt (continuous_const : Continuous fun _ : Point2 => (2 / 3 : ℝ))
          continuous_strictBubbleHeight)
        strictTriangle.centroid
        (by change (2 / 3 : ℝ) < strictBubbleHeight strictTriangle.centroid; linarith)
    let U₁ : Set Point2 := ⋂ j : Fin 3, (strictTriangle.affineBasis.coord j) ⁻¹' Set.Ioi 0
    have hU₁_open : IsOpen U₁ := isOpen_iInter_of_finite fun j =>
      isOpen_Ioi.preimage (strictTriangle.affineBasis.coord j).continuous_of_finiteDimensional
    have hcU₁ : strictTriangle.centroid ∈ U₁ := by
      rw [Set.mem_iInter]
      intro j
      change (0 : ℝ) < strictTriangle.affineBasis.coord j strictTriangle.centroid
      rw [← baryCoord_eq_simplex_coord]
      have hcomb : strictTriangle.centroid =
          ((1 : ℝ) / 3) • strictTriangle.vertex 0 + ((2 : ℝ) / 3) •
            (((1 : ℝ) / 2) • strictTriangle.vertex 1 +
              ((1 : ℝ) / 2) • strictTriangle.vertex 2) := by
        rw [Triangle2.centroid_def, Triangle2.vertex_zero, Triangle2.vertex_one,
          Triangle2.vertex_two]
        module
      rw [hcomb, baryCoord_combo strictTriangle j (by norm_num),
        baryCoord_combo strictTriangle j (by norm_num), baryCoord_apply_vertex,
        baryCoord_apply_vertex, baryCoord_apply_vertex]
      fin_cases j <;> norm_num
    have hU₁_sub : U₁ ⊆ strictTriangle.domain := by
      intro p hp
      have hw : ∀ j : Fin 3, 0 < baryCoord strictTriangle j p := fun j => by
        rw [baryCoord_eq_simplex_coord]; exact Set.mem_iInter.mp hp j
      have h12 : 0 < baryCoord strictTriangle 1 p + baryCoord strictTriangle 2 p :=
        add_pos (hw 1) (hw 2)
      have hsum := baryCoord_sum_one strictTriangle p
      let q : Point2 :=
        (baryCoord strictTriangle 1 p /
          (baryCoord strictTriangle 1 p + baryCoord strictTriangle 2 p)) • strictTriangle.v₂ +
        (baryCoord strictTriangle 2 p /
          (baryCoord strictTriangle 1 p + baryCoord strictTriangle 2 p)) • strictTriangle.v₃
      have hq : q ∈ strictTriangle.domain :=
        (convex_convexHull ℝ _) (strictTriangle.vertex_mem_domain 1)
          (strictTriangle.vertex_mem_domain 2)
          (div_nonneg (hw 1).le h12.le) (div_nonneg (hw 2).le h12.le)
          (by rw [← add_div, div_self h12.ne'])
      have hrec : baryCoord strictTriangle 0 p • strictTriangle.v₁ +
          (baryCoord strictTriangle 1 p + baryCoord strictTriangle 2 p) • q = p := by
        dsimp only [q]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12.ne',
          mul_div_cancel₀ _ h12.ne', ← add_assoc]; exact baryCoord_reconstruct strictTriangle p
      rw [← hrec]
      exact (convex_convexHull ℝ _) (strictTriangle.vertex_mem_domain 0) hq (hw 0).le h12.le
        (by linarith)
    let V : Set Point2 := Metric.ball strictTriangle.centroid U₀ ∩ U₁
    have hV_open : IsOpen V := Metric.isOpen_ball.inter hU₁_open
    have hV_ne : V.Nonempty := ⟨strictTriangle.centroid, Metric.mem_ball_self hU₀_pos, hcU₁⟩
    have hV_sub : V ⊆ strictTriangle.domain := fun _ hp => hU₁_sub hp.2
    have hfExt_nonneg : ∀ p ∈ strictTriangle.domain, 0 ≤ fExt p := fun p hp => by
      rw [hfExt_eq p hp]
      change 0 ≤ strictBubbleHeight p
      rw [strictBubbleHeight_def]
      have b0 := baryCoord_nonneg_of_mem_domain strictTriangle hp 0
      have b1 := baryCoord_nonneg_of_mem_domain strictTriangle hp 1
      have b2 := baryCoord_nonneg_of_mem_domain strictTriangle hp 2
      positivity
    have hV_pos : 0 < MeasureTheory.volume V := hV_open.measure_pos MeasureTheory.volume hV_ne
    have hV_fin : MeasureTheory.volume V < ⊤ :=
      lt_of_le_of_lt (MeasureTheory.measure_mono hV_sub)
        strictTriangle.isCompact_domain.measure_lt_top
    have hint_V : MeasureTheory.IntegrableOn fExt V := hint_f.mono_set hV_sub
    have hsub_int : ∫ p in V, fExt p ≤ ∫ p in strictTriangle.domain, fExt p :=
      MeasureTheory.setIntegral_mono_set hint_f
        (MeasureTheory.ae_of_all _ fun p => by
          by_cases h : p ∈ strictTriangle.domain
          · exact hfExt_nonneg p h
          · simp only [Pi.zero_apply, hfExt_out p h, le_rfl])
        (Filter.Eventually.of_forall hV_sub)
    have hconst_int : ∫ _ in V, (2 / 3 : ℝ) ≤ ∫ p in V, fExt p := by
      refine MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const hV_fin.ne) hint_V hV_open.measurableSet fun p hp => ?_
      have hpD : p ∈ strictTriangle.domain := hV_sub hp
      rw [hfExt_eq p hpD]
      exact le_of_lt (hU₀_val hp.1)
    have hpos_const : 0 < ∫ _ in V, (2 / 3 : ℝ) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      exact mul_pos (ENNReal.toReal_pos hV_pos.ne' hV_fin.ne) (by norm_num)
    linarith
  have hw_tendsto : Filter.Tendsto
      (fun m => strictBubbleHeightMap.modulusOfContinuity (gridMeshBound strictTriangle m))
      Filter.atTop (nhds 0) :=
    strictBubbleHeightMap.tendsto_modulusOfContinuity_nhdsWithin_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
          (Filter.tendsto_add_atTop_nat 1)))
        (Filter.Eventually.of_forall (gridMeshBound_pos strictTriangle)))
  let volD : ℝ := (MeasureTheory.volume strictTriangle.domain).toReal
  have hev_w : ∀ᶠ m in Filter.atTop,
      strictBubbleHeightMap.modulusOfContinuity (gridMeshBound strictTriangle m) * volD ≤
        (1 / 4 : ℝ) * ∫ p in strictTriangle.domain, fExt p := by
    have hmul : Filter.Tendsto
        (fun m => strictBubbleHeightMap.modulusOfContinuity (gridMeshBound strictTriangle m) * volD)
        Filter.atTop (nhds (0 * volD)) := hw_tendsto.mul_const volD
    rw [zero_mul] at hmul
    exact (hmul.eventually (gt_mem_nhds (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hI_pos))).mono
      fun _ h => le_of_lt h
  have hlower : ∀ᶠ m in Filter.atTop,
      (3 / 2 : ℝ) * (∫ p in strictTriangle.domain, fExt p) ≤
        ∫ p in strictTriangle.domain,
          (constAlphaGridIFS m).bfifExt (constAlphaGridIFS_valid m) p := by
    filter_upwards [hev_w] with m hm
    have hdisj : ∀ n s : (constAlphaGridIFS m).ι, n ≠ s →
        MeasureTheory.volume
          ((constAlphaGridIFS m).subDomain n ∩ (constAlphaGridIFS m).subDomain s) = 0 :=
      fun n s hns => gridSubVerts_pairwise_inter_volume_zero strictTriangle m n s hns
    have hform :=
      (constAlphaGridIFS m).bfif_double_integral_formula (constAlphaGridIFS_valid m) hdisj
    have hbase_dom : (constAlphaGridIFS m).base.domain = strictTriangle.domain := rfl
    rw [hbase_dom] at hform
    have hsum1 :
        ∑ n : (constAlphaGridIFS m).ι, |((constAlphaGridIFS m).baseLinearMatrix n).det| = 1 :=
      (constAlphaGridIFS m).sum_abs_det_baseLinearMatrix_eq_one hdisj
    have hA_eq : (∑ n : (constAlphaGridIFS m).ι, (constAlphaGridIFS m).alpha7 n *
        |((constAlphaGridIFS m).baseLinearMatrix n).det|) = 1 / 2 := by
      have hcongr : (∑ n : (constAlphaGridIFS m).ι, (constAlphaGridIFS m).alpha7 n *
          |((constAlphaGridIFS m).baseLinearMatrix n).det|) =
          (1 / 2 : ℝ) *
            ∑ n : (constAlphaGridIFS m).ι, |((constAlphaGridIFS m).baseLinearMatrix n).det| := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => rfl
      rw [hcongr, hsum1, mul_one]
    have hbase0 : (constAlphaGridIFS m).basePlane = 0 := by
      ext p
      rw [(constAlphaGridIFS m).basePlane_eq_bary_sum p]
      have hz0 : ∀ j : Fin 3, (constAlphaGridIFS m).zBase j = 0 :=
        fun j => strictBubbleHeight_vertex j
      simp [hz0]
    have hB_eq :
        (∑ n : (constAlphaGridIFS m).ι, |((constAlphaGridIFS m).baseLinearMatrix n).det| *
          ∫ u in (constAlphaGridIFS m).base.domain, (constAlphaGridIFS m).planarPart n u) =
        ∑ n : (constAlphaGridIFS m).ι,
          ∫ p in (constAlphaGridIFS m).subDomain n, (constAlphaGridIFS m).subPlane n p := by
      refine Finset.sum_congr rfl fun n _ => ?_
      have hpl : ∀ u, (constAlphaGridIFS m).planarPart n u =
          (constAlphaGridIFS m).subPlane n ((constAlphaGridIFS m).baseAffineMap n u) := fun u => by
        rw [(constAlphaGridIFS m).planarPart_eq_subPlane_sub_basePlane n u, hbase0]
        simp
      rw [MeasureTheory.setIntegral_congr_fun
        ((constAlphaGridIFS m).base.isCompact_domain.measurableSet) (fun u _ => hpl u)]
      exact ((constAlphaGridIFS m).setIntegral_subDomain_comp_baseAffineMap n
        ((constAlphaGridIFS m).subPlane n)).symm
    have hsub_ge : ∀ n : (constAlphaGridIFS m).ι,
        ∫ p in (constAlphaGridIFS m).subDomain n,
          (fExt p - strictBubbleHeightMap.modulusOfContinuity (gridMeshBound strictTriangle m)) ≤
        ∫ p in (constAlphaGridIFS m).subDomain n, (constAlphaGridIFS m).subPlane n p := by
      intro n
      have hint_sub : MeasureTheory.IntegrableOn fExt ((constAlphaGridIFS m).subDomain n) :=
        hint_f.mono_set (fun p hp =>
          (constAlphaGridIFS m).cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩)
      have hfin_sub : MeasureTheory.volume ((constAlphaGridIFS m).subDomain n) < ⊤ :=
        ((constAlphaGridIFS m).isCompact_subDomain n).measure_lt_top
      refine MeasureTheory.setIntegral_mono_on
        (hint_sub.sub (MeasureTheory.integrableOn_const hfin_sub.ne))
        (((constAlphaGridIFS m).subPlane n).continuous_of_finiteDimensional
          |>.continuousOn.integrableOn_compact ((constAlphaGridIFS m).isCompact_subDomain n))
        ((constAlphaGridIFS m).isCompact_subDomain n).measurableSet fun p hp => ?_
      have hpD : p ∈ strictTriangle.domain :=
        (constAlphaGridIFS m).cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩
      have herr := (constAlphaGridIFS m).subPlane_approx_error_bary_le strictBubbleHeightMap
        (fun _ _ => rfl)
        (fun k p q => gridTriangulationIFS_mesh_le strictTriangle strictBubbleHeightMap m k p q)
        n hp
      change |strictBubbleHeightMap ⟨p, hpD⟩ - (constAlphaGridIFS m).subPlane n p| ≤
        strictBubbleHeightMap.modulusOfContinuity (gridMeshBound strictTriangle m) at herr
      rw [hfExt_eq p hpD]
      linarith [(abs_le.mp herr).2]
    have hcov_fin : (⋃ n ∈ (Finset.univ : Finset (constAlphaGridIFS m).ι),
        (constAlphaGridIFS m).subDomain n) = strictTriangle.domain := by
      have hc := (constAlphaGridIFS m).cover_domain
      change strictTriangle.domain = ⋃ n, (constAlphaGridIFS m).subDomain n at hc
      rw [hc]; ext p; simp
    have hsum_parts : ∀ g : Point2 → ℝ, MeasureTheory.IntegrableOn g strictTriangle.domain →
        (∑ n : (constAlphaGridIFS m).ι, ∫ p in (constAlphaGridIFS m).subDomain n, g p) =
          ∫ p in strictTriangle.domain, g p := by
      intro g hg
      have hpart : ∀ n, MeasureTheory.IntegrableOn g ((constAlphaGridIFS m).subDomain n) :=
        fun n => hg.mono_set
          (fun p hp => (constAlphaGridIFS m).cover_domain ▸ Set.mem_iUnion.mpr ⟨n, hp⟩)
      have hind : ∀ s : Finset (constAlphaGridIFS m).ι,
          (∫ p in ⋃ n ∈ s, (constAlphaGridIFS m).subDomain n, g p) =
            ∑ n ∈ s, ∫ p in (constAlphaGridIFS m).subDomain n, g p := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih]
          refine MeasureTheory.setIntegral_union₀ ?_
            (Finset.measurableSet_biUnion s fun n _ =>
              ((constAlphaGridIFS m).isCompact_subDomain n).measurableSet).nullMeasurableSet
            (hpart a) (MeasureTheory.integrableOn_finset_iUnion.mpr fun n _ => hpart n)
          change MeasureTheory.volume
            ((constAlphaGridIFS m).subDomain a ∩
              ⋃ n ∈ s, (constAlphaGridIFS m).subDomain n) = 0
          rw [Set.inter_iUnion₂]
          exact (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet s)).mpr
            fun n hn => hdisj a n (ne_of_mem_of_not_mem hn ha).symm
      rw [← hcov_fin, hind Finset.univ]
    let cFn : Point2 → ℝ := fun _ =>
      strictBubbleHeightMap.modulusOfContinuity (gridMeshBound strictTriangle m)
    have hconst_int : MeasureTheory.IntegrableOn cFn strictTriangle.domain :=
      MeasureTheory.integrableOn_const strictTriangle.isCompact_domain.measure_lt_top.ne
    have hB_ge : (∫ p in strictTriangle.domain, fExt p) -
          strictBubbleHeightMap.modulusOfContinuity (gridMeshBound strictTriangle m) * volD ≤
        ∑ n : (constAlphaGridIFS m).ι,
          ∫ p in (constAlphaGridIFS m).subDomain n, (constAlphaGridIFS m).subPlane n p := by
      have hsub_sum : (∑ n : (constAlphaGridIFS m).ι,
          ∫ p in (constAlphaGridIFS m).subDomain n, (fExt p - cFn p)) ≤
          ∑ n : (constAlphaGridIFS m).ι,
            ∫ p in (constAlphaGridIFS m).subDomain n, (constAlphaGridIFS m).subPlane n p :=
        Finset.sum_le_sum fun n _ => hsub_ge n
      have hvol : MeasureTheory.volume.real strictTriangle.domain = volD := rfl
      have hlhs : (∑ n : (constAlphaGridIFS m).ι,
          ∫ p in (constAlphaGridIFS m).subDomain n, (fExt p - cFn p)) =
          (∫ p in strictTriangle.domain, fExt p) -
            strictBubbleHeightMap.modulusOfContinuity (gridMeshBound strictTriangle m) * volD := by
        rw [hsum_parts (fun p => fExt p - cFn p) (hint_f.sub hconst_int),
          MeasureTheory.integral_sub hint_f hconst_int, MeasureTheory.setIntegral_const,
          smul_eq_mul, hvol, mul_comm volD]
      linarith
    have hB_ge' : (3 / 4 : ℝ) * (∫ p in strictTriangle.domain, fExt p) ≤
        ∑ n : (constAlphaGridIFS m).ι, |((constAlphaGridIFS m).baseLinearMatrix n).det| *
          ∫ u in (constAlphaGridIFS m).base.domain, (constAlphaGridIFS m).planarPart n u := by
      rw [hB_eq]; linarith
    rw [hbase_dom] at hB_ge'
    rw [hform, hA_eq]
    have hdiv : ∀ x : ℝ, x / (1 - 1 / 2) = 2 * x := fun x => by ring
    change (3 / 2 : ℝ) * (∫ p in strictTriangle.domain, fExt p) ≤
      (∑ n : (constAlphaGridIFS m).ι, |((constAlphaGridIFS m).baseLinearMatrix n).det| *
        ∫ u in strictTriangle.domain, (constAlphaGridIFS m).planarPart n u) / (1 - 1 / 2)
    rw [hdiv]
    linarith
  have hev_lt : ∀ᶠ m in Filter.atTop,
      ∫ p in strictTriangle.domain, (constAlphaGridIFS m).bfifExt (constAlphaGridIFS_valid m) p <
        (5 / 4 : ℝ) * ∫ p in strictTriangle.domain, fExt p :=
    htend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm1, hm2⟩ := (hlower.and hev_lt).exists
  linarith

end Theorem61Counterexample

section LeastSquaresConvergenceWitness

/-- Unit right triangle $\mathrm{conv}\{(0, 0), (1, 0), (0, 1)\}$ for the least-squares
Theorem 6.1 witness. -/
@[expose] noncomputable def lsBaseTriangle : Triangle2 where
  v₁ := mkPoint2 0 0
  v₂ := mkPoint2 1 0
  v₃ := mkPoint2 0 1
  area_ne_zero := by
    simp only [twiceSignedArea_def, xCoord_mkPoint2, yCoord_mkPoint2]
    norm_num

/-- Non-affine quadratic test function $f(x, y) = x^2 + y^2$ on $\mathbb{R}^2$. -/
@[expose] def lsTestFun (p : Point2) : ℝ := xCoord p ^ 2 + yCoord p ^ 2

/-- Continuous restriction of `lsTestFun` to `lsBaseTriangle.domain`. -/
noncomputable def lsTestMap : C(lsBaseTriangle.domain, ℝ) where
  toFun p := lsTestFun p.1
  continuous_toFun :=
    ((continuous_xCoord'.pow 2).add (continuous_yCoord'.pow 2)).comp continuous_subtype_val

/-- Uniform $(m + 2)$-grid `TriangulationIFSData` for `lsBaseTriangle` and `lsTestMap` with zero
vertical scaling $\alpha_{n7} = 0$, matching vertex least-squares scaling. -/
@[expose] noncomputable def lsGridIFS (m : ℕ) : TriangulationIFSData where
  base := lsBaseTriangle
  zBase j := lsTestMap ⟨lsBaseTriangle.vertex j, lsBaseTriangle.vertex_mem_domain j⟩
  ι := GridSubIdx (m + 1)
  nonempty := ⟨Sum.inl ⟨(0, 0), by simp⟩⟩
  subVerts := gridSubVerts lsBaseTriangle (m + 1)
  subVerts_nondeg := gridSubVerts_nondeg lsBaseTriangle (m + 1)
  subVerts_mem_domain := gridSubVerts_mem_domain lsBaseTriangle (m + 1)
  zSub n j := lsTestMap ⟨gridSubVerts lsBaseTriangle (m + 1) n j,
    gridSubVerts_mem_domain lsBaseTriangle (m + 1) n j⟩
  zSub_consistent := fun _ _ _ _ h => congrArg lsTestMap (Subtype.ext h)
  zSub_base_consistent := fun _ _ _ h => congrArg lsTestMap (Subtype.ext h)
  alpha7 := fun _ => 0
  abs_alpha7_lt_one := fun _ => by norm_num
  cover_domain := gridSubVerts_cover lsBaseTriangle (m + 1)

/-- `lsGridIFS m` satisfies `ValidTriangulation` for every $m$. -/
theorem lsGridIFS_valid (m : ℕ) : (lsGridIFS m).ValidTriangulation :=
  TriangulationIFSData.ValidTriangulation.of_const_alpha7 _
    (gridSubVerts_valid_geom lsBaseTriangle (m + 1)) (fun _ _ => rfl)

private theorem lsGridIFS_subPlane_eq (m : ℕ) (n : GridSubIdx (m + 1)) (p : Point2) :
    let N : ℝ := ((m + 2 : ℕ) : ℝ)
    let u : ℝ := ((gridCell n).1 : ℝ) / N
    let v : ℝ := ((gridCell n).2 : ℝ) / N
    let h : ℝ := 1 / N
    (lsGridIFS m).subPlane n p =
      (2 * u + h) * xCoord p + (2 * v + h) * yCoord p - (u ^ 2 + v ^ 2 + u * h + v * h) := by
  let N : ℝ := ((m + 2 : ℕ) : ℝ)
  let u : ℝ := ((gridCell n).1 : ℝ) / N
  let v : ℝ := ((gridCell n).2 : ℝ) / N
  let h : ℝ := 1 / N
  have hN : N ≠ 0 := by positivity
  let P : Point2 →ᵃ[ℝ] ℝ :=
    { toFun := fun q =>
        (2 * u + h) * xCoord q + (2 * v + h) * yCoord q - (u ^ 2 + v ^ 2 + u * h + v * h)
      linear :=
        { toFun := fun q => (2 * u + h) * xCoord q + (2 * v + h) * yCoord q
          map_add' := fun a b => by simp [xCoord_def, yCoord_def]; ring
          map_smul' := fun r a => by simp [xCoord_def, yCoord_def]; ring }
      map_vadd' := fun a b => by simp [xCoord_def, yCoord_def]; ring }
  have hgp_xy : ∀ a b : ℕ,
      xCoord (gridPoint lsBaseTriangle (m + 1) a b) = (a : ℝ) / N ∧
      yCoord (gridPoint lsBaseTriangle (m + 1) a b) = (b : ℝ) / N := fun a b => by
    have hgp : gridPoint lsBaseTriangle (m + 1) a b =
        (1 - (a : ℝ) / N - (b : ℝ) / N) • mkPoint2 0 0 +
          ((a : ℝ) / N) • mkPoint2 1 0 + ((b : ℝ) / N) • mkPoint2 0 1 :=
      gridPoint_def _ _ _ _
    constructor
    · simp [hgp, xCoord_def, mkPoint2_def]
    · simp [hgp, yCoord_def, mkPoint2_def]
  have hvert : ∀ j : Fin 3, lsTestFun (gridSubVerts lsBaseTriangle (m + 1) n j) =
      P (gridSubVerts lsBaseTriangle (m + 1) n j) := fun j => by
    have hb := gridVertexCoord_bounds n j
    rw [gridSubVerts_def]
    dsimp [lsTestFun, P]
    rcases hgc : gridVertexCoord (m + 1) n j with ⟨a₀, b₀⟩
    rw [hgc] at hb
    rw [(hgp_xy a₀ b₀).1, (hgp_xy a₀ b₀).2]
    have ha : a₀ = (gridCell n).1 ∨ a₀ = (gridCell n).1 + 1 := by omega
    have hb' : b₀ = (gridCell n).2 ∨ b₀ = (gridCell n).2 + 1 := by omega
    rcases ha with ha | ha <;> rcases hb' with hb' | hb'
    · rw [ha, hb']; dsimp [u, v, h]; ring
    · rw [ha, hb']; dsimp [u, v, h]; push_cast; ring
    · rw [ha, hb']; dsimp [u, v, h]; push_cast; ring
    · rw [ha, hb']; dsimp [u, v, h]; push_cast; ring
  let n₀ : (lsGridIFS m).ι := n
  have hsum : baryCoord ((lsGridIFS m).subTriangle n₀) 0 p +
      baryCoord ((lsGridIFS m).subTriangle n₀) 1 p +
      baryCoord ((lsGridIFS m).subTriangle n₀) 2 p = 1 :=
    baryCoord_sum_one ((lsGridIFS m).subTriangle n₀) p
  have hrec : p =
      baryCoord ((lsGridIFS m).subTriangle n₀) 0 p • (lsGridIFS m).subVerts n₀ 0 +
      baryCoord ((lsGridIFS m).subTriangle n₀) 1 p • (lsGridIFS m).subVerts n₀ 1 +
      baryCoord ((lsGridIFS m).subTriangle n₀) 2 p • (lsGridIFS m).subVerts n₀ 2 :=
    (baryCoord_reconstruct ((lsGridIFS m).subTriangle n₀) p).symm
  have hP_bary : P p =
      baryCoord ((lsGridIFS m).subTriangle n₀) 0 p * P ((lsGridIFS m).subVerts n₀ 0) +
      baryCoord ((lsGridIFS m).subTriangle n₀) 1 p * P ((lsGridIFS m).subVerts n₀ 1) +
      baryCoord ((lsGridIFS m).subTriangle n₀) 2 p * P ((lsGridIFS m).subVerts n₀ 2) := by
    conv_lhs => rw [hrec]
    have hP_lin : ∀ a b c : ℝ, a + b + c = 1 → ∀ x y z : Point2,
        P (a • x + b • y + c • z) = a * P x + b * P y + c * P z := fun a b c hab x y z => by
      dsimp [P]; simp only [xCoord_def, yCoord_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (u ^ 2 + v ^ 2 + u * h + v * h) * hab
    exact hP_lin _ _ _ hsum _ _ _
  have hv0 : (lsGridIFS m).zSub n₀ 0 = P ((lsGridIFS m).subVerts n₀ 0) := hvert 0
  have hv1 : (lsGridIFS m).zSub n₀ 1 = P ((lsGridIFS m).subVerts n₀ 1) := hvert 1
  have hv2 : (lsGridIFS m).zSub n₀ 2 = P ((lsGridIFS m).subVerts n₀ 2) := hvert 2
  change (lsGridIFS m).subPlane n₀ p = P p
  rw [(lsGridIFS m).subPlane_eq_bary_sum n₀ p, hv0, hv1, hv2]
  exact hP_bary.symm

/-- Concrete non-degenerate intended-domain witness for `double_integral_tendsto_of_leastSquares`
(Theorem 6.1 least-squares specialization) on `lsBaseTriangle` and `lsTestMap` ($f(x, y) =
x^2 + y^2$) with $S = 3$ vertex samples per subtriangle, $k' = 1$, and $k_h = 1 / 18 > 0$. -/
theorem leastSquares_double_integral_tendsto_witness :
    let fExt : Point2 → ℝ := fun p => by
      classical
      exact if hp : p ∈ lsBaseTriangle.domain then lsTestMap ⟨p, hp⟩ else 0
    Filter.Tendsto
      (fun m => ∫ p in lsBaseTriangle.domain, (lsGridIFS m).bfifExt (lsGridIFS_valid m) p)
      Filter.atTop (nhds (∫ p in lsBaseTriangle.domain, fExt p)) := by
  let pts : ∀ m : ℕ, (lsGridIFS m).ι → Fin 3 → Point2 :=
    fun m n l => (lsGridIFS m).subVerts n l
  let zVals : ∀ m : ℕ, (lsGridIFS m).ι → Fin 3 → ℝ := fun m n l =>
    lsTestMap ⟨pts m n l, (lsGridIFS m).subVerts_mem_domain n l⟩
  have hδ_tendsto :
      Filter.Tendsto (fun m => gridMeshBound lsBaseTriangle (m + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2))
  have hkh_le : ∀ (m : ℕ) (n : (lsGridIFS m).ι),
      (1 / 18 : ℝ) ≤ Real.sqrt (∑ l : Fin 3,
        (((lsGridIFS m).subPlane n - (lsGridIFS m).basePlane)
          ((lsGridIFS m).baseAffineInv n (pts m n l))) ^ 2) := by
    intro m n
    let n' : GridSubIdx (m + 1) := n
    rw [Fin.sum_univ_three]
    have hinv : ∀ l : Fin 3,
        ((lsGridIFS m).subPlane n - (lsGridIFS m).basePlane)
          ((lsGridIFS m).baseAffineInv n (pts m n l)) =
        (lsGridIFS m).subPlane n (lsBaseTriangle.vertex l) - (lsGridIFS m).zBase l := fun l => by
      change (lsGridIFS m).subPlane n ((lsGridIFS m).baseAffineInv n (pts m n l)) -
        (lsGridIFS m).basePlane ((lsGridIFS m).baseAffineInv n (pts m n l)) = _
      have hbv : (lsGridIFS m).base.vertex l = lsBaseTriangle.vertex l := rfl
      rw [(lsGridIFS m).baseAffineInv_apply_vertex n l, (lsGridIFS m).basePlane_apply_vertex, hbv]
    rw [hinv 0, hinv 1, hinv 2]
    have hzb0 : (lsGridIFS m).zBase 0 = 0 := by
      change lsTestFun lsBaseTriangle.v₁ = 0
      simp [lsTestFun, lsBaseTriangle]
    have hzb1 : (lsGridIFS m).zBase 1 = 1 := by
      change lsTestFun lsBaseTriangle.v₂ = 1
      simp [lsTestFun, lsBaseTriangle]
    have hzb2 : (lsGridIFS m).zBase 2 = 1 := by
      change lsTestFun lsBaseTriangle.v₃ = 1
      simp [lsTestFun, lsBaseTriangle]
    rw [hzb0, hzb1, hzb2, sub_zero]
    have hv1 : lsBaseTriangle.v₁ = mkPoint2 0 0 := rfl
    have hv2 : lsBaseTriangle.v₂ = mkPoint2 1 0 := rfl
    have h0 := lsGridIFS_subPlane_eq m n' (mkPoint2 0 0)
    have h1 := lsGridIFS_subPlane_eq m n' (mkPoint2 1 0)
    dsimp only at h0 h1
    simp only [xCoord_mkPoint2, yCoord_mkPoint2, mul_zero, add_zero, zero_sub, mul_one] at h0 h1
    rw [← hv1, ← Triangle2.vertex_zero] at h0
    rw [← hv2, ← Triangle2.vertex_one] at h1
    change (lsGridIFS m).subPlane n (lsBaseTriangle.vertex 0) = _ at h0
    change (lsGridIFS m).subPlane n (lsBaseTriangle.vertex 1) = _ at h1
    let N : ℝ := ((m + 2 : ℕ) : ℝ)
    let u : ℝ := ((gridCell n').1 : ℝ) / N
    let v : ℝ := ((gridCell n').2 : ℝ) / N
    let h : ℝ := 1 / N
    have hN_ge : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 2 ≤ m + 2)
    have hN_pos : 0 < N := by linarith
    have hu_nonneg : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hv_nonneg : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hh_pos : 0 < h := div_pos one_pos hN_pos
    have hh_le : h ≤ 1 / 2 := by dsimp [h]; rw [div_le_iff₀ hN_pos]; linarith
    have huvh : u + v + h ≤ 1 := by
      have hab : (gridCell n').1 + (gridCell n').2 + 1 ≤ m + 2 := by
        rcases n' with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩ <;>
          simp only [gridCell_inl, gridCell_inr] <;> dsimp at hab <;> omega
      have habR : ((gridCell n').1 : ℝ) + ((gridCell n').2 : ℝ) + 1 ≤ N := by
        dsimp [N]; exact_mod_cast hab
      dsimp [u, v, h]
      rw [← add_div, ← add_div, div_le_one hN_pos]
      exact habR
    have hsq : (1 / 18 : ℝ) ^ 2 ≤
        ((lsGridIFS m).subPlane n (lsBaseTriangle.vertex 0)) ^ 2 +
        ((lsGridIFS m).subPlane n (lsBaseTriangle.vertex 1) - 1) ^ 2 := by
      rw [h0, h1]
      by_cases huv : (1 / 3 : ℝ) ≤ u + v
      · have hd0 : 1 / 18 ≤ u ^ 2 + v ^ 2 + u * h + v * h := by
          have h18 : 1 / 18 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
          nlinarith [mul_nonneg hu_nonneg hh_pos.le, mul_nonneg hv_nonneg hh_pos.le]
        have hd0_sq : (1 / 18 : ℝ) ^ 2 ≤ (-(u ^ 2 + v ^ 2 + u * h + v * h)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (2 * u + h - (u ^ 2 + v ^ 2 + u * h + v * h) - 1)]
      · push Not at huv
        have hd1 : (2 * u + h - (u ^ 2 + v ^ 2 + u * h + v * h) - 1) ≤ -(1 / 9 : ℝ) := by
          nlinarith [sq_nonneg (1 - u)]
        have hd1_sq : (1 / 18 : ℝ) ^ 2 ≤
            (2 * u + h - (u ^ 2 + v ^ 2 + u * h + v * h) - 1) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (-(u ^ 2 + v ^ 2 + u * h + v * h))]
    exact Real.le_sqrt_of_sq_le
      (by nlinarith [sq_nonneg ((lsGridIFS m).subPlane n (lsBaseTriangle.vertex 2) - 1)])
  have halpha_eq : ∀ (m : ℕ) (n : (lsGridIFS m).ι),
      (lsGridIFS m).alpha7 n =
        (lsGridIFS m).subTriangleLeastSquaresAlpha7 n (pts m n) (zVals m n) := by
    intro m n
    rw [TriangulationIFSData.subTriangleLeastSquaresAlpha7_def]
    have hnum : ∑ l : Fin 3,
        (zVals m n l - (lsGridIFS m).subPlane n (pts m n l)) *
          ((lsGridIFS m).subPlane n - (lsGridIFS m).basePlane)
            ((lsGridIFS m).baseAffineInv n (pts m n l)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hpl : (lsGridIFS m).subPlane n (pts m n l) = zVals m n l :=
        (lsGridIFS m).subPlane_apply_vertex n l
      rw [hpl, sub_self, zero_mul]
    rw [hnum, zero_div]
    rfl
  exact double_integral_tendsto_of_leastSquares lsBaseTriangle lsTestMap lsGridIFS (fun _ => rfl)
    lsGridIFS_valid (fun _ _ _ => rfl) (fun m => gridMeshBound lsBaseTriangle (m + 1))
    (fun m => gridMeshBound_pos lsBaseTriangle (m + 1)) hδ_tendsto
    (fun m n p q => gridTriangulationIFS_mesh_le lsBaseTriangle lsTestMap (m + 1) n p q)
    (by norm_num : 1 ≤ 3) pts (fun m n l => subset_convexHull ℝ _ ⟨l, rfl⟩) zVals
    (fun _ _ _ => rfl) zero_le_one (by norm_num : (0 : ℝ) < 1 / 18)
    (fun m n p hp => by
      rw [mul_one]
      exact (lsGridIFS m).subPlane_approx_error_bary_le lsTestMap (fun _ _ => rfl)
        (fun k a b => gridTriangulationIFS_mesh_le lsBaseTriangle lsTestMap (m + 1) k a b) n hp)
    hkh_le halpha_eq

end LeastSquaresConvergenceWitness

end

end Papers.arxiv_2210_06435
