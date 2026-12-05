module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.Defs
public import Papers.arxiv_2206_02396.RealRAM
public import Papers.arxiv_2206_02396.VisibilityGeom
public import Papers.arxiv_2206_02396.VisibilityIntervals

import Papers.arxiv_2206_02396.Diameter
import Papers.arxiv_2206_02396.ExactTriangle
import Papers.arxiv_2206_02396.FPTASArea
import Papers.arxiv_2206_02396.FPTASPerimeter
import Papers.arxiv_2206_02396.TerrainLemmas
import Papers.arxiv_2206_02396.Visibility

/-!
# Non-Degenerate Witnesses and Ground Instantiations

This module provides concrete, non-degenerate ground witnesses for the 1.5D terrain definitions
and headline theorems of Vahideh Keikha, *"Large $k$-gons in a 1.5D Terrain"* (`arXiv:2206.02396`):

## Main definitions

* `Papers.arxiv_2206_02396.reflexValleyTerrain`: a 7-vertex non-convex 1.5D terrain with two
  reflex valleys (`(0, 3) - (1, 1) - (2, 3) - (3, 1) - (4, 3)` above base `[0, 4] × {0}`).
* `Papers.arxiv_2206_02396.rectTerrain`: a 4-vertex rectangular 1.5D terrain `[0, 2] × [0, 1]`
  illustrating non-uniqueness of optimal triangles (`main.tex:159, 170`).

## Main results

* `Papers.arxiv_2206_02396.reflexValleyTerrain_vertexCount` and
  `Papers.arxiv_2206_02396.reflexValleyTerrain_nonconvex`: certifies `vertexCount = 7` and
  genuine reflex visibility blocking between `(0, 3)` and `(2, 3)`.
* `Papers.arxiv_2206_02396.reflexValleyTerrain_strictly_positive_optima`: certifies strictly
  positive `maxTrianglePerimeter`, `terrainDiameter`, `maxKGonPerimeter`, and `maxKGonArea`.
* `Papers.arxiv_2206_02396.rectTerrain_two_distinct_equal_triangles`: two distinct congruent
  inscribed triangles in `[0, 2] × [0, 1]` with identical perimeter `3 + √5`.
* `Papers.arxiv_2206_02396.witness_area_similarity_half`: concrete numerical witness at `ε = 1/2`
  to the Area-Similarity Lemma counterexample (`main.tex:711-716`).
* `Papers.arxiv_2206_02396.witness_all_headline_algorithms`: joint non-vacuity instantiation of
  Theorems 1, 2, 3, 4 and the Pairwise Cell Visibility Lemma on `reflexValleyTerrain`.
-/

public section

namespace Papers.arxiv_2206_02396

open Set

/-- Concrete 7-vertex non-convex 1.5D terrain with upper chain
`(0, 3) - (1, 1) - (2, 3) - (3, 1) - (4, 3)` over base `[0, 4] × {0}`. -/
@[expose] def reflexValleyTerrain : Terrain where
  m := 4
  hm := by decide
  xs := ![0, 1, 2, 3, 4]
  ys := ![3, 1, 3, 1, 3]
  hxs := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  hys_nonneg := by
    intro i
    fin_cases i <;> norm_num
  hys_interior_pos := by
    intro i _ _
    fin_cases i <;> norm_num
  hnondeg := ⟨0, by norm_num⟩

/-- `reflexValleyTerrain` has exactly 7 polygon vertices (5 upper knots plus 2 base corners). -/
theorem reflexValleyTerrain_vertexCount : reflexValleyTerrain.vertexCount = 7 := by
  rw [Terrain.vertexCount_eq_sum]
  have h0 : reflexValleyTerrain.ys 0 = 3 := rfl
  have h4 : reflexValleyTerrain.ys (Fin.last reflexValleyTerrain.m) = 3 := rfl
  rw [h0, h4]
  norm_num [reflexValleyTerrain]

/-- `reflexValleyTerrain` is genuinely non-convex: the chord from `(0, 3)` to `(2, 3)` passes
strictly above the reflex valley `(1, 1)`, so those two boundary peaks are not mutually visible. -/
theorem reflexValleyTerrain_nonconvex :
    ¬ reflexValleyTerrain.Visible (mkPt 0 3) (mkPt 2 3) := by
  intro hvis
  have hmid : mkPt 1 3 ∈ segment ℝ (mkPt 0 3) (mkPt 2 3) := by
    rw [mem_segment_iff_exists_t]
    refine ⟨1 / 2, by norm_num, ?_, ?_⟩ <;> norm_num
  have hreg := hvis hmid
  have hknot := reflexValleyTerrain.upperEnv_knot (1 : Fin (reflexValleyTerrain.m + 1))
  have hxs1 : reflexValleyTerrain.xs (1 : Fin (reflexValleyTerrain.m + 1)) = 1 := rfl
  have hys1 : reflexValleyTerrain.ys (1 : Fin (reflexValleyTerrain.m + 1)) = 1 := rfl
  rw [hxs1, hys1] at hknot
  have hle : (3 : ℝ) ≤ reflexValleyTerrain.upperEnv 1 := by simpa using hreg.2.2.2
  linarith

/-- Helper: every point `(x, y)` with `0 ≤ x ≤ 4` and `0 ≤ y ≤ 1` lies in `reflexValleyTerrain`. -/
private theorem mem_reflexValleyTerrain_of_le_one {p : Point}
    (hx0 : 0 ≤ p 0) (hx4 : p 0 ≤ 4) (hy0 : 0 ≤ p 1) (hy1 : p 1 ≤ 1) :
    p ∈ reflexValleyTerrain.region := by
  have hleft : reflexValleyTerrain.leftX = 0 := rfl
  have hright : reflexValleyTerrain.rightX = 4 := rfl
  refine ⟨by rwa [hleft], by rwa [hright], hy0, ?_⟩
  obtain ⟨e, he1, he2⟩ :=
    reflexValleyTerrain.exists_edge_containing (x := p 0) (by rwa [hleft]) (by rwa [hright])
  rw [reflexValleyTerrain.upperEnv_on_edge e he1 he2]
  have hdx : 0 < reflexValleyTerrain.xs e.succ - reflexValleyTerrain.xs e.castSucc :=
    sub_pos.mpr (reflexValleyTerrain.hxs (Fin.lt_def.mpr (by simp)))
  have hy_ge1 : ∀ j : Fin (reflexValleyTerrain.m + 1), (1 : ℝ) ≤ reflexValleyTerrain.ys j := by
    intro j
    fin_cases j <;> simp [reflexValleyTerrain]
  have h0 := hy_ge1 e.castSucc
  have h1 := hy_ge1 e.succ
  set u := (p 0 - reflexValleyTerrain.xs e.castSucc) /
    (reflexValleyTerrain.xs e.succ - reflexValleyTerrain.xs e.castSucc)
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr he1) hdx.le
  have hu1 : u ≤ 1 := (div_le_one hdx).mpr (by linarith)
  have hlin : reflexValleyTerrain.ys e.castSucc +
      (reflexValleyTerrain.ys e.succ - reflexValleyTerrain.ys e.castSucc) * u =
      (1 - u) * reflexValleyTerrain.ys e.castSucc + u * reflexValleyTerrain.ys e.succ := by ring
  change p 1 ≤ reflexValleyTerrain.ys e.castSucc +
    (reflexValleyTerrain.ys e.succ - reflexValleyTerrain.ys e.castSucc) * u
  rw [hlin]
  nlinarith

/-- Non-degenerate inscribed triangle `(0, 0) - (4, 0) - (2, 1)` inside `reflexValleyTerrain`
witnessing strictly positive optimal perimeter, area, and diameter. -/
theorem reflexValleyTerrain_strictly_positive_optima :
    0 < maxTrianglePerimeter reflexValleyTerrain ∧
    0 < terrainDiameter reflexValleyTerrain ∧
    0 < maxKGonPerimeter reflexValleyTerrain 5 ∧
    0 < maxKGonArea reflexValleyTerrain 5 := by
  let a := mkPt 0 0
  let b := mkPt 4 0
  let c := mkPt 2 1
  have hsub : convexHull ℝ ({a, b, c} : Set Point) ⊆ reflexValleyTerrain.region := by
    intro p hp
    have hbox : convexHull ℝ ({a, b, c} : Set Point) ⊆
        {q : Point | 0 ≤ q 0 ∧ q 0 ≤ 4 ∧ 0 ≤ q 1 ∧ q 1 ≤ 1} := by
      refine convexHull_min ?_ ?_
      · intro q hq
        rcases hq with rfl | rfl | rfl
        · norm_num [a]
        · norm_num [b]
        · norm_num [c]
      · intro x hx y hy u v hu hv huv
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
          nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
    have hq := hbox hp
    exact mem_reflexValleyTerrain_of_le_one hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have htri : TriangleInTerrain reflexValleyTerrain a b c := hsub
  have hab : dist a b = 4 := by
    rw [dist_mkPt, show ((0 - 4 : ℝ) ^ 2 + (0 - 0) ^ 2) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hper_pos : 0 < trianglePerimeter a b c := by
    simp only [trianglePerimeter_eq_sum]
    have h1 : 0 ≤ dist b c := dist_nonneg
    have h2 : 0 ≤ dist c a := dist_nonneg
    linarith
  have harea_eq : triangleArea a b c = 2 := by
    simp [triangleArea_eq_half_abs_cross2, cross2_eq_det, a, b, c]; norm_num
  have hpoly : IsConvexPolygonInTerrain reflexValleyTerrain 5 [a, b, c] := by
    refine ⟨by simp, Or.inr ?_, ?_⟩
    · refine ⟨by simp, ?_⟩
      intro i j k hij hjk
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cross2_eq_det, a, b, c]
    · have hset : ({q : Point | q ∈ ([a, b, c] : List Point)} : Set Point) = {a, b, c} := by
        ext q; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [hset]; exact hsub
  have hpoly_per : polyPerimeter [a, b, c] = trianglePerimeter a b c :=
    polyPerimeter_three a b c
  have hpoly_area : polyArea [a, b, c] = 2 := by
    rw [polyArea_three, harea_eq]
  have hdiam_pos : 0 < terrainDiameter reflexValleyTerrain := by
    have hvis : reflexValleyTerrain.Visible a b := fun q hq ↦
      hsub (convexHull_mono (s := ({a, b} : Set Point)) (t := {a, b, c})
        (by intro r hr; rcases hr with rfl | rfl <;> simp)
        (by rw [convexHull_pair]; exact hq))
    have hle := dist_le_terrainDiameter hvis
    linarith
  refine ⟨lt_of_lt_of_le hper_pos (trianglePerimeter_le_max htri),
    hdiam_pos,
    lt_of_lt_of_le (by rw [hpoly_per]; exact hper_pos) (polyPerimeter_le_maxKGon hpoly),
    lt_of_lt_of_le (by linarith [hpoly_area]) (polyArea_le_maxKGon hpoly)⟩

/-- Concrete 4-vertex rectangular 1.5D terrain `[0, 2] × [0, 1]` illustrating that a
largest-perimeter inscribed triangle is not necessarily unique (`main.tex:159, 170`). -/
@[expose] def rectTerrain : Terrain where
  m := 1
  hm := by decide
  xs := ![0, 2]
  ys := ![1, 1]
  hxs := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  hys_nonneg := by
    intro i; fin_cases i <;> norm_num
  hys_interior_pos := by
    intro i hi1 hi2; omega
  hnondeg := ⟨0, by norm_num⟩

/-- Two distinct triangles in `rectTerrain` (`△(0,0)(2,0)(0,1)` and `△(0,0)(2,0)(2,1)`) both lie
in `rectTerrain` and achieve the same perimeter `3 + √5` (`main.tex:159`). -/
theorem rectTerrain_two_distinct_equal_triangles :
    TriangleInTerrain rectTerrain (mkPt 0 0) (mkPt 2 0) (mkPt 0 1) ∧
    TriangleInTerrain rectTerrain (mkPt 0 0) (mkPt 2 0) (mkPt 2 1) ∧
    mkPt 0 1 ≠ mkPt 2 1 ∧
    trianglePerimeter (mkPt 0 0) (mkPt 2 0) (mkPt 0 1) = 3 + Real.sqrt 5 ∧
    trianglePerimeter (mkPt 0 0) (mkPt 2 0) (mkPt 2 1) = 3 + Real.sqrt 5 := by
  have hmem : ∀ p : Point, 0 ≤ p 0 → p 0 ≤ 2 → 0 ≤ p 1 → p 1 ≤ 1 → p ∈ rectTerrain.region := by
    intro p hx0 hx2 hy0 hy1
    refine ⟨hx0, hx2, hy0, ?_⟩
    have he := rectTerrain.upperEnv_on_edge (0 : Fin 1) hx0 hx2
    have hy_eq : rectTerrain.upperEnv (p 0) = 1 := by
      rw [he]; simp [rectTerrain]
    linarith
  have hbox_sub : ∀ c : Point, 0 ≤ c 0 → c 0 ≤ 2 → 0 ≤ c 1 → c 1 ≤ 1 →
      TriangleInTerrain rectTerrain (mkPt 0 0) (mkPt 2 0) c := by
    intro c hc0 hc2 hcy0 hcy1 p hp
    have hbox : convexHull ℝ ({mkPt 0 0, mkPt 2 0, c} : Set Point) ⊆
        {q : Point | 0 ≤ q 0 ∧ q 0 ≤ 2 ∧ 0 ≤ q 1 ∧ q 1 ≤ 1} := by
      refine convexHull_min ?_ ?_
      · intro q hq
        rcases hq with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact ⟨hc0, hc2, hcy0, hcy1⟩
      · intro x hx y hy u v hu hv huv
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
          nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]
    have hq := hbox hp
    exact hmem p hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hne : mkPt 0 1 ≠ mkPt 2 1 := by
    intro h
    have h0 := congrArg (fun p : Point ↦ p 0) h
    norm_num at h0
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp1 : trianglePerimeter (mkPt 0 0) (mkPt 2 0) (mkPt 0 1) = 3 + Real.sqrt 5 := by
    simp only [trianglePerimeter_eq_sum, dist_mkPt]
    norm_num [hsqrt4]; ring
  have hp2 : trianglePerimeter (mkPt 0 0) (mkPt 2 0) (mkPt 2 1) = 3 + Real.sqrt 5 := by
    simp only [trianglePerimeter_eq_sum, dist_mkPt]
    norm_num [hsqrt4]
  exact ⟨hbox_sub (mkPt 0 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hbox_sub (mkPt 2 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hne, hp1, hp2⟩

/-- Concrete numerical ground witness (`ε = 1 / 2`) to the Area-Similarity Lemma repair note
(`main.tex:711-716`): scaling every side by `1 - 1/2 = 1/2` scales triangle area by `(1/2)² = 1/4`,
strictly smaller than `(1 - 1/2) = 1/2`. -/
theorem witness_area_similarity_half :
    let a := mkPt 0 0
    let b := mkPt (1 / 2) 0
    let c := mkPt 0 (1 / 2)
    let a' := mkPt 0 0
    let b' := mkPt 1 0
    let c' := mkPt 0 1
    dist a b = (1 - (1 / 2 : ℝ)) * dist a' b' ∧
    dist b c = (1 - (1 / 2 : ℝ)) * dist b' c' ∧
    dist c a = (1 - (1 / 2 : ℝ)) * dist c' a' ∧
    triangleArea a' b' c' = 1 / 2 ∧
    triangleArea a b c = 1 / 8 ∧
    triangleArea a b c < (1 - (1 / 2 : ℝ)) * triangleArea a' b' c' := by
  dsimp only
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hab : dist (mkPt 0 0) (mkPt (1 / 2) 0) = (1 - (1 / 2 : ℝ)) * dist (mkPt 0 0) (mkPt 1 0) := by
    simp only [dist_mkPt]; norm_num [hsqrt4]
  have hbc : dist (mkPt (1 / 2) 0) (mkPt 0 (1 / 2)) =
      (1 - (1 / 2 : ℝ)) * dist (mkPt 1 0) (mkPt 0 1) := by
    simp only [dist_mkPt]
    have h1 : ((1 / 2 : ℝ) - 0) ^ 2 + (0 - 1 / 2) ^ 2 = (1 / 2) ^ 2 * ((1 - 0) ^ 2 + (0 - 1) ^ 2) :=
      by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hca : dist (mkPt 0 (1 / 2)) (mkPt 0 0) =
      (1 - (1 / 2 : ℝ)) * dist (mkPt 0 1) (mkPt 0 0) := by
    simp only [dist_mkPt]; norm_num [hsqrt4]
  have hA' : triangleArea (mkPt 0 0) (mkPt 1 0) (mkPt 0 1) = 1 / 2 := by
    simp [triangleArea_eq_half_abs_cross2, cross2_eq_det]
  have hA : triangleArea (mkPt 0 0) (mkPt (1 / 2) 0) (mkPt 0 (1 / 2)) = 1 / 8 := by
    simp [triangleArea_eq_half_abs_cross2, cross2_eq_det]; norm_num
  exact ⟨hab, hbc, hca, hA', hA, by linarith⟩

/-- Joint non-vacuity instantiation of **all five algorithmic headline theorems** (Theorem 1,
Theorem 2, Pairwise Cell Visibility Lemma, Theorem 3, Theorem 4) simultaneously on the non-convex
7-vertex terrain `reflexValleyTerrain` (with `k = 5`, `ε = 1 / 2`, and two disjoint unit finer
cells `[0, 1] × [0, 1]` and `[3, 4] × [0, 1]`). -/
theorem witness_all_headline_algorithms :
    let T := reflexValleyTerrain
    let c₁ : FinerCell := ⟨0, 0, 1, by norm_num⟩
    let c₂ : FinerCell := ⟨3, 0, 1, by norm_num⟩
    (∃ (prog : Stmt true) (σ' : RealRAMState) (steps : ℕ),
      Exec prog (RealRAMState.ofTerrain T) σ' steps ∧
      IsLargestPerimeterTriangle T (mkPt (σ'.regR 1) (σ'.regR 2))
        (mkPt (σ'.regR 3) (σ'.regR 4)) (mkPt (σ'.regR 5) (σ'.regR 6)) ∧
      σ'.regR 0 = maxTrianglePerimeter T) ∧
    (∃ (prog : Stmt false) (σ' : RealRAMState) (steps : ℕ),
      Exec prog (RealRAMState.ofTerrain T) σ' steps ∧
      IsDiameterSegment T (mkPt (σ'.regR 1) (σ'.regR 2)) (mkPt (σ'.regR 3) (σ'.regR 4)) ∧
      (mkPt (σ'.regR 1) (σ'.regR 2) ∈ T.base ∨ mkPt (σ'.regR 3) (σ'.regR 4) ∈ T.base)) ∧
    (∃ (prog : Stmt false) (σ' : RealRAMState) (steps : ℕ),
      Exec prog (RealRAMState.ofTerrainTwoCells T c₁ c₂) σ' steps ∧
      ∀ r < σ'.regN 3,
        let i := σ'.arrN 2 r; let j := σ'.arrN 3 r
        ∃ (_ : i < σ'.regN 1) (_ : j < σ'.regN 2)
          (hs₁ : σ'.arrN 0 i < 4) (hs₂ : σ'.arrN 1 j < 4),
          IntervalsVisible T (c₁.sideAt ⟨σ'.arrN 0 i, hs₁⟩) (σ'.arrR 2 i) (σ'.arrR 3 i)
            (c₂.sideAt ⟨σ'.arrN 1 j, hs₂⟩) (σ'.arrR 4 j) (σ'.arrR 5 j)) ∧
    (∃ (prog : Stmt false) (σ' : RealRAMState) (steps : ℕ),
      Exec prog (RealRAMState.ofTerrainParam T 5 (1 / 2)) σ' steps ∧
      let ws : List Point := List.ofFn fun i : Fin (σ'.regN 31) ↦
        mkPt (σ'.arrR 14 i.val) (σ'.arrR 15 i.val)
      IsConvexPolygonInTerrain T 5 ws ∧
      (1 - (1 / 2 : ℝ)) * maxKGonPerimeter T 5 ≤ polyPerimeter ws) ∧
    (∃ (prog : Stmt false) (σ' : RealRAMState) (steps : ℕ),
      Exec prog (RealRAMState.ofTerrainParam T 5 (1 / 2)) σ' steps ∧
      let ws : List Point := List.ofFn fun i : Fin (σ'.regN 31) ↦
        mkPt (σ'.arrR 14 i.val) (σ'.arrR 15 i.val)
      IsConvexPolygonInTerrain T 5 ws ∧
      (1 - (1 / 2 : ℝ)) * maxKGonArea T 5 ≤ polyArea ws) := by
  intro T c₁ c₂
  obtain ⟨p1, _, _, h1⟩ := theorem_exact_largest_perimeter_triangle
  obtain ⟨σ1, t1, he1, htri1, hmax1, _, _⟩ := h1 T
  obtain ⟨p2, _, _, h2⟩ := theorem_diameter_linear_time
  obtain ⟨σ2, t2, he2, hdiam2, hbase2, _, _⟩ := h2 T
  obtain ⟨pv, _, _, hv⟩ := lemma_pairwise_visible_intervals
  obtain ⟨σv, tv, hev, _, _, _, _, hvis_v, _, _, _, _⟩ := hv T c₁ c₂
  obtain ⟨p3, _, _, h3⟩ := theorem_fptas_largest_perimeter_kgon
  obtain ⟨σ3, t3, he3, hpoly3, happr3, _, _, _⟩ :=
    h3 T 5 (1 / 2) (by decide) (by norm_num) (by norm_num)
  obtain ⟨p4, _, _, h4⟩ := theorem_fptas_largest_area_kgon
  obtain ⟨σ4, t4, he4, hpoly4, happr4, _, _, _⟩ :=
    h4 T 5 (1 / 2) (by decide) (by norm_num) (by norm_num)
  exact ⟨⟨p1, σ1, t1, he1, htri1, hmax1⟩,
    ⟨p2, σ2, t2, he2, hdiam2, hbase2⟩,
    ⟨pv, σv, tv, hev, hvis_v⟩,
    ⟨p3, σ3, t3, he3, hpoly3, happr3⟩,
    ⟨p4, σ4, t4, he4, hpoly4, happr4⟩⟩

end Papers.arxiv_2206_02396
