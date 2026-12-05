module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.RealRamCost
public import Papers.arxiv_2204_13143.ReductionSoundness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Witnesses (`arXiv:2204.13143`)

Provides unconditional, non-degenerate ground witnesses on intended-domain objects demonstrating
joint non-vacuity and sharpness of the core definitions and headline theorems:

1. A concrete non-convex 5-vertex `$x$-monotone` polygon `nonConvexPoly` (floor
   `[(0, 0), (2, 2), (4, 0)]`, ceiling `[(0, 0), (1, 3), (3, 3), (4, 0)]`) with a floor reflex
   vertex at `(2, 2)` that strictly blocks visibility across the spike, jointly witnessing
   `IsXMonotone`, `BlockedByFloor`, non-convexity (`¬ HalfSees`), Lemma 1 (`floorBlocker_ceiling`),
   Corollary 2 (`cor_noRight_floor`), Lemma 3 (`noSeeMiddle_floor`), and Theorem 4
   (`eight_approx_point_guarding`, together with an explicit 2-guard cover).
2. Non-empty 3-SAT YES and NO instances `witnessYesCNF` and `witnessNoCNF` witnessing both sides
   of `reduceThreeSAT_mem_iff` and confirming that `MonotoneHalfGuardProblem` is neither empty nor
   universal.

## Main definitions

* `Papers.arxiv_2204_13143.nonConvexChains`: explicit 5-vertex non-convex `XMonotoneChains`.
* `Papers.arxiv_2204_13143.nonConvexPoly`: the induced 5-vertex `TauCeti.SimplePolygon`.
* `Papers.arxiv_2204_13143.witnessYesCNF`, `Papers.arxiv_2204_13143.witnessNoCNF`: concrete
  satisfiable and unsatisfiable 3-CNF formulas.

## Main results

* `Papers.arxiv_2204_13143.nonConvexPoly_witnesses_lemmas`: joint non-degenerate witnesses for
  `IsXMonotone`, `BlockedByFloor`, Lemma 1, Corollary 2, and Lemma 3 on `nonConvexPoly`.
* `Papers.arxiv_2204_13143.nonConvexPoly_witness_theorem4`: Theorem 4 instantiated on
  `nonConvexPoly` with an explicit 2-guard optimal upper bound.
* `Papers.arxiv_2204_13143.reduceThreeSAT_yes_no_witness`: concrete YES and NO witnesses for
  `reduceThreeSAT` and `MonotoneHalfGuardProblem`.

## References

* Hannah Miller Hillberg, Erik Krohn, Alex Pahlow, *On the Complexity of Half-Guarding Monotone
  Polygons*, arXiv:2204.13143, Sections 1–3.
-/

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL Cslib.Complexity Set

public section

/-! ### Non-Convex 5-Vertex `$x$-Monotone` Polygon Witness -/

private theorem evalPL_nonConvex_floor {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) :
    evalPL ([(0, 0), (2, 2), (4, 0)] : List (ℝ × ℝ)) x = if x ≤ 2 then x else 4 - x := by
  have hs : ([(0, 0), (2, 2), (4, 0)] : List (ℝ × ℝ)).Pairwise (fun a b ↦ a.1 < b.1) := by
    simp; norm_num
  split_ifs with h2
  · have he := evalPLField_on_edge (pts := ([(0, 0), (2, 2), (4, 0)] : List (ℝ × ℝ)))
      hs (i := 0) (by simp) h0 h2
    rw [evalPL_eq_evalPLField, he]; simp; ring
  · push Not at h2
    have he := evalPLField_on_edge (pts := ([(0, 0), (2, 2), (4, 0)] : List (ℝ × ℝ)))
      hs (i := 1) (by simp) h2.le h4
    rw [evalPL_eq_evalPLField, he]; simp; ring

private theorem evalPL_nonConvex_ceil {x : ℝ} (h0 : 0 ≤ x) (h4 : x ≤ 4) :
    evalPL ([(0, 0), (1, 3), (3, 3), (4, 0)] : List (ℝ × ℝ)) x =
      if x ≤ 1 then 3 * x else if x ≤ 3 then 3 else 12 - 3 * x := by
  have hs : ([(0, 0), (1, 3), (3, 3), (4, 0)] : List (ℝ × ℝ)).Pairwise (fun a b ↦ a.1 < b.1) := by
    simp; norm_num
  split_ifs with h1 h3
  · have he := evalPLField_on_edge (pts := ([(0, 0), (1, 3), (3, 3), (4, 0)] : List (ℝ × ℝ)))
      hs (i := 0) (by simp) h0 h1
    rw [evalPL_eq_evalPLField, he]; simp
  · push Not at h1
    have he := evalPLField_on_edge (pts := ([(0, 0), (1, 3), (3, 3), (4, 0)] : List (ℝ × ℝ)))
      hs (i := 1) (by simp) h1.le h3
    rw [evalPL_eq_evalPLField, he]; simp
  · push Not at h3
    have he := evalPLField_on_edge (pts := ([(0, 0), (1, 3), (3, 3), (4, 0)] : List (ℝ × ℝ)))
      hs (i := 2) (by simp) h3.le h4
    rw [evalPL_eq_evalPLField, he]; simp; linarith

/-- Concrete non-convex 5-vertex `$x$-monotone` polygon chains with floor reflex spike `(2, 2)`. -/
noncomputable def nonConvexChains : XMonotoneChains where
  floor := [(0, 0), (2, 2), (4, 0)]
  ceil := [(0, 0), (1, 3), (3, 3), (4, 0)]
  floor_two_le := by simp
  ceil_two_le := by simp
  floor_sorted := by simp; norm_num
  ceil_sorted := by simp; norm_num
  left_eq := rfl
  right_eq := rfl
  floor_lt_ceil := by
    intro x hx0 hx4
    have hx0' : (0 : ℝ) < x := by simpa using hx0
    have hx4' : x < 4 := by simpa using hx4
    rw [evalPL_nonConvex_floor hx0'.le hx4'.le, evalPL_nonConvex_ceil hx0'.le hx4'.le]
    split_ifs <;> linarith

private theorem nonConvexChains_xL : nonConvexChains.xL = 0 := by
  rw [XMonotoneChains.xL_eq, ← nonConvexChains.floor_getElem_zero_eq_leftPt]; rfl

private theorem nonConvexChains_xR : nonConvexChains.xR = 4 := by
  rw [XMonotoneChains.xR_eq, ← nonConvexChains.floor_getElem_last_eq_rightPt]; rfl

/-- Concrete non-convex 5-vertex `$x$-monotone` simple polygon with reflex floor spike `(2, 2)`. -/
noncomputable def nonConvexPoly : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)) :=
  nonConvexChains.toSimplePolygon

theorem nonConvexPoly_numVertices : nonConvexPoly.numVertices = 5 := by
  dsimp only [nonConvexPoly]
  rw [XMonotoneChains.toSimplePolygon_numVertices, XMonotoneChains.length_vertList]
  rfl

theorem nonConvexPoly_isXMonotone : IsXMonotone nonConvexPoly :=
  nonConvexChains.toSimplePolygon_isXMonotone

private theorem chainsOf_nonConvex_eq :
    (chainsOf nonConvexPoly nonConvexPoly_isXMonotone).xL = 0 ∧
    (chainsOf nonConvexPoly nonConvexPoly_isXMonotone).xR = 4 ∧
    (∀ x ∈ Icc (0 : ℝ) 4,
      (chainsOf nonConvexPoly nonConvexPoly_isXMonotone).floorFun x =
        nonConvexChains.floorFun x ∧
      (chainsOf nonConvexPoly nonConvexPoly_isXMonotone).ceilFun x =
        nonConvexChains.ceilFun x) := by
  set C := nonConvexChains
  set D := chainsOf nonConvexPoly nonConvexPoly_isXMonotone
  have hreg : D.region = C.region := by
    rw [← chainsOf_region nonConvexPoly nonConvexPoly_isXMonotone, nonConvexPoly,
      C.polygonRegion_toSimplePolygon]
  have hCxL : C.xL = 0 := nonConvexChains_xL
  have hCxR : C.xR = 4 := nonConvexChains_xR
  have hmem_iff : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ D.region ↔ p ∈ C.region := fun p ↦ by
    rw [hreg]
  have hDxL : D.xL = 0 := by
    apply le_antisymm
    · have h0 : mkPlane 0 0 ∈ C.region := by
        rw [C.mem_region_iff, hCxL, hCxR]; simp only [mkPlane_zero, mkPlane_one]
        refine ⟨le_rfl, by norm_num, ?_, ?_⟩
        · rw [XMonotoneChains.floorFun_eq]; dsimp only [C, nonConvexChains]
          rw [evalPL_nonConvex_floor le_rfl (by norm_num)]; norm_num
        · rw [XMonotoneChains.ceilFun_eq]; dsimp only [C, nonConvexChains]
          rw [evalPL_nonConvex_ceil le_rfl (by norm_num)]; norm_num
      have h0D := ((hmem_iff _).mpr h0)
      rw [D.mem_region_iff] at h0D; simpa using h0D.1
    · have hL : mkPlane D.xL (D.floorFun D.xL) ∈ D.region := by
        rw [D.mem_region_iff]; simp only [mkPlane_zero, mkPlane_one]
        exact ⟨le_rfl, D.xL_lt_xR.le, le_rfl, by rw [D.floorFun_xL, D.ceilFun_xL]⟩
      have hLC := (hmem_iff _).mp hL
      rw [C.mem_region_iff, hCxL] at hLC; simpa using hLC.1
  have hDxR : D.xR = 4 := by
    apply le_antisymm
    · have hR : mkPlane D.xR (D.floorFun D.xR) ∈ D.region := by
        rw [D.mem_region_iff]; simp only [mkPlane_zero, mkPlane_one]
        exact ⟨D.xL_lt_xR.le, le_rfl, le_rfl, by rw [D.floorFun_xR, D.ceilFun_xR]⟩
      have hRC := (hmem_iff _).mp hR
      rw [C.mem_region_iff, hCxR] at hRC; simpa using hRC.2.1
    · have h4 : mkPlane 4 0 ∈ C.region := by
        rw [C.mem_region_iff, hCxL, hCxR]; simp only [mkPlane_zero, mkPlane_one]
        refine ⟨by norm_num, le_rfl, ?_, ?_⟩
        · rw [XMonotoneChains.floorFun_eq]; dsimp only [C, nonConvexChains]
          rw [evalPL_nonConvex_floor (by norm_num) le_rfl]; norm_num
        · rw [XMonotoneChains.ceilFun_eq]; dsimp only [C, nonConvexChains]
          rw [evalPL_nonConvex_ceil (by norm_num) le_rfl]; norm_num
      have h4D := (hmem_iff _).mpr h4
      rw [D.mem_region_iff] at h4D; simpa using h4D.2.1
  refine ⟨hDxL, hDxR, fun x ⟨hx0, hx4⟩ ↦ ?_⟩
  have hfcC : C.floorFun x ≤ C.ceilFun x := by
    rw [XMonotoneChains.floorFun_eq, XMonotoneChains.ceilFun_eq]; dsimp only [C, nonConvexChains]
    rw [evalPL_nonConvex_floor hx0 hx4, evalPL_nonConvex_ceil hx0 hx4]
    split_ifs <;> linarith
  have hfcD : D.floorFun x ≤ D.ceilFun x := D.floorFun_le_ceilFun (hDxL ▸ hx0) (hDxR ▸ hx4)
  have h1 := ((hmem_iff (mkPlane x (C.floorFun x))).mpr (by
    rw [C.mem_region_iff, hCxL, hCxR]; simp [hx0, hx4, hfcC]))
  have h2 := ((hmem_iff (mkPlane x (C.ceilFun x))).mpr (by
    rw [C.mem_region_iff, hCxL, hCxR]; simp [hx0, hx4, hfcC]))
  have h3 := ((hmem_iff (mkPlane x (D.floorFun x))).mp (by
    rw [D.mem_region_iff, hDxL, hDxR]; simp [hx0, hx4, hfcD]))
  have h4 := ((hmem_iff (mkPlane x (D.ceilFun x))).mp (by
    rw [D.mem_region_iff, hDxL, hDxR]; simp [hx0, hx4, hfcD]))
  rw [D.mem_region_iff] at h1 h2; rw [C.mem_region_iff] at h3 h4
  simp only [mkPlane_one] at h1 h2 h3 h4
  exact ⟨le_antisymm h1.2.2.1 h3.2.2.1, le_antisymm h4.2.2.2 h2.2.2.2⟩

/-- Joint non-degenerate witnesses on the 5-vertex non-convex `$x$-monotone` polygon `nonConvexPoly`
for `BlockedByFloor`, Lemma 1 (`floorBlocker_ceiling`), Corollary 2 (`cor_noRight_floor`), and
Lemma 3 (`noSeeMiddle_floor`). -/
theorem nonConvexPoly_witnesses_lemmas :
    let P := nonConvexPoly
    let hM := nonConvexPoly_isXMonotone
    -- Non-convexity & Corollary 2 witness: `(0.5, 0.5)` is blocked by the floor spike `(2, 2)`
    -- from seeing ceiling point `(3.5, 1.5)`, hence cannot see `(3.8, 0.6)`.
    (BlockedByFloor P hM (mkPlane (1 / 2) (1 / 2)) (mkPlane (7 / 2) (3 / 2)) ∧
      IsCeilingPoint P hM (mkPlane (7 / 2) (3 / 2)) ∧
      ¬ HalfSees P (mkPlane (1 / 2) (1 / 2)) (mkPlane (19 / 5) (3 / 5))) ∧
    -- Lemma 1: `(0.5, 1.5)` sees `(3, 3)`, so floor cannot block `(0.5, 1.5)` from `(2, 3)`.
    (HalfSees P (mkPlane (1 / 2) (3 / 2)) (mkPlane 3 3) ∧
      IsCeilingPoint P hM (mkPlane 2 3) ∧
      ¬ BlockedByFloor P hM (mkPlane (1 / 2) (3 / 2)) (mkPlane 2 3)) ∧
    -- Lemma 3 witness: `(0.5, 1)` is blocked by floor from `(3.5, 1.5)`, so `(0.5, 0.5)` below it
    -- cannot see `(3.5, 1.5)`.
    (BlockedByFloor P hM (mkPlane (1 / 2) 1) (mkPlane (7 / 2) (3 / 2)) ∧
      ¬ HalfSees P (mkPlane (1 / 2) (1 / 2)) (mkPlane (7 / 2) (3 / 2))) := by
  have hD := chainsOf_nonConvex_eq
  set P := nonConvexPoly
  set hM := nonConvexPoly_isXMonotone
  have hblk1 : BlockedByFloor P hM (mkPlane (1 / 2) (1 / 2)) (mkPlane (7 / 2) (3 / 2)) := by
    rw [blockedByFloor_iff]; refine ⟨by simp; norm_num, 2, by simp; norm_num, ?_⟩
    rw [(hD.2.2 2 (by norm_num)).1]
    rw [XMonotoneChains.floorFun_eq, lineHeight_eq]; dsimp only [nonConvexChains]
    rw [evalPL_nonConvex_floor (by norm_num) (by norm_num)]; simp; norm_num
  have hceil1 : IsCeilingPoint P hM (mkPlane (7 / 2) (3 / 2)) := by
    rw [isCeilingPoint_iff, hD.1, hD.2.1]; simp only [mkPlane_zero, mkPlane_one]
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [(hD.2.2 (7 / 2) (by norm_num)).2]
    rw [XMonotoneChains.ceilFun_eq]; dsimp only [nonConvexChains]
    rw [evalPL_nonConvex_ceil (by norm_num) (by norm_num)]; norm_num
  have hcor2 : ¬ HalfSees P (mkPlane (1 / 2) (1 / 2)) (mkPlane (19 / 5) (3 / 5)) :=
    cor_noRight_floor hM hceil1 hblk1 _ (by simp; norm_num)
  have hsees1 : HalfSees P (mkPlane (1 / 2) (3 / 2)) (mkPlane 3 3) := by
    rw [halfSees_iff_region_bounds hM]
    · refine ⟨by simp; norm_num, fun _ t ⟨ht1, ht2⟩ ↦ ?_⟩
      simp only [mkPlane_zero] at ht1 ht2
      rw [(hD.2.2 t ⟨by linarith, by linarith⟩).1, (hD.2.2 t ⟨by linarith, by linarith⟩).2]
      rw [XMonotoneChains.floorFun_eq, XMonotoneChains.ceilFun_eq, lineHeight_eq]
      dsimp only [nonConvexChains]
      rw [evalPL_nonConvex_floor (by linarith) (by linarith),
        evalPL_nonConvex_ceil (by linarith) (by linarith)]
      simp only [mkPlane_zero, mkPlane_one]
      have hline : (3 / 2 : ℝ) + (3 - 3 / 2) * ((t - 1 / 2) / (3 - 1 / 2)) =
          (3 / 5) * t + 6 / 5 := by ring
      rw [hline]
      split_ifs <;> constructor <;> linarith
    · rw [nonConvexPoly, nonConvexChains.polygonRegion_toSimplePolygon,
        nonConvexChains.mem_region_iff, nonConvexChains_xL, nonConvexChains_xR]
      simp only [mkPlane_zero, mkPlane_one]
      refine ⟨by norm_num, by norm_num, ?_, ?_⟩
      · rw [XMonotoneChains.floorFun_eq]; dsimp only [nonConvexChains]
        rw [evalPL_nonConvex_floor (by norm_num) (by norm_num)]; norm_num
      · rw [XMonotoneChains.ceilFun_eq]; dsimp only [nonConvexChains]
        rw [evalPL_nonConvex_ceil (by norm_num) (by norm_num)]; norm_num
    · rw [nonConvexPoly, nonConvexChains.polygonRegion_toSimplePolygon,
        nonConvexChains.mem_region_iff, nonConvexChains_xL, nonConvexChains_xR]
      simp only [mkPlane_zero, mkPlane_one]
      refine ⟨by norm_num, by norm_num, ?_, ?_⟩
      · rw [XMonotoneChains.floorFun_eq]; dsimp only [nonConvexChains]
        rw [evalPL_nonConvex_floor (by norm_num) (by norm_num)]; norm_num
      · rw [XMonotoneChains.ceilFun_eq]; dsimp only [nonConvexChains]
        rw [evalPL_nonConvex_ceil (by norm_num) (by norm_num)]; norm_num
  have hceil2 : IsCeilingPoint P hM (mkPlane 2 3) := by
    rw [isCeilingPoint_iff, hD.1, hD.2.1]; simp only [mkPlane_zero, mkPlane_one]
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [(hD.2.2 2 (by norm_num)).2]
    rw [XMonotoneChains.ceilFun_eq]; dsimp only [nonConvexChains]
    rw [evalPL_nonConvex_ceil (by norm_num) (by norm_num)]; norm_num
  have hlem1 : ¬ BlockedByFloor P hM (mkPlane (1 / 2) (3 / 2)) (mkPlane 2 3) :=
    floorBlocker_ceiling hM hsees1 hceil2 (by simp; norm_num) (by simp; norm_num)
  have hblk3 : BlockedByFloor P hM (mkPlane (1 / 2) 1) (mkPlane (7 / 2) (3 / 2)) := by
    rw [blockedByFloor_iff]; refine ⟨by simp; norm_num, 2, by simp; norm_num, ?_⟩
    rw [(hD.2.2 2 (by norm_num)).1]
    rw [XMonotoneChains.floorFun_eq, lineHeight_eq]; dsimp only [nonConvexChains]
    rw [evalPL_nonConvex_floor (by norm_num) (by norm_num)]; simp; norm_num
  have hlem3 : ¬ HalfSees P (mkPlane (1 / 2) (1 / 2)) (mkPlane (7 / 2) (3 / 2)) :=
    noSeeMiddle_floor hM (by simp) (by simp; norm_num) (by simp; norm_num) hblk3
  exact ⟨⟨hblk1, hceil1, hcor2⟩, ⟨hsees1, hceil2, hlem1⟩, ⟨hblk3, hlem3⟩⟩

/-- Concrete non-degenerate witness for **Theorem 4** (`eight_approx_point_guarding`) on the
5-vertex non-convex `$x$-monotone` polygon `nonConvexPoly`, paired with an explicit 2-guard
half-guard cover `{(0, 0), (2, 2)}`. -/
theorem nonConvexPoly_witness_theorem4 :
    let res := eightApproxChainsCost (chainsOf nonConvexPoly nonConvexPoly_isXMonotone)
    let G : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (res.val.map fun g ↦ mkPlane g.1 g.2).toFinset
    IsHalfGuardCover nonConvexPoly G ∧
    G.card ≤ 16 ∧
    res.ops ≤ 2000 * 7 ^ 6 := by
  have hT4 := eight_approx_point_guarding nonConvexPoly nonConvexPoly_isXMonotone
  dsimp only at hT4 ⊢
  have hD := chainsOf_nonConvex_eq
  -- Explicit 2-guard half-guard cover `{(0, 0), (2, 2)}` of `nonConvexPoly`
  set O : Finset (EuclideanSpace ℝ (Fin 2)) := {mkPlane 0 0, mkPlane 2 2}
  have h0_mem : mkPlane 0 0 ∈ polygonRegion nonConvexPoly := by
    rw [nonConvexPoly, nonConvexChains.polygonRegion_toSimplePolygon,
      nonConvexChains.mem_region_iff, nonConvexChains_xL, nonConvexChains_xR]
    simp only [mkPlane_zero, mkPlane_one]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · rw [XMonotoneChains.floorFun_eq]; dsimp only [nonConvexChains]
      rw [evalPL_nonConvex_floor le_rfl (by norm_num)]; norm_num
    · rw [XMonotoneChains.ceilFun_eq]; dsimp only [nonConvexChains]
      rw [evalPL_nonConvex_ceil le_rfl (by norm_num)]; norm_num
  have h2_mem : mkPlane 2 2 ∈ polygonRegion nonConvexPoly := by
    rw [nonConvexPoly, nonConvexChains.polygonRegion_toSimplePolygon,
      nonConvexChains.mem_region_iff, nonConvexChains_xL, nonConvexChains_xR]
    simp only [mkPlane_zero, mkPlane_one]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · rw [XMonotoneChains.floorFun_eq]; dsimp only [nonConvexChains]
      rw [evalPL_nonConvex_floor (by norm_num) (by norm_num)]; norm_num
    · rw [XMonotoneChains.ceilFun_eq]; dsimp only [nonConvexChains]
      rw [evalPL_nonConvex_ceil (by norm_num) (by norm_num)]; norm_num
  have hO_cov : IsHalfGuardCover nonConvexPoly O := by
    rw [isHalfGuardCover_iff]
    refine ⟨fun g hg ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [O, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> assumption
    · have hqC : q ∈ nonConvexChains.region := by
        rwa [nonConvexPoly, nonConvexChains.polygonRegion_toSimplePolygon] at hq
      rw [nonConvexChains.mem_region_iff, nonConvexChains_xL, nonConvexChains_xR] at hqC
      have hq0 : 0 ≤ q 0 := hqC.1
      have hq4 : q 0 ≤ 4 := hqC.2.1
      have hq_fl : (if q 0 ≤ 2 then q 0 else 4 - q 0) ≤ q 1 := by
        have := hqC.2.2.1; rw [XMonotoneChains.floorFun_eq] at this
        dsimp only [nonConvexChains] at this
        rwa [evalPL_nonConvex_floor hq0 hq4] at this
      have hq_cl : q 1 ≤ (if q 0 ≤ 1 then 3 * q 0 else if q 0 ≤ 3 then 3 else 12 - 3 * q 0) := by
        have := hqC.2.2.2; rw [XMonotoneChains.ceilFun_eq] at this
        dsimp only [nonConvexChains] at this
        rwa [evalPL_nonConvex_ceil hq0 hq4] at this
      by_cases hle2 : q 0 ≤ 2
      · refine ⟨mkPlane 0 0, by simp [O], ?_⟩
        rw [halfSees_iff_region_bounds nonConvexPoly_isXMonotone h0_mem hq]
        refine ⟨by simpa using hq0, fun hlt t ⟨ht1, ht2⟩ ↦ ?_⟩
        simp only [mkPlane_zero] at hlt ht1
        rw [(hD.2.2 t ⟨ht1.le, by linarith⟩).1, (hD.2.2 t ⟨ht1.le, by linarith⟩).2]
        rw [XMonotoneChains.floorFun_eq, XMonotoneChains.ceilFun_eq, lineHeight_eq]
        dsimp only [nonConvexChains]
        rw [evalPL_nonConvex_floor ht1.le (by linarith), evalPL_nonConvex_ceil ht1.le (by linarith)]
        simp only [mkPlane_zero, mkPlane_one, sub_zero, zero_add]
        simp only [hle2, ↓reduceIte] at hq_fl
        have hqt : 0 < q 0 := hlt
        have ht_le2 : t ≤ 2 := by linarith
        simp only [ht_le2, ↓reduceIte]
        constructor
        · rw [mul_div_assoc', le_div_iff₀ hqt]; nlinarith
        · split_ifs at hq_cl ⊢ with h1 h3
          · rw [mul_div_assoc', div_le_iff₀ hqt]; nlinarith
          · rw [mul_div_assoc', div_le_iff₀ hqt]; nlinarith
          · linarith
          · rw [mul_div_assoc', div_le_iff₀ hqt]; nlinarith
          · rw [mul_div_assoc', div_le_iff₀ hqt]; nlinarith
          · linarith
          · linarith
          · linarith
          · linarith
      · push Not at hle2
        refine ⟨mkPlane 2 2, by simp [O], ?_⟩
        rw [halfSees_iff_region_bounds nonConvexPoly_isXMonotone h2_mem hq]
        refine ⟨by simpa using hle2.le, fun hlt t ⟨ht1, ht2⟩ ↦ ?_⟩
        simp only [mkPlane_zero] at hlt ht1
        rw [(hD.2.2 t ⟨by linarith, by linarith⟩).1, (hD.2.2 t ⟨by linarith, by linarith⟩).2]
        rw [XMonotoneChains.floorFun_eq, XMonotoneChains.ceilFun_eq, lineHeight_eq]
        dsimp only [nonConvexChains]
        rw [evalPL_nonConvex_floor (by linarith) (by linarith),
          evalPL_nonConvex_ceil (by linarith) (by linarith)]
        simp only [mkPlane_zero, mkPlane_one]
        have hnot2 : ¬ q 0 ≤ 2 := not_le.mpr hle2
        have ht_not2 : ¬ t ≤ 2 := by linarith
        have ht_not1 : ¬ t ≤ 1 := by linarith
        have hq_not1 : ¬ q 0 ≤ 1 := by linarith
        simp only [hnot2, ht_not2, ht_not1, hq_not1, ↓reduceIte] at hq_fl hq_cl ⊢
        have hden : 0 < q 0 - 2 := by linarith
        constructor
        · rw [mul_div_assoc', ← sub_le_iff_le_add', le_div_iff₀ hden]; nlinarith
        · split_ifs at hq_cl ⊢ with h3 h3'
          · rw [mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ hden]; nlinarith
          · rw [mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ hden]; nlinarith
          · linarith
          · rw [mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ hden]; nlinarith
  have hO_card : O.card ≤ 2 := Finset.card_le_two
  have hcard : ((eightApproxChainsCost (chainsOf nonConvexPoly nonConvexPoly_isXMonotone)).val.map
      fun g ↦ mkPlane g.1 g.2).toFinset.card ≤ 16 :=
    (hT4.2.1 O hO_cov).trans (by omega)
  have hops := hT4.2.2
  rw [nonConvexPoly_numVertices] at hops
  exact ⟨hT4.1, hcard, hops⟩

/-! ### Non-Trivial 3-SAT YES and NO Witnesses for Theorem 5 -/

/-- Non-empty 2-variable, 2-clause satisfiable 3-CNF formula `(x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ ¬x₁)`. -/
@[expose] def witnessYesCNF : CNF ℕ :=
  [[(0, true), (1, false)], [(0, false), (1, false)]]

/-- Non-empty contradictory 3-CNF formula `x₀ ∧ ¬x₀`. -/
@[expose] def witnessNoCNF : CNF ℕ :=
  [[(0, true)], [(0, false)]]

/-- Concrete YES and NO witnesses for `reduceThreeSAT` and `MonotoneHalfGuardProblem`. -/
theorem reduceThreeSAT_yes_no_witness :
    (witnessYesCNF ∈ ThreeSAT ∧ reduceThreeSAT witnessYesCNF ∈ MonotoneHalfGuardProblem) ∧
    (witnessNoCNF ∉ ThreeSAT ∧ reduceThreeSAT witnessNoCNF ∉ MonotoneHalfGuardProblem) := by
  have hyes : witnessYesCNF ∈ ThreeSAT := by
    refine ⟨?_, fun _ ↦ false, ?_⟩
    · intro c hc; simp only [witnessYesCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · decide
  have hno : witnessNoCNF ∉ ThreeSAT := by
    rintro ⟨-, σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    have h1 := (Clause.eval_eq_true_iff σ [(0, true)]).mp (hσ [(0, true)] (by simp [witnessNoCNF]))
    have h2 := (Clause.eval_eq_true_iff σ [(0, false)]).mp
      (hσ [(0, false)] (by simp [witnessNoCNF]))
    simp only [List.mem_singleton, exists_eq_left] at h1 h2
    rw [h1] at h2; cases h2
  exact ⟨⟨hyes, (reduceThreeSAT_mem_iff witnessYesCNF).mp hyes⟩,
    ⟨hno, fun h ↦ hno ((reduceThreeSAT_mem_iff witnessNoCNF).mpr h)⟩⟩

end

end Papers.arxiv_2204_13143
