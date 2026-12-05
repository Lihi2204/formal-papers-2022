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

public import Papers.arxiv_2204_13143.CeilingGuard
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Floor Guarding, Boundary 4-Approximation, and Interior 8-Approximation (`arXiv:2204.13143`)

Combines Algorithm 1 (`Ceiling Guard`) with its vertical reflection to obtain a 2-approximation
`floorGuard` for the floor and a 4-approximation `boundaryGuard` for the entire boundary, then
adds at most one interior completion guard per consecutive pair of boundary-guard `x`-coordinates
to produce a complete 8-approximation `eightApproxGuard` for point half-guarding any `$x$-monotone`
polygon (`main.tex:264-271`).

## Main definitions

* `Papers.arxiv_2204_13143.floorGuardChains` / `floorGuard`: 2-approx floor half-guarding.
* `Papers.arxiv_2204_13143.boundaryGuardChains` / `boundaryGuard`: 4-approx boundary guarding.
* `Papers.arxiv_2204_13143.eightApproxChains` / `eightApproxGuard`: 8-approx full guarding.

## Main results

* `Papers.arxiv_2204_13143.floorGuard_isFloorGuardCover`
* `Papers.arxiv_2204_13143.floorGuard_card_le_two_mul`
* `Papers.arxiv_2204_13143.boundaryGuard_isBoundaryGuardCover`
* `Papers.arxiv_2204_13143.boundaryGuard_card_le_four_mul`
* `Papers.arxiv_2204_13143.eightApproxGuard_isHalfGuardCover`
* `Papers.arxiv_2204_13143.eightApproxGuard_card_le_eight_mul`
-/

public section

namespace Papers.arxiv_2204_13143

open Set Function Topology Filter

/-! ### Floor Guarding via Vertical Reflection (2-Approximation) -/

/-- Symmetric floor-guarding algorithm obtained by running Algorithm 1 on `C.reflect` and
reflecting the resulting guard coordinates back across the `x`-axis. -/
@[expose] noncomputable def floorGuardChains (C : XMonotoneChains) : List (ℝ × ℝ) :=
  (ceilingGuardChains C.reflect).map fun g ↦ (g.1, -g.2)

theorem floorGuardChains_eq (C : XMonotoneChains) :
    floorGuardChains C = (ceilingGuardChains C.reflect).map fun g ↦ (g.1, -g.2) := rfl

/-- 2-approximation floor half-guarding on an `$x$-monotone` simple polygon `P`. -/
noncomputable def floorGuard (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ((floorGuardChains (chainsOf P hM)).map fun g ↦ mkPlane g.1 g.2).toFinset

theorem floorGuardChains_in_region (C : XMonotoneChains) :
    ∀ g ∈ floorGuardChains C, mkPlane g.1 g.2 ∈ C.region := by
  intro g hg
  simp only [floorGuardChains, List.mem_map] at hg
  obtain ⟨p, hp, rfl⟩ := hg
  have hreg := ceilingGuardChains_in_region C.reflect p hp
  rw [C.mem_reflect_region_iff, reflectY_mkPlane] at hreg
  exact hreg

theorem floorGuardChains_covers (C : XMonotoneChains) :
    ∀ x ∈ Icc C.xL C.xR, ∃ g ∈ floorGuardChains C,
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.floorFun x)) := by
  intro x hx
  have hx' : x ∈ Icc C.reflect.xL C.reflect.xR := by
    rwa [C.reflect_xL, C.reflect_xR]
  obtain ⟨p, hp, hsees⟩ := ceilingGuardChains_covers C.reflect x hx'
  refine ⟨(p.1, -p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
  rw [← halfSees_reflectY_iff C, reflectY_mkPlane, reflectY_mkPlane, neg_neg, ← C.reflect_ceilFun]
  exact hsees

theorem floorGuardChains_length_le (C : XMonotoneChains) :
    (floorGuardChains C).length ≤ C.reflect.ceil.length - 1 := by
  unfold floorGuardChains
  rw [List.length_map]
  exact ceilingGuardChains_length_le C.reflect

theorem floorGuardChains_length_le_two_mul (C : XMonotoneChains)
    {O : Finset (EuclideanSpace ℝ (Fin 2))}
    (hO : IsFloorGuardCover C.toSimplePolygon C.toSimplePolygon_isXMonotone O) :
    (floorGuardChains C).length ≤ 2 * O.card := by
  classical
  let O' : Finset (EuclideanSpace ℝ (Fin 2)) := O.image reflectY
  have hO'_card : O'.card ≤ O.card := Finset.card_image_le
  have hM := C.toSimplePolygon_isXMonotone
  have hMr := C.reflect.toSimplePolygon_isXMonotone
  have hch := chains_eq_functions_of_boundary_eq (chainsOf_boundary C.toSimplePolygon hM)
  have hchr := chains_eq_functions_of_boundary_eq
    (chainsOf_boundary C.reflect.toSimplePolygon hMr)
  have hO'_cov : IsCeilingGuardCover C.reflect.toSimplePolygon hMr O' := by
    rw [isCeilingGuardCover_iff]
    rw [isFloorGuardCover_iff] at hO
    refine ⟨?_, ?_⟩
    · intro g hg
      obtain ⟨o, hoO, rfl⟩ := Finset.mem_image.mp hg
      rw [C.reflect.polygonRegion_toSimplePolygon, C.mem_reflect_region_iff, reflectY_reflectY,
        ← C.polygonRegion_toSimplePolygon]
      exact hO.1 o hoO
    · intro q hq
      rw [isCeilingPoint_iff] at hq
      have hqx1 : C.xL ≤ q 0 := by rw [← C.reflect_xL, hchr.1]; exact hq.1
      have hqx2 : q 0 ≤ C.xR := by rw [← C.reflect_xR, hchr.2.1]; exact hq.2.1
      have hqy : q 1 = -C.floorFun (q 0) := by
        rw [hq.2.2, ← hchr.2.2.2 (q 0) (by rw [C.reflect_xL, C.reflect_xR]; exact ⟨hqx1, hqx2⟩),
          C.reflect_ceilFun]
      have hrf : IsFloorPoint C.toSimplePolygon hM (reflectY q) := by
        rw [isFloorPoint_iff]
        refine ⟨by rw [reflectY_zero, ← hch.1]; exact hqx1,
          by rw [reflectY_zero, ← hch.2.1]; exact hqx2, ?_⟩
        rw [reflectY_one, reflectY_zero, ← hch.2.2.1 (q 0) ⟨hqx1, hqx2⟩, hqy, neg_neg]
      obtain ⟨o, hoO, hsees⟩ := hO.2 (reflectY q) hrf
      refine ⟨reflectY o, Finset.mem_image.mpr ⟨o, hoO, rfl⟩, ?_⟩
      have h := (halfSees_reflectY_iff C).mpr hsees
      rwa [reflectY_reflectY] at h
  have hlen : (floorGuardChains C).length = (ceilingGuardChains C.reflect).length :=
    List.length_map _
  rw [hlen]
  exact (ceilingGuardChains_length_le_two_mul C.reflect hO'_cov).trans
    (Nat.mul_le_mul_left 2 hO'_card)

theorem floorGuard_isFloorGuardCover
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P) :
    IsFloorGuardCover P hM (floorGuard P hM) := by
  set C := chainsOf P hM
  rw [isFloorGuardCover_iff]
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [floorGuard, List.mem_toFinset, List.mem_map] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    have hreg := floorGuardChains_in_region C p hp
    rwa [← chainsOf_region P hM] at hreg
  · intro q hq
    rw [isFloorPoint_iff] at hq
    obtain ⟨hx1, hx2, hy⟩ := hq
    obtain ⟨g, hgS, hsees⟩ := floorGuardChains_covers C (q 0) ⟨hx1, hx2⟩
    have hq_eq : mkPlane (q 0) (C.floorFun (q 0)) = q := by
      ext k; fin_cases k
      · simp [mkPlane_zero]
      · simp [mkPlane_one, hy, C]
    rw [hq_eq] at hsees
    refine ⟨mkPlane g.1 g.2, ?_, (halfSees_iff_chainsOf hM).mpr hsees⟩
    simp only [floorGuard, List.mem_toFinset, List.mem_map]
    exact ⟨g, hgS, rfl⟩

theorem floorGuard_card_le_two_mul
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P)
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (hO : IsFloorGuardCover P hM O) :
    (floorGuard P hM).card ≤ 2 * O.card := by
  set C := chainsOf P hM
  have hO_C : IsFloorGuardCover C.toSimplePolygon C.toSimplePolygon_isXMonotone O := by
    have hch := chains_eq_functions_of_boundary_eq (chainsOf_boundary C.toSimplePolygon
      C.toSimplePolygon_isXMonotone)
    rw [isFloorGuardCover_iff] at hO ⊢
    refine ⟨fun o ho ↦ ?_, fun q hq ↦ ?_⟩
    · rw [C.polygonRegion_toSimplePolygon, ← chainsOf_region P hM]; exact hO.1 o ho
    · have hqP : IsFloorPoint P hM q := by
        rw [isFloorPoint_iff] at hq ⊢
        refine ⟨by rw [hch.1]; exact hq.1, by rw [hch.2.1]; exact hq.2.1, ?_⟩
        rw [hch.2.2.1 (q 0) ⟨by rw [hch.1]; exact hq.1, by rw [hch.2.1]; exact hq.2.1⟩]
        exact hq.2.2
      obtain ⟨o, hoO, hsees⟩ := hO.2 q hqP
      exact ⟨o, hoO, (halfSees_iff_chainsOf hM).mp hsees⟩
  have hcard_le : (floorGuard P hM).card ≤ (floorGuardChains C).length := by
    unfold floorGuard
    exact (List.toFinset_card_le _).trans (by simp [C])
  exact hcard_le.trans (floorGuardChains_length_le_two_mul C hO_C)

/-! ### Boundary Guarding (4-Approximation) -/

/-- Combined boundary half-guarding list (`Ceiling Guard ++ Floor Guard`). -/
@[expose] noncomputable def boundaryGuardChains (C : XMonotoneChains) : List (ℝ × ℝ) :=
  ceilingGuardChains C ++ floorGuardChains C

theorem boundaryGuardChains_eq (C : XMonotoneChains) :
    boundaryGuardChains C = ceilingGuardChains C ++ floorGuardChains C := rfl

/-- 4-approximation boundary half-guarding on an `$x$-monotone` polygon `P`. -/
noncomputable def boundaryGuard (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ceilingGuard P hM ∪ floorGuard P hM

theorem boundaryGuardChains_in_region (C : XMonotoneChains) :
    ∀ g ∈ boundaryGuardChains C, mkPlane g.1 g.2 ∈ C.region := by
  intro g hg
  rcases List.mem_append.mp hg with hc | hf
  · exact ceilingGuardChains_in_region C g hc
  · exact floorGuardChains_in_region C g hf

theorem boundaryGuardChains_covers_ceil (C : XMonotoneChains) :
    ∀ x ∈ Icc C.xL C.xR, ∃ g ∈ boundaryGuardChains C,
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) := by
  intro x hx
  obtain ⟨g, hg, hsees⟩ := ceilingGuardChains_covers C x hx
  exact ⟨g, List.mem_append_left _ hg, hsees⟩

theorem boundaryGuardChains_covers_floor (C : XMonotoneChains) :
    ∀ x ∈ Icc C.xL C.xR, ∃ g ∈ boundaryGuardChains C,
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.floorFun x)) := by
  intro x hx
  obtain ⟨g, hg, hsees⟩ := floorGuardChains_covers C x hx
  exact ⟨g, List.mem_append_right _ hg, hsees⟩

private theorem isBoundaryGuardCover_iff_ceil_and_floor
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (hM : IsXMonotone P)
    {G : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsBoundaryGuardCover P G ↔ IsCeilingGuardCover P hM G ∧ IsFloorGuardCover P hM G := by
  rw [isBoundaryGuardCover_iff, isCeilingGuardCover_iff, isFloorGuardCover_iff]
  have hb := chainsOf_boundary P hM
  rw [XMonotoneChains.toSimplePolygon_boundary] at hb
  constructor
  · rintro ⟨hreg, hcov⟩
    refine ⟨⟨hreg, fun p hp ↦ ?_⟩, ⟨hreg, fun p hp ↦ ?_⟩⟩
    · rw [isCeilingPoint_iff] at hp
      exact hcov p (by rw [hb]; exact ⟨hp.1, hp.2.1, .inr hp.2.2⟩)
    · rw [isFloorPoint_iff] at hp
      exact hcov p (by rw [hb]; exact ⟨hp.1, hp.2.1, .inl hp.2.2⟩)
  · rintro ⟨⟨hreg, hc⟩, ⟨-, hf⟩⟩
    refine ⟨hreg, fun p hp ↦ ?_⟩
    rw [hb] at hp
    rcases hp.2.2 with hfl | hcl
    · exact hf p ((isFloorPoint_iff P hM p).mpr ⟨hp.1, hp.2.1, hfl⟩)
    · exact hc p ((isCeilingPoint_iff P hM p).mpr ⟨hp.1, hp.2.1, hcl⟩)

theorem boundaryGuardChains_length_le_four_mul (C : XMonotoneChains)
    {O : Finset (EuclideanSpace ℝ (Fin 2))}
    (hO : IsBoundaryGuardCover C.toSimplePolygon O) :
    (boundaryGuardChains C).length ≤ 4 * O.card := by
  rw [isBoundaryGuardCover_iff_ceil_and_floor C.toSimplePolygon_isXMonotone] at hO
  have h1 := ceilingGuardChains_length_le_two_mul C hO.1
  have h2 := floorGuardChains_length_le_two_mul C hO.2
  unfold boundaryGuardChains
  rw [List.length_append]
  omega

theorem boundaryGuard_isBoundaryGuardCover
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P) :
    IsBoundaryGuardCover P (boundaryGuard P hM) := by
  rw [isBoundaryGuardCover_iff_ceil_and_floor hM, isCeilingGuardCover_iff, isFloorGuardCover_iff]
  have hc := (isCeilingGuardCover_iff P hM _).mp (ceilingGuard_isCeilingGuardCover P hM)
  have hf := (isFloorGuardCover_iff P hM _).mp (floorGuard_isFloorGuardCover P hM)
  refine ⟨⟨fun g hg ↦ ?_, fun p hp ↦ ?_⟩, ⟨fun g hg ↦ ?_, fun p hp ↦ ?_⟩⟩
  · rcases Finset.mem_union.mp hg with h1 | h2
    · exact hc.1 g h1
    · exact hf.1 g h2
  · obtain ⟨g, hg, hsees⟩ := hc.2 p hp
    exact ⟨g, Finset.mem_union_left _ hg, hsees⟩
  · rcases Finset.mem_union.mp hg with h1 | h2
    · exact hc.1 g h1
    · exact hf.1 g h2
  · obtain ⟨g, hg, hsees⟩ := hf.2 p hp
    exact ⟨g, Finset.mem_union_right _ hg, hsees⟩

theorem boundaryGuard_card_le_four_mul
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P)
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (hO : IsBoundaryGuardCover P O) :
    (boundaryGuard P hM).card ≤ 4 * O.card := by
  rw [isBoundaryGuardCover_iff_ceil_and_floor hM] at hO
  have h1 := ceilingGuard_card_le_two_mul P hM hO.1
  have h2 := floorGuard_card_le_two_mul P hM hO.2
  have hu : (boundaryGuard P hM).card ≤ (ceilingGuard P hM).card + (floorGuard P hM).card :=
    Finset.card_union_le _ _
  omega

/-! ### Self-Contained Interior Completion (8-Approximation) -/

/-- Remove consecutive duplicate values from a sorted `List ℝ`. -/
@[expose] noncomputable def dedupSorted : List ℝ → List ℝ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x = y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

theorem dedupSorted_nil : dedupSorted [] = [] := rfl

theorem dedupSorted_singleton (x : ℝ) : dedupSorted [x] = [x] := rfl

theorem dedupSorted_cons_cons (x y : ℝ) (rest : List ℝ) :
    dedupSorted (x :: y :: rest) =
      if x = y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest) := rfl

private theorem length_dedupSorted_le (l : List ℝ) : (dedupSorted l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupSorted]
  | cons x tl ih =>
    cases tl with
    | nil => simp [dedupSorted]
    | cons y rest =>
      unfold dedupSorted
      split_ifs
      · exact ih.trans (by simp)
      · simp only [List.length_cons] at ih ⊢; omega

private theorem mem_dedupSorted_iff {x : ℝ} {l : List ℝ} : x ∈ dedupSorted l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupSorted]
  | cons a tl ih =>
    cases tl with
    | nil => simp [dedupSorted]
    | cons b rest =>
      unfold dedupSorted
      split_ifs with hab
      · simp only [List.mem_cons, ih, hab]; tauto
      · simp only [List.mem_cons, ih]

private theorem dedupSorted_strict_sorted {l : List ℝ} (hs : l.Pairwise (· ≤ ·)) :
    (dedupSorted l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [dedupSorted]
  | cons a tl ih =>
    cases tl with
    | nil => simp [dedupSorted]
    | cons b rest =>
      have ha := (List.pairwise_cons.mp hs).1
      have htl := (List.pairwise_cons.mp hs).2
      unfold dedupSorted
      split_ifs with hab
      · exact ih htl
      · rw [List.pairwise_cons]
        refine ⟨fun z hz ↦ ?_, ih htl⟩
        rw [mem_dedupSorted_iff] at hz
        have haz : a ≤ z := ha z hz
        rcases List.mem_cons.mp hz with rfl | hzrest
        · exact lt_of_le_of_ne haz hab
        · have hab_lt : a < b := lt_of_le_of_ne (ha b (by simp)) hab
          have hbz : b ≤ z := (List.pairwise_cons.mp htl).1 z hzrest
          exact lt_of_lt_of_le hab_lt hbz

/-- Sorted strictly increasing list of distinct `x`-coordinates of guards in `G`. -/
@[expose] noncomputable def guardXs (G : List (ℝ × ℝ)) : List ℝ :=
  dedupSorted (sortRealList (G.map Prod.fst))

/-- Exact arithmetic visibility test `HalfSees` for `g, q ∈ C.region`. -/
@[expose] noncomputable def halfSeesChainsBool (C : XMonotoneChains) (g q : ℝ × ℝ) : Bool :=
  decide (g.1 ≤ q.1) &&
    (decide (g.1 = q.1) ||
      decide (visLowerBound C g.1 q ≤ g.2 ∧ g.2 ≤ visUpperBound C g.1 q))

theorem halfSeesChainsBool_eq_true_iff (C : XMonotoneChains) {g q : ℝ × ℝ}
    (hg : mkPlane g.1 g.2 ∈ C.region) (hq : mkPlane q.1 q.2 ∈ C.region) :
    halfSeesChainsBool C g q = true ↔
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane q.1 q.2) := by
  unfold halfSeesChainsBool
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  have hgx1 : C.xL ≤ g.1 := by simpa using (C.mem_region_iff.mp hg).1
  have hgx2 : g.1 ≤ C.xR := by simpa using (C.mem_region_iff.mp hg).2.1
  constructor
  · rintro ⟨hle, heq | hvis⟩
    · exact halfSees_same_x C.toSimplePolygon_isXMonotone
        (by rw [C.polygonRegion_toSimplePolygon]; exact hg)
        (by rw [C.polygonRegion_toSimplePolygon]; exact hq) (by simp [heq])
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact halfSees_same_x C.toSimplePolygon_isXMonotone
          (by rw [C.polygonRegion_toSimplePolygon]; exact hg)
          (by rw [C.polygonRegion_toSimplePolygon]; exact hq) (by simp [heq])
      · exact (halfSees_vertical_interval_iff C hgx1 hgx2 hq hlt).mpr hvis
  · intro hsees
    have hle : g.1 ≤ q.1 := by
      simpa [mkPlane_zero] using ((halfSees_iff _ _ _).mp hsees).2.2.1
    refine ⟨hle, ?_⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact .inl heq
    · exact .inr ((halfSees_vertical_interval_iff C hgx1 hgx2 hq hlt).mp hsees)

/-- Constructive single interior completion guard for the strip `(x₁, x₂)` between consecutive
boundary-guard `x`-coordinates `x₁ < x₂`. -/
@[expose] noncomputable def gapGuard (C : XMonotoneChains) (G : List (ℝ × ℝ))
    (x₁ x₂ : ℝ) : Option (ℝ × ℝ) :=
  let t2 := C.ceilFun x₂
  let b2 := C.floorFun x₂
  match
    G.find? (fun g ↦ decide (g.1 ≤ x₁) && halfSeesChainsBool C g (x₂, t2)),
    G.find? (fun g ↦ decide (g.1 ≤ x₁) && halfSeesChainsBool C g (x₂, b2))
  with
  | some gT, some gB =>
    let t1 := gT.2 + (t2 - gT.2) * ((x₁ - gT.1) / (x₂ - gT.1))
    let b1 := gB.2 + (b2 - gB.2) * ((x₁ - gB.1) / (x₂ - gB.1))
    if b1 ≤ t1 then some (x₁, (b1 + t1) / 2)
    else
      let d0 := b1 - t1
      let d1 := t2 - b2
      let lam := d0 / (d0 + d1)
      some (x₁ + lam * (x₂ - x₁), t1 + lam * (t2 - t1))
  | _, _ => none

/-- Interior completion guards across consecutive boundary-guard `x`-coordinates (`≤ |G| - 1`). -/
@[expose] noncomputable def interiorGuardsChains (C : XMonotoneChains) (G : List (ℝ × ℝ)) :
    List (ℝ × ℝ) :=
  let xs := guardXs G
  (xs.zip xs.tail).filterMap fun p ↦ gapGuard C G p.1 p.2

/-- Complete 8-approximation guard list on `XMonotoneChains`. -/
@[expose] noncomputable def eightApproxChains (C : XMonotoneChains) : List (ℝ × ℝ) :=
  let G := boundaryGuardChains C
  G ++ interiorGuardsChains C G

theorem guardXs_eq (G : List (ℝ × ℝ)) :
    guardXs G = dedupSorted (sortRealList (G.map Prod.fst)) := rfl

theorem halfSeesChainsBool_eq (C : XMonotoneChains) (g q : ℝ × ℝ) :
    halfSeesChainsBool C g q =
      (decide (g.1 ≤ q.1) &&
        (decide (g.1 = q.1) ||
          decide (visLowerBound C g.1 q ≤ g.2 ∧ g.2 ≤ visUpperBound C g.1 q))) := rfl

theorem gapGuard_eq (C : XMonotoneChains) (G : List (ℝ × ℝ)) (x₁ x₂ : ℝ) :
    gapGuard C G x₁ x₂ =
      let t2 := C.ceilFun x₂
      let b2 := C.floorFun x₂
      match
        G.find? (fun g ↦ decide (g.1 ≤ x₁) && halfSeesChainsBool C g (x₂, t2)),
        G.find? (fun g ↦ decide (g.1 ≤ x₁) && halfSeesChainsBool C g (x₂, b2))
      with
      | some gT, some gB =>
        let t1 := gT.2 + (t2 - gT.2) * ((x₁ - gT.1) / (x₂ - gT.1))
        let b1 := gB.2 + (b2 - gB.2) * ((x₁ - gB.1) / (x₂ - gB.1))
        if b1 ≤ t1 then some (x₁, (b1 + t1) / 2)
        else
          let d0 := b1 - t1
          let d1 := t2 - b2
          let lam := d0 / (d0 + d1)
          some (x₁ + lam * (x₂ - x₁), t1 + lam * (t2 - t1))
      | _, _ => none := rfl

theorem interiorGuardsChains_eq (C : XMonotoneChains) (G : List (ℝ × ℝ)) :
    interiorGuardsChains C G =
      let xs := guardXs G
      (xs.zip xs.tail).filterMap fun p ↦ gapGuard C G p.1 p.2 := rfl

theorem eightApproxChains_eq (C : XMonotoneChains) :
    eightApproxChains C =
      let G := boundaryGuardChains C
      G ++ interiorGuardsChains C G := rfl

/-- Complete 8-approximation point half-guarding algorithm on any `$x$-monotone` polygon `P`. -/
noncomputable def eightApproxGuard (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ((eightApproxChains (chainsOf P hM)).map fun g ↦ mkPlane g.1 g.2).toFinset

/-! ### Affine Crossing and Connectedness Lemmas for Interior Coverage -/

/-- If two guards `gHi, gLo ∈ C.region` strictly left of `xq` both see `p ∈ C.region` (`xq ≤ p 0`),
with `lineHeight gLo p xq < yq < lineHeight gHi p xq`, then one of `gHi, gLo` sees `(xq, yq)`. -/
private theorem halfSees_of_above_and_below_same_target (C : XMonotoneChains)
    {gHi gLo p : EuclideanSpace ℝ (Fin 2)} {xq yq : ℝ}
    (hq : mkPlane xq yq ∈ C.region)
    (hHi_lt : gHi 0 < xq) (hLo_lt : gLo 0 < xq) (hxq_p : xq ≤ p 0)
    (hHi_sees : HalfSees C.toSimplePolygon gHi p)
    (hLo_sees : HalfSees C.toSimplePolygon gLo p)
    (hlo : lineHeight gLo p xq < yq) (hhi : yq < lineHeight gHi p xq) :
    HalfSees C.toSimplePolygon gHi (mkPlane xq yq) ∨
      HalfSees C.toSimplePolygon gLo (mkPlane xq yq) := by
  have hM := C.toSimplePolygon_isXMonotone
  have hreg := C.polygonRegion_toSimplePolygon
  have hHi_reg : gHi ∈ polygonRegion C.toSimplePolygon := ((halfSees_iff _ _ _).mp hHi_sees).1
  have hLo_reg : gLo ∈ polygonRegion C.toSimplePolygon := ((halfSees_iff _ _ _).mp hLo_sees).1
  have hp_reg : p ∈ polygonRegion C.toSimplePolygon := ((halfSees_iff _ _ _).mp hHi_sees).2.1
  have hq_reg : mkPlane xq yq ∈ polygonRegion C.toSimplePolygon := by rw [hreg]; exact hq
  -- Note `xq < p 0` strictly (if `xq = p 0` then both lineHeights equal `p 1`, impossible!):
  have hxq_lt_p : xq < p 0 := by
    rcases eq_or_lt_of_le hxq_p with heq | hlt
    · have h1 : lineHeight gHi p (p 0) = p 1 := by
        have hne : p 0 - gHi 0 ≠ 0 := (sub_pos.mpr (hHi_lt.trans_le hxq_p)).ne'
        simp only [lineHeight_eq]; field_simp; ring
      have h2 : lineHeight gLo p (p 0) = p 1 := by
        have hne : p 0 - gLo 0 ≠ 0 := (sub_pos.mpr (hLo_lt.trans_le hxq_p)).ne'
        simp only [lineHeight_eq]; field_simp; ring
      rw [heq] at hlo hhi; linarith
    · exact hlt
  have hHi_bnd := ((halfSees_iff_region_bounds hM hHi_reg hp_reg).mp hHi_sees).2
    (hHi_lt.trans hxq_lt_p)
  have hLo_bnd := ((halfSees_iff_region_bounds hM hLo_reg hp_reg).mp hLo_sees).2
    (hLo_lt.trans hxq_lt_p)
  -- Since `lineHeight gHi p x - lineHeight gLo p x` vanishes at `p 0` and is positive at
  -- `xq < p 0`, it is positive for EVERY `x < p 0`!
  have hdiff_pos : ∀ x, x < p 0 → lineHeight gLo p x < lineHeight gHi p x := by
    intro x hx
    have h1 : 0 < p 0 - gHi 0 := sub_pos.mpr (hHi_lt.trans hxq_lt_p)
    have h2 : 0 < p 0 - gLo 0 := sub_pos.mpr (hLo_lt.trans hxq_lt_p)
    have h3 : 0 < p 0 - xq := sub_pos.mpr hxq_lt_p
    have h4 : 0 < p 0 - x := sub_pos.mpr hx
    have hrew : ∀ (g : EuclideanSpace ℝ (Fin 2)) (z : ℝ), p 0 - g 0 ≠ 0 →
        lineHeight g p z = p 1 - ((p 1 - g 1) / (p 0 - g 0)) * (p 0 - z) := by
      intro g z hne; simp only [lineHeight_eq]; field_simp; ring
    rw [hrew gHi x h1.ne', hrew gLo x h2.ne']
    rw [hrew gHi xq h1.ne'] at hhi
    rw [hrew gLo xq h2.ne'] at hlo
    have hslope : (p 1 - gHi 1) / (p 0 - gHi 0) < (p 1 - gLo 1) / (p 0 - gLo 0) := by
      have hprod : ((p 1 - gLo 1) / (p 0 - gLo 0) - (p 1 - gHi 1) / (p 0 - gHi 0)) * (p 0 - xq) >
          0 := by nlinarith
      have := pos_of_mul_pos_left hprod h3.le
      linarith
    nlinarith
  rcases le_total (gLo 0) (gHi 0) with hle | hle
  · -- `gLo 0 ≤ gHi 0`: `gHi` sees `(xq, yq)`!
    left
    rw [halfSees_iff_region_bounds hM hHi_reg hq_reg]
    refine ⟨by simpa [mkPlane_zero] using hHi_lt.le, fun _ t ⟨ht1, ht2⟩ ↦ ?_⟩
    simp only [mkPlane_zero] at ht2
    have hlo_t : (chainsOf C.toSimplePolygon hM).floorFun t ≤ lineHeight gLo p t :=
      (hLo_bnd t ⟨hle.trans_lt ht1, ht2.trans hxq_lt_p⟩).1
    have hhi_t : lineHeight gHi p t ≤ (chainsOf C.toSimplePolygon hM).ceilFun t :=
      (hHi_bnd t ⟨ht1, ht2.trans hxq_lt_p⟩).2
    -- Convexity on `[gHi 0, xq]` gives
    -- `lineHeight gLo p t ≤ lineHeight gHi q t ≤ lineHeight gHi p t`:
    have hgHi_at : lineHeight gLo p (gHi 0) < gHi 1 := by
      have h := hdiff_pos (gHi 0) (hHi_lt.trans hxq_lt_p)
      have heq : lineHeight gHi p (gHi 0) = gHi 1 := by simp [lineHeight_eq]
      linarith
    set lam := (t - gHi 0) / (xq - gHi 0)
    have hlam0 : 0 < lam := div_pos (sub_pos.mpr ht1) (sub_pos.mpr hHi_lt)
    have hlam1 : lam < 1 := (div_lt_one (sub_pos.mpr hHi_lt)).mpr (sub_lt_sub_right ht2 (gHi 0))
    have hL_lin : lineHeight gLo p t =
        (1 - lam) * lineHeight gLo p (gHi 0) + lam * lineHeight gLo p xq := by
      have hne1 : p 0 - gLo 0 ≠ 0 := (sub_pos.mpr (hLo_lt.trans hxq_lt_p)).ne'
      have hne2 : xq - gHi 0 ≠ 0 := (sub_pos.mpr hHi_lt).ne'
      simp only [lam, lineHeight_eq]; field_simp; ring
    have hH_lin : lineHeight gHi p t = (1 - lam) * gHi 1 + lam * lineHeight gHi p xq := by
      have hne1 : p 0 - gHi 0 ≠ 0 := (sub_pos.mpr (hHi_lt.trans hxq_lt_p)).ne'
      have hne2 : xq - gHi 0 ≠ 0 := (sub_pos.mpr hHi_lt).ne'
      simp only [lam, lineHeight_eq]; field_simp; ring
    have hQ_lin : lineHeight gHi (mkPlane xq yq) t = (1 - lam) * gHi 1 + lam * yq := by
      have hne : xq - gHi 0 ≠ 0 := (sub_pos.mpr hHi_lt).ne'
      simp only [lam, lineHeight_eq, mkPlane_zero, mkPlane_one]; field_simp; ring
    refine ⟨?_, ?_⟩ <;> nlinarith
  · -- `gHi 0 ≤ gLo 0`: `gLo` sees `(xq, yq)`!
    right
    rw [halfSees_iff_region_bounds hM hLo_reg hq_reg]
    refine ⟨by simpa [mkPlane_zero] using hLo_lt.le, fun _ t ⟨ht1, ht2⟩ ↦ ?_⟩
    simp only [mkPlane_zero] at ht2
    have hlo_t : (chainsOf C.toSimplePolygon hM).floorFun t ≤ lineHeight gLo p t :=
      (hLo_bnd t ⟨ht1, ht2.trans hxq_lt_p⟩).1
    have hhi_t : lineHeight gHi p t ≤ (chainsOf C.toSimplePolygon hM).ceilFun t :=
      (hHi_bnd t ⟨hle.trans_lt ht1, ht2.trans hxq_lt_p⟩).2
    have hgLo_at : gLo 1 < lineHeight gHi p (gLo 0) := by
      have h := hdiff_pos (gLo 0) (hLo_lt.trans hxq_lt_p)
      have heq : lineHeight gLo p (gLo 0) = gLo 1 := by simp [lineHeight_eq]
      linarith
    set lam := (t - gLo 0) / (xq - gLo 0)
    have hlam0 : 0 < lam := div_pos (sub_pos.mpr ht1) (sub_pos.mpr hLo_lt)
    have hlam1 : lam < 1 := (div_lt_one (sub_pos.mpr hLo_lt)).mpr (sub_lt_sub_right ht2 (gLo 0))
    have hL_lin : lineHeight gLo p t = (1 - lam) * gLo 1 + lam * lineHeight gLo p xq := by
      have hne1 : p 0 - gLo 0 ≠ 0 := (sub_pos.mpr (hLo_lt.trans hxq_lt_p)).ne'
      have hne2 : xq - gLo 0 ≠ 0 := (sub_pos.mpr hLo_lt).ne'
      simp only [lam, lineHeight_eq]; field_simp; ring
    have hH_lin : lineHeight gHi p t =
        (1 - lam) * lineHeight gHi p (gLo 0) + lam * lineHeight gHi p xq := by
      have hne1 : p 0 - gHi 0 ≠ 0 := (sub_pos.mpr (hHi_lt.trans hxq_lt_p)).ne'
      have hne2 : xq - gLo 0 ≠ 0 := (sub_pos.mpr hLo_lt).ne'
      simp only [lam, lineHeight_eq]; field_simp; ring
    have hQ_lin : lineHeight gLo (mkPlane xq yq) t = (1 - lam) * gLo 1 + lam * yq := by
      have hne : xq - gLo 0 ≠ 0 := (sub_pos.mpr hLo_lt).ne'
      simp only [lam, lineHeight_eq, mkPlane_zero, mkPlane_one]; field_simp; ring
    refine ⟨?_, ?_⟩ <;> nlinarith

/-- If a guard `g` (`g 0 < xq ≤ p 0`) sees `p` and `lineHeight g p xq = yq`, then `g` sees
`(xq, yq)`. -/
private theorem halfSees_of_lineHeight_eq (C : XMonotoneChains)
    {g p : EuclideanSpace ℝ (Fin 2)} {xq yq : ℝ}
    (hg_lt : g 0 < xq) (hxq_p : xq ≤ p 0)
    (hsees : HalfSees C.toSimplePolygon g p) (heq : lineHeight g p xq = yq) :
    HalfSees C.toSimplePolygon g (mkPlane xq yq) := by
  have hreg := ((halfSees_iff _ _ _).mp hsees)
  have hq_seg : mkPlane xq yq ∈ segment ℝ g p := by
    rw [mem_segment_iff_lineHeight (hg_lt.trans_le hxq_p)]
    exact ⟨⟨by simpa [mkPlane_zero] using hg_lt.le, by simpa [mkPlane_zero] using hxq_p⟩,
      by simpa [mkPlane_zero, mkPlane_one] using heq.symm⟩
  rw [halfSees_iff]
  refine ⟨hreg.1, hreg.2.2.2 hq_seg, by simpa [mkPlane_zero] using hg_lt.le, ?_⟩
  exact ((convex_segment g p).segment_subset (left_mem_segment ℝ g p) hq_seg).trans hreg.2.2.2

/-- **Connectedness Sign-Invariance Lemma**: along any continuous curve `γ : Icc a b → C.region`
lying at `x ≥ xq` and completely covered by a finite guard set `H` strictly left of `xq`, if
`q = (xq, yq)` is unseen by `H`, then no two guards seeing points on `γ` can pass on opposite sides
(above vs. below) of `q` at `x = xq`. -/
private theorem curve_no_both_sides (C : XMonotoneChains) {H : List (ℝ × ℝ)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b xq yq : ℝ}
    (hγ_cont : ContinuousOn γ (Icc a b))
    (hγ_right : ∀ t ∈ Icc a b, xq ≤ (γ t) 0)
    (hH_left : ∀ g ∈ H, g.1 < xq)
    (hH_cov : ∀ t ∈ Icc a b, ∃ g ∈ H, HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (γ t))
    (hq : mkPlane xq yq ∈ C.region)
    (hq_unseen : ∀ g ∈ H, ¬ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane xq yq))
    {t1 t2 : ℝ} (ht1 : t1 ∈ Icc a b) (ht2 : t2 ∈ Icc a b)
    {g1 g2 : ℝ × ℝ} (hg1 : g1 ∈ H) (hg2 : g2 ∈ H)
    (hsees1 : HalfSees C.toSimplePolygon (mkPlane g1.1 g1.2) (γ t1))
    (hsees2 : HalfSees C.toSimplePolygon (mkPlane g2.1 g2.2) (γ t2))
    (habove : yq < lineHeight (mkPlane g1.1 g1.2) (γ t1) xq)
    (hbelow : lineHeight (mkPlane g2.1 g2.2) (γ t2) xq < yq) : False := by
  let U_hi : Set ℝ := {t | t ∈ Icc a b ∧
    ∃ g ∈ H, HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (γ t) ∧
      yq ≤ lineHeight (mkPlane g.1 g.2) (γ t) xq}
  let U_lo : Set ℝ := {t | t ∈ Icc a b ∧
    ∃ g ∈ H, HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (γ t) ∧
      lineHeight (mkPlane g.1 g.2) (γ t) xq ≤ yq}
  -- Both `U_hi` and `U_lo` are closed in `ℝ`:
  have hclosed_piece : ∀ (g : ℝ × ℝ), g ∈ H →
      IsClosed {t | t ∈ Icc a b ∧ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (γ t) ∧
        yq ≤ lineHeight (mkPlane g.1 g.2) (γ t) xq} ∧
      IsClosed {t | t ∈ Icc a b ∧ HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (γ t) ∧
        lineHeight (mkPlane g.1 g.2) (γ t) xq ≤ yq} := by
    intro g hgH
    have hg_lt : g.1 < xq := hH_left g hgH
    have hcont_lh : ContinuousOn (fun t ↦ lineHeight (mkPlane g.1 g.2) (γ t) xq) (Icc a b) := by
      simp only [lineHeight_eq]
      have h0 : ContinuousOn (fun t ↦ (γ t) 0) (Icc a b) :=
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hγ_cont)
      have h1 : ContinuousOn (fun t ↦ (γ t) 1) (Icc a b) :=
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hγ_cont)
      refine continuousOn_const.add ((h1.sub continuousOn_const).mul ?_)
      refine continuousOn_const.div (h0.sub continuousOn_const) fun t ht ↦ ?_
      simp only [mkPlane_zero]
      exact (sub_pos.mpr (hg_lt.trans_le (hγ_right t ht))).ne'
    have hcl_sees : IsClosed {t | t ∈ Icc a b ∧
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (γ t)} :=
      hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_halfSees_right C.toSimplePolygon_isXMonotone (mkPlane g.1 g.2))
    have hcl_ge : IsClosed {t | t ∈ Icc a b ∧ yq ≤ lineHeight (mkPlane g.1 g.2) (γ t) xq} :=
      hcont_lh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hcl_le : IsClosed {t | t ∈ Icc a b ∧ lineHeight (mkPlane g.1 g.2) (γ t) xq ≤ yq} :=
      hcont_lh.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    refine ⟨?_, ?_⟩
    · convert hcl_sees.inter hcl_ge using 1; ext t; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
    · convert hcl_sees.inter hcl_le using 1; ext t; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
  have hcl_hi : IsClosed U_hi := by
    have heq : U_hi = ⋃ g ∈ H.toFinset, {t | t ∈ Icc a b ∧
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (γ t) ∧
        yq ≤ lineHeight (mkPlane g.1 g.2) (γ t) xq} := by
      ext t
      simp only [U_hi, mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset]
      constructor
      · rintro ⟨ht, g, hg, h1, h2⟩; exact ⟨g, hg, ht, h1, h2⟩
      · rintro ⟨g, hg, ht, h1, h2⟩; exact ⟨ht, g, hg, h1, h2⟩
    rw [heq]
    exact isClosed_biUnion_finset fun g hg ↦ (hclosed_piece g (List.mem_toFinset.mp hg)).1
  have hcl_lo : IsClosed U_lo := by
    have heq : U_lo = ⋃ g ∈ H.toFinset, {t | t ∈ Icc a b ∧
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (γ t) ∧
        lineHeight (mkPlane g.1 g.2) (γ t) xq ≤ yq} := by
      ext t
      simp only [U_lo, mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset]
      constructor
      · rintro ⟨ht, g, hg, h1, h2⟩; exact ⟨g, hg, ht, h1, h2⟩
      · rintro ⟨g, hg, ht, h1, h2⟩; exact ⟨ht, g, hg, h1, h2⟩
    rw [heq]
    exact isClosed_biUnion_finset fun g hg ↦ (hclosed_piece g (List.mem_toFinset.mp hg)).2
  have hcov_union : Icc a b ⊆ U_hi ∪ U_lo := by
    intro t ht
    obtain ⟨g, hgH, hsees⟩ := hH_cov t ht
    rcases le_total yq (lineHeight (mkPlane g.1 g.2) (γ t) xq) with h | h
    · exact .inl ⟨ht, g, hgH, hsees, h⟩
    · exact .inr ⟨ht, g, hgH, hsees, h⟩
  have hne_inter : (Icc a b ∩ (U_hi ∩ U_lo)).Nonempty := by
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub := isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc
      U_hi U_lo hcl_hi hcl_lo hcov_union (by rw [hdisj])
    rcases hsub with hsub_hi | hsub_lo
    · have ht2_hi : t2 ∈ U_hi := hsub_hi ht2
      have ht2_lo : t2 ∈ U_lo := ⟨ht2, g2, hg2, hsees2, hbelow.le⟩
      have hmem : t2 ∈ Icc a b ∩ (U_hi ∩ U_lo) := ⟨ht2, ht2_hi, ht2_lo⟩
      rw [hdisj] at hmem; exact hmem
    · have ht1_lo : t1 ∈ U_lo := hsub_lo ht1
      have ht1_hi : t1 ∈ U_hi := ⟨ht1, g1, hg1, hsees1, habove.le⟩
      have hmem : t1 ∈ Icc a b ∩ (U_hi ∩ U_lo) := ⟨ht1, ht1_hi, ht1_lo⟩
      rw [hdisj] at hmem; exact hmem
  obtain ⟨t0, ht0, ⟨-, gHi, hgHi, hseesHi, hgeHi⟩, ⟨-, gLo, hgLo, hseesLo, hleLo⟩⟩ := hne_inter
  have hne_Hi : lineHeight (mkPlane gHi.1 gHi.2) (γ t0) xq ≠ yq := fun heq ↦
    hq_unseen gHi hgHi (halfSees_of_lineHeight_eq C (by simpa using hH_left gHi hgHi)
      (hγ_right t0 ht0) hseesHi heq)
  have hne_Lo : lineHeight (mkPlane gLo.1 gLo.2) (γ t0) xq ≠ yq := fun heq ↦
    hq_unseen gLo hgLo (halfSees_of_lineHeight_eq C (by simpa using hH_left gLo hgLo)
      (hγ_right t0 ht0) hseesLo heq)
  have hgtHi : yq < lineHeight (mkPlane gHi.1 gHi.2) (γ t0) xq :=
    lt_of_le_of_ne hgeHi (Ne.symm hne_Hi)
  have hltLo : lineHeight (mkPlane gLo.1 gLo.2) (γ t0) xq < yq :=
    lt_of_le_of_ne hleLo hne_Lo
  rcases halfSees_of_above_and_below_same_target C hq (by simpa using hH_left gHi hgHi)
      (by simpa using hH_left gLo hgLo) (hγ_right t0 ht0) hseesHi hseesLo hltLo hgtHi with h | h
  · exact hq_unseen gHi hgHi h
  · exact hq_unseen gLo hgLo h

/-! ### Complete 8-Approximation Coverage and Cardinality Theorems -/

private theorem gapGuard_spec (C : XMonotoneChains) {G : List (ℝ × ℝ)}
    (hG_reg : ∀ g ∈ G, mkPlane g.1 g.2 ∈ C.region)
    {x₁ x₂ : ℝ} (hx1_ge : C.xL ≤ x₁) (hx12 : x₁ < x₂) (hx2_le : x₂ ≤ C.xR)
    (hT_ex : ∃ g ∈ G, g.1 ≤ x₁ ∧
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x₂ (C.ceilFun x₂)))
    (hB_ex : ∃ g ∈ G, g.1 ≤ x₁ ∧
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x₂ (C.floorFun x₂))) :
    ∃ h : ℝ × ℝ, gapGuard C G x₁ x₂ = some h ∧ mkPlane h.1 h.2 ∈ C.region ∧
      ∀ (xq yq : ℝ), x₁ < xq → xq < x₂ → mkPlane xq yq ∈ C.region →
        (∀ g ∈ G, g.1 ≤ x₁ →
          HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x₂ (C.ceilFun x₂)) →
          yq < lineHeight (mkPlane g.1 g.2) (mkPlane x₂ (C.ceilFun x₂)) xq) →
        (∀ g ∈ G, g.1 ≤ x₁ →
          HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x₂ (C.floorFun x₂)) →
          lineHeight (mkPlane g.1 g.2) (mkPlane x₂ (C.floorFun x₂)) xq < yq) →
        HalfSees C.toSimplePolygon (mkPlane h.1 h.2) (mkPlane xq yq) := by
  have hM := C.toSimplePolygon_isXMonotone
  have hch := chains_eq_functions_of_boundary_eq (chainsOf_boundary C.toSimplePolygon hM)
  have hreg := C.polygonRegion_toSimplePolygon
  have hpT_reg : mkPlane x₂ (C.ceilFun x₂) ∈ C.region :=
    C.mem_region_iff.mpr ⟨hx1_ge.trans hx12.le, hx2_le,
      C.floorFun_le_ceilFun (hx1_ge.trans hx12.le) hx2_le, le_rfl⟩
  have hpB_reg : mkPlane x₂ (C.floorFun x₂) ∈ C.region :=
    C.mem_region_iff.mpr ⟨hx1_ge.trans hx12.le, hx2_le, le_rfl,
      C.floorFun_le_ceilFun (hx1_ge.trans hx12.le) hx2_le⟩
  have hfindT_ne : (G.find? fun g ↦
      decide (g.1 ≤ x₁) && halfSeesChainsBool C g (x₂, C.ceilFun x₂)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨g, hg, hle, hsees⟩ := hT_ex
    refine ⟨g, hg, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hle, (halfSeesChainsBool_eq_true_iff C (q := (x₂, C.ceilFun x₂))
      (hG_reg g hg) hpT_reg).mpr hsees⟩
  have hfindB_ne : (G.find? fun g ↦
      decide (g.1 ≤ x₁) && halfSeesChainsBool C g (x₂, C.floorFun x₂)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨g, hg, hle, hsees⟩ := hB_ex
    refine ⟨g, hg, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hle, (halfSeesChainsBool_eq_true_iff C (q := (x₂, C.floorFun x₂))
      (hG_reg g hg) hpB_reg).mpr hsees⟩
  obtain ⟨gT, hgT_eq⟩ := Option.isSome_iff_exists.mp hfindT_ne
  obtain ⟨gB, hgB_eq⟩ := Option.isSome_iff_exists.mp hfindB_ne
  have hgT_mem : gT ∈ G := List.mem_of_find?_eq_some hgT_eq
  have hgB_mem : gB ∈ G := List.mem_of_find?_eq_some hgB_eq
  have hgT_p := List.find?_some hgT_eq
  have hgB_p := List.find?_some hgB_eq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgT_p hgB_p
  have hgT_le : gT.1 ≤ x₁ := hgT_p.1
  have hgB_le : gB.1 ≤ x₁ := hgB_p.1
  have hgT_sees : HalfSees C.toSimplePolygon (mkPlane gT.1 gT.2) (mkPlane x₂ (C.ceilFun x₂)) :=
    (halfSeesChainsBool_eq_true_iff C (hG_reg gT hgT_mem) hpT_reg).mp hgT_p.2
  have hgB_sees : HalfSees C.toSimplePolygon (mkPlane gB.1 gB.2) (mkPlane x₂ (C.floorFun x₂)) :=
    (halfSeesChainsBool_eq_true_iff C (hG_reg gB hgB_mem) hpB_reg).mp hgB_p.2
  set t2 := C.ceilFun x₂
  set b2 := C.floorFun x₂
  set t1 := gT.2 + (t2 - gT.2) * ((x₁ - gT.1) / (x₂ - gT.1))
  set b1 := gB.2 + (b2 - gB.2) * ((x₁ - gB.1) / (x₂ - gB.1))
  -- Define affine top/bottom envelopes `T(x)` and `B(x)` on `[x₁, x₂]`:
  have hT_eq_lh : ∀ x, lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) x =
      t1 + (t2 - t1) * ((x - x₁) / (x₂ - x₁)) := by
    intro x
    have h1 : x₂ - gT.1 ≠ 0 := (sub_pos.mpr (hgT_le.trans_lt hx12)).ne'
    have h2 : x₂ - x₁ ≠ 0 := (sub_pos.mpr hx12).ne'
    simp only [t1, lineHeight_eq, mkPlane_zero, mkPlane_one]; field_simp; ring
  have hB_eq_lh : ∀ x, lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) x =
      b1 + (b2 - b1) * ((x - x₁) / (x₂ - x₁)) := by
    intro x
    have h1 : x₂ - gB.1 ≠ 0 := (sub_pos.mpr (hgB_le.trans_lt hx12)).ne'
    have h2 : x₂ - x₁ ≠ 0 := (sub_pos.mpr hx12).ne'
    simp only [b1, lineHeight_eq, mkPlane_zero, mkPlane_one]; field_simp; ring
  have hT_in_reg : ∀ x ∈ Icc x₁ x₂,
      C.floorFun x ≤ lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) x ∧
      lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) x ≤ C.ceilFun x := by
    intro x hx
    have hseg := ((halfSees_iff _ _ _).mp hgT_sees).2.2.2
    have hmem : mkPlane x (lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) x) ∈
        segment ℝ (mkPlane gT.1 gT.2) (mkPlane x₂ t2) := by
      rw [mem_segment_iff_lineHeight (by simpa [mkPlane_zero] using hgT_le.trans_lt hx12)]
      exact ⟨⟨by simpa [mkPlane_zero] using hgT_le.trans hx.1,
        by simpa [mkPlane_zero] using hx.2⟩, by simp [mkPlane_zero, mkPlane_one]⟩
    have hr := hseg hmem
    rw [hreg, C.mem_region_iff] at hr
    simpa [mkPlane_zero, mkPlane_one] using hr.2.2
  have hB_in_reg : ∀ x ∈ Icc x₁ x₂,
      C.floorFun x ≤ lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) x ∧
      lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) x ≤ C.ceilFun x := by
    intro x hx
    have hseg := ((halfSees_iff _ _ _).mp hgB_sees).2.2.2
    have hmem : mkPlane x (lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) x) ∈
        segment ℝ (mkPlane gB.1 gB.2) (mkPlane x₂ b2) := by
      rw [mem_segment_iff_lineHeight (by simpa [mkPlane_zero] using hgB_le.trans_lt hx12)]
      exact ⟨⟨by simpa [mkPlane_zero] using hgB_le.trans hx.1,
        by simpa [mkPlane_zero] using hx.2⟩, by simp [mkPlane_zero, mkPlane_one]⟩
    have hr := hseg hmem
    rw [hreg, C.mem_region_iff] at hr
    simpa [mkPlane_zero, mkPlane_one] using hr.2.2
  -- Generic convexity helper: if `x₁ ≤ xh < xq < x₂`, `B(xh) ≤ yh ≤ T(xh)`, and
  -- `B(xq) < yq < T(xq)`, then `(xh, yh)` half-sees `(xq, yq)`!
  have hconv_sees : ∀ {xh yh xq yq : ℝ}, x₁ ≤ xh → xh < xq → xq < x₂ →
      lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) xh ≤ yh →
      yh ≤ lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) xh →
      lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) xq < yq →
      yq < lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) xq →
      mkPlane xq yq ∈ C.region →
      HalfSees C.toSimplePolygon (mkPlane xh yh) (mkPlane xq yq) := by
    intro xh yh xq yq hxh1 hxhq hxq2 hBh hTh hBq hTq hq_reg
    have hh_reg : mkPlane xh yh ∈ C.region := by
      have h1 := hB_in_reg xh ⟨hxh1, (hxhq.trans hxq2).le⟩
      have h2 := hT_in_reg xh ⟨hxh1, (hxhq.trans hxq2).le⟩
      exact C.mem_region_iff.mpr ⟨by simpa using hx1_ge.trans hxh1,
        by simpa using (hxhq.trans hxq2).le.trans hx2_le,
        by simpa using h1.1.trans hBh, by simpa using hTh.trans h2.2⟩
    rw [halfSees_iff_region_bounds hM (by rw [hreg]; exact hh_reg) (by rw [hreg]; exact hq_reg)]
    refine ⟨by simpa [mkPlane_zero] using hxhq.le, fun _ t ⟨ht1, ht2⟩ ↦ ?_⟩
    simp only [mkPlane_zero] at ht1 ht2
    set lam := (t - xh) / (xq - xh)
    have hlam0 : 0 < lam := div_pos (sub_pos.mpr ht1) (sub_pos.mpr hxhq)
    have hlam1 : lam < 1 := (div_lt_one (sub_pos.mpr hxhq)).mpr (sub_lt_sub_right ht2 xh)
    have hQ : lineHeight (mkPlane xh yh) (mkPlane xq yq) t = (1 - lam) * yh + lam * yq := by
      have hne : xq - xh ≠ 0 := (sub_pos.mpr hxhq).ne'
      simp only [lam, lineHeight_eq, mkPlane_zero, mkPlane_one]; field_simp; ring
    have hT_lin : lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) t =
        (1 - lam) * lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) xh +
        lam * lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) xq := by
      rw [hT_eq_lh t, hT_eq_lh xh, hT_eq_lh xq]
      have hne1 : x₂ - x₁ ≠ 0 := (sub_pos.mpr hx12).ne'
      have hne2 : xq - xh ≠ 0 := (sub_pos.mpr hxhq).ne'
      dsimp only [lam]; field_simp; ring
    have hB_lin : lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) t =
        (1 - lam) * lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) xh +
        lam * lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) xq := by
      rw [hB_eq_lh t, hB_eq_lh xh, hB_eq_lh xq]
      have hne1 : x₂ - x₁ ≠ 0 := (sub_pos.mpr hx12).ne'
      have hne2 : xq - xh ≠ 0 := (sub_pos.mpr hxhq).ne'
      dsimp only [lam]; field_simp; ring
    have ht_Icc : t ∈ Icc x₁ x₂ := ⟨hxh1.trans ht1.le, ht2.le.trans hxq2.le⟩
    have ht_C : t ∈ Icc C.xL C.xR := ⟨hx1_ge.trans ht_Icc.1, ht_Icc.2.trans hx2_le⟩
    rw [← hch.2.2.1 t ht_C, ← hch.2.2.2 t ht_C]
    have h1 := (hB_in_reg t ht_Icc).1
    have h2 := (hT_in_reg t ht_Icc).2
    refine ⟨?_, ?_⟩ <;> nlinarith
  have ht1_eq : lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) x₁ = t1 := by
    rw [hT_eq_lh x₁]; simp
  have hb1_eq : lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) x₁ = b1 := by
    rw [hB_eq_lh x₁]; simp
  by_cases hbt : b1 ≤ t1
  · refine ⟨(x₁, (b1 + t1) / 2), ?_, ?_, ?_⟩
    · unfold gapGuard; simp only [t2, b2, hgT_eq, hgB_eq, t1, b1, hbt, ↓reduceIte]
    · have h1 := hB_in_reg x₁ ⟨le_rfl, hx12.le⟩
      have h2 := hT_in_reg x₁ ⟨le_rfl, hx12.le⟩
      rw [hb1_eq] at h1; rw [ht1_eq] at h2
      exact C.mem_region_iff.mpr ⟨by simpa using hx1_ge, by simpa using hx12.le.trans hx2_le,
        by simpa using (by linarith : C.floorFun x₁ ≤ (b1 + t1) / 2),
        by simpa using (by linarith : (b1 + t1) / 2 ≤ C.ceilFun x₁)⟩
    · intro xq yq h1 h2 hq_reg hT_all hB_all
      exact hconv_sees le_rfl h1 h2 (by rw [hb1_eq]; linarith) (by rw [ht1_eq]; linarith)
        (hB_all gB hgB_mem hgB_le hgB_sees) (hT_all gT hgT_mem hgT_le hgT_sees) hq_reg
  · have ht1_lt_b1 : t1 < b1 := lt_of_not_ge hbt
    have hb2_le_t2 : b2 ≤ t2 := C.floorFun_le_ceilFun (hx1_ge.trans hx12.le) hx2_le
    set d0 := b1 - t1
    set d1 := t2 - b2
    have hd0 : 0 < d0 := sub_pos.mpr ht1_lt_b1
    have hd1 : 0 ≤ d1 := sub_nonneg.mpr hb2_le_t2
    have hsum : 0 < d0 + d1 := by linarith
    set lam := d0 / (d0 + d1)
    have hlam0 : 0 < lam := div_pos hd0 hsum
    have hlam1 : lam ≤ 1 := (div_le_one hsum).mpr (by linarith)
    set xS := x₁ + lam * (x₂ - x₁)
    set yS := t1 + lam * (t2 - t1)
    have hxS_ge : x₁ ≤ xS := by dsimp [xS]; nlinarith
    have hxS_le : xS ≤ x₂ := by dsimp [xS]; nlinarith
    have hT_xS : lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) xS = yS := by
      rw [hT_eq_lh xS]
      have hne : x₂ - x₁ ≠ 0 := (sub_pos.mpr hx12).ne'
      dsimp only [xS, yS]; field_simp; ring
    have hB_xS : lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) xS = yS := by
      rw [hB_eq_lh xS]
      have hne1 : x₂ - x₁ ≠ 0 := (sub_pos.mpr hx12).ne'
      have hne2 : d0 + d1 ≠ 0 := hsum.ne'
      dsimp only [xS, yS, lam, d0, d1]; field_simp; ring
    refine ⟨(xS, yS), ?_, ?_, ?_⟩
    · unfold gapGuard
      simp only [t2, b2, hgT_eq, hgB_eq, t1, b1, hbt, ↓reduceIte, d0, d1, lam, xS, yS]
    · have h2 := hT_in_reg xS ⟨hxS_ge, hxS_le⟩
      rw [hT_xS] at h2
      exact C.mem_region_iff.mpr ⟨by simpa using hx1_ge.trans hxS_ge,
        by simpa using hxS_le.trans hx2_le, by simpa using h2.1, by simpa using h2.2⟩
    · intro xq yq h1 h2 hq_reg hT_all hB_all
      have hTq := hT_all gT hgT_mem hgT_le hgT_sees
      have hBq := hB_all gB hgB_mem hgB_le hgB_sees
      have hxS_lt_xq : xS < xq := by
        have hdiff_pos : 0 < lineHeight (mkPlane gT.1 gT.2) (mkPlane x₂ t2) xq -
            lineHeight (mkPlane gB.1 gB.2) (mkPlane x₂ b2) xq := by linarith
        rw [hT_eq_lh xq, hB_eq_lh xq] at hdiff_pos
        have hrew : (t1 + (t2 - t1) * ((xq - x₁) / (x₂ - x₁))) -
            (b1 + (b2 - b1) * ((xq - x₁) / (x₂ - x₁))) =
            ((d0 + d1) / (x₂ - x₁)) * (xq - xS) := by
          have hne1 : x₂ - x₁ ≠ 0 := (sub_pos.mpr hx12).ne'
          have hne2 : d0 + d1 ≠ 0 := hsum.ne'
          dsimp only [xS, lam, d0, d1]; field_simp; ring
        rw [hrew] at hdiff_pos
        have hslope_pos : 0 < (d0 + d1) / (x₂ - x₁) := div_pos hsum (sub_pos.mpr hx12)
        have := pos_of_mul_pos_right hdiff_pos hslope_pos.le
        linarith
      exact hconv_sees hxS_ge hxS_lt_xq h2 hB_xS.le hT_xS.ge hBq hTq hq_reg

theorem eightApproxChains_in_region (C : XMonotoneChains) :
    ∀ g ∈ eightApproxChains C, mkPlane g.1 g.2 ∈ C.region := by
  intro g hg
  unfold eightApproxChains at hg
  rcases List.mem_append.mp hg with hbdy | hint
  · exact boundaryGuardChains_in_region C g hbdy
  · unfold interiorGuardsChains at hint
    rw [List.mem_filterMap] at hint
    obtain ⟨p, hp_mem, hgap⟩ := hint
    set G := boundaryGuardChains C
    set xs := guardXs G
    have hsorted : xs.Pairwise (· < ·) := dedupSorted_strict_sorted (sortRealList_sorted _)
    obtain ⟨i, hi_zip, hp_eq⟩ := List.getElem_of_mem hp_mem
    have hi : i + 1 < xs.length := by
      simp only [List.length_zip, List.length_tail] at hi_zip; omega
    have hi0 : i < xs.length := by omega
    have hget : (xs.zip xs.tail)[i]'hi_zip = (xs[i]'hi0, xs[i + 1]'hi) := by
      simp only [List.getElem_zip, List.getElem_tail]
    have hp_pair : p = (xs[i]'hi0, xs[i + 1]'hi) := hp_eq.symm.trans hget
    have hp12 : p.1 < p.2 := by
      rw [hp_pair]; exact List.pairwise_iff_getElem.mp hsorted i (i + 1) hi0 hi (by omega)
    have hp_in_G : ∀ x ∈ xs, C.xL ≤ x ∧ x ≤ C.xR := by
      intro x hx
      unfold xs guardXs at hx
      rw [mem_dedupSorted_iff, mem_sortRealList_iff, List.mem_map] at hx
      obtain ⟨g0, hg0, rfl⟩ := hx
      have hreg := C.mem_region_iff.mp (boundaryGuardChains_in_region C g0 hg0)
      exact ⟨by simpa using hreg.1, by simpa using hreg.2.1⟩
    have hx1_ge : C.xL ≤ p.1 := (hp_in_G p.1 (by rw [hp_pair]; exact List.getElem_mem hi0)).1
    have hx2_le : p.2 ≤ C.xR := (hp_in_G p.2 (by rw [hp_pair]; exact List.getElem_mem hi)).2
    -- Extract `gT` and `gB` directly from `gapGuard = some g`:
    have hgap0 : gapGuard C G p.1 p.2 = some g := hgap
    unfold gapGuard at hgap
    dsimp only at hgap
    cases hT : G.find? (fun g ↦ decide (g.1 ≤ p.1) &&
        halfSeesChainsBool C g (p.2, C.ceilFun p.2)) with
    | none => simp [hT] at hgap
    | some gT =>
      cases hB : G.find? (fun g ↦ decide (g.1 ≤ p.1) &&
          halfSeesChainsBool C g (p.2, C.floorFun p.2)) with
      | none => simp [hT, hB] at hgap
      | some gB =>
        have hgT_mem : gT ∈ G := List.mem_of_find?_eq_some hT
        have hgB_mem : gB ∈ G := List.mem_of_find?_eq_some hB
        have hgT_p := List.find?_some hT
        have hgB_p := List.find?_some hB
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hgT_p hgB_p
        have hpT_reg : mkPlane p.2 (C.ceilFun p.2) ∈ C.region :=
          C.mem_region_iff.mpr ⟨hx1_ge.trans hp12.le, hx2_le,
            C.floorFun_le_ceilFun (hx1_ge.trans hp12.le) hx2_le, le_rfl⟩
        have hpB_reg : mkPlane p.2 (C.floorFun p.2) ∈ C.region :=
          C.mem_region_iff.mpr ⟨hx1_ge.trans hp12.le, hx2_le, le_rfl,
            C.floorFun_le_ceilFun (hx1_ge.trans hp12.le) hx2_le⟩
        have hT_sees := (halfSeesChainsBool_eq_true_iff C
          (boundaryGuardChains_in_region C gT hgT_mem) hpT_reg).mp hgT_p.2
        have hB_sees := (halfSeesChainsBool_eq_true_iff C
          (boundaryGuardChains_in_region C gB hgB_mem) hpB_reg).mp hgB_p.2
        obtain ⟨h, hh_eq, hh_reg, -⟩ := gapGuard_spec C (boundaryGuardChains_in_region C)
          hx1_ge hp12 hx2_le ⟨gT, hgT_mem, hgT_p.1, hT_sees⟩ ⟨gB, hgB_mem, hgB_p.1, hB_sees⟩
        have hhg : h = g := Option.some.inj (hh_eq.symm.trans hgap0)
        exact hhg ▸ hh_reg

theorem eightApproxChains_covers (C : XMonotoneChains) :
    ∀ q ∈ C.region, ∃ g ∈ eightApproxChains C,
      HalfSees C.toSimplePolygon (mkPlane g.1 g.2) q := by
  intro q hq
  set G := boundaryGuardChains C
  set xs := guardXs G
  set xq := q 0
  set yq := q 1
  have hq_eq : mkPlane xq yq = q := by
    ext k; fin_cases k
    · simp [mkPlane_zero, xq]
    · simp [mkPlane_one, yq]
  rw [← hq_eq] at hq ⊢
  have hq_bnds := C.mem_region_iff.mp hq
  simp only [mkPlane_zero, mkPlane_one] at hq_bnds
  have hG_reg := boundaryGuardChains_in_region C
  -- If any `g ∈ G` already sees `q`, done!
  by_cases hseen_G : ∃ g ∈ G, HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane xq yq)
  · obtain ⟨g, hgG, hsees⟩ := hseen_G
    exact ⟨g, List.mem_append_left _ hgG, hsees⟩
  push Not at hseen_G
  -- Notice `xq ∉ xs` (otherwise some `g ∈ G` has `g.1 = xq` and sees `q` vertically!).
  have hxq_not_xs : xq ∉ xs := by
    intro hmem
    unfold xs guardXs at hmem
    rw [mem_dedupSorted_iff, mem_sortRealList_iff, List.mem_map] at hmem
    obtain ⟨g, hgG, hgx⟩ := hmem
    exact hseen_G g hgG (halfSees_same_x C.toSimplePolygon_isXMonotone
      (by rw [C.polygonRegion_toSimplePolygon]; exact hG_reg g hgG)
      (by rw [C.polygonRegion_toSimplePolygon]; exact hq) (by simp [hgx]))
  -- Also `C.xL ∈ xs` (because `C.leftPt` is seen by some `g ∈ G` with `g.1 = C.xL`!).
  have hxL_xs : C.xL ∈ xs := by
    obtain ⟨g, hgG, hsees⟩ := boundaryGuardChains_covers_ceil C C.xL ⟨le_rfl, C.xL_lt_xR.le⟩
    have hgx1 : C.xL ≤ g.1 := by simpa using (C.mem_region_iff.mp (hG_reg g hgG)).1
    have hgx2 : g.1 ≤ C.xL := by
      simpa [mkPlane_zero] using ((halfSees_iff _ _ _).mp hsees).2.2.1
    have hgx : g.1 = C.xL := le_antisymm hgx2 hgx1
    unfold xs guardXs
    rw [mem_dedupSorted_iff, mem_sortRealList_iff, List.mem_map]
    exact ⟨g, hgG, hgx⟩
  have hxs_ne : xs ≠ [] := List.ne_nil_of_mem hxL_xs
  have hxs_sorted : xs.Pairwise (· < ·) := dedupSorted_strict_sorted (sortRealList_sorted _)
  have hxs_le_sorted : xs.Pairwise (· ≤ ·) := hxs_sorted.imp le_of_lt
  have hlast_mem : xs.getLast hxs_ne ∈ xs := List.getLast_mem hxs_ne
  have hcont_mk : ∀ f : ℝ → ℝ, Continuous f → Continuous (fun x ↦ mkPlane x (f x)) := by
    intro f hf
    have h1 : Continuous (fun x : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, f x]) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
      rw [continuous_pi_iff]
      intro k; fin_cases k
      · exact continuous_id
      · exact hf
    exact h1
  -- Case 1: `xs.getLast hxs_ne < xq` -> impossible by connectedness of the right boundary loop!
  by_cases hright : xs.getLast hxs_ne < xq
  · exfalso
    have hG_left : ∀ g ∈ G, g.1 < xq := by
      intro g hgG
      have hmem : g.1 ∈ xs := by
        unfold xs guardXs
        rw [mem_dedupSorted_iff, mem_sortRealList_iff, List.mem_map]
        exact ⟨g, hgG, rfl⟩
      obtain ⟨k, hk, hkg⟩ := List.getElem_of_mem hmem
      have hle : xs[k]'hk ≤ xs[xs.length - 1]'(by omega) := by
        rcases eq_or_lt_of_le (show k ≤ xs.length - 1 by omega) with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hxs_le_sorted k (xs.length - 1) hk (by omega) hlt
      rw [← List.getLast_eq_getElem hxs_ne] at hle
      exact lt_of_le_of_lt (hkg ▸ hle) hright
    -- Continuous loop `γ : [0, 2] → ∂P ∩ {x ≥ xq}`:
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ 1 then
        let x := xq + t * (C.xR - xq)
        mkPlane x (C.ceilFun x)
      else
        let x := C.xR - (t - 1) * (C.xR - xq)
        mkPlane x (C.floorFun x)
    have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 2) := by
      have h1 : Continuous (fun t : ℝ ↦ mkPlane (xq + t * (C.xR - xq))
          (C.ceilFun (xq + t * (C.xR - xq)))) :=
        (hcont_mk C.ceilFun C.continuous_ceilFun).comp (by fun_prop)
      have h2 : Continuous (fun t : ℝ ↦ mkPlane (C.xR - (t - 1) * (C.xR - xq))
          (C.floorFun (C.xR - (t - 1) * (C.xR - xq)))) :=
        (hcont_mk C.floorFun C.continuous_floorFun).comp (by fun_prop)
      have hmatch : mkPlane (xq + 1 * (C.xR - xq)) (C.ceilFun (xq + 1 * (C.xR - xq))) =
          mkPlane (C.xR - (1 - 1) * (C.xR - xq)) (C.floorFun (C.xR - (1 - 1) * (C.xR - xq))) := by
        have hxR1 : xq + 1 * (C.xR - xq) = C.xR := by ring
        have hxR2 : C.xR - (1 - 1) * (C.xR - xq) = C.xR := by ring
        rw [hxR1, hxR2]
        have hc := C.ceilFun_mem (List.getLast_mem C.ceil_ne_nil)
        have hf := C.floorFun_mem (List.getLast_mem C.floor_ne_nil)
        rw [← C.rightPt_eq_ceil_getLast] at hc
        rw [← C.rightPt_eq_floor_getLast] at hf
        congr 1; exact hc.trans hf.symm
      exact (Continuous.if_le h1 h2 continuous_id continuous_const fun t ht ↦ by
        dsimp only [id] at ht; rw [ht]; exact hmatch).continuousOn
    have hγ_right : ∀ t ∈ Icc (0 : ℝ) 2, xq ≤ (γ t) 0 := by
      intro t ⟨ht0, ht2⟩
      dsimp only [γ]; split_ifs with ht1
      · simp only [mkPlane_zero]; nlinarith [hq_bnds.2.1]
      · simp only [mkPlane_zero]; nlinarith [hq_bnds.2.1]
    have hG_cov_γ : ∀ t ∈ Icc (0 : ℝ) 2, ∃ g ∈ G,
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (γ t) := by
      intro t ⟨ht0, ht2⟩
      dsimp only [γ]; split_ifs with ht1
      · exact boundaryGuardChains_covers_ceil C _
          ⟨hq_bnds.1.trans (by nlinarith [hq_bnds.2.1]), by nlinarith [hq_bnds.2.1]⟩
      · exact boundaryGuardChains_covers_floor C _
          ⟨hq_bnds.1.trans (by nlinarith [hq_bnds.2.1]), by nlinarith [hq_bnds.2.1]⟩
    obtain ⟨g1, hg1, hsees1⟩ := boundaryGuardChains_covers_ceil C xq ⟨hq_bnds.1, hq_bnds.2.1⟩
    obtain ⟨g2, hg2, hsees2⟩ := boundaryGuardChains_covers_floor C xq ⟨hq_bnds.1, hq_bnds.2.1⟩
    have hγ0 : γ 0 = mkPlane xq (C.ceilFun xq) := by simp [γ]
    have hγ2 : γ 2 = mkPlane xq (C.floorFun xq) := by
      dsimp only [γ]; rw [ite_eq_right_iff.mpr (by intro h; linarith)]
      have h2x : C.xR - (2 - 1) * (C.xR - xq) = xq := by ring
      rw [h2x]
    have hlt1 : yq < C.ceilFun xq := lt_of_le_of_ne hq_bnds.2.2.2 fun heq ↦
      hseen_G g1 hg1 (heq ▸ hsees1)
    have hlt2 : C.floorFun xq < yq := lt_of_le_of_ne hq_bnds.2.2.1 fun heq ↦
      hseen_G g2 hg2 (heq.symm ▸ hsees2)
    have hlh1 : lineHeight (mkPlane g1.1 g1.2) (γ 0) xq = C.ceilFun xq := by
      rw [hγ0]; have hne : xq - g1.1 ≠ 0 := (sub_pos.mpr (hG_left g1 hg1)).ne'
      simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]; field_simp; ring
    have hlh2 : lineHeight (mkPlane g2.1 g2.2) (γ 2) xq = C.floorFun xq := by
      rw [hγ2]; have hne : xq - g2.1 ≠ 0 := (sub_pos.mpr (hG_left g2 hg2)).ne'
      simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]; field_simp; ring
    exact curve_no_both_sides C hγ_cont hγ_right hG_left hG_cov_γ
      hq hseen_G ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ hg1 hg2
      (hγ0.symm ▸ hsees1) (hγ2.symm ▸ hsees2) (hlh1.symm ▸ hlt1) (hlh2.symm ▸ hlt2)
  · -- Case 2: `C.xL ≤ xq ≤ xs.getLast hxs_ne` and `xq ∉ xs`, so `xq ∈ Ioo xs[i] xs[i + 1]`!
    have hxq_le_last : xq ≤ xs.getLast hxs_ne := le_of_not_gt hright
    have hex_adj : ∃ (i : ℕ) (hi : i + 1 < xs.length), xs[i] < xq ∧ xq < xs[i + 1] := by
      -- Since `C.xL ≤ xq ≤ xs.getLast`, `xs` sorted, and `xq ∉ xs`, find consecutive bracket!
      have hfind : ∀ (l : List ℝ), l.Pairwise (· < ·) → ∀ a b : ℝ,
          a ∈ l → b ∈ l → a ≤ xq → xq ≤ b → xq ∉ l →
          ∃ (i : ℕ) (hi : i + 1 < l.length), l[i] < xq ∧ xq < l[i + 1] := by
        intro l hs
        induction l with
        | nil => intro _ _ ha; simp at ha
        | cons y ys ih =>
          intro a b ha hb hax hxb hnot
          rcases ys with _ | ⟨z, zs⟩
          · simp only [List.mem_singleton] at ha hb
            subst ha hb; exact absurd (by simp [le_antisymm hxb hax]) hnot
          · have hy := (List.pairwise_cons.mp hs).1
            have hys := (List.pairwise_cons.mp hs).2
            have hy_ne : xq ≠ y := fun h ↦ hnot (by simp [h])
            by_cases hxz : xq < z
            · have hyx : y < xq := by
                rcases List.mem_cons.mp ha with rfl | hays
                · exact lt_of_le_of_ne hax (Ne.symm hy_ne)
                · exact lt_of_lt_of_le (hy a hays) hax
              exact ⟨0, by simp, by simpa using hyx, by simpa using hxz⟩
            · have hzx : z ≤ xq := le_of_not_gt hxz
              have hb' : b ∈ z :: zs := by
                rcases List.mem_cons.mp hb with hby | hbzs
                · exact absurd (lt_of_lt_of_le (hy z (by simp)) (hzx.trans (hby ▸ hxb)))
                    (lt_irrefl y)
                · exact hbzs
              obtain ⟨i, hi, h1, h2⟩ := ih hys z b (by simp) hb' hzx hxb
                (fun h ↦ hnot (List.mem_cons_of_mem y h))
              exact ⟨i + 1, by simpa using hi, h1, h2⟩
      exact hfind xs hxs_sorted C.xL (xs.getLast hxs_ne) hxL_xs hlast_mem hq_bnds.1
        hxq_le_last hxq_not_xs
    obtain ⟨i, hi, hx1_lt, hlt_x2⟩ := hex_adj
    have hi0 : i < xs.length := by omega
    set x₁ : ℝ := xs[i]'hi0
    set x₂ : ℝ := xs[i + 1]'hi
    have hx12 : x₁ < x₂ := hx1_lt.trans hlt_x2
    have hxs_bnds : ∀ x ∈ xs, C.xL ≤ x ∧ x ≤ C.xR := by
      intro x hx
      unfold xs guardXs at hx
      rw [mem_dedupSorted_iff, mem_sortRealList_iff, List.mem_map] at hx
      obtain ⟨g0, hg0, rfl⟩ := hx
      have hr := C.mem_region_iff.mp (hG_reg g0 hg0)
      exact ⟨by simpa using hr.1, by simpa using hr.2.1⟩
    have hx1_ge : C.xL ≤ x₁ := (hxs_bnds x₁ (List.getElem_mem hi0)).1
    have hx2_le : x₂ ≤ C.xR := (hxs_bnds x₂ (List.getElem_mem hi)).2
    -- Filter guards `H := G.filter (fun g ↦ decide (g.1 ≤ x₁))`:
    set H := G.filter fun g ↦ decide (g.1 ≤ x₁)
    have hH_sub : ∀ g ∈ H, g ∈ G := fun g hg ↦ (List.mem_filter.mp hg).1
    have hH_le : ∀ g ∈ H, g.1 ≤ x₁ := fun g hg ↦ of_decide_eq_true (List.mem_filter.mp hg).2
    have hH_left : ∀ g ∈ H, g.1 < xq := fun g hg ↦ (hH_le g hg).trans_lt hx1_lt
    -- No guard of `G` lies in `(x₁, x₂)`:
    have hno_G_between : ∀ g ∈ G, g.1 < x₂ → g.1 ≤ x₁ := by
      intro g hgG hg2
      have hmem : g.1 ∈ xs := by
        unfold xs guardXs
        rw [mem_dedupSorted_iff, mem_sortRealList_iff, List.mem_map]
        exact ⟨g, hgG, rfl⟩
      obtain ⟨k, hk, hkg⟩ := List.getElem_of_mem hmem
      have hki : k ≤ i := by
        by_contra hgt
        have hle : xs[i + 1]'hi ≤ xs[k]'hk := by
          rcases eq_or_lt_of_le (show i + 1 ≤ k by omega) with rfl | hlt
          · exact le_rfl
          · exact List.pairwise_iff_getElem.mp hxs_le_sorted (i + 1) k hi hk hlt
        linarith
      rcases eq_or_lt_of_le hki with rfl | hlt
      · exact hkg.symm.le
      · exact hkg ▸ List.pairwise_iff_getElem.mp hxs_le_sorted k i hk hi0 hlt
    -- Every ceiling/floor point in `[x₁, x₂)` is seen by `H`, hence by closedness so are `x₂`'s!
    have hH_cov_ceil_Ico : ∀ x ∈ Ico x₁ x₂, ∃ g ∈ H,
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) := by
      intro x ⟨h1, h2⟩
      obtain ⟨g, hgG, hsees⟩ := boundaryGuardChains_covers_ceil C x
        ⟨hx1_ge.trans h1, h2.le.trans hx2_le⟩
      have hgx : g.1 ≤ x := by simpa [mkPlane_zero] using ((halfSees_iff _ _ _).mp hsees).2.2.1
      exact ⟨g, List.mem_filter.mpr ⟨hgG, decide_eq_true (hno_G_between g hgG (hgx.trans_lt h2))⟩,
        hsees⟩
    have hH_cov_floor_Ico : ∀ x ∈ Ico x₁ x₂, ∃ g ∈ H,
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.floorFun x)) := by
      intro x ⟨h1, h2⟩
      obtain ⟨g, hgG, hsees⟩ := boundaryGuardChains_covers_floor C x
        ⟨hx1_ge.trans h1, h2.le.trans hx2_le⟩
      have hgx : g.1 ≤ x := by simpa [mkPlane_zero] using ((halfSees_iff _ _ _).mp hsees).2.2.1
      exact ⟨g, List.mem_filter.mpr ⟨hgG, decide_eq_true (hno_G_between g hgG (hgx.trans_lt h2))⟩,
        hsees⟩
    -- Closedness extends `H`-coverage to the right endpoints `(x₂, C.ceilFun x₂)` and
    -- `(x₂, C.floorFun x₂)`:
    have hH_cov_end : ∀ (f : ℝ → ℝ), Continuous f →
        (∀ x ∈ Ico x₁ x₂, ∃ g ∈ H, HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (f x))) →
        ∃ g ∈ H, HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x₂ (f x₂)) := by
      intro f hf hIco
      let Hfin : Finset (EuclideanSpace ℝ (Fin 2)) := (H.map fun g ↦ mkPlane g.1 g.2).toFinset
      have hcl : IsClosed {p | ∃ g ∈ Hfin, HalfSees C.toSimplePolygon g p} :=
        isClosed_seenBy_finset C.toSimplePolygon_isXMonotone Hfin
      let seq : ℕ → ℝ := fun n ↦ x₂ - (x₂ - x₁) / ((n : ℝ) + 2)
      have hseq_Ico : ∀ n, seq n ∈ Ico x₁ x₂ := fun n ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv : (x₂ - x₁) / ((n : ℝ) + 2) < x₂ - x₁ := div_lt_self (sub_pos.mpr hx12) hgt1
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith [div_pos (sub_pos.mpr hx12) hpos]⟩
      have htend_x : Tendsto seq atTop (𝓝 x₂) := by
        have h0 : Tendsto (fun n : ℕ ↦ (x₂ - x₁) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub h0
      have htend_p : Tendsto (fun n ↦ mkPlane (seq n) (f (seq n))) atTop
          (𝓝 (mkPlane x₂ (f x₂))) := ((hcont_mk f hf).continuousAt).tendsto.comp htend_x
      have hmem_lim := hcl.mem_of_tendsto htend_p (Eventually.of_forall fun n ↦ by
        obtain ⟨g, hgH, hsees⟩ := hIco (seq n) (hseq_Ico n)
        refine ⟨mkPlane g.1 g.2, ?_, hsees⟩
        simp only [Hfin, List.mem_toFinset, List.mem_map]
        exact ⟨g, hgH, rfl⟩)
      obtain ⟨gp, hgp, hsees⟩ := hmem_lim
      simp only [Hfin, List.mem_toFinset, List.mem_map] at hgp
      obtain ⟨g, hgH, rfl⟩ := hgp
      exact ⟨g, hgH, hsees⟩
    have hH_cov_ceil : ∀ x ∈ Icc xq x₂, ∃ g ∈ H,
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.ceilFun x)) := by
      intro x ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact hH_cov_end C.ceilFun C.continuous_ceilFun hH_cov_ceil_Ico
      · exact hH_cov_ceil_Ico x ⟨hx1_lt.le.trans h1, hlt⟩
    have hH_cov_floor : ∀ x ∈ Icc xq x₂, ∃ g ∈ H,
        HalfSees C.toSimplePolygon (mkPlane g.1 g.2) (mkPlane x (C.floorFun x)) := by
      intro x ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact hH_cov_end C.floorFun C.continuous_floorFun hH_cov_floor_Ico
      · exact hH_cov_floor_Ico x ⟨hx1_lt.le.trans h1, hlt⟩
    obtain ⟨gT0, hgT0, hT0_sees⟩ := hH_cov_ceil x₂ ⟨hlt_x2.le, le_rfl⟩
    obtain ⟨gB0, hgB0, hB0_sees⟩ := hH_cov_floor x₂ ⟨hlt_x2.le, le_rfl⟩
    obtain ⟨h, hh_eq, -, hh_sees⟩ := gapGuard_spec C hG_reg hx1_ge hx12 hx2_le
      ⟨gT0, hH_sub gT0 hgT0, hH_le gT0 hgT0, hT0_sees⟩
      ⟨gB0, hH_sub gB0 hgB0, hH_le gB0 hgB0, hB0_sees⟩
    have hh_mem : h ∈ interiorGuardsChains C G := by
      unfold interiorGuardsChains
      rw [List.mem_filterMap]
      refine ⟨(x₁, x₂), ?_, hh_eq⟩
      have hlen : i < (xs.zip xs.tail).length := by
        simp only [List.length_zip, List.length_tail]; omega
      have hget : (xs.zip xs.tail)[i]'hlen = (x₁, x₂) := by
        simp only [List.getElem_zip, List.getElem_tail, x₁, x₂]
      rw [← hget]; exact List.getElem_mem hlen
    refine ⟨h, List.mem_append_right _ hh_mem, hh_sees xq yq hx1_lt hlt_x2 hq ?_ ?_⟩
    · -- Every `g ∈ H` seeing `(x₂, C.ceilFun x₂)` passes strictly ABOVE `q` at `xq`!
      intro g hgG hgle hsees_end
      have hgH : g ∈ H := List.mem_filter.mpr ⟨hgG, decide_eq_true hgle⟩
      have hne_eq : lineHeight (mkPlane g.1 g.2) (mkPlane x₂ (C.ceilFun x₂)) xq ≠ yq :=
        fun heq ↦ hseen_G g hgG (halfSees_of_lineHeight_eq C (by simpa using hH_left g hgH)
          (by simpa [mkPlane_zero] using hlt_x2.le) hsees_end heq)
      by_contra hnot
      have hlt_lh : lineHeight (mkPlane g.1 g.2) (mkPlane x₂ (C.ceilFun x₂)) xq < yq :=
        lt_of_le_of_ne (le_of_not_gt hnot) hne_eq
      obtain ⟨g1, hg1, hsees1⟩ := hH_cov_ceil xq ⟨le_rfl, hlt_x2.le⟩
      have hlt1 : yq < C.ceilFun xq := lt_of_le_of_ne hq_bnds.2.2.2 fun heq ↦
        hseen_G g1 (hH_sub g1 hg1) (heq ▸ hsees1)
      have hlh1 : lineHeight (mkPlane g1.1 g1.2) (mkPlane xq (C.ceilFun xq)) xq = C.ceilFun xq := by
        have hne : xq - g1.1 ≠ 0 := (sub_pos.mpr (hH_left g1 hg1)).ne'
        simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]; field_simp; ring
      exact curve_no_both_sides C
        (hcont_mk C.ceilFun C.continuous_ceilFun).continuousOn
        (fun t ht ↦ by simpa [mkPlane_zero] using ht.1) hH_left hH_cov_ceil hq
        (fun g' hg' ↦ hseen_G g' (hH_sub g' hg')) ⟨le_rfl, hlt_x2.le⟩ ⟨hlt_x2.le, le_rfl⟩
        hg1 hgH hsees1 hsees_end (hlh1.symm ▸ hlt1) hlt_lh
    · -- Every `g ∈ H` seeing `(x₂, C.floorFun x₂)` passes strictly BELOW `q` at `xq`!
      intro g hgG hgle hsees_end
      have hgH : g ∈ H := List.mem_filter.mpr ⟨hgG, decide_eq_true hgle⟩
      have hne_eq : lineHeight (mkPlane g.1 g.2) (mkPlane x₂ (C.floorFun x₂)) xq ≠ yq :=
        fun heq ↦ hseen_G g hgG (halfSees_of_lineHeight_eq C (by simpa using hH_left g hgH)
          (by simpa [mkPlane_zero] using hlt_x2.le) hsees_end heq)
      by_contra hnot
      have hgt_lh : yq < lineHeight (mkPlane g.1 g.2) (mkPlane x₂ (C.floorFun x₂)) xq :=
        lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne_eq)
      obtain ⟨g2, hg2, hsees2⟩ := hH_cov_floor xq ⟨le_rfl, hlt_x2.le⟩
      have hlt2 : C.floorFun xq < yq := lt_of_le_of_ne hq_bnds.2.2.1 fun heq ↦
        hseen_G g2 (hH_sub g2 hg2) (heq.symm ▸ hsees2)
      have hlh2 : lineHeight (mkPlane g2.1 g2.2) (mkPlane xq (C.floorFun xq)) xq =
          C.floorFun xq := by
        have hne : xq - g2.1 ≠ 0 := (sub_pos.mpr (hH_left g2 hg2)).ne'
        simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]; field_simp; ring
      exact curve_no_both_sides C
        (hcont_mk C.floorFun C.continuous_floorFun).continuousOn
        (fun t ht ↦ by simpa [mkPlane_zero] using ht.1) hH_left hH_cov_floor hq
        (fun g' hg' ↦ hseen_G g' (hH_sub g' hg')) ⟨hlt_x2.le, le_rfl⟩ ⟨le_rfl, hlt_x2.le⟩
        hgH hg2 hsees_end hsees2 hgt_lh (hlh2.symm ▸ hlt2)

theorem eightApproxChains_length_le_eight_mul (C : XMonotoneChains)
    {O : Finset (EuclideanSpace ℝ (Fin 2))}
    (hO : IsHalfGuardCover C.toSimplePolygon O) :
    (eightApproxChains C).length ≤ 8 * O.card := by
  have hM := C.toSimplePolygon_isXMonotone
  have hObdy : IsBoundaryGuardCover C.toSimplePolygon O := by
    rw [isBoundaryGuardCover_iff_ceil_and_floor hM, isCeilingGuardCover_iff, isFloorGuardCover_iff]
    rw [isHalfGuardCover_iff] at hO
    exact ⟨⟨hO.1, fun p hp ↦ hO.2 p (isCeilingPoint_mem_region hM hp)⟩,
      ⟨hO.1, fun p hp ↦ hO.2 p (isFloorPoint_mem_region hM hp)⟩⟩
  have hG4 := boundaryGuardChains_length_le_four_mul C hObdy
  set G := boundaryGuardChains C
  have hxs_le : (guardXs G).length ≤ G.length := by
    unfold guardXs
    exact (length_dedupSorted_le _).trans (by rw [(sortRealList_perm _).length_eq, List.length_map])
  have hint_le : (interiorGuardsChains C G).length ≤ G.length := by
    dsimp only [interiorGuardsChains]
    have h1 := List.length_filterMap_le (fun p : ℝ × ℝ ↦ gapGuard C G p.1 p.2)
      ((guardXs G).zip (guardXs G).tail)
    have h2 : ((guardXs G).zip (guardXs G).tail).length = (guardXs G).length - 1 := by
      simp only [List.length_zip, List.length_tail]; omega
    omega
  change (G ++ interiorGuardsChains C G).length ≤ 8 * O.card
  rw [List.length_append]
  omega

/-- `eightApproxGuard` is a valid point half-guard cover of any `$x$-monotone` polygon `P`. -/
theorem eightApproxGuard_isHalfGuardCover
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P) :
    IsHalfGuardCover P (eightApproxGuard P hM) := by
  set C := chainsOf P hM
  rw [isHalfGuardCover_iff]
  refine ⟨?_, ?_⟩
  · intro g hg
    simp only [eightApproxGuard, List.mem_toFinset, List.mem_map] at hg
    obtain ⟨p, hp, rfl⟩ := hg
    have hr := eightApproxChains_in_region C p hp
    rwa [← chainsOf_region P hM] at hr
  · intro q hq
    rw [chainsOf_region P hM] at hq
    obtain ⟨g, hg, hsees⟩ := eightApproxChains_covers C q hq
    refine ⟨mkPlane g.1 g.2, ?_, (halfSees_iff_chainsOf hM).mpr hsees⟩
    simp only [eightApproxGuard, List.mem_toFinset, List.mem_map]
    exact ⟨g, hg, rfl⟩

/-- **8-Approximation Cardinality Bound** (`main.tex:269-271`): `eightApproxGuard P hM` uses at
most `8 * O.card` guards against any point half-guard cover `O` of `P`. -/
theorem eightApproxGuard_card_le_eight_mul
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P)
    {O : Finset (EuclideanSpace ℝ (Fin 2))} (hO : IsHalfGuardCover P O) :
    (eightApproxGuard P hM).card ≤ 8 * O.card := by
  set C := chainsOf P hM
  have hO_C : IsHalfGuardCover C.toSimplePolygon O := by
    rw [isHalfGuardCover_iff] at hO ⊢
    refine ⟨fun o ho ↦ ?_, fun q hq ↦ ?_⟩
    · rw [C.polygonRegion_toSimplePolygon, ← chainsOf_region P hM]; exact hO.1 o ho
    · rw [C.polygonRegion_toSimplePolygon, ← chainsOf_region P hM] at hq
      obtain ⟨o, hoO, hsees⟩ := hO.2 q hq
      exact ⟨o, hoO, (halfSees_iff_chainsOf hM).mp hsees⟩
  have hcard : (eightApproxGuard P hM).card ≤ (eightApproxChains C).length := by
    unfold eightApproxGuard
    exact (List.toFinset_card_le _).trans (by simp [C])
  exact hcard.trans (eightApproxChains_length_le_eight_mul C hO_C)

end Papers.arxiv_2204_13143
