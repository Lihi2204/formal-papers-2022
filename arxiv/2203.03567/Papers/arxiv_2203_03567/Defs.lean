module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Flores-Velazco, "Improved Search
   of Relevant Points for Nearest-Neighbor Classification", arXiv:2203.03567,
   https://arxiv.org/abs/2203.03567. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Inversion.Basic

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Max

/-!
# Core Definitions for Nearest-Neighbor Border Point Search

Core geometric and combinatorial definitions for `arXiv:2203.03567` (*Improved Search of Relevant
Points for Nearest-Neighbor Classification*, Alejandro Flores-Velazco): labeled Euclidean training
sets in `EuclideanSpace ℝ (Fin d)`, Voronoi cells and walls, strict and weak border points,
relevant points, class boundaries and open class regions, sphere-inversion neighbor sets, and the
affine squared-distance difference identity used throughout the proofs.

## Main definitions

* `Papers.arxiv_2203_03567.voronoiCell`, `openVoronoiCell`, `nearestNeighbors`, `HasUniqueNN`:
  Voronoi cells and nearest-neighbor queries for a finite training set `P ⊂ ℝ^d`.
* `Papers.arxiv_2203_03567.classSubset`, `otherClassSubset`, `nearestEnemies`,
  `openClassRegion`, `NonMonochromatic`: class-partitioned subsets and open class regions.
* `Papers.arxiv_2203_03567.IsVoronoiWallPair`, `voronoiWall`, `IsBichromaticWallPair`,
  `IsBorderPoint`, `borderPoints`, `IsWeakBorderPoint`, `IsRelevantPoint`: Voronoi walls,
  bichromatic walls, border points, and relevant points.
* `Papers.arxiv_2203_03567.invertedSet`, `extremePointsFinset`, `inversionNeighbors`:
  the sphere-inversion subroutine (`S_p` and `E_p`) from Section 1.1 and Algorithm 2.
* `Papers.arxiv_2203_03567.WallsAdjacent`, `BichromaticWallsAdjacent`, `SameClassBoundary`:
  wall adjacency and class boundaries from Section 2.
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2203_03567

/-- Euclidean space $\mathbb{R}^d$ modeled canonically via `EuclideanSpace ℝ (Fin d)`. -/
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

section CoreDefs

variable {d : ℕ} {C : Type*}

/-- The closed Voronoi cell of `p` with respect to a finite training set `P ⊂ ℝ^d`:
all query points `q ∈ ℝ^d` at least as close to `p` as to every point of `P`. -/
def voronoiCell (P : Finset (Point d)) (p : Point d) : Set (Point d) :=
  {q | ∀ x ∈ P, dist q p ≤ dist q x}

/-- The open Voronoi cell of `p` with respect to `P ⊂ ℝ^d`:
all query points `q ∈ ℝ^d` strictly closer to `p` than to every other point of `P`. -/
def openVoronoiCell (P : Finset (Point d)) (p : Point d) : Set (Point d) :=
  {q | ∀ x ∈ P, x ≠ p → dist q p < dist q x}

/-- The finite set of nearest neighbors of `q ∈ ℝ^d` in `P`. -/
noncomputable def nearestNeighbors (P : Finset (Point d)) (q : Point d) : Finset (Point d) :=
  by
    classical
    exact P.filter fun p ↦ ∀ x ∈ P, dist q p ≤ dist q x

/-- `p` is the unique nearest neighbor of query point `q` in `P`. -/
def HasUniqueNN (P : Finset (Point d)) (q p : Point d) : Prop :=
  p ∈ P ∧ ∀ x ∈ P, x ≠ p → dist q p < dist q x

/-- The subset `P_c` of points in `P` with class label `c`. -/
noncomputable def classSubset (P : Finset (Point d)) (l : Point d → C) (c : C) :
    Finset (Point d) :=
  by
    classical
    exact P.filter fun x ↦ l x = c

/-- The subset `P \ P_{l(p)}` of points in `P` whose class differs from `l p`. -/
noncomputable def otherClassSubset (P : Finset (Point d)) (l : Point d → C) (p : Point d) :
    Finset (Point d) :=
  by
    classical
    exact P.filter fun x ↦ l x ≠ l p

/-- The set of nearest points to `q` in `P` whose class differs from `c`. -/
noncomputable def nearestEnemies (P : Finset (Point d)) (l : Point d → C) (c : C) (q : Point d) :
    Finset (Point d) :=
  by
    classical
    exact nearestNeighbors (P.filter fun x ↦ l x ≠ c) q

/-- The open class region of class `c`: query points strictly closer to `P_c` than to `P \ P_c`. -/
def openClassRegion (P : Finset (Point d)) (l : Point d → C) (c : C) : Set (Point d) :=
  {q | ∃ p ∈ P, l p = c ∧ ∀ y ∈ P, l y ≠ c → dist q p < dist q y}

/-- A training set `(P, l)` is non-monochromatic if it contains two points of different classes. -/
def NonMonochromatic (P : Finset (Point d)) (l : Point d → C) : Prop :=
  ∃ x ∈ P, ∃ y ∈ P, l x ≠ l y

/-- The Voronoi wall shared by `p` and `p'` in the Voronoi diagram of `P`:
the intersection of their closed Voronoi cells. -/
def voronoiWall (P : Finset (Point d)) (p p' : Point d) : Set (Point d) :=
  voronoiCell P p ∩ voronoiCell P p'

/-- Two distinct sites `p, p' ∈ P` define a $(d - 1)$-dimensional Voronoi wall of `P`,
characterized equivalently by the existence of a strictly empty open ball with only `p` and `p'`
on its boundary sphere. -/
def IsVoronoiWallPair (P : Finset (Point d)) (p p' : Point d) : Prop :=
  p ∈ P ∧ p' ∈ P ∧ p ≠ p' ∧
    ∃ q : Point d, dist q p = dist q p' ∧ ∀ x ∈ P, x ≠ p → x ≠ p' → dist q p < dist q x

/-- Two sites `p, p' ∈ P` define a bichromatic Voronoi wall of `(P, l)`. -/
def IsBichromaticWallPair (P : Finset (Point d)) (l : Point d → C) (p p' : Point d) : Prop :=
  IsVoronoiWallPair P p p' ∧ l p ≠ l p'

/-- A training point `p ∈ P` is a border point of `(P, l)` if it defines a bichromatic Voronoi
wall of `P` with some site `p' ∈ P` of a different class. -/
def IsBorderPoint (P : Finset (Point d)) (l : Point d → C) (p : Point d) : Prop :=
  ∃ p' : Point d, IsBichromaticWallPair P l p p'

/-- The finite set `K` of all border points of `(P, l)`. -/
noncomputable def borderPoints (P : Finset (Point d)) (l : Point d → C) : Finset (Point d) :=
  by
    classical
    exact P.filter (IsBorderPoint P l)

/-- Weak (non-strict empty-ball) border point condition from Section 1: `p ∈ P` shares a
nonempty closed Voronoi-cell intersection with some site `p' ∈ P` of a different class.
Coincides with `IsBorderPoint` under general position, but can strictly include redundant
cospherical points in degenerate configurations. -/
def IsWeakBorderPoint (P : Finset (Point d)) (l : Point d → C) (p : Point d) : Prop :=
  p ∈ P ∧ ∃ p' ∈ P, l p ≠ l p' ∧ (voronoiWall P p p').Nonempty

/-- Relevance definition from the Abstract and Section 1: omitting `p` from `P` misclassifies
some query point `q ∈ ℝ^d` whose unique nearest neighbor in `P` is `p` and whose unique nearest
neighbor in `P \ {p}` has a different class. -/
def IsRelevantPoint (P : Finset (Point d)) (l : Point d → C) (p : Point d) : Prop :=
  by
    classical
    exact p ∈ P ∧ ∃ q : Point d, HasUniqueNN P q p ∧
      ∃ p' : Point d, HasUniqueNN (P.erase p) q p' ∧ l p ≠ l p'

/-- The inverted point set `S_p = {p} ∪ {inversion p R x | x ∈ P \ P_{l(p)}}` around `p` with
radius `R`. -/
noncomputable def invertedSet (P : Finset (Point d)) (l : Point d → C) (p : Point d) (R : ℝ) :
    Finset (Point d) :=
  by
    classical
    exact insert p ((otherClassSubset P l p).image (EuclideanGeometry.inversion p R))

/-- The finite set of extreme points of `convexHull ℝ (S : Set (Point d))`. -/
noncomputable def extremePointsFinset (S : Finset (Point d)) : Finset (Point d) :=
  by
    classical
    exact S.filter fun x ↦ x ∈ (convexHull ℝ (S : Set (Point d))).extremePoints ℝ

/-- The set `E_p` returned by the inversion method on `p`: those points `q ∈ P \ P_{l(p)}` whose
inversions around `p` are extreme points of `convexHull ℝ (S_p)`. -/
noncomputable def inversionNeighbors (P : Finset (Point d)) (l : Point d → C)
    (p : Point d) (R : ℝ) : Finset (Point d) :=
  by
    classical
    exact (otherClassSubset P l p).filter fun q ↦
      EuclideanGeometry.inversion p R q ∈
        (convexHull ℝ (invertedSet P l p R : Set (Point d))).extremePoints ℝ

/-- Two Voronoi walls `(p₁, q₁)` and `(p₂, q₂)` are adjacent if their intersection is nonempty. -/
def WallsAdjacent (P : Finset (Point d)) (w₁ w₂ : Point d × Point d) : Prop :=
  (voronoiWall P w₁.1 w₁.2 ∩ voronoiWall P w₂.1 w₂.2).Nonempty

/-- Single-step adjacency between bichromatic Voronoi walls of `(P, l)`. -/
def BichromaticWallsAdjacent (P : Finset (Point d)) (l : Point d → C)
    (w₁ w₂ : Point d × Point d) : Prop :=
  IsBichromaticWallPair P l w₁.1 w₁.2 ∧ IsBichromaticWallPair P l w₂.1 w₂.2 ∧
    WallsAdjacent P w₁ w₂

/-- Two bichromatic Voronoi walls belong to the same class boundary if they lie in the same
connected component of the bichromatic wall adjacency graph. -/
def SameClassBoundary (P : Finset (Point d)) (l : Point d → C)
    (w₁ w₂ : Point d × Point d) : Prop :=
  Relation.ReflTransGen (BichromaticWallsAdjacent P l) w₁ w₂

end CoreDefs

section BasicAPI

variable {d : ℕ} {C : Type*} {P : Finset (Point d)} {l : Point d → C}

/-- Membership characterization for `voronoiCell`. -/
theorem mem_voronoiCell_iff {p q : Point d} :
    q ∈ voronoiCell P p ↔ ∀ x ∈ P, dist q p ≤ dist q x :=
  Iff.rfl

/-- Membership characterization for `openVoronoiCell`. -/
theorem mem_openVoronoiCell_iff {p q : Point d} :
    q ∈ openVoronoiCell P p ↔ ∀ x ∈ P, x ≠ p → dist q p < dist q x :=
  Iff.rfl

/-- Membership characterization for `voronoiWall` when both sites lie in `P`. -/
theorem mem_voronoiWall_iff {p p' q : Point d} (hp : p ∈ P) (hp' : p' ∈ P) :
    q ∈ voronoiWall P p p' ↔
      dist q p = dist q p' ∧ ∀ x ∈ P, dist q p ≤ dist q x := by
  constructor
  · rintro ⟨hq1, hq2⟩
    exact ⟨le_antisymm (hq1 p' hp') (hq2 p hp), hq1⟩
  · rintro ⟨heq, hmin⟩
    exact ⟨hmin, fun x hx ↦ heq ▸ hmin x hx⟩

/-- Symmetry of `voronoiWall`. -/
theorem voronoiWall_comm (P : Finset (Point d)) (p p' : Point d) :
    voronoiWall P p p' = voronoiWall P p' p :=
  Set.inter_comm _ _

/-- Membership characterization for `nearestNeighbors`. -/
theorem mem_nearestNeighbors_iff {q p : Point d} :
    p ∈ nearestNeighbors P q ↔ p ∈ P ∧ ∀ x ∈ P, dist q p ≤ dist q x := by
  classical
  simp [nearestNeighbors]

/-- Every nonempty finite set has at least one nearest neighbor to any query point `q`. -/
theorem nearestNeighbors_nonempty (hP : P.Nonempty) (q : Point d) :
    (nearestNeighbors P q).Nonempty := by
  obtain ⟨p, hpP, hmin⟩ := P.exists_min_image (fun x ↦ dist q x) hP
  exact ⟨p, mem_nearestNeighbors_iff.mpr ⟨hpP, hmin⟩⟩

/-- Membership characterization for `classSubset`. -/
theorem mem_classSubset_iff {c : C} {x : Point d} :
    x ∈ classSubset P l c ↔ x ∈ P ∧ l x = c := by
  classical
  simp [classSubset]

/-- Membership characterization for `otherClassSubset`. -/
theorem mem_otherClassSubset_iff {p x : Point d} :
    x ∈ otherClassSubset P l p ↔ x ∈ P ∧ l x ≠ l p := by
  classical
  simp [otherClassSubset]

/-- Points in `otherClassSubset P l p` are distinct from `p`. -/
theorem ne_of_mem_otherClassSubset {p x : Point d} (hx : x ∈ otherClassSubset P l p) :
    x ≠ p := by
  intro h
  exact (mem_otherClassSubset_iff.mp hx).2 (congrArg l h)

/-- Membership characterization for `nearestEnemies`. -/
theorem mem_nearestEnemies_iff {c : C} {q y : Point d} :
    y ∈ nearestEnemies P l c q ↔
      y ∈ P ∧ l y ≠ c ∧ ∀ x ∈ P, l x ≠ c → dist q y ≤ dist q x := by
  classical
  simp only [nearestEnemies, mem_nearestNeighbors_iff, Finset.mem_filter, and_imp]
  tauto

/-- Every non-monochromatic training set has a nonempty set of enemies of any given class `c`. -/
theorem exists_ne_class_of_nonMonochromatic (hnm : NonMonochromatic P l) (c : C) :
    ∃ y ∈ P, l y ≠ c := by
  obtain ⟨x, hxP, y, hyP, hxy⟩ := hnm
  by_cases hxc : l x = c
  · exact ⟨y, hyP, fun hyc ↦ hxy (hxc.trans hyc.symm)⟩
  · exact ⟨x, hxP, hxc⟩

/-- In a non-monochromatic training set, `otherClassSubset P l p` is nonempty for every `p`. -/
theorem otherClassSubset_nonempty (hnm : NonMonochromatic P l) (p : Point d) :
    (otherClassSubset P l p).Nonempty := by
  obtain ⟨y, hyP, hyne⟩ := exists_ne_class_of_nonMonochromatic hnm (l p)
  exact ⟨y, mem_otherClassSubset_iff.mpr ⟨hyP, hyne⟩⟩

/-- In a non-monochromatic training set, `nearestEnemies P l c q` is nonempty for all `c, q`. -/
theorem nearestEnemies_nonempty (hnm : NonMonochromatic P l) (c : C) (q : Point d) :
    (nearestEnemies P l c q).Nonempty := by
  classical
  obtain ⟨y, hyP, hyne⟩ := exists_ne_class_of_nonMonochromatic hnm c
  exact nearestNeighbors_nonempty ⟨y, Finset.mem_filter.mpr ⟨hyP, hyne⟩⟩ q

/-- Membership characterization for `openClassRegion`. -/
theorem mem_openClassRegion_iff {c : C} {q : Point d} :
    q ∈ openClassRegion P l c ↔
      ∃ p ∈ P, l p = c ∧ ∀ y ∈ P, l y ≠ c → dist q p < dist q y :=
  Iff.rfl

/-- Characterization of `openClassRegion` via nearest neighbors for nonempty `P`. -/
theorem mem_openClassRegion_iff_forall_nearestNeighbors (hP : P.Nonempty) {c : C} {q : Point d} :
    q ∈ openClassRegion P l c ↔ ∀ x ∈ nearestNeighbors P q, l x = c := by
  constructor
  · rintro ⟨p, hpP, hpc, hlt⟩ x hx
    obtain ⟨hxP, hxmin⟩ := mem_nearestNeighbors_iff.mp hx
    by_contra hxc
    exact (hlt x hxP hxc).not_ge (hxmin p hpP)
  · intro hall
    obtain ⟨p, hp⟩ := nearestNeighbors_nonempty hP q
    obtain ⟨hpP, hpmin⟩ := mem_nearestNeighbors_iff.mp hp
    refine ⟨p, hpP, hall p hp, fun y hyP hyc ↦ ?_⟩
    refine lt_of_le_of_ne (hpmin y hyP) ?_
    intro heq
    have hy : y ∈ nearestNeighbors P q :=
      mem_nearestNeighbors_iff.mpr ⟨hyP, fun z hz ↦ heq ▸ hpmin z hz⟩
    exact hyc (hall y hy)

/-- Characterization of `HasUniqueNN`. -/
theorem hasUniqueNN_iff {q p : Point d} :
    HasUniqueNN P q p ↔ p ∈ P ∧ ∀ x ∈ P, x ≠ p → dist q p < dist q x :=
  Iff.rfl

/-- Characterization of `NonMonochromatic`. -/
theorem nonMonochromatic_iff :
    NonMonochromatic P l ↔ ∃ x ∈ P, ∃ y ∈ P, l x ≠ l y :=
  Iff.rfl

/-- Characterization of `IsVoronoiWallPair`. -/
theorem isVoronoiWallPair_iff {p p' : Point d} :
    IsVoronoiWallPair P p p' ↔
      p ∈ P ∧ p' ∈ P ∧ p ≠ p' ∧
        ∃ q : Point d, dist q p = dist q p' ∧ ∀ x ∈ P, x ≠ p → x ≠ p' → dist q p < dist q x :=
  Iff.rfl

/-- Characterization of `IsBichromaticWallPair`. -/
theorem isBichromaticWallPair_iff {p p' : Point d} :
    IsBichromaticWallPair P l p p' ↔ IsVoronoiWallPair P p p' ∧ l p ≠ l p' :=
  Iff.rfl

/-- Characterization of `IsBorderPoint`. -/
theorem isBorderPoint_iff {p : Point d} :
    IsBorderPoint P l p ↔ ∃ p' : Point d, IsBichromaticWallPair P l p p' :=
  Iff.rfl

/-- Characterization of `IsWeakBorderPoint`. -/
theorem isWeakBorderPoint_iff {p : Point d} :
    IsWeakBorderPoint P l p ↔
      p ∈ P ∧ ∃ p' ∈ P, l p ≠ l p' ∧ (voronoiWall P p p').Nonempty :=
  Iff.rfl

/-- Characterization of `IsRelevantPoint`. -/
theorem isRelevantPoint_iff {p : Point d} :
    IsRelevantPoint P l p ↔
      p ∈ P ∧ ∃ q : Point d, HasUniqueNN P q p ∧
        ∃ p' : Point d,
          (by classical exact HasUniqueNN (P.erase p) q p') ∧ l p ≠ l p' :=
  Iff.rfl

/-- Characterization of `WallsAdjacent`. -/
theorem wallsAdjacent_iff {w₁ w₂ : Point d × Point d} :
    WallsAdjacent P w₁ w₂ ↔ (voronoiWall P w₁.1 w₁.2 ∩ voronoiWall P w₂.1 w₂.2).Nonempty :=
  Iff.rfl

/-- Characterization of `BichromaticWallsAdjacent`. -/
theorem bichromaticWallsAdjacent_iff {w₁ w₂ : Point d × Point d} :
    BichromaticWallsAdjacent P l w₁ w₂ ↔
      IsBichromaticWallPair P l w₁.1 w₁.2 ∧ IsBichromaticWallPair P l w₂.1 w₂.2 ∧
        WallsAdjacent P w₁ w₂ :=
  Iff.rfl

/-- Characterization of `SameClassBoundary`. -/
theorem sameClassBoundary_iff {w₁ w₂ : Point d × Point d} :
    SameClassBoundary P l w₁ w₂ ↔ Relation.ReflTransGen (BichromaticWallsAdjacent P l) w₁ w₂ :=
  Iff.rfl

/-- Symmetry of `IsVoronoiWallPair`. -/
theorem IsVoronoiWallPair.symm {p p' : Point d} (h : IsVoronoiWallPair P p p') :
    IsVoronoiWallPair P p' p := by
  obtain ⟨hp, hp', hne, q, hdist, hstr⟩ := h
  refine ⟨hp', hp, hne.symm, q, hdist.symm, fun x hx hxp' hxp ↦ ?_⟩
  rw [← hdist]
  exact hstr x hx hxp hxp'

/-- Symmetry of `IsBichromaticWallPair`. -/
theorem IsBichromaticWallPair.symm {p p' : Point d} (h : IsBichromaticWallPair P l p p') :
    IsBichromaticWallPair P l p' p :=
  ⟨h.1.symm, h.2.symm⟩

/-- Both defining points of a bichromatic wall are border points. -/
theorem IsBichromaticWallPair.isBorderPoint_left {p p' : Point d}
    (h : IsBichromaticWallPair P l p p') : IsBorderPoint P l p :=
  ⟨p', h⟩

/-- Both defining points of a bichromatic wall are border points. -/
theorem IsBichromaticWallPair.isBorderPoint_right {p p' : Point d}
    (h : IsBichromaticWallPair P l p p') : IsBorderPoint P l p' :=
  ⟨p, h.symm⟩

/-- Membership characterization for `borderPoints`. -/
theorem mem_borderPoints_iff {p : Point d} :
    p ∈ borderPoints P l ↔ IsBorderPoint P l p := by
  classical
  simp only [borderPoints, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨p', h⟩
  exact h.1.1

/-- Every border point lies in `P`. -/
theorem borderPoints_subset : borderPoints P l ⊆ P := by
  classical
  exact Finset.filter_subset _ _

/-- Every strict border point is a weak border point. -/
theorem IsBorderPoint.isWeakBorderPoint {p : Point d} (h : IsBorderPoint P l p) :
    IsWeakBorderPoint P l p := by
  obtain ⟨p', ⟨hp, hp', _, q, hdist, hstr⟩, hne⟩ := h
  refine ⟨hp, p', hp', hne, q, (mem_voronoiWall_iff hp hp').mpr ⟨hdist, fun x hx ↦ ?_⟩⟩
  by_cases hxp : x = p
  · simp [hxp]
  · by_cases hxp' : x = p'
    · simp [hxp', hdist]
    · exact (hstr x hx hxp hxp').le

/-- Membership characterization for `invertedSet`. -/
theorem mem_invertedSet_iff {p : Point d} {R : ℝ} {z : Point d} :
    z ∈ invertedSet P l p R ↔
      z = p ∨ ∃ x ∈ otherClassSubset P l p, EuclideanGeometry.inversion p R x = z := by
  classical
  simp [invertedSet]

/-- Membership characterization for `extremePointsFinset`. -/
theorem mem_extremePointsFinset_iff {S : Finset (Point d)} {x : Point d} :
    x ∈ extremePointsFinset S ↔ x ∈ (convexHull ℝ (S : Set (Point d))).extremePoints ℝ := by
  classical
  simp only [extremePointsFinset, Finset.mem_filter, and_iff_right_iff_imp]
  intro hx
  exact Finset.mem_coe.mp (extremePoints_convexHull_subset hx)

/-- Membership characterization for `inversionNeighbors`. -/
theorem mem_inversionNeighbors_iff_extreme {p : Point d} {R : ℝ} {q : Point d} :
    q ∈ inversionNeighbors P l p R ↔
      q ∈ otherClassSubset P l p ∧
        EuclideanGeometry.inversion p R q ∈
          (convexHull ℝ (invertedSet P l p R : Set (Point d))).extremePoints ℝ := by
  classical
  simp [inversionNeighbors]

/-- Every point in `inversionNeighbors P l p R` lies in `P` and has different class from `p`. -/
theorem inversionNeighbors_subset_otherClassSubset (P : Finset (Point d)) (l : Point d → C)
    (p : Point d) (R : ℝ) : inversionNeighbors P l p R ⊆ otherClassSubset P l p := by
  classical
  exact Finset.filter_subset _ _

/-- Symmetry of `BichromaticWallsAdjacent`. -/
theorem BichromaticWallsAdjacent.symm {w₁ w₂ : Point d × Point d}
    (h : BichromaticWallsAdjacent P l w₁ w₂) : BichromaticWallsAdjacent P l w₂ w₁ := by
  refine ⟨h.2.1, h.1, ?_⟩
  obtain ⟨r, hr1, hr2⟩ := h.2.2
  exact ⟨r, hr2, hr1⟩

/-- Symmetry of `SameClassBoundary`. -/
theorem SameClassBoundary.symm {w₁ w₂ : Point d × Point d}
    (h : SameClassBoundary P l w₁ w₂) : SameClassBoundary P l w₂ w₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head hab.symm ih

end BasicAPI

section DistanceAlgebra

variable {d : ℕ}

/-- Fundamental inner-product identity for squared-distance differences in Euclidean space:
`dist y x ^ 2 - dist y p ^ 2 = ‖x‖ ^ 2 - ‖p‖ ^ 2 - 2 * ⟪x - p, y⟫`. -/
theorem dist_sq_sub_dist_sq_eq (y x p : Point d) :
    dist y x ^ 2 - dist y p ^ 2 = ‖x‖ ^ 2 - ‖p‖ ^ 2 - 2 * ⟪x - p, y⟫ := by
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
    real_inner_comm y x, real_inner_comm y p]
  ring

/-- Squared-distance difference rewritten around a base point `p`:
`dist y x ^ 2 - dist y p ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫`. -/
theorem dist_sq_sub_dist_sq_eq_sub (y x p : Point d) :
    dist y x ^ 2 - dist y p ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ := by
  have h1 : y - x = (y - p) - (x - p) := by abel
  rw [dist_eq_norm, dist_eq_norm, h1, norm_sub_sq_real, real_inner_comm (y - p) (x - p)]
  ring

/-- Affine linearity of squared-distance differences along a convex combination / line map:
`dist ((1 - t) • a + t • b) x ^ 2 - dist ((1 - t) • a + t • b) p ^ 2`
equals `(1 - t) * (dist a x ^ 2 - dist a p ^ 2) + t * (dist b x ^ 2 - dist b p ^ 2)`. -/
theorem dist_sq_sub_dist_sq_combo (a b x p : Point d) (t : ℝ) :
    dist ((1 - t) • a + t • b) x ^ 2 - dist ((1 - t) • a + t • b) p ^ 2 =
      (1 - t) * (dist a x ^ 2 - dist a p ^ 2) + t * (dist b x ^ 2 - dist b p ^ 2) := by
  rw [dist_sq_sub_dist_sq_eq, dist_sq_sub_dist_sq_eq a, dist_sq_sub_dist_sq_eq b,
    inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- Strict distance comparison is equivalent to strict squared-distance comparison. -/
theorem dist_lt_dist_iff_sq (y x p : Point d) :
    dist y p < dist y x ↔ dist y p ^ 2 < dist y x ^ 2 := by
  constructor
  · intro h
    exact sq_lt_sq' (by linarith [dist_nonneg (x := y) (y := p)]) h
  · intro h
    nlinarith [dist_nonneg (x := y) (y := p), dist_nonneg (x := y) (y := x)]

/-- Non-strict distance comparison is equivalent to non-strict squared-distance comparison. -/
theorem dist_le_dist_iff_sq (y x p : Point d) :
    dist y p ≤ dist y x ↔ dist y p ^ 2 ≤ dist y x ^ 2 := by
  constructor
  · intro h
    exact sq_le_sq' (by linarith [dist_nonneg (x := y) (y := p)]) h
  · intro h
    nlinarith [dist_nonneg (x := y) (y := p), dist_nonneg (x := y) (y := x)]

/-- Distance equality is equivalent to squared-distance equality. -/
theorem dist_eq_dist_iff_sq (y x p : Point d) :
    dist y p = dist y x ↔ dist y p ^ 2 = dist y x ^ 2 := by
  constructor
  · intro h; rw [h]
  · intro h
    nlinarith [dist_nonneg (x := y) (y := p), dist_nonneg (x := y) (y := x)]

/-- Midpoint tie-breaking lemma: if `r` has `q` and a nonempty subset `S ⊆ P \ {q}` on its
empty sphere (every point of `P` is at distance `≥ dist r q` from `r`), then choosing
`x^* ∈ S` minimizing `dist q x` and perturbing `r` slightly toward the midpoint `(q + x^*) / 2`
yields a strict Voronoi wall center witnessing `IsVoronoiWallPair P q x^*`. -/
theorem exists_strictWall_of_emptySphere {P : Finset (Point d)} {q r : Point d}
    (hqP : q ∈ P) (hmin : ∀ x ∈ P, dist r q ≤ dist r x)
    (hne : ∃ x ∈ P, x ≠ q ∧ dist r x = dist r q) :
    ∃ x_star ∈ P, x_star ≠ q ∧ dist r x_star = dist r q ∧ IsVoronoiWallPair P q x_star := by
  classical
  let S : Finset (Point d) := P.filter fun x ↦ x ≠ q ∧ dist r x = dist r q
  have hSne : S.Nonempty := by
    obtain ⟨x, hxP, hxq, hdx⟩ := hne
    exact ⟨x, Finset.mem_filter.mpr ⟨hxP, hxq, hdx⟩⟩
  obtain ⟨x_star, hx_starS, hx_star_min⟩ := S.exists_min_image (fun x ↦ dist q x) hSne
  have hx_star_mem := Finset.mem_filter.mp hx_starS
  have hx_starP : x_star ∈ P := hx_star_mem.1
  have hx_star_ne : x_star ≠ q := hx_star_mem.2.1
  have hx_star_dist : dist r x_star = dist r q := hx_star_mem.2.2
  refine ⟨x_star, hx_starP, hx_star_ne, hx_star_dist, hqP, hx_starP, hx_star_ne.symm, ?_⟩
  let m : Point d := ((1 / 2 : ℝ) • (q + x_star))
  have hm_eq : dist m q = dist m x_star := by
    rw [dist_eq_norm, dist_eq_norm]
    have h1 : m - q = (1 / 2 : ℝ) • (x_star - q) := by
      simp only [m, smul_add, smul_sub]
      module
    have h2 : m - x_star = -((1 / 2 : ℝ) • (x_star - q)) := by
      simp only [m, smul_add, smul_sub]
      module
    rw [h1, h2, norm_neg]
  have hm_strict_S : ∀ x ∈ S, x ≠ x_star → dist m q ^ 2 < dist m x ^ 2 := by
    intro x hxS hxx
    have hdist_le : dist q x_star ≤ dist q x := hx_star_min x hxS
    have hnorm_le : ‖x_star - q‖ ≤ ‖x - q‖ := by
      simpa only [dist_eq_norm, norm_sub_rev] using hdist_le
    have hsub : dist m x ^ 2 - dist m q ^ 2 = ‖x - q‖ ^ 2 - ⟪x - q, x_star - q⟫ := by
      rw [dist_sq_sub_dist_sq_eq_sub]
      have hm_q : m - q = (1 / 2 : ℝ) • (x_star - q) := by
        simp only [m, smul_add, smul_sub]
        module
      rw [hm_q, inner_smul_right]
      ring
    have hcs : ⟪x - q, x_star - q⟫ ≤ ‖x - q‖ * ‖x_star - q‖ := real_inner_le_norm _ _
    have hlt : ⟪x - q, x_star - q⟫ < ‖x - q‖ ^ 2 := by
      by_cases heq : ⟪x - q, x_star - q⟫ = ‖x - q‖ ^ 2
      · exfalso
        have hnorm_eq : ‖x_star - q‖ = ‖x - q‖ := by
          have hpos : 0 < ‖x - q‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hxS).2.1)
          nlinarith [norm_nonneg (x_star - q)]
        have hsq_zero : ‖(x - q) - (x_star - q)‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hnorm_eq, heq]
          ring
        have hvec_eq : x - q = x_star - q :=
          sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
        exact hxx (sub_left_inj.mp hvec_eq)
      · have hle : ⟪x - q, x_star - q⟫ ≤ ‖x - q‖ ^ 2 := by
          nlinarith [norm_nonneg (x - q), norm_nonneg (x_star - q)]
        exact lt_of_le_of_ne hle heq
    linarith
  -- Choose a small positive `ε ∈ (0, 1)` preserving strict inequality for `P \ (insert q S)`.
  let T : Finset (Point d) := P.filter fun x ↦ dist r q < dist r x
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ x ∈ T, 0 < (1 - ε) * (dist r x ^ 2 - dist r q ^ 2) +
        ε * (dist m x ^ 2 - dist m q ^ 2) := by
    by_cases hT : T.Nonempty
    · let g : Point d → ℝ := fun x ↦
        (dist r x ^ 2 - dist r q ^ 2) /
          (|dist r x ^ 2 - dist r q ^ 2| + |dist m x ^ 2 - dist m q ^ 2| + 1)
      obtain ⟨y, hyT, hymin⟩ := T.exists_min_image g hT
      have hg_pos : ∀ x ∈ T, 0 < g x := by
        intro x hxT
        have hlt : dist r q < dist r x := (Finset.mem_filter.mp hxT).2
        have hnum : 0 < dist r x ^ 2 - dist r q ^ 2 := by
          linarith [(dist_lt_dist_iff_sq r x q).mp hlt]
        have hden : 0 < |dist r x ^ 2 - dist r q ^ 2| + |dist m x ^ 2 - dist m q ^ 2| + 1 := by
          positivity
        exact div_pos hnum hden
      have hg_lt_one : g y < 1 := by
        have hy_lt : dist r q < dist r y := (Finset.mem_filter.mp hyT).2
        have hnum_pos : 0 < dist r y ^ 2 - dist r q ^ 2 := by
          linarith [(dist_lt_dist_iff_sq r y q).mp hy_lt]
        have hden_pos : 0 < |dist r y ^ 2 - dist r q ^ 2| + |dist m y ^ 2 - dist m q ^ 2| + 1 := by
          positivity
        rw [div_lt_one hden_pos]
        linarith [le_abs_self (dist r y ^ 2 - dist r q ^ 2),
          abs_nonneg (dist m y ^ 2 - dist m q ^ 2)]
      refine ⟨g y / 2, by linarith [hg_pos y hyT], by linarith, fun x hxT ↦ ?_⟩
      have hε_le : g y / 2 < g x := by
        have := hymin x hxT
        linarith [hg_pos y hyT]
      have hx_lt : dist r q < dist r x := (Finset.mem_filter.mp hxT).2
      have hA : 0 < dist r x ^ 2 - dist r q ^ 2 := by
        linarith [(dist_lt_dist_iff_sq r x q).mp hx_lt]
      have hden : 0 < |dist r x ^ 2 - dist r q ^ 2| + |dist m x ^ 2 - dist m q ^ 2| + 1 := by
        positivity
      have hmul : (g y / 2) * (|dist r x ^ 2 - dist r q ^ 2| +
          |dist m x ^ 2 - dist m q ^ 2| + 1) < dist r x ^ 2 - dist r q ^ 2 := by
        exact (lt_div_iff₀ hden).mp hε_le
      have hε_pos : 0 < g y / 2 := by linarith [hg_pos y hyT]
      have h1 : (g y / 2) * (dist r x ^ 2 - dist r q ^ 2) ≤
          (g y / 2) * |dist r x ^ 2 - dist r q ^ 2| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      have h2 : -(g y / 2) * (dist m x ^ 2 - dist m q ^ 2) ≤
          (g y / 2) * |dist m x ^ 2 - dist m q ^ 2| := by
        have := neg_le_abs (dist m x ^ 2 - dist m q ^ 2)
        nlinarith
      nlinarith
    · refine ⟨1 / 2, by norm_num, by norm_num, fun x hxT ↦ ?_⟩
      exact absurd ⟨x, hxT⟩ hT
  obtain ⟨ε, hε0, hε1, hεT⟩ := hε_exists
  let r' : Point d := (1 - ε) • r + ε • m
  refine ⟨r', ?_, ?_⟩
  · rw [dist_eq_dist_iff_sq]
    have h0 := dist_sq_sub_dist_sq_combo r m x_star q ε
    rw [hx_star_dist, ← hm_eq] at h0
    linarith
  · intro x hxP hxq hxx
    rw [dist_lt_dist_iff_sq]
    have h0 := dist_sq_sub_dist_sq_combo r m x q ε
    have hle := hmin x hxP
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxP, hlt⟩
      linarith [hεT x hxT]
    · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxP, hxq, heq.symm⟩
      have hm_lt := hm_strict_S x hxS hxx
      rw [← heq] at h0
      nlinarith

/-- Ball-shrinking lemma: given `r ∈ ℝ^d`, `q ∈ P`, a nonempty subset `A ⊆ P` with at least one
point `p ∈ A` satisfying `dist r p ≤ dist r q`, and all points of `P \ A` other than `q` having
strictly larger squared distance from `r` than `q` (or `dist r p < dist r q` and all of
`P \ A` having `dist r q ≤ dist r x`), shrinking the ball centered at `r` with `q` on its
boundary toward `q` hits a first point `x_star ∈ A` witnessing `IsVoronoiWallPair P q x_star`
with `dist r x_star ≤ dist r q` (and `< dist r q` whenever `dist r p < dist r q`). -/
theorem exists_wall_of_ball_shrink {P A : Finset (Point d)} {q r : Point d}
    (hAP : A ⊆ P) (hqP : q ∈ P) (hqA : q ∉ A)
    (hother : ∀ x ∈ P, x ∉ A → x ≠ q → dist r q ≤ dist r x)
    (hhit : ∃ p ∈ A, dist r p ≤ dist r q)
    (hstrict : (∃ p ∈ A, dist r p < dist r q) ∨
      (∀ x ∈ P, x ∉ A → x ≠ q → dist r q < dist r x)) :
    ∃ x_star ∈ A, IsVoronoiWallPair P q x_star ∧
      (dist r x_star ≤ dist r q) ∧
      ((∃ p ∈ A, dist r p < dist r q) → dist r x_star < dist r q) := by
  classical
  -- Consider the candidate points in `A` inside or on the ball `B(r, dist r q)`.
  let B : Finset (Point d) := A.filter fun x ↦ dist r x ≤ dist r q
  have hBne : B.Nonempty := by
    obtain ⟨p, hpA, hple⟩ := hhit
    exact ⟨p, Finset.mem_filter.mpr ⟨hpA, hple⟩⟩
  -- For `x ∈ B`, the linear function `f_x(t) = (1-t)‖x-q‖² + t(dist r x² - dist r q²)` vanishes
  -- at `t_x = ‖x-q‖² / (‖x-q‖² - (dist r x² - dist r q²)) ∈ (0, 1]`.
  let tVal : Point d → ℝ := fun x ↦
    dist q x ^ 2 / (dist q x ^ 2 - (dist r x ^ 2 - dist r q ^ 2))
  have ht_denom_pos : ∀ x ∈ B, 0 < dist q x ^ 2 - (dist r x ^ 2 - dist r q ^ 2) := by
    intro x hxB
    have hxA : x ∈ A := (Finset.mem_filter.mp hxB).1
    have hxle : dist r x ≤ dist r q := (Finset.mem_filter.mp hxB).2
    have hxq : x ≠ q := fun h ↦ hqA (h ▸ hxA)
    have hqx_pos : 0 < dist q x ^ 2 := sq_pos_of_pos (dist_pos.mpr hxq.symm)
    have hsq_le : dist r x ^ 2 ≤ dist r q ^ 2 := (dist_le_dist_iff_sq r q x).mp hxle
    linarith
  have ht_pos : ∀ x ∈ B, 0 < tVal x := fun x hxB ↦ by
    have hxq : x ≠ q := fun h ↦ hqA (h ▸ (Finset.mem_filter.mp hxB).1)
    exact div_pos (sq_pos_of_pos (dist_pos.mpr hxq.symm)) (ht_denom_pos x hxB)
  have ht_le_one : ∀ x ∈ B, tVal x ≤ 1 := fun x hxB ↦ by
    have hxle : dist r x ≤ dist r q := (Finset.mem_filter.mp hxB).2
    have hsq_le : dist r x ^ 2 ≤ dist r q ^ 2 := (dist_le_dist_iff_sq r q x).mp hxle
    rw [div_le_one (ht_denom_pos x hxB)]
    linarith
  have ht_lt_one_iff : ∀ x ∈ B, tVal x < 1 ↔ dist r x < dist r q := fun x hxB ↦ by
    rw [div_lt_one (ht_denom_pos x hxB), dist_lt_dist_iff_sq]
    constructor <;> intro h <;> linarith
  obtain ⟨p_min, hp_minB, hp_min_le⟩ := B.exists_min_image tVal hBne
  let t : ℝ := tVal p_min
  have ht0 : 0 < t := ht_pos p_min hp_minB
  have ht1 : t ≤ 1 := ht_le_one p_min hp_minB
  have ht_lt1_of_strict : (∃ p ∈ A, dist r p < dist r q) → t < 1 := by
    rintro ⟨p, hpA, hplt⟩
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hpA, hplt.le⟩
    exact lt_of_le_of_lt (hp_min_le p hpB) ((ht_lt_one_iff p hpB).mpr hplt)
  let c : Point d := (1 - t) • q + t • r
  have hf_eq : ∀ x : Point d,
      dist c x ^ 2 - dist c q ^ 2 =
        (1 - t) * dist q x ^ 2 + t * (dist r x ^ 2 - dist r q ^ 2) := by
    intro x
    simpa only [c, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      using dist_sq_sub_dist_sq_combo q r x q t
  have hp_min_zero : dist c p_min = dist c q := by
    rw [dist_eq_dist_iff_sq]
    have h := hf_eq p_min
    have hden := ne_of_gt (ht_denom_pos p_min hp_minB)
    have hcalc : (1 - t) * dist q p_min ^ 2 + t * (dist r p_min ^ 2 - dist r q ^ 2) = 0 := by
      simp only [t, tVal]
      field_simp [hden]
      ring
    linarith
  have hc_other_strict : ∀ x ∈ P, x ∉ A → x ≠ q → dist c q < dist c x := by
    intro x hxP hxA hxq
    rw [dist_lt_dist_iff_sq]
    have h := hf_eq x
    have hqx : 0 < dist q x ^ 2 := sq_pos_of_pos (dist_pos.mpr hxq.symm)
    rcases hstrict with hstrictA | hstrictO
    · have htlt : t < 1 := ht_lt1_of_strict hstrictA
      have hxle : dist r q ^ 2 ≤ dist r x ^ 2 :=
        (dist_le_dist_iff_sq r x q).mp (hother x hxP hxA hxq)
      nlinarith
    · have hxlt : dist r q ^ 2 < dist r x ^ 2 :=
        (dist_lt_dist_iff_sq r x q).mp (hstrictO x hxP hxA hxq)
      nlinarith
  have hc_min : ∀ x ∈ P, dist c q ≤ dist c x := by
    intro x hxP
    by_cases hxq : x = q
    · simp [hxq]
    · by_cases hxA : x ∈ A
      · by_cases hxB : x ∈ B
        · rw [dist_le_dist_iff_sq]
          have h := hf_eq x
          have hden := ht_denom_pos x hxB
          have htle : t ≤ tVal x := hp_min_le x hxB
          have hmul : t * (dist q x ^ 2 - (dist r x ^ 2 - dist r q ^ 2)) ≤ dist q x ^ 2 :=
            (le_div_iff₀ hden).mp htle
          linarith
        · have hxgt : dist r q < dist r x :=
            lt_of_not_ge (fun hle ↦ hxB (Finset.mem_filter.mpr ⟨hxA, hle⟩))
          rw [dist_le_dist_iff_sq]
          have h := hf_eq x
          have hqx : 0 ≤ dist q x ^ 2 := sq_nonneg _
          have hsq : dist r q ^ 2 < dist r x ^ 2 := (dist_lt_dist_iff_sq r x q).mp hxgt
          nlinarith
      · exact (hc_other_strict x hxP hxA hxq).le
  have hp_min_ne : p_min ≠ q := fun h ↦ hqA (h ▸ (Finset.mem_filter.mp hp_minB).1)
  obtain ⟨x_star, hx_starP, hx_star_ne, hx_star_c, hwall⟩ :=
    exists_strictWall_of_emptySphere hqP hc_min
      ⟨p_min, hAP (Finset.mem_filter.mp hp_minB).1, hp_min_ne, hp_min_zero⟩
  have hx_starA : x_star ∈ A := by
    by_contra hxA
    exact (hc_other_strict x_star hx_starP hxA hx_star_ne).ne' hx_star_c
  have hx_star_dist_le : dist r x_star ≤ dist r q := by
    have h0 := hf_eq x_star
    have hzero : (1 - t) * dist q x_star ^ 2 + t * (dist r x_star ^ 2 - dist r q ^ 2) = 0 := by
      rw [hx_star_c] at h0
      linarith
    have hqx : 0 < dist q x_star ^ 2 := sq_pos_of_pos (dist_pos.mpr hx_star_ne.symm)
    rw [dist_le_dist_iff_sq]
    nlinarith
  have hx_star_dist_lt : (∃ p ∈ A, dist r p < dist r q) → dist r x_star < dist r q := by
    intro hex
    have htlt : t < 1 := ht_lt1_of_strict hex
    have h0 := hf_eq x_star
    have hzero : (1 - t) * dist q x_star ^ 2 + t * (dist r x_star ^ 2 - dist r q ^ 2) = 0 := by
      rw [hx_star_c] at h0
      linarith
    have hqx : 0 < dist q x_star ^ 2 := sq_pos_of_pos (dist_pos.mpr hx_star_ne.symm)
    rw [dist_lt_dist_iff_sq]
    nlinarith
  exact ⟨x_star, hx_starA, hwall, hx_star_dist_le, hx_star_dist_lt⟩

end DistanceAlgebra

end Papers.arxiv_2203_03567
