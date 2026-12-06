module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Algorithm for Finding an
   Exact Maximum Distance in E2 with Oexp(N) Complexity: Analysis and Experimental Results",
   arXiv:2209.01543, https://arxiv.org/abs/2209.01543, DOI: https://doi.org/10.1063/1.4826047.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2209_01543.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Pruning, Convex Hull Connection, and Brute Force Analysis

This module proves the geometric foundations of Skala's exact maximum distance algorithm in
`EuclideanSpace ℝ (Fin k)` and `EuclideanSpace ℝ (Fin 2)` (`arXiv:2209.01543`, Sections 2, 3,
4, and 6):

## Main results

- `Papers.arxiv_2209_01543.diam_convexHull_eq`: diameter equals convex-hull diameter (Section 3).
- `Papers.arxiv_2209_01543.bruteForceDiam_eq_diam` and `bruteForceComparisons_isBigO_sq`:
  exactness and `O(N²)` comparison complexity of Algorithm 1 (Section 2).
- `Papers.arxiv_2209_01543.AABB.distSq_le_oppositeCorner_of_mem_box` and
  `AABB.omega0_pruning_preserves_diam`: in any dimension `k`, the opposite AABB corner maximizes
  distance over the entire bounding box and removing `Ω₀(d)` preserves the exact diameter.
- `Papers.arxiv_2209_01543.AABB.same_quadrant_distSq_le_max_side_sq`,
  `AABB.same_octant_distSq_le_max_side_sq`, `AABB.adjacent_quadrant_distSq_le_neighborThresholdSq`,
  and `AABB.neighborThreshold_le_sqrt_five_div_two`: same-quadrant/octant and adjacent-quadrant
  diameter bounds together with the symmetric threshold `dd` (Sections 2, 4, Table 1).
- `Papers.arxiv_2209_01543.linear_halfspace_square_sound` and `linear_halfspace_rect_sound`:
  soundness of linear half-space separation as a conservative filter for `Ω₀(d)` (Section 4,
  line 242).
- `Papers.arxiv_2209_01543.circle_points_outside_omega0`: points on an inscribed circle are
  never eliminated by `Ω₀` (Sections 1, 2, 6).
-/

namespace Papers.arxiv_2209_01543

public section

/-! ### Convex Hull and Finite Diameter Preliminaries (Section 3) -/

/-- The diameter of any point set in `EuclideanSpace ℝ (Fin k)` equals the diameter of its convex
hull (`paper.md`, Section 3, line 110). -/
public theorem diam_convexHull_eq {k : ℕ} (s : Set (EuclideanSpace ℝ (Fin k))) :
    Metric.diam (convexHull ℝ s) = Metric.diam s :=
  convexHull_diam s

private lemma dist_le_diam_range {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k))
    (i j : Fin N) : dist (pts i) (pts j) ≤ Metric.diam (Set.range pts) :=
  Metric.dist_le_diam_of_mem (Set.finite_range pts).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩

/-- Upper bound criterion for `Metric.diam (Set.range pts)`. -/
public lemma diam_range_le {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k)) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i j : Fin N, dist (pts i) (pts j) ≤ M) :
    Metric.diam (Set.range pts) ≤ M := by
  refine Metric.diam_le_of_forall_dist_le hM ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact h i j

/-- Squared-distance upper bound criterion for `Metric.diam (Set.range pts)`. -/
public lemma diam_range_sq_le {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k)) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i j : Fin N, distSq (pts i) (pts j) ≤ M) :
    Metric.diam (Set.range pts) ^ 2 ≤ M := by
  have hle : Metric.diam (Set.range pts) ≤ Real.sqrt M := by
    refine diam_range_le pts (Real.sqrt_nonneg M) fun i j ↦ ?_
    rw [← distSq_le_iff_le_sqrt (Real.sqrt_nonneg M), Real.sq_sqrt hM]
    exact h i j
  calc
    Metric.diam (Set.range pts) ^ 2 ≤ Real.sqrt M ^ 2 :=
      sq_le_sq₀ Metric.diam_nonneg (Real.sqrt_nonneg M) |>.mpr hle
    _ = M := Real.sq_sqrt hM

/-- A nonempty finite subset of `EuclideanSpace ℝ (Fin k)` attains its diameter at a pair of
points in the set. -/
public theorem exists_diam_pair_finset {k : ℕ} (S : Finset (EuclideanSpace ℝ (Fin k)))
    (hS : S.Nonempty) :
    ∃ p ∈ S, ∃ q ∈ S, dist p q = Metric.diam (S : Set (EuclideanSpace ℝ (Fin k))) := by
  let f : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → ℝ := fun z ↦ dist z.1 z.2
  have hprod : (S ×ˢ S).Nonempty := hS.product hS
  obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup' hprod f
  rcases z with ⟨p, q⟩
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp hz
  refine ⟨p, hp, q, hq, le_antisymm ?_ ?_⟩
  · exact Metric.dist_le_diam_of_mem S.finite_toSet.isBounded
      (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hq)
  · refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
    change f (x, y) ≤ f (p, q)
    rw [← hmax]
    exact Finset.le_sup' f (Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩)

/-! ### Algorithm 1 (Brute Force) Exactness and Complexity (Section 2, lines 38–54) -/

/-- **Algorithm 1 Exactness** (`paper.md`, Section 2, lines 38–53): the brute force algorithm
returns the exact Euclidean diameter `Metric.diam (Set.range pts)` for every finite point family
in `EuclideanSpace ℝ (Fin k)`. -/
public theorem bruteForceDiam_eq_diam {k N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin k)) :
    bruteForceDiam pts = Metric.diam (Set.range pts) := by
  apply le_antisymm
  · rw [bruteForceDiam_eq_sqrt]
    have hle : bruteForceDistSq pts ≤ Metric.diam (Set.range pts) ^ 2 := by
      refine bruteForceDistSq_le (sq_nonneg _) fun i j ↦ ?_
      rw [distSq_le_iff_le_sqrt Metric.diam_nonneg]
      exact dist_le_diam_range pts i j
    calc
      Real.sqrt (bruteForceDistSq pts) ≤ Real.sqrt (Metric.diam (Set.range pts) ^ 2) :=
        Real.sqrt_le_sqrt hle
      _ = Metric.diam (Set.range pts) := Real.sqrt_sq Metric.diam_nonneg
  · refine diam_range_le pts (bruteForceDiam_nonneg pts) fun i j ↦ ?_
    rw [← distSq_le_iff_le_sqrt (bruteForceDiam_nonneg pts), bruteForceDiam_sq]
    exact distSq_le_bruteForceDistSq pts i j

/-- **Algorithm 1 Complexity** (`paper.md`, Section 2, line 54): the number of `distance_2`
evaluations in Algorithm 1 is `O(N²)`. -/
public theorem bruteForceComparisons_isBigO_sq :
    Asymptotics.IsBigO Filter.atTop (fun N : ℕ ↦ (bruteForceComparisons N : ℝ))
      (fun N : ℕ ↦ (N : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun N ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul,
    bruteForceComparisons_eq]
  have hle : N * (N - 1) / 2 ≤ N * N :=
    le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left N (Nat.sub_le N 1))
  have hcast : ((N * (N - 1) / 2 : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr hle
  simpa only [Nat.cast_mul, sq] using hcast

/-! ### `ℝ^k` AABB Corner-Maximization and `Ω₀` Pruning (Sections 2, 4, and 6) -/

private lemma coord_diff_sq_le_opp {lo hi p q : ℝ} (hq1 : lo ≤ q) (hq2 : q ≤ hi)
    (b : Bool) (hb : b = true ↔ (lo + hi) / 2 ≤ p) :
    (p - q) ^ 2 ≤ (p - if b then lo else hi) ^ 2 := by
  cases b with
  | true =>
    have h : (lo + hi) / 2 ≤ p := hb.mp rfl
    simp only [↓reduceIte]
    have h1 : p - q ≤ p - lo := by linarith
    have h2 : -(p - lo) ≤ p - q := by linarith
    nlinarith
  | false =>
    have h : ¬ (lo + hi) / 2 ≤ p := by
      intro hle
      have := hb.mpr hle
      simp at this
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : p - q ≤ hi - p := by linarith
    have h2 : -(hi - p) ≤ p - q := by linarith
    nlinarith

/-- **Orthant Opposite-Corner Maximization (`ℝ^k`)**: for any two points `p, q` inside an AABB `B`,
the squared distance `distSq p q` is bounded above by the squared distance from `p` to the single
AABB corner opposite to `p`'s orthant (`paper.md`, Sections 2, 4, and 6). -/
public theorem AABB.distSq_le_oppositeCorner_of_mem_box {k : ℕ} {B : AABB k}
    {p q : EuclideanSpace ℝ (Fin k)} (_hp : p ∈ B.box) (hq : q ∈ B.box) :
    distSq p q ≤ distSq p (B.oppositeCorner (B.orthantSign p)) := by
  rw [distSq_eq_sum, distSq_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [AABB.oppositeCorner_apply]
  have hqi := AABB.mem_box_iff.mp hq i
  refine coord_diff_sq_le_opp hqi.1 hqi.2 (B.orthantSign p i) ?_
  rw [B.orthantSign_eq_true_iff, AABB.center_apply]

/-- Euclidean-distance form of `AABB.distSq_le_oppositeCorner_of_mem_box`. -/
public theorem AABB.dist_le_oppositeCorner_of_mem_box {k : ℕ} {B : AABB k}
    {p q : EuclideanSpace ℝ (Fin k)} (hp : p ∈ B.box) (hq : q ∈ B.box) :
    dist p q ≤ dist p (B.oppositeCorner (B.orthantSign p)) :=
  distSq_le_distSq_iff.mp (B.distSq_le_oppositeCorner_of_mem_box hp hq)

/-- Every corner of `B` is at most as far from `p ∈ B.box` as the opposite corner of `p`'s
orthant. -/
public theorem AABB.corner_dist_le_oppositeCorner {k : ℕ} {B : AABB k}
    {p : EuclideanSpace ℝ (Fin k)} (hp : p ∈ B.box) (s : Fin k → Bool) :
    dist p (B.corner s) ≤ dist p (B.oppositeCorner (B.orthantSign p)) :=
  B.dist_le_oppositeCorner_of_mem_box hp (B.corner_mem_box s)

/-- Equivalence between being strictly closer than `d` to all `2^k` corners (`p ∈ Ω₀(d)`) and
being strictly closer than `d` to the single opposite corner (`paper.md`, lines 138, 199). -/
public theorem AABB.mem_omega0_iff_dist_oppositeCorner_lt {k : ℕ} {B : AABB k} {d : ℝ}
    {p : EuclideanSpace ℝ (Fin k)} (hp : p ∈ B.box) :
    p ∈ B.omega0 d ↔ dist p (B.oppositeCorner (B.orthantSign p)) < d := by
  rw [AABB.mem_omega0_iff, AABB.oppositeCorner_eq_corner]
  constructor
  · intro h
    exact h.2 (fun i ↦ !(B.orthantSign p i))
  · intro h
    refine ⟨hp, fun s ↦ lt_of_le_of_lt (B.corner_dist_le_oppositeCorner hp s) ?_⟩
    rwa [AABB.oppositeCorner_eq_corner]

/-- Closed-ball analogue of `AABB.mem_omega0_iff_dist_oppositeCorner_lt`. -/
public theorem AABB.mem_omega0Closed_iff_dist_oppositeCorner_le {k : ℕ} {B : AABB k} {d : ℝ}
    {p : EuclideanSpace ℝ (Fin k)} (hp : p ∈ B.box) :
    p ∈ B.omega0Closed d ↔ dist p (B.oppositeCorner (B.orthantSign p)) ≤ d := by
  rw [AABB.mem_omega0Closed_iff, AABB.oppositeCorner_eq_corner]
  constructor
  · intro h
    exact h.2 (fun i ↦ !(B.orthantSign p i))
  · intro h
    refine ⟨hp, fun s ↦ le_trans (B.corner_dist_le_oppositeCorner hp s) ?_⟩
    rwa [AABB.oppositeCorner_eq_corner]

/-- **`Ω₀` Pruning Soundness (`ℝ^k`)** (`paper.md`, Sections 2, 4, and 6, lines 71, 128, 138):
given any bounded subset `S ⊆ B.box` and any lower bound `d ≤ diam S`, deleting every point in
`Ω₀(d)` leaves the exact maximum distance unchanged: `max d (diam (S \ Ω₀(d))) = diam S`. -/
public theorem AABB.omega0_pruning_preserves_diam {k : ℕ} {B : AABB k}
    {S : Set (EuclideanSpace ℝ (Fin k))} (hSB : S ⊆ B.box)
    (hBdd : Bornology.IsBounded S) {d : ℝ} (hd : d ≤ Metric.diam S) :
    max d (Metric.diam (S \ B.omega0 d)) = Metric.diam S := by
  apply le_antisymm
  · exact max_le hd (Metric.diam_mono Set.sdiff_subset hBdd)
  · refine Metric.diam_le_of_forall_dist_le (le_trans Metric.diam_nonneg (le_max_right _ _))
      fun x hx y hy ↦ ?_
    by_cases hx0 : x ∈ B.omega0 d
    · have hdx : dist x y < d :=
        lt_of_le_of_lt (B.dist_le_oppositeCorner_of_mem_box (hSB hx) (hSB hy))
          ((B.mem_omega0_iff_dist_oppositeCorner_lt (hSB hx)).mp hx0)
      exact le_trans (le_of_lt hdx) (le_max_left _ _)
    · by_cases hy0 : y ∈ B.omega0 d
      · have hdy : dist y x < d :=
          lt_of_le_of_lt (B.dist_le_oppositeCorner_of_mem_box (hSB hy) (hSB hx))
            ((B.mem_omega0_iff_dist_oppositeCorner_lt (hSB hy)).mp hy0)
        rw [dist_comm]
        exact le_trans (le_of_lt hdy) (le_max_left _ _)
      · exact le_trans
          (Metric.dist_le_diam_of_mem (hBdd.subset Set.sdiff_subset) ⟨hx, hx0⟩ ⟨hy, hy0⟩)
          (le_max_right _ _)

/-- Closed-ball pruning soundness (`max d (diam (S \ Ω₀_closed(d))) = diam S`). -/
public theorem AABB.omega0Closed_pruning_preserves_diam {k : ℕ} {B : AABB k}
    {S : Set (EuclideanSpace ℝ (Fin k))} (hSB : S ⊆ B.box)
    (hBdd : Bornology.IsBounded S) {d : ℝ} (hd : d ≤ Metric.diam S) :
    max d (Metric.diam (S \ B.omega0Closed d)) = Metric.diam S := by
  apply le_antisymm
  · exact max_le hd (Metric.diam_mono Set.sdiff_subset hBdd)
  · refine Metric.diam_le_of_forall_dist_le (le_trans Metric.diam_nonneg (le_max_right _ _))
      fun x hx y hy ↦ ?_
    by_cases hx0 : x ∈ B.omega0Closed d
    · have hdx : dist x y ≤ d :=
        le_trans (B.dist_le_oppositeCorner_of_mem_box (hSB hx) (hSB hy))
          ((B.mem_omega0Closed_iff_dist_oppositeCorner_le (hSB hx)).mp hx0)
      exact le_trans hdx (le_max_left _ _)
    · by_cases hy0 : y ∈ B.omega0Closed d
      · have hdy : dist y x ≤ d :=
          le_trans (B.dist_le_oppositeCorner_of_mem_box (hSB hy) (hSB hx))
            ((B.mem_omega0Closed_iff_dist_oppositeCorner_le (hSB hy)).mp hy0)
        rw [dist_comm]
        exact le_trans hdy (le_max_left _ _)
      · exact le_trans
          (Metric.dist_le_diam_of_mem (hBdd.subset Set.sdiff_subset) ⟨hx, hx0⟩ ⟨hy, hy0⟩)
          (le_max_right _ _)

/-- Every pair of points in `B.box` has squared distance at most `B.diagSq = ∑ i, (B.side i)²`
(`d₂²` in Section 2, Table 1). -/
public theorem AABB.distSq_le_diagSq_of_mem_box {k : ℕ} {B : AABB k}
    {p q : EuclideanSpace ℝ (Fin k)} (hp : p ∈ B.box) (hq : q ∈ B.box) :
    distSq p q ≤ B.diagSq := by
  rw [distSq_eq_sum, AABB.diagSq_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [AABB.side_eq_sub]
  have hp1 := (AABB.mem_box_iff.mp hp i).1
  have hp2 := (AABB.mem_box_iff.mp hp i).2
  have hq1 := (AABB.mem_box_iff.mp hq i).1
  have hq2 := (AABB.mem_box_iff.mp hq i).2
  nlinarith

/-- Every pair of points in `B.box` has distance at most the AABB main diagonal `B.diagLength`. -/
public theorem AABB.dist_le_diagLength_of_mem_box {k : ℕ} {B : AABB k}
    {p q : EuclideanSpace ℝ (Fin k)} (hp : p ∈ B.box) (hq : q ∈ B.box) :
    dist p q ≤ B.diagLength := by
  rw [← distSq_le_iff_le_sqrt B.diagLength_nonneg, AABB.diagLength_sq]
  exact B.distSq_le_diagSq_of_mem_box hp hq

/-- Each side length of the tight AABB of a nonempty finite set `S ⊂ ℝ^k` is a lower bound on the
diameter of `S` (`paper.md`, Section 4, Step 1d, line 137). -/
public theorem AABB.side_le_diam_ofFinset {k : ℕ} (S : Finset (EuclideanSpace ℝ (Fin k)))
    (hS : S.Nonempty) (i : Fin k) :
    (AABB.ofFinset S hS).side i ≤ Metric.diam (S : Set (EuclideanSpace ℝ (Fin k))) := by
  obtain ⟨p, hp, hplo⟩ := AABB.exists_ofFinset_lo hS i
  obtain ⟨q, hq, hqhi⟩ := AABB.exists_ofFinset_hi hS i
  have hcoord : (AABB.ofFinset S hS).side i ≤ dist p q := by
    rw [← le_distSq_iff_sqrt_le (AABB.side_nonneg _ i)]
    rw [AABB.side_eq_sub, ← hplo, ← hqhi, distSq_eq_sum]
    calc
      (q i - p i) ^ 2 = (p i - q i) ^ 2 := by ring
      _ ≤ ∑ j : Fin k, (p j - q j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin k ↦ (p j - q j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact le_trans hcoord
    (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded (Finset.mem_coe.mpr hp)
      (Finset.mem_coe.mpr hq))

/-! ### Same-Orthant and Adjacent-Quadrant Diameter Bounds (`ℝ²`, `ℝ³`, `ℝ^k`) -/

private lemma coord_diff_sq_le_half_side_sq {lo hi p q : ℝ} (hp1 : lo ≤ p) (hp2 : p ≤ hi)
    (hq1 : lo ≤ q) (hq2 : q ≤ hi) {bp bq : Bool}
    (hbp : bp = true ↔ (lo + hi) / 2 ≤ p)
    (hbq : bq = true ↔ (lo + hi) / 2 ≤ q)
    (hsame : bp = bq) :
    (p - q) ^ 2 ≤ ((hi - lo) / 2) ^ 2 := by
  cases bp with
  | true =>
    have hp : (lo + hi) / 2 ≤ p := hbp.mp rfl
    have hq : (lo + hi) / 2 ≤ q := hbq.mp hsame.symm
    nlinarith
  | false =>
    have hp : ¬ (lo + hi) / 2 ≤ p := fun h ↦ by
      have := hbp.mpr h
      simp at this
    have hq : ¬ (lo + hi) / 2 ≤ q := fun h ↦ by
      have := hbq.mpr h
      rw [← hsame] at this
      simp at this
    nlinarith

/-- Two points in `B.box` lying in the same orthant have squared distance at most
`B.diagSq / 4 = ∑ i, (B.side i / 2)²`. -/
public theorem AABB.same_orthant_distSq_le {k : ℕ} {B : AABB k}
    {p q : EuclideanSpace ℝ (Fin k)} (hp : p ∈ B.box) (hq : q ∈ B.box)
    (hsame : B.orthantSign p = B.orthantSign q) :
    distSq p q ≤ B.diagSq / 4 := by
  rw [distSq_eq_sum, AABB.diagSq_eq_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := congrFun hsame i
  have hpi := AABB.mem_box_iff.mp hp i
  have hqi := AABB.mem_box_iff.mp hq i
  have hle := coord_diff_sq_le_half_side_sq hpi.1 hpi.2 hqi.1 hqi.2
    (by rw [B.orthantSign_eq_true_iff, AABB.center_apply])
    (by rw [B.orthantSign_eq_true_iff, AABB.center_apply]) hi
  rw [AABB.side_eq_sub]
  linarith

/-- In `ℝ²`, any two points in the same quadrant of `B` have squared distance at most
`max(a, b)² / 2 ≤ max(a, b)²`, so intra-quadrant comparisons can never improve upon `d₀ ≥ max(a,b)`
(`paper.md`, Section 4). -/
public theorem AABB.same_quadrant_distSq_le_max_side_sq {B : AABB 2}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B.box) (hq : q ∈ B.box)
    (hsame : B.quadrantOf p = B.quadrantOf q) :
    distSq p q ≤ max (B.side 0) (B.side 1) ^ 2 := by
  have hsign : B.orthantSign p = B.orthantSign q := by
    rw [← B.quadrantOf_toSign, ← B.quadrantOf_toSign, hsame]
  have h1 := B.same_orthant_distSq_le hp hq hsign
  rw [AABB.diagSq_eq_sum, Fin.sum_univ_two] at h1
  have ha : B.side 0 ^ 2 ≤ max (B.side 0) (B.side 1) ^ 2 :=
    sq_le_sq₀ (B.side_nonneg 0) (le_trans (B.side_nonneg 0) (le_max_left _ _))
      |>.mpr (le_max_left _ _)
  have hb : B.side 1 ^ 2 ≤ max (B.side 0) (B.side 1) ^ 2 :=
    sq_le_sq₀ (B.side_nonneg 1) (le_trans (B.side_nonneg 1) (le_max_right _ _))
      |>.mpr (le_max_right _ _)
  have hnn : 0 ≤ max (B.side 0) (B.side 1) ^ 2 := sq_nonneg _
  linarith

/-- In `ℝ³`, any two points in the same octant of `B` have squared distance at most
`(3/4) * max(a, b, c)² ≤ max(a, b, c)²` (`paper.md`, Sections 2 and 6). -/
public theorem AABB.same_octant_distSq_le_max_side_sq {B : AABB 3}
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ B.box) (hq : q ∈ B.box)
    (hsame : B.orthantSign p = B.orthantSign q) :
    distSq p q ≤ max (B.side 0) (max (B.side 1) (B.side 2)) ^ 2 := by
  have h1 := B.same_orthant_distSq_le hp hq hsame
  rw [AABB.diagSq_eq_sum, Fin.sum_univ_three] at h1
  set M := max (B.side 0) (max (B.side 1) (B.side 2))
  have hM0 : 0 ≤ M := le_trans (B.side_nonneg 0) (le_max_left _ _)
  have h0 : B.side 0 ^ 2 ≤ M ^ 2 :=
    sq_le_sq₀ (B.side_nonneg 0) hM0 |>.mpr (le_max_left _ _)
  have h1' : B.side 1 ^ 2 ≤ M ^ 2 :=
    sq_le_sq₀ (B.side_nonneg 1) hM0 |>.mpr (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 : B.side 2 ^ 2 ≤ M ^ 2 :=
    sq_le_sq₀ (B.side_nonneg 2) hM0 |>.mpr (le_trans (le_max_right _ _) (le_max_right _ _))
  have hnn : 0 ≤ M ^ 2 := sq_nonneg M
  linarith

/-- Two points in `B.box ⊂ ℝ²` lying in horizontally adjacent quadrants (sharing the same vertical
half-plane: `(Ω₁, Ω₂)` or `(Ω₃, Ω₄)`) have squared distance at most `a² + (b / 2)²`. -/
public theorem AABB.horiz_adjacent_distSq_le {B : AABB 2}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B.box) (hq : q ∈ B.box)
    (hsameY : B.orthantSign p 1 = B.orthantSign q 1) :
    distSq p q ≤ B.side 0 ^ 2 + (B.side 1 / 2) ^ 2 := by
  rw [distSq_fin2]
  have hp0 := AABB.mem_box_iff.mp hp 0
  have hq0 := AABB.mem_box_iff.mp hq 0
  have hp1 := AABB.mem_box_iff.mp hp 1
  have hq1 := AABB.mem_box_iff.mp hq 1
  have hx : (p 0 - q 0) ^ 2 ≤ B.side 0 ^ 2 := by
    rw [AABB.side_eq_sub]
    nlinarith [hp0.1, hp0.2, hq0.1, hq0.2]
  have hy : (p 1 - q 1) ^ 2 ≤ (B.side 1 / 2) ^ 2 := by
    rw [AABB.side_eq_sub]
    exact coord_diff_sq_le_half_side_sq hp1.1 hp1.2 hq1.1 hq1.2
      (by rw [B.orthantSign_eq_true_iff, AABB.center_apply])
      (by rw [B.orthantSign_eq_true_iff, AABB.center_apply]) hsameY
  linarith

/-- Two points in `B.box ⊂ ℝ²` lying in vertically adjacent quadrants (sharing the same horizontal
half-plane: `(Ω₁, Ω₄)` or `(Ω₂, Ω₃)`) have squared distance at most `(a / 2)² + b²`. -/
public theorem AABB.vert_adjacent_distSq_le {B : AABB 2}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B.box) (hq : q ∈ B.box)
    (hsameX : B.orthantSign p 0 = B.orthantSign q 0) :
    distSq p q ≤ (B.side 0 / 2) ^ 2 + B.side 1 ^ 2 := by
  rw [distSq_fin2]
  have hp0 := AABB.mem_box_iff.mp hp 0
  have hq0 := AABB.mem_box_iff.mp hq 0
  have hp1 := AABB.mem_box_iff.mp hp 1
  have hq1 := AABB.mem_box_iff.mp hq 1
  have hx : (p 0 - q 0) ^ 2 ≤ (B.side 0 / 2) ^ 2 := by
    rw [AABB.side_eq_sub]
    exact coord_diff_sq_le_half_side_sq hp0.1 hp0.2 hq0.1 hq0.2
      (by rw [B.orthantSign_eq_true_iff, AABB.center_apply])
      (by rw [B.orthantSign_eq_true_iff, AABB.center_apply]) hsameX
  have hy : (p 1 - q 1) ^ 2 ≤ B.side 1 ^ 2 := by
    rw [AABB.side_eq_sub]
    nlinarith [hp1.1, hp1.2, hq1.1, hq1.2]
  linarith

/-- **Symmetric Neighbor-Skip Bound** (repaired version of `paper.md`, Section 4, lines 155–158,
170): any two points in non-opposite quadrants of `B` (same or adjacent quadrants) have squared
distance at most `B.neighborThresholdSq = max(a, b)² + (min(a, b) / 2)²`. -/
public theorem AABB.nonOpposite_quadrant_distSq_le_neighborThresholdSq {B : AABB 2}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ B.box) (hq : q ∈ B.box)
    (hnotOpp : B.quadrantOf p ≠ (B.quadrantOf q).opposite) :
    distSq p q ≤ B.neighborThresholdSq := by
  have hshare : B.orthantSign p 0 = B.orthantSign q 0 ∨
      B.orthantSign p 1 = B.orthantSign q 1 := by
    rw [← B.quadrantOf_toSign, ← B.quadrantOf_toSign]
    exact Quadrant.nonOpposite_share_coord hnotOpp
  rw [AABB.neighborThresholdSq_eq]
  have ha : 0 ≤ B.side 0 := B.side_nonneg 0
  have hb : 0 ≤ B.side 1 := B.side_nonneg 1
  rcases hshare with hx | hy
  · have hle := B.vert_adjacent_distSq_le hp hq hx
    rcases le_total (B.side 0) (B.side 1) with hab | hba
    · rw [max_eq_right hab, min_eq_left hab]
      linarith
    · rw [max_eq_left hba, min_eq_right hba]
      nlinarith
  · have hle := B.horiz_adjacent_distSq_le hp hq hy
    rcases le_total (B.side 0) (B.side 1) with hab | hba
    · rw [max_eq_right hab, min_eq_left hab]
      nlinarith
    · rw [max_eq_left hba, min_eq_right hba]
      linarith

/-- **Repaired Threshold Inequality (`b ≤ a`)** (`paper.md`, Section 4, line 157): when `b ≤ a`
(note the paper prints the reversed inequality `a ≤ b`), the symmetric threshold equals
`√(a² + (b / 2)²)` and satisfies `dd ≤ (√5 / 2) * a`. -/
public theorem AABB.neighborThreshold_le_sqrt_five_div_two {B : AABB 2}
    (hba : B.side 1 ≤ B.side 0) :
    B.neighborThreshold = B.paperNeighborThreshold ∧
      B.neighborThreshold ≤ Real.sqrt 5 / 2 * B.side 0 := by
  have ha : 0 ≤ B.side 0 := B.side_nonneg 0
  have hb : 0 ≤ B.side 1 := B.side_nonneg 1
  have heq : B.neighborThresholdSq = B.side 0 ^ 2 + (B.side 1 / 2) ^ 2 := by
    rw [AABB.neighborThresholdSq_eq, max_eq_left hba, min_eq_right hba]
  refine ⟨?_, ?_⟩
  · rw [AABB.neighborThreshold_eq_sqrt, heq, AABB.paperNeighborThreshold_eq]
  · rw [AABB.neighborThreshold_eq_sqrt, heq]
    have hsq : B.side 0 ^ 2 + (B.side 1 / 2) ^ 2 ≤ (Real.sqrt 5 / 2 * B.side 0) ^ 2 := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hrhs : (Real.sqrt 5 / 2 * B.side 0) ^ 2 = 5 / 4 * B.side 0 ^ 2 := by
        calc
          (Real.sqrt 5 / 2 * B.side 0) ^ 2 = Real.sqrt 5 ^ 2 / 4 * B.side 0 ^ 2 := by ring
          _ = 5 / 4 * B.side 0 ^ 2 := by rw [h5]
      rw [hrhs]
      nlinarith
    calc
      Real.sqrt (B.side 0 ^ 2 + (B.side 1 / 2) ^ 2)
          ≤ Real.sqrt ((Real.sqrt 5 / 2 * B.side 0) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 5 / 2 * B.side 0 := Real.sqrt_sq (by positivity)

/-! ### Half-Space (Linear) Separation Soundness (`paper.md`, Section 4, line 242) -/

/-- **Linear Half-Space Pruning Soundness (Square Case)** (`paper.md`, Section 4, line 242):
for a square `[0, a]²` and threshold `a ≤ d ≤ √2 * a`, any point `(u, v) ∈ [0, a]²` strictly on
the origin side of the chord `u + v = a + √(d² - a²)` satisfies `u² + v² < d²`, so replacing the
quadratic circular boundary by this linear half-space is a sound conservative filter. -/
public theorem linear_halfspace_square_sound {a d u v : ℝ} (ha : 0 ≤ a)
    (hd1 : a ≤ d) (hu0 : 0 ≤ u) (hua : u ≤ a) (hv0 : 0 ≤ v) (hva : v ≤ a)
    (hlin : u + v < a + Real.sqrt (d ^ 2 - a ^ 2)) :
    u ^ 2 + v ^ 2 < d ^ 2 := by
  have hd_sq : a ^ 2 ≤ d ^ 2 := sq_le_sq₀ ha (le_trans ha hd1) |>.mpr hd1
  have hξ_sq : Real.sqrt (d ^ 2 - a ^ 2) ^ 2 = d ^ 2 - a ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hd_sq)
  have hξ_nn : 0 ≤ Real.sqrt (d ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  by_cases hs : u + v ≤ a
  · by_cases hda : a = d
    · subst hda
      simp only [sub_self, Real.sqrt_zero, add_zero] at hlin
      nlinarith
    · have hlt' : a < d := lt_of_le_of_ne hd1 hda
      have hlt_d : a ^ 2 < d ^ 2 := by nlinarith
      nlinarith
  · push Not at hs
    have h1 : (a - u) * (a - v) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    have h2 : u ^ 2 + v ^ 2 ≤ (u + v - a) ^ 2 + a ^ 2 := by nlinarith
    have h3 : (u + v - a) ^ 2 < Real.sqrt (d ^ 2 - a ^ 2) ^ 2 := by nlinarith
    linarith

/-- **Linear Half-Space Pruning Soundness (General Rectangle Case)** (`paper.md`, Section 4,
line 242): on `[0, a] × [0, b]` with `max(a, b) ≤ d ≤ √(a² + b²)`, letting `ξ = √(d² - b²)` and
`η = √(d² - a²)`, every point `(u, v) ∈ [0, a] × [0, b]` strictly on the origin side of the chord
joining `(ξ, b)` to `(a, η)` lies strictly inside the disk `u² + v² < d²`. -/
public theorem linear_halfspace_rect_sound {a b d u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hda : a ≤ d) (hdb : b ≤ d) (hd2 : d ^ 2 ≤ a ^ 2 + b ^ 2)
    (hu0 : 0 ≤ u) (hua : u ≤ a) (hv0 : 0 ≤ v) (hvb : v ≤ b)
    (hlin : (b - Real.sqrt (d ^ 2 - a ^ 2)) * (u - Real.sqrt (d ^ 2 - b ^ 2)) +
      (a - Real.sqrt (d ^ 2 - b ^ 2)) * (v - b) < 0) :
    u ^ 2 + v ^ 2 < d ^ 2 := by
  set ξ := Real.sqrt (d ^ 2 - b ^ 2)
  set η := Real.sqrt (d ^ 2 - a ^ 2)
  have hξ_nn : 0 ≤ ξ := Real.sqrt_nonneg _
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hd_nn : 0 ≤ d := le_trans (le_of_lt ha) hda
  have hξ_sq : ξ ^ 2 = d ^ 2 - b ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq₀ (le_of_lt hb) hd_nn |>.mpr hdb))
  have hη_sq : η ^ 2 = d ^ 2 - a ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq₀ (le_of_lt ha) hd_nn |>.mpr hda))
  have hξ_le : ξ ≤ a := by
    have : ξ ^ 2 ≤ a ^ 2 := by linarith
    exact (sq_le_sq₀ hξ_nn (le_of_lt ha)).mp this
  have hη_le : η ≤ b := by
    have : η ^ 2 ≤ b ^ 2 := by linarith
    exact (sq_le_sq₀ hη_nn (le_of_lt hb)).mp this
  by_cases huξ : u ≤ ξ
  · by_cases heq : u = ξ ∧ v = b
    · rcases heq with ⟨rfl, rfl⟩
      linarith
    · have hstrict : u < ξ ∨ v < b := by
        by_contra hnot
        push Not at hnot
        exact heq ⟨le_antisymm huξ hnot.1, le_antisymm hvb hnot.2⟩
      rcases hstrict with hu_lt | hv_lt
      · nlinarith
      · nlinarith
  · push Not at huξ
    have haξ_pos : 0 < a - ξ := by linarith
    set t := (u - ξ) / (a - ξ)
    have ht0 : 0 < t := div_pos (by linarith) haξ_pos
    have ht1 : t ≤ 1 := (div_le_one haξ_pos).mpr (by linarith)
    have hu_eq : u = (1 - t) * ξ + t * a := by
      have hne : a - ξ ≠ 0 := ne_of_gt haξ_pos
      dsimp only [t]
      field_simp [hne]
      ring
    have hv_lt : v < (1 - t) * b + t * η := by
      have hmul : (a - ξ) * v < (a - ξ) * ((1 - t) * b + t * η) := by
        have hrhs : (a - ξ) * ((1 - t) * b + t * η) =
            (a - ξ) * b - (b - η) * (u - ξ) := by
          have hne : a - ξ ≠ 0 := ne_of_gt haξ_pos
          dsimp only [t]
          field_simp [hne]
          ring
        linarith
      exact lt_of_mul_lt_mul_left hmul (le_of_lt haξ_pos)
    have hv_rhs_nn : 0 ≤ (1 - t) * b + t * η := by nlinarith
    have hv_sq_lt : v ^ 2 < ((1 - t) * b + t * η) ^ 2 := by nlinarith
    have hconv_u : ((1 - t) * ξ + t * a) ^ 2 ≤ (1 - t) * ξ ^ 2 + t * a ^ 2 := by
      have hdiff : (1 - t) * ξ ^ 2 + t * a ^ 2 - ((1 - t) * ξ + t * a) ^ 2 =
          t * (1 - t) * (a - ξ) ^ 2 := by ring
      have hnn : 0 ≤ t * (1 - t) * (a - ξ) ^ 2 := by positivity
      linarith
    have hconv_v : ((1 - t) * b + t * η) ^ 2 ≤ (1 - t) * b ^ 2 + t * η ^ 2 := by
      have hdiff : (1 - t) * b ^ 2 + t * η ^ 2 - ((1 - t) * b + t * η) ^ 2 =
          t * (1 - t) * (b - η) ^ 2 := by ring
      have hnn : 0 ≤ t * (1 - t) * (b - η) ^ 2 := by positivity
      linarith
    calc
      u ^ 2 + v ^ 2 < ((1 - t) * ξ + t * a) ^ 2 + ((1 - t) * b + t * η) ^ 2 := by
        rw [← hu_eq]; linarith
      _ ≤ ((1 - t) * ξ ^ 2 + t * a ^ 2) + ((1 - t) * b ^ 2 + t * η ^ 2) := by linarith
      _ = (1 - t) * (ξ ^ 2 + b ^ 2) + t * (a ^ 2 + η ^ 2) := by ring
      _ = d ^ 2 := by rw [hξ_sq, hη_sq]; ring

/-! ### Circle Worst-Case Zero-Pruning Property (`paper.md`, Sections 1, 2, 6) -/

/-- **Circle Worst-Case Property** (`paper.md`, Sections 1, 2, and 6, lines 20, 56, 299):
for a centered square `[-R, R]²` of side `2R`, every point `p` on the inscribed circle
`p₀² + p₁² = R²` lies at squared distance at least `5 R² > (2 R)²` from its opposite AABB corner,
so `Ω₀(2 R)` eliminates zero points from any circular configuration. -/
public theorem circle_points_outside_omega0 {R : ℝ} (hR : 0 < R)
    {p : EuclideanSpace ℝ (Fin 2)} (hcirc : p 0 ^ 2 + p 1 ^ 2 = R ^ 2) :
    let B := AABB.centeredRect (2 * R) (2 * R) (by linarith) (by linarith)
    5 * R ^ 2 ≤ distSq p (B.oppositeCorner (B.orthantSign p)) ∧
      p ∉ B.omega0Closed (2 * R) := by
  intro B
  have hlo0 : B.lo 0 = -R := by
    rw [show B = AABB.centeredRect (2 * R) (2 * R) (by linarith) (by linarith) from rfl,
      AABB.centeredRect_lo_zero]
    ring
  have hhi0 : B.hi 0 = R := by
    rw [show B = AABB.centeredRect (2 * R) (2 * R) (by linarith) (by linarith) from rfl,
      AABB.centeredRect_hi_zero]
    ring
  have hlo1 : B.lo 1 = -R := by
    rw [show B = AABB.centeredRect (2 * R) (2 * R) (by linarith) (by linarith) from rfl,
      AABB.centeredRect_lo_one]
    ring
  have hhi1 : B.hi 1 = R := by
    rw [show B = AABB.centeredRect (2 * R) (2 * R) (by linarith) (by linarith) from rfl,
      AABB.centeredRect_hi_one]
    ring
  have hc0 : B.center 0 = 0 := by rw [AABB.center_apply, hlo0, hhi0]; ring
  have hc1 : B.center 1 = 0 := by rw [AABB.center_apply, hlo1, hhi1]; ring
  have hp0_abs : |p 0| ≤ R := by
    rw [← sq_le_sq₀ (abs_nonneg _) (le_of_lt hR), sq_abs]
    nlinarith [sq_nonneg (p 1)]
  have hp1_abs : |p 1| ≤ R := by
    rw [← sq_le_sq₀ (abs_nonneg _) (le_of_lt hR), sq_abs]
    nlinarith [sq_nonneg (p 0)]
  have hbox : p ∈ B.box := by
    rw [AABB.mem_box_iff, Fin.forall_fin_two, hlo0, hhi0, hlo1, hhi1]
    exact ⟨abs_le.mp hp0_abs, abs_le.mp hp1_abs⟩
  have hdistSq :
      distSq p (B.oppositeCorner (B.orthantSign p)) = (|p 0| + R) ^ 2 + (|p 1| + R) ^ 2 := by
    rw [distSq_fin2, AABB.oppositeCorner_apply, AABB.oppositeCorner_apply, hlo0, hhi0, hlo1, hhi1]
    have hterm0 : (p 0 - if B.orthantSign p 0 then -R else R) ^ 2 = (|p 0| + R) ^ 2 := by
      cases hs : B.orthantSign p 0 with
      | true =>
        have h0 : 0 ≤ p 0 := by
          have := (B.orthantSign_eq_true_iff p 0).mp hs
          rwa [hc0] at this
        simp only [↓reduceIte, abs_of_nonneg h0]; ring
      | false =>
        have h0 : p 0 < 0 := by
          have := (B.orthantSign_eq_false_iff p 0).mp hs
          rwa [hc0] at this
        simp only [Bool.false_eq_true, ↓reduceIte, abs_of_neg h0]; ring
    have hterm1 : (p 1 - if B.orthantSign p 1 then -R else R) ^ 2 = (|p 1| + R) ^ 2 := by
      cases hs : B.orthantSign p 1 with
      | true =>
        have h1 : 0 ≤ p 1 := by
          have := (B.orthantSign_eq_true_iff p 1).mp hs
          rwa [hc1] at this
        simp only [↓reduceIte, abs_of_nonneg h1]; ring
      | false =>
        have h1 : p 1 < 0 := by
          have := (B.orthantSign_eq_false_iff p 1).mp hs
          rwa [hc1] at this
        simp only [Bool.false_eq_true, ↓reduceIte, abs_of_neg h1]; ring
    rw [hterm0, hterm1]
  have hsum_ge : R ≤ |p 0| + |p 1| := by
    have hsq : R ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
      have habs : |p 0| ^ 2 + |p 1| ^ 2 = R ^ 2 := by rw [sq_abs, sq_abs, hcirc]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
    exact (sq_le_sq₀ (le_of_lt hR) (by positivity)).mp hsq
  have h5 : 5 * R ^ 2 ≤ distSq p (B.oppositeCorner (B.orthantSign p)) := by
    rw [hdistSq]
    have habs : |p 0| ^ 2 + |p 1| ^ 2 = R ^ 2 := by rw [sq_abs, sq_abs, hcirc]
    nlinarith
  refine ⟨h5, ?_⟩
  rw [B.mem_omega0Closed_iff_dist_oppositeCorner_le hbox]
  intro hle
  have hleSq : distSq p (B.oppositeCorner (B.orthantSign p)) ≤ (2 * R) ^ 2 :=
    (distSq_le_iff_le_sqrt (by linarith)).mpr hle
  nlinarith

/-! ### `ℝ^k` Orthant-Pair Bounds and Sharp `ℝ³` Octant Bounds (Section 2, Table 1) -/

/-- Exact coordinatewise squared-distance upper bound between two points of `B.box ⊂ ℝ^k` lying in
orthants `s₁, s₂ : Fin k → Bool`. -/
public noncomputable def AABB.orthantPairDistSqBound {k : ℕ} (B : AABB k)
    (s₁ s₂ : Fin k → Bool) : ℝ :=
  ∑ i : Fin k, if s₁ i = s₂ i then (B.side i / 2) ^ 2 else B.side i ^ 2

public lemma AABB.orthantPairDistSqBound_nonneg {k : ℕ} (B : AABB k) (s₁ s₂ : Fin k → Bool) :
    0 ≤ B.orthantPairDistSqBound s₁ s₂ :=
  show 0 ≤ ∑ i : Fin k, if s₁ i = s₂ i then (B.side i / 2) ^ 2 else B.side i ^ 2 from
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity

public lemma AABB.orthantPairDistSqBound_comm {k : ℕ} (B : AABB k) (s₁ s₂ : Fin k → Bool) :
    B.orthantPairDistSqBound s₁ s₂ = B.orthantPairDistSqBound s₂ s₁ := by
  simp only [AABB.orthantPairDistSqBound, eq_comm]

/-- For any `k` and any `p, q ∈ B.box`, `distSq p q` is bounded by `orthantPairDistSqBound` of
their orthant signs. -/
public theorem AABB.orthantPair_distSq_le {k : ℕ} {B : AABB k}
    {p q : EuclideanSpace ℝ (Fin k)} (hp : p ∈ B.box) (hq : q ∈ B.box) :
    distSq p q ≤ B.orthantPairDistSqBound (B.orthantSign p) (B.orthantSign q) := by
  rw [distSq_eq_sum, AABB.orthantPairDistSqBound]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpi := AABB.mem_box_iff.mp hp i
  have hqi := AABB.mem_box_iff.mp hq i
  rw [AABB.side_eq_sub]
  split_ifs with hsame
  · exact coord_diff_sq_le_half_side_sq hpi.1 hpi.2 hqi.1 hqi.2
      (by rw [B.orthantSign_eq_true_iff, AABB.center_apply])
      (by rw [B.orthantSign_eq_true_iff, AABB.center_apply]) hsame
  · nlinarith [hpi.1, hpi.2, hqi.1, hqi.2]

/-- **Sharp `ℝ³` Face-Adjacent Octant Bound**: two points in `B.box ⊂ ℝ³` whose octants agree in
at least two coordinates satisfy
`distSq p q ≤ (B.diagSq + 3 * max(a, b, c)²) / 4 = max(a, b, c)² + (mid² + min²) / 4`. -/
public theorem AABB.face_adjacent_octant_distSq_le {B : AABB 3}
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ B.box) (hq : q ∈ B.box)
    (hagree :
      (B.orthantSign p 0 = B.orthantSign q 0 ∧ B.orthantSign p 1 = B.orthantSign q 1) ∨
      (B.orthantSign p 0 = B.orthantSign q 0 ∧ B.orthantSign p 2 = B.orthantSign q 2) ∨
      (B.orthantSign p 1 = B.orthantSign q 1 ∧ B.orthantSign p 2 = B.orthantSign q 2)) :
    distSq p q ≤
      (B.diagSq + 3 * max (B.side 0) (max (B.side 1) (B.side 2)) ^ 2) / 4 := by
  have hle := B.orthantPair_distSq_le hp hq
  rw [AABB.orthantPairDistSqBound, Fin.sum_univ_three] at hle
  rw [AABB.diagSq_eq_sum, Fin.sum_univ_three]
  set M := max (B.side 0) (max (B.side 1) (B.side 2))
  have hM0 : 0 ≤ M := le_trans (B.side_nonneg 0) (le_max_left _ _)
  have h0 : B.side 0 ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ (B.side_nonneg 0) hM0).mpr (le_max_left _ _)
  have h1 : B.side 1 ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ (B.side_nonneg 1) hM0).mpr (le_trans (le_max_left _ _) (le_max_right _ _))
  have h2 : B.side 2 ^ 2 ≤ M ^ 2 :=
    (sq_le_sq₀ (B.side_nonneg 2) hM0).mpr (le_trans (le_max_right _ _) (le_max_right _ _))
  rcases hagree with ⟨ha0, ha1⟩ | ⟨ha0, ha2⟩ | ⟨ha1, ha2⟩
  · simp only [ha0, ha1, ↓reduceIte] at hle
    split_ifs at hle <;> linarith [sq_nonneg (B.side 2)]
  · simp only [ha0, ha2, ↓reduceIte] at hle
    split_ifs at hle <;> linarith [sq_nonneg (B.side 1)]
  · simp only [ha1, ha2, ↓reduceIte] at hle
    split_ifs at hle <;> linarith [sq_nonneg (B.side 0)]

/-- **Sharp `ℝ³` Non-Opposite Octant Bound**: two points in `B.box ⊂ ℝ³` in non-opposite octants
(sharing at least one coordinate half-space) satisfy
`distSq p q ≤ B.diagSq - (3 / 4) * min(a, b, c)²`. -/
public theorem AABB.nonOpposite_octant_distSq_le {B : AABB 3}
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ B.box) (hq : q ∈ B.box)
    (hnotOpp : B.orthantSign p ≠ fun i ↦ !(B.orthantSign q i)) :
    distSq p q ≤ B.diagSq - 3 / 4 * min (B.side 0) (min (B.side 1) (B.side 2)) ^ 2 := by
  have hex : ∃ i : Fin 3, B.orthantSign p i = B.orthantSign q i := by
    by_contra hnone
    push Not at hnone
    apply hnotOpp
    ext i
    have hi := hnone i
    cases hpi : B.orthantSign p i <;> cases hqi : B.orthantSign q i <;> simp_all
  have hle := B.orthantPair_distSq_le hp hq
  rw [AABB.orthantPairDistSqBound, Fin.sum_univ_three] at hle
  rw [AABB.diagSq_eq_sum, Fin.sum_univ_three]
  set m := min (B.side 0) (min (B.side 1) (B.side 2))
  have hm0 : 0 ≤ m := le_min (B.side_nonneg 0) (le_min (B.side_nonneg 1) (B.side_nonneg 2))
  have h0 : m ^ 2 ≤ B.side 0 ^ 2 :=
    (sq_le_sq₀ hm0 (B.side_nonneg 0)).mpr (min_le_left _ _)
  have h1 : m ^ 2 ≤ B.side 1 ^ 2 :=
    (sq_le_sq₀ hm0 (B.side_nonneg 1)).mpr (le_trans (min_le_right _ _) (min_le_left _ _))
  have h2 : m ^ 2 ≤ B.side 2 ^ 2 :=
    (sq_le_sq₀ hm0 (B.side_nonneg 2)).mpr (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨i, hi⟩ := hex
  fin_cases i
  · dsimp at hi
    simp only [hi, ↓reduceIte] at hle
    split_ifs at hle <;> linarith [sq_nonneg (B.side 1), sq_nonneg (B.side 2)]
  · dsimp at hi
    simp only [hi, ↓reduceIte] at hle
    split_ifs at hle <;> linarith [sq_nonneg (B.side 0), sq_nonneg (B.side 2)]
  · dsimp at hi
    simp only [hi, ↓reduceIte] at hle
    split_ifs at hle <;> linarith [sq_nonneg (B.side 0), sq_nonneg (B.side 1)]

end

end Papers.arxiv_2209_01543
