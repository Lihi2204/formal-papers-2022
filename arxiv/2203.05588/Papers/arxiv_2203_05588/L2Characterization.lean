module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marisa Gutierrez, Fábio Protti, Silvia B.
   Tondato, "Convex geometries over induced paths with bounded length", arXiv:2203.05588,
   https://arxiv.org/abs/2203.05588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2203_05588.Defs

import Mathlib.Tactic.Abel

/-!
# Characterization of $l^2$-Convex Geometries and General $l^k$ Necessity Bounds

This module formalizes Section 3 (Theorem 1) and the Section 5 necessity
proposition of Gutierrez, Protti, and Tondato, *Convex geometries over
induced paths with bounded length* (`main.tex`), directly on
canonical `SimpleGraph V` carriers:

1. **General $k \ge 2$ necessity (`\label{sec:conclu}`, `main.tex` lines 652–654)**:
   - Unconditional chordality `SimpleGraph.IsLkConvexGeometry.isChordal` of every $l^k$-convex
     geometry (`2 ≤ k`) on arbitrary (possibly infinite, possibly disconnected) vertex types `V`.
   - Unconditional pairwise distance bound `SimpleGraph.IsLkConvexGeometry.dist_le`
     (`G.dist u v ≤ k` for reachable `u, v`), extended-diameter bound
     `SimpleGraph.IsLkConvexGeometry.ediam_le` (`G.ediam ≤ k` for connected `G`, certifying
     `G.ediam ≠ ⊤`), diameter bound `SimpleGraph.IsLkConvexGeometry.diam_le`, and combined
     Section 5 proposition `SimpleGraph.isChordal_and_diam_le_of_isLkConvexGeometry`.
2. **Characterization of $l^2$-convex geometries (`\label{thm:l2}`, `main.tex` lines 233–235)**:
   - Unconditional cograph (`P_4`-free) necessity `SimpleGraph.IsLkConvexGeometry.isCograph` for
     $l^2$-convex geometries on arbitrary vertex types `V`.
   - Single-step extreme-point generation `SimpleGraph.IsChordal.lkStep_lkExt_two_eq`
     (`G.lkStep 2 (G.lkExt 2 S) = S`) for every $l^2$-convex set `S` in a finite chordal cograph,
     sufficiency `SimpleGraph.IsChordal.isLkConvexGeometry_two`, and the full equivalence
     `SimpleGraph.isLkConvexGeometry_two_iff` (`G.IsLkConvexGeometry 2 ↔ G.IsChordal ∧ G.IsCograph`)
     on all finite simple graphs (generalizing finite connected simple graphs to arbitrary finite
     simple graphs).
3. **Intended-domain non-vacuity and hypothesis-sharpness witnesses**:
   - Degeneracy at `k = 1` (`SimpleGraph.isLkConvexGeometry_one`), proving `2 ≤ k` is sharp in
     `SimpleGraph.IsLkConvexGeometry.isChordal` and `SimpleGraph.IsLkConvexGeometry.diam_le`.
   - Joint non-vacuity witness `SimpleGraph.isLkConvexGeometry_two_diamondGraph` on `diamondGraph`
     (connected, non-complete, cyclic, diameter `2`, $l^2$-convex geometry).
   - Sharpness of `IsChordal` (`SimpleGraph.not_isLkConvexGeometry_of_two_le_cycleGraph_four` on
     cograph `cycleGraph 4`), sharpness of `IsCograph` on trees
     (`SimpleGraph.not_isLkConvexGeometry_two_pathGraph_four`), and strict non-reversibility of the
     Section 5 proposition even at `k = 2`
     (`SimpleGraph.not_isLkConvexGeometry_two_gemGraph_three`: `gemGraph 3` is connected and chordal
     with `diam = 2`, yet is not an $l^2$-convex geometry).

## Main declarations

- `SimpleGraph.IsLkConvexGeometry.isChordal`, `SimpleGraph.IsLkConvexGeometry.dist_le`,
  `SimpleGraph.IsLkConvexGeometry.ediam_le`, `SimpleGraph.IsLkConvexGeometry.diam_le`,
  `SimpleGraph.isChordal_and_diam_le_of_isLkConvexGeometry`
- `SimpleGraph.IsLkConvexGeometry.isCograph`, `SimpleGraph.IsChordal.lkStep_lkExt_two_eq`,
  `SimpleGraph.IsChordal.isLkConvexGeometry_two`, `SimpleGraph.isLkConvexGeometry_two_iff`
- `SimpleGraph.isLkConvexGeometry_one`, `SimpleGraph.isLkConvexGeometry_two_diamondGraph`,
  `SimpleGraph.not_isLkConvexGeometry_of_two_le_cycleGraph_four`,
  `SimpleGraph.not_isLkConvexGeometry_two_pathGraph_four`,
  `SimpleGraph.not_isLkConvexGeometry_two_gemGraph_three`

## Source correspondence

- `main.tex`:
  - Section 5 Proposition (`\label{sec:conclu}`, lines 652–654):
    `SimpleGraph.IsLkConvexGeometry.isChordal` (`GENERALIZES` finite connected simple graphs to
    arbitrary simple graphs), `SimpleGraph.IsLkConvexGeometry.dist_le`,
    `SimpleGraph.IsLkConvexGeometry.ediam_le`, `SimpleGraph.IsLkConvexGeometry.diam_le`,
    `SimpleGraph.isChordal_and_diam_le_of_isLkConvexGeometry` (`GENERALIZES` finite connected simple
    graphs to arbitrary connected simple graphs).
  - Theorem 1 (`\label{thm:l2}`, Section 3, lines 233–235):
    `SimpleGraph.IsLkConvexGeometry.isCograph` (`GENERALIZES` finite connected simple graphs to
    arbitrary simple graphs), `SimpleGraph.IsChordal.lkStep_lkExt_two_eq`,
    `SimpleGraph.IsChordal.isLkConvexGeometry_two`,
    `SimpleGraph.isLkConvexGeometry_two_iff` (`GENERALIZES` finite connected simple graphs to all
    finite simple graphs).

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. General $k \ge 2$ Necessity: Chordality and Diameter Bound -/

section GeneralLkNecessity

variable {V : Type*} {G : SimpleGraph V}

private lemma not_isSimplicial_cycleGraph {m : ℕ} (hm : 4 ≤ m) (v : Fin m) :
    ¬ (cycleGraph m).IsSimplicial v := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 4 := ⟨m - 4, by omega⟩
  intro hv
  have hmem_prev : v - 1 ∈ (cycleGraph ((n + 2) + 2)).neighborSet v := by
    rw [cycleGraph_neighborSet]
    exact Set.mem_insert _ _
  have hmem_next : v + 1 ∈ (cycleGraph ((n + 2) + 2)).neighborSet v := by
    rw [cycleGraph_neighborSet]
    exact Set.mem_insert_of_mem _ rfl
  have h1val : (1 : Fin (n + 4)).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have h2val : ((1 : Fin (n + 4)) + 1).val = 2 := by
    rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
  have h3val : ((1 : Fin (n + 4)) + 1 + 1).val = 3 := by
    rw [Fin.val_add, h2val, h1val, Nat.mod_eq_of_lt (by omega)]
  have htwo : (v + 1) - (v - 1) = 1 + 1 := by abel
  have hne : v - 1 ≠ v + 1 := fun heq ↦ by
    have hdiff : (v + 1) - (v - 1) = 0 := sub_eq_zero.mpr heq.symm
    rw [htwo] at hdiff
    have hval := congrArg Fin.val hdiff
    rw [h2val, Fin.val_zero] at hval
    omega
  have hadj := isSimplicial_iff.mp hv hmem_prev hmem_next hne
  rw [cycleGraph_adj] at hadj
  rcases hadj with hsub1 | hsub2
  · have hzero : ((v + 1) - (v - 1)) + ((v - 1) - (v + 1)) = 0 := by abel
    rw [htwo, hsub1] at hzero
    have hval := congrArg Fin.val hzero
    rw [h3val, Fin.val_zero] at hval
    omega
  · rw [htwo] at hsub2
    have hval := congrArg Fin.val hsub2
    rw [h2val, h1val] at hval
    omega

private lemma lkExt_lkHull_support_subset_endpoints {k : ℕ} (hk : 2 ≤ k) {u v : V}
    {p : G.Walk u v} (hp : p.IsInducedPath) :
    G.lkExt k (G.lkHull k {w : V | w ∈ p.support}) ⊆ {u, v} := by
  intro x hx
  obtain ⟨hxW, hsimpW⟩ := mem_lkExt_lkHull_isSimplicial hk hx
  by_contra hx_end
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_end
  let W : Set V := {w : V | w ∈ p.support}
  have hs : ∀ z ∈ p.support, z ∈ W := fun _ hz ↦ hz
  have hmap : (p.induce W hs).map (Embedding.induce W).toHom = p := Walk.map_induce p hs
  have hx_map : x ∈ ((p.induce W hs).map (Embedding.induce W).toHom).support :=
    hmap.symm ▸ hxW
  rw [Walk.support_map, List.mem_map] at hx_map
  obtain ⟨z, hz, hzx⟩ := hx_map
  have hzx' : z = ⟨x, hxW⟩ := Subtype.ext hzx
  have hne_u : (⟨x, hxW⟩ : ↥W) ≠ ⟨u, p.start_mem_support⟩ :=
    fun h ↦ hx_end.1 (congrArg Subtype.val h)
  have hne_v : (⟨x, hxW⟩ : ↥W) ≠ ⟨v, p.end_mem_support⟩ :=
    fun h ↦ hx_end.2 (congrArg Subtype.val h)
  exact (hp.induce hs).not_isSimplicial_of_mem_support (hzx' ▸ hz) hne_u hne_v hsimpW

/-- For every integer `2 ≤ k`, any $l^k$-convex geometry `G : SimpleGraph V` (on an arbitrary
vertex type `V`) is chordal. -/
theorem IsLkConvexGeometry.isChordal {k : ℕ} (hk : 2 ≤ k) (hG : G.IsLkConvexGeometry k) :
    G.IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  let W : Set V := Set.range f
  have hne : (G.lkHull k W).Nonempty :=
    ⟨f ⟨0, by omega⟩, G.subset_lkHull k W ⟨⟨0, by omega⟩, rfl⟩⟩
  obtain ⟨u, hu⟩ := hG.lkExt_nonempty (G.isLkConvex_lkHull k W) hne
  obtain ⟨huW, hsimpW⟩ := mem_lkExt_lkHull_isSimplicial hk hu
  obtain ⟨i, hi⟩ := id huW
  have hiso : f.isoInduceRange i = ⟨u, huW⟩ := Subtype.ext hi
  rw [← hiso, f.isoInduceRange.isSimplicial_iff i] at hsimpW
  exact not_isSimplicial_cycleGraph hm i hsimpW

/-- For every integer `2 ≤ k`, in any $l^k$-convex geometry `G : SimpleGraph V` (on an arbitrary
vertex type `V`), every reachable pair of vertices `u, v : V` satisfies `G.dist u v ≤ k`. -/
theorem IsLkConvexGeometry.dist_le {k : ℕ} (hk : 2 ≤ k) (hG : G.IsLkConvexGeometry k)
    {u v : V} (hreach : G.Reachable u v) : G.dist u v ≤ k := by
  by_contra! hgt
  obtain ⟨p, hp, hplen⟩ := hreach.exists_isInducedPath_length_eq_dist
  let W : Set V := {w : V | w ∈ p.support}
  have hExt_sub : G.lkExt k (G.lkHull k W) ⊆ {u, v} :=
    lkExt_lkHull_support_subset_endpoints hk hp
  have huv_int : G.lkInterval k u v = {u, v} := hreach.lkInterval_eq_pair_of_lt_dist hgt
  have hpair_conv : G.IsLkConvex k ({u, v} : Set V) := by
    intro a b ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [lkInterval_self]
      exact Set.singleton_subset_iff.mpr (.inl rfl)
    · rw [huv_int]
    · rw [lkInterval_comm, huv_int]
    · rw [lkInterval_self]
      exact Set.singleton_subset_iff.mpr (.inr rfl)
  have hW_sub : W ⊆ {u, v} := by
    refine (G.subset_lkHull k W).trans ?_
    rw [← hG.lkHull_lkExt (G.isLkConvex_lkHull k W)]
    exact G.lkHull_min hExt_sub hpair_conv
  have h1_mem : p.getVert 1 ∈ ({u, v} : Set V) := hW_sub (p.getVert_mem_support 1)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1_mem
  rcases h1_mem with h1u | h1v
  · have h01 : (1 : ℕ) = 0 := hp.isPath.getVert_injOn
      (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega)
      (h1u.trans p.getVert_zero.symm)
    omega
  · have h1l : 1 = p.length := hp.isPath.getVert_injOn
      (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq])
      (h1v.trans p.getVert_length.symm)
    omega

/-- For every integer `2 ≤ k`, any connected $l^k$-convex geometry `G : SimpleGraph V` (on an
arbitrary vertex type `V`) has extended diameter `G.ediam ≤ (k : ℕ∞)` (and hence `G.ediam ≠ ⊤`). -/
theorem IsLkConvexGeometry.ediam_le {k : ℕ} (hk : 2 ≤ k) (hconn : G.Connected)
    (hG : G.IsLkConvexGeometry k) : G.ediam ≤ k := by
  refine ediam_le_of_edist_le fun u v ↦ ?_
  rw [← (hconn u v).coe_dist_eq_edist]
  exact Nat.cast_le.mpr (hG.dist_le hk (hconn u v))

/-- For every integer `2 ≤ k`, any connected $l^k$-convex geometry `G : SimpleGraph V` (on an
arbitrary vertex type `V`) has diameter `G.diam ≤ k`. -/
theorem IsLkConvexGeometry.diam_le {k : ℕ} (hk : 2 ≤ k) (hconn : G.Connected)
    (hG : G.IsLkConvexGeometry k) : G.diam ≤ k := by
  have := hconn.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  exact huv ▸ hG.dist_le hk (hconn u v)

/-- For every integer `2 ≤ k`, any connected $l^k$-convex geometry `G : SimpleGraph V` (on an
arbitrary vertex type `V`) is chordal and satisfies `G.diam ≤ k`. -/
theorem isChordal_and_diam_le_of_isLkConvexGeometry {k : ℕ} (hk : 2 ≤ k) (hconn : G.Connected)
    (hG : G.IsLkConvexGeometry k) : G.IsChordal ∧ G.diam ≤ k :=
  ⟨hG.isChordal hk, hG.diam_le hk hconn⟩

end GeneralLkNecessity

/-! ### 2. Characterization of $l^2$-Convex Geometries -/

section L2Characterization

variable {V : Type*} {G : SimpleGraph V}

/-- Every $l^2$-convex geometry `G : SimpleGraph V` (on an arbitrary vertex type `V`) is a cograph
(`P_4`-free graph). -/
theorem IsLkConvexGeometry.isCograph (hG : G.IsLkConvexGeometry 2) : G.IsCograph := by
  have hch : G.IsChordal := hG.isChordal (by omega)
  rw [isCograph_iff]
  refine ⟨fun f ↦ ?_⟩
  let a : V := f 0
  let b : V := f (Fin.last 3)
  let p : G.Walk a b := f.toInducedPath
  have hp : p.IsInducedPath := f.isInducedPath_toInducedPath
  let W : Set V := {w : V | w ∈ p.support}
  have hExt_sub : G.lkExt 2 (G.lkHull 2 W) ⊆ {a, b} :=
    lkExt_lkHull_support_subset_endpoints (by omega) hp
  have hab_ne : a ≠ b := f.injective.ne (by decide)
  have hab_nadj : ¬ G.Adj a b := fun h ↦ absurd (f.map_adj_iff.mp h) (by decide)
  let M : Set V := G.neighborSet a ∩ G.neighborSet b
  have hM_cl : G.IsClique M := hch.isClique_neighborSet_inter_of_not_adj hab_ne hab_nadj
  let K : Set V := {a, b} ∪ M
  have hK_conv : G.IsLkConvex 2 K := by
    rw [isLkConvex_iff_forall_isInducedPath]
    intro x y hx hy q hq hqlen w hw
    obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rcases Nat.lt_or_eq_of_le hqlen with hlt | hq2
    · rcases (show t = 0 ∨ t = q.length by omega) with rfl | rfl
      · simpa using hx
      · simpa using hy
    · rcases (show t = 0 ∨ t = 1 ∨ t = q.length by omega) with rfl | rfl | rfl
      · simpa using hx
      · have hxy_ne : x ≠ y := fun hxy ↦ by
          have h02 : (0 : ℕ) = q.length := hq.isPath.getVert_injOn
            (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq])
            (q.getVert_zero.trans (hxy.trans q.getVert_length.symm))
          omega
        have hxy_nadj : ¬ G.Adj x y := fun hadj ↦ by
          have h1 := hq.length_eq_one_of_adj hadj
          omega
        have hx' : (x = a ∨ x = b) ∨ x ∈ M := by
          simpa only [K, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] using hx
        have hy' : (y = a ∨ y = b) ∨ y ∈ M := by
          simpa only [K, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] using hy
        have hpair : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
          rcases hx' with (rfl | rfl) | hxM <;> rcases hy' with (rfl | rfl) | hyM
          · exact (hxy_ne rfl).elim
          · exact .inl ⟨rfl, rfl⟩
          · exact (hxy_nadj hyM.1).elim
          · exact .inr ⟨rfl, rfl⟩
          · exact (hxy_ne rfl).elim
          · exact (hxy_nadj hyM.2).elim
          · exact (hxy_nadj hxM.1.symm).elim
          · exact (hxy_nadj hxM.2.symm).elim
          · exact (hxy_nadj (hM_cl hxM hyM hxy_ne)).elim
        have hadj_x : G.Adj x (q.getVert 1) := by
          simpa using q.adj_getVert_succ (i := 0) (by omega)
        have hadj_y : G.Adj y (q.getVert 1) := by
          have h := (q.adj_getVert_succ (i := 1) (by omega)).symm
          rwa [show 1 + 1 = q.length by omega, q.getVert_length] at h
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨hadj_x, hadj_y⟩
        · exact .inr ⟨hadj_y, hadj_x⟩
      · simpa using hy
  have hW_sub : W ⊆ K := by
    refine (G.subset_lkHull 2 W).trans ?_
    rw [← hG.lkHull_lkExt (G.isLkConvex_lkHull 2 W)]
    exact G.lkHull_min (hExt_sub.trans Set.subset_union_left) hK_conv
  have hf1_K := hW_sub (f.mem_support_toInducedPath_iff.mpr ⟨1, rfl⟩)
  simp only [K, M, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_inter_iff, mem_neighborSet] at hf1_K
  rcases hf1_K with (h10 | h13) | ⟨-, h31⟩
  · exact absurd (f.injective h10) (by decide)
  · exact absurd (f.injective h13) (by decide)
  · exact absurd (f.map_adj_iff.mp h31) (by decide)

/-- In a chordal cograph `G` on a finite vertex type `V`, every $l^2$-convex subset `S : Set V` is
generated from its $l^2$-extreme points in a single application of `SimpleGraph.lkStep 2`:
`G.lkStep 2 (G.lkExt 2 S) = S`. -/
theorem IsChordal.lkStep_lkExt_two_eq [Finite V] (hch : G.IsChordal) (hcog : G.IsCograph)
    {S : Set V} (hS : G.IsLkConvex 2 S) :
    G.lkStep 2 (G.lkExt 2 S) = S := by
  apply Set.Subset.antisymm
  · exact (G.lkStep_subset_lkHull 2 (G.lkExt 2 S)).trans
      (G.lkHull_min (G.lkExt_subset 2 S) hS)
  · intro x hx
    obtain ⟨s₁, s₂, hs₁, hs₂, p₀, hp₀, hx₀⟩ :=
      (hch.induce S).exists_isInducedPath_between_isSimplicial ⟨x, hx⟩
    have hs₁_ext : s₁.1 ∈ G.lkExt 2 S :=
      (hS.mem_lkExt_iff_isSimplicial (by omega)).mpr ⟨s₁.2, hs₁⟩
    have hs₂_ext : s₂.1 ∈ G.lkExt 2 S :=
      (hS.mem_lkExt_iff_isSimplicial (by omega)).mpr ⟨s₂.2, hs₂⟩
    let p := p₀.map (Embedding.induce S).toHom
    have hp : p.IsInducedPath := hp₀.map_embedding (Embedding.induce S)
    have hxp : x ∈ p.support := by
      rw [Walk.support_map, List.mem_map]
      exact ⟨⟨x, hx⟩, hx₀, rfl⟩
    have hlen : p.length ≤ 2 := by
      by_contra! hgt
      have h4 : (p.take 3).length + 1 = 4 := by
        rw [Walk.take_length]
        omega
      exact (isCograph_iff.mp hcog).false (h4 ▸ (hp.take 3).pathGraphEmbedding)
    exact mem_lkStep_iff.mpr
      ⟨s₁.1, hs₁_ext, s₂.1, hs₂_ext, mem_lkInterval_of_isInducedPath hp hlen hxp⟩

/-- Every chordal cograph `G` on a finite vertex type `V` is an $l^2$-convex geometry. -/
theorem IsChordal.isLkConvexGeometry_two [Finite V] (hch : G.IsChordal) (hcog : G.IsCograph) :
    G.IsLkConvexGeometry 2 := by
  rw [isLkConvexGeometry_iff]
  intro S hS
  exact Set.Subset.antisymm (G.lkHull_min (G.lkExt_subset 2 S) hS)
    ((hch.lkStep_lkExt_two_eq hcog hS).symm.trans_subset
      (G.lkStep_subset_lkHull 2 (G.lkExt 2 S)))

/-- On a finite vertex type `V`, a simple graph `G : SimpleGraph V` is an $l^2$-convex geometry if
and only if `G` is chordal and `P_4`-free (`G.IsCograph`). -/
theorem isLkConvexGeometry_two_iff [Finite V] :
    G.IsLkConvexGeometry 2 ↔ G.IsChordal ∧ G.IsCograph :=
  ⟨fun hG ↦ ⟨hG.isChordal (by omega), hG.isCograph⟩,
    fun ⟨hch, hcog⟩ ↦ hch.isLkConvexGeometry_two hcog⟩

end L2Characterization

/-! ### 3. Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section WitnessesAndSharpness

private lemma diam_eq_two_of_isUniversal_of_not_adj {α : Type*} {H : SimpleGraph α} {u₀ x y : α}
    (hu₀ : H.IsUniversal u₀) (hne : x ≠ y) (hnadj : ¬ H.Adj x y) :
    H.diam = 2 := by
  have hdist_le (a b : α) : H.dist a b ≤ 2 := by
    by_cases ha : u₀ = a
    · rw [← ha]
      by_cases hb : u₀ = b
      · rw [← hb, dist_self]
        omega
      · exact (dist_le (hu₀ hb).toWalk).trans (by rw [Adj.length_toWalk]; omega)
    · by_cases hb : u₀ = b
      · rw [← hb]
        exact (dist_le (hu₀ ha).symm.toWalk).trans (by rw [Adj.length_toWalk]; omega)
      · let w : H.Walk a b := Walk.cons (hu₀ ha).symm (Walk.cons (hu₀ hb) .nil)
        exact dist_le w
  have : Nonempty α := ⟨u₀⟩
  have : Nontrivial α := ⟨⟨x, y, hne⟩⟩
  obtain ⟨a, b, hab⟩ := H.exists_dist_eq_diam
  have hle : H.diam ≤ 2 := hab ▸ hdist_le a b
  have hediam : H.ediam ≤ 2 := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [← (Connected.of_isUniversal hu₀ u v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (hdist_le u v)
  have hne0 : H.diam ≠ 0 :=
    H.diam_ne_zero_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hediam)
  have hne1 : H.diam ≠ 1 :=
    mt H.diam_eq_one.mp (ne_top_iff_exists_not_adj.mpr ⟨x, y, hne, hnadj⟩)
  omega

/-- Sharpness of `2 ≤ k`: for `k = 1`, every simple graph `G` (including non-chordal graphs and
graphs of arbitrary diameter) is trivially an $l^1$-convex geometry because every subset is
$l^1$-convex with `G.lkExt 1 S = S`. -/
theorem isLkConvexGeometry_one {V : Type*} (G : SimpleGraph V) : G.IsLkConvexGeometry 1 := by
  have hint (u v : V) : G.lkInterval 1 u v = {u, v} := by
    apply Set.Subset.antisymm _ (G.pair_subset_lkInterval 1 u v)
    intro w hw
    rcases mem_lkInterval_iff.mp hw with rfl | rfl | ⟨p, -, hlen, hwp⟩
    · exact Set.mem_insert w {v}
    · exact Set.mem_insert_of_mem u (Set.mem_singleton w)
    · obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
      rcases (show t = 0 ∨ t = p.length by omega) with rfl | rfl
      · exact p.getVert_zero.symm ▸ Set.mem_insert u {v}
      · exact p.getVert_length.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  have hall (T : Set V) : G.IsLkConvex 1 T := by
    intro u v hu hv w hw
    rw [hint u v] at hw
    rcases hw with rfl | h
    · exact hu
    · exact (Set.mem_singleton_iff.mp h) ▸ hv
  intro S _
  have hext : G.lkExt 1 S = S :=
    Set.Subset.antisymm (G.lkExt_subset 1 S) fun x hx ↦ mem_lkExt_iff.mpr ⟨hx, hall (S \ {x})⟩
  rw [hext, (hall S).lkHull_eq]

/-- Joint intended-domain non-vacuity witness on `diamondGraph` (`K_4` minus `{0, 3}`): a finite,
connected, non-complete, cyclic graph of diameter `2` that is an $l^2$-convex geometry. -/
theorem isLkConvexGeometry_two_diamondGraph :
    diamondGraph.Connected ∧ diamondGraph ≠ ⊤ ∧ ¬ diamondGraph.IsAcyclic ∧
      diamondGraph.diam = 2 ∧ diamondGraph.IsLkConvexGeometry 2 := by
  have huniv : diamondGraph.IsUniversal 1 := fun v hv ↦ by
    fin_cases v
    · decide
    · exact (hv rfl).elim
    · decide
    · decide
  refine ⟨Connected.of_isUniversal huniv, diamondGraph_ne_top, not_isAcyclic_diamondGraph,
    diam_eq_two_of_isUniversal_of_not_adj huniv (by decide) not_adj_diamondGraph_zero_three,
    isChordal_diamondGraph.isLkConvexGeometry_two (by decide)⟩

/-- Sharpness of `IsChordal` in `SimpleGraph.isLkConvexGeometry_two_iff`: the `4`-cycle
`cycleGraph 4` is a connected cograph, yet fails `IsLkConvexGeometry k` for every `2 ≤ k`. -/
theorem not_isLkConvexGeometry_of_two_le_cycleGraph_four {k : ℕ} (hk : 2 ≤ k) :
    ¬ (cycleGraph 4).IsLkConvexGeometry k :=
  fun h ↦ not_isChordal_cycleGraph_four (h.isChordal hk)

/-- Sharpness of `IsCograph` in `SimpleGraph.isLkConvexGeometry_two_iff` on trees: `pathGraph 4` is
chordal, yet is not an $l^2$-convex geometry. -/
theorem not_isLkConvexGeometry_two_pathGraph_four : ¬ (pathGraph 4).IsLkConvexGeometry 2 :=
  fun h ↦ not_isCograph_pathGraph_four h.isCograph

/-- Strict one-wayness of `SimpleGraph.isChordal_and_diam_le_of_isLkConvexGeometry` at `k = 2` and
sharpness of `IsCograph` at diameter `2`: the `5`-vertex gem `gemGraph 3` is connected and chordal
with `diam = 2`, yet is not an $l^2$-convex geometry because its spine induces `pathGraph 4`. -/
theorem not_isLkConvexGeometry_two_gemGraph_three :
    (gemGraph 3).Connected ∧ (gemGraph 3).IsChordal ∧ (gemGraph 3).diam = 2 ∧
      ¬ (gemGraph 3).IsLkConvexGeometry 2 := by
  have hnadj : ¬ (gemGraph 3).Adj (some 0) (some (Fin.last 3)) := by
    rw [gemGraph_adj_some_some, pathGraph_adj]
    decide
  refine ⟨connected_gemGraph 3, isChordal_gemGraph 3,
    diam_eq_two_of_isUniversal_of_not_adj (isUniversal_gemGraph_none 3) (by decide) hnadj,
    fun h ↦ (isCograph_iff.mp h.isCograph).false (gemGraphSpineEmbedding 3)⟩

end WitnessesAndSharpness

end SimpleGraph
