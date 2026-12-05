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

public import Papers.arxiv_2203_05588.L2Characterization

/-!
# Characterization of $l^3$-Convex Geometries via Chordality, Diameter, and Solved Gems

This module formalizes Section 4 of Gutierrez, Protti, and Tondato, *Convex geometries over induced
paths with bounded length* (`main.tex`, lines 290–623), on canonical
`SimpleGraph V` carriers:

1. **Distance and diameter inheritance**:
   `SimpleGraph.IsLkConvex.dist_induce_eq`, `SimpleGraph.IsLkConvex.connected_induce_of_diam_le`,
   `SimpleGraph.IsLkConvex.ediam_induce_le_of_diam_le`, `SimpleGraph.IsLkConvex.diam_induce_le`, and
   `SimpleGraph.IsLkConvex.diam_induce_le_three`.
2. **Necessity of solved gems (`\label{thm:l3}` forward direction)**:
   `SimpleGraph.IsLkConvexGeometry.isSolvedGem` on arbitrary vertex types `V`.
3. **Gem-free simplicial path bound and capture**:
   `SimpleGraph.IsChordal.exists_isInducedPath_length_le_four_of_isEmpty_gemGraph`,
   `SimpleGraph.IsLkConvex.exists_isInducedPath_length_le_four_of_isEmpty_gemGraph`,
   `SimpleGraph.IsLkConvex.mem_lkIterStep_three_lkExt_of_isEmpty_gemGraph`, and
   `SimpleGraph.IsLkConvex.isLkCaptured_lkExt_of_isEmpty_gemGraph`.
4. **Solved-gem hull propagation and $l^3$-convex geometry characterization**:
`SimpleGraph.IsChordal.range_gemGraph_subset_of_isLkConvex`,
   `SimpleGraph.IsChordal.isLkCaptured_of_gemGraph`,
   `SimpleGraph.IsLkConvex.induce_isLkCaptured_lkExt_of_gemGraph`,
   `SimpleGraph.IsChordal.isLkConvexGeometry_three_of_dist_le`,
   `SimpleGraph.IsChordal.isLkConvexGeometry_three`, `SimpleGraph.isLkConvexGeometry_three_iff`, and
   `SimpleGraph.isLkConvexGeometry_three_iff_dist_le`.
5. **Sharpness witnesses**: `SimpleGraph.not_isLkConvexGeometry_three_pathGraph_five`,
   `SimpleGraph.not_isLkConvexGeometry_three_gemGraph_four`, and
   `SimpleGraph.not_isLkConvexGeometry_three_sum_pathGraph_five`.

## Main declarations

- `SimpleGraph.IsLkConvex.dist_induce_eq`, `SimpleGraph.IsLkConvex.connected_induce_of_diam_le`,
  `SimpleGraph.IsLkConvex.ediam_induce_le_of_diam_le`, `SimpleGraph.IsLkConvex.diam_induce_le`,
  `SimpleGraph.IsLkConvex.diam_induce_le_three`
- `SimpleGraph.IsLkConvexGeometry.isSolvedGem`
- `SimpleGraph.IsChordal.exists_isInducedPath_length_le_four_of_isEmpty_gemGraph`,
  `SimpleGraph.IsLkConvex.exists_isInducedPath_length_le_four_of_isEmpty_gemGraph`,
  `SimpleGraph.IsLkConvex.mem_lkIterStep_three_lkExt_of_isEmpty_gemGraph`,
  `SimpleGraph.IsLkConvex.isLkCaptured_lkExt_of_isEmpty_gemGraph`
- `SimpleGraph.IsChordal.range_gemGraph_subset_of_isLkConvex`,
  `SimpleGraph.IsChordal.isLkCaptured_of_gemGraph`,
  `SimpleGraph.IsLkConvex.induce_isLkCaptured_lkExt_of_gemGraph`
- `SimpleGraph.IsChordal.isLkConvexGeometry_three_of_dist_le`,
  `SimpleGraph.IsChordal.isLkConvexGeometry_three`,
  `SimpleGraph.isLkConvexGeometry_three_iff`, `SimpleGraph.isLkConvexGeometry_three_iff_dist_le`
- `SimpleGraph.not_isLkConvexGeometry_three_pathGraph_five`,
  `SimpleGraph.not_isLkConvexGeometry_three_gemGraph_four`,
  `SimpleGraph.not_isLkConvexGeometry_three_sum_pathGraph_five`

## Source correspondence

- `main.tex`:
  - Lemma 1 (`\label{lem:diam3}`, lines 302–308): `SimpleGraph.IsLkConvex.dist_induce_eq`,
    `SimpleGraph.IsLkConvex.connected_induce_of_diam_le`,
    `SimpleGraph.IsLkConvex.ediam_induce_le_of_diam_le`,
    `SimpleGraph.IsLkConvex.diam_induce_le` (`GENERALIZES` `k = 3` to arbitrary `k : ℕ` and drops
    connectedness of `G.induce S`), `SimpleGraph.IsLkConvex.diam_induce_le_three` (`GENERALIZES`
    by dropping connectedness of `G.induce S`).
  - Claim 1 (`\label{claim1}`, lines 347–466):
    `SimpleGraph.IsChordal.exists_isInducedPath_length_le_four_of_isEmpty_gemGraph`,
    `SimpleGraph.IsLkConvex.exists_isInducedPath_length_le_four_of_isEmpty_gemGraph`.
  - Claim 2 (`\label{claim2}`, lines 468–506):
    `SimpleGraph.IsLkConvex.mem_lkIterStep_three_lkExt_of_isEmpty_gemGraph`,
    `SimpleGraph.IsLkConvex.isLkCaptured_lkExt_of_isEmpty_gemGraph`.
  - Claim 3 (`\label{claim3}`, lines 508–603):
    `SimpleGraph.IsChordal.range_gemGraph_subset_of_isLkConvex` (`GENERALIZES` finite connected
    chordal graphs to arbitrary chordal graphs and arbitrary $l^3$-convex sets),
    `SimpleGraph.IsChordal.isLkCaptured_of_gemGraph`,
    `SimpleGraph.IsLkConvex.induce_isLkCaptured_lkExt_of_gemGraph`.
  - Theorem 2 (`\label{thm:l3}`, lines 310–322 & 605–622):
    `SimpleGraph.IsLkConvexGeometry.isSolvedGem` (`GENERALIZES` finite connected graphs to
    arbitrary simple graphs), `SimpleGraph.IsChordal.isLkConvexGeometry_three_of_dist_le`,
    `SimpleGraph.IsChordal.isLkConvexGeometry_three`, `SimpleGraph.isLkConvexGeometry_three_iff`,
    `SimpleGraph.isLkConvexGeometry_three_iff_dist_le` (`GENERALIZES` finite connected simple
    graphs to arbitrary finite simple graphs).

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Distance and Diameter Inheritance on $l^k$-Convex Subgraphs -/

section LkConvexMetricInheritance

variable {V : Type*} {G : SimpleGraph V}

/-- If `S` is $l^k$-convex in `G` and two vertices `a, b : ↥S` are reachable in `G` with
`G.dist a.1 b.1 ≤ k`, then `a` and `b` are reachable in `G.induce S` with the same distance
`(G.induce S).dist a b = G.dist a.1 b.1`. -/
theorem IsLkConvex.dist_induce_eq {k : ℕ} {S : Set V} (hS : G.IsLkConvex k S) {a b : ↥S}
    (hreach : G.Reachable a.1 b.1) (hd : G.dist a.1 b.1 ≤ k) :
    (G.induce S).Reachable a b ∧ (G.induce S).dist a b = G.dist a.1 b.1 := by
  obtain ⟨p, hp, hplen⟩ := hreach.exists_isInducedPath_length_eq_dist
  have hs : ∀ w ∈ p.support, w ∈ S :=
    isLkConvex_iff_forall_isInducedPath.mp hS a.2 b.2 hp (hplen.trans_le hd)
  let pS : (G.induce S).Walk a b := p.induce S hs
  have hpS_len : pS.length = G.dist a.1 b.1 := by
    have h1 := congrArg Walk.length (Walk.map_induce p hs)
    rw [Walk.length_map] at h1; exact h1.trans hplen
  have hrS : (G.induce S).Reachable a b := ⟨pS⟩
  refine ⟨hrS, le_antisymm (hpS_len ▸ dist_le pS) ?_⟩
  obtain ⟨qS, hqS⟩ := hrS.exists_walk_length_eq_dist
  exact (dist_le (qS.map (Embedding.induce S).toHom)).trans_eq (by rw [Walk.length_map, hqS])

/-- In a finite connected simple graph `G` with `G.diam ≤ k`, every nonempty $l^k$-convex subset
`S` induces a connected subgraph `G.induce S`. -/
theorem IsLkConvex.connected_induce_of_diam_le [Finite V] {k : ℕ} (hconn : G.Connected)
    (hdiam : G.diam ≤ k) {S : Set V} (hS : G.IsLkConvex k S) (hne : S.Nonempty) :
    (G.induce S).Connected := by
  have : Nonempty V := hconn.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  have : Nonempty ↥S := hne.to_subtype
  exact ⟨fun a b ↦ (hS.dist_induce_eq (hconn a.1 b.1) ((G.dist_le_diam hediam).trans hdiam)).1⟩

/-- In a finite connected simple graph `G` with `G.diam ≤ k`, every $l^k$-convex subset `S`
satisfies `(G.induce S).ediam ≤ k`. -/
theorem IsLkConvex.ediam_induce_le_of_diam_le [Finite V] {k : ℕ} (hconn : G.Connected)
    (hdiam : G.diam ≤ k) {S : Set V} (hS : G.IsLkConvex k S) :
    (G.induce S).ediam ≤ k := by
  have : Nonempty V := hconn.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  refine ediam_le_of_edist_le fun a b ↦ ?_
  have hd : G.dist a.1 b.1 ≤ k := (G.dist_le_diam hediam).trans hdiam
  obtain ⟨hr, hdist⟩ := hS.dist_induce_eq (hconn a.1 b.1) hd
  rw [← hr.coe_dist_eq_edist, hdist]; exact Nat.cast_le.mpr hd

/-- In a finite connected simple graph `G` with `G.diam ≤ k`, every $l^k$-convex subset `S`
satisfies `(G.induce S).diam ≤ k`. -/
theorem IsLkConvex.diam_induce_le [Finite V] {k : ℕ} (hconn : G.Connected)
    (hdiam : G.diam ≤ k) {S : Set V} (hS : G.IsLkConvex k S) :
    (G.induce S).diam ≤ k := by
  have hed := hS.ediam_induce_le_of_diam_le hconn hdiam
  have hne_top : (G.induce S).ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed
  exact Nat.cast_le.mp (((G.induce S).natCast_diam_eq_ediam_iff.mpr hne_top).trans_le hed)

/-- In a finite connected simple graph `G` with `G.diam ≤ 3`, every $l^3$-convex subset `S`
satisfies `(G.induce S).diam ≤ 3`. -/
theorem IsLkConvex.diam_induce_le_three [Finite V] (hconn : G.Connected)
    (hdiam : G.diam ≤ 3) {S : Set V} (hS : G.IsLkConvex 3 S) :
    (G.induce S).diam ≤ 3 :=
  hS.diam_induce_le hconn hdiam

end LkConvexMetricInheritance

/-! ### 2. Necessity of Solved Gems -/

section SolvedGemNecessity

variable {V : Type*} {G : SimpleGraph V}

/-- In any $l^3$-convex geometry `G : SimpleGraph V` (on an arbitrary vertex type `V`), every
induced `n`-gem `f : gemGraph n ↪g G` with `4 ≤ n` is solved (`G.IsSolvedGem f`). -/
theorem IsLkConvexGeometry.isSolvedGem (hG : G.IsLkConvexGeometry 3) {n : ℕ} (hn : 4 ≤ n)
    (f : gemGraph n ↪g G) : G.IsSolvedGem f := by
  by_contra hnsol
  have hch : G.IsChordal := hG.isChordal (by omega)
  let x₀ : V := f (some 0)
  let xₙ : V := f (some (Fin.last n))
  have hx_ne : x₀ ≠ xₙ := f.injective.ne (by simp [Fin.ext_iff]; omega)
  have hx_nadj : ¬ G.Adj x₀ xₙ := fun hadj ↦ by
    have hg := (gemGraph_adj_some_some n 0 (Fin.last n)).mp (f.map_adj_iff.mp hadj)
    rw [pathGraph_adj] at hg; simp only [Fin.val_zero, Fin.val_last] at hg; omega
  let M : Set V := G.neighborSet x₀ ∩ G.neighborSet xₙ
  have hM_cl : G.IsClique M := hch.isClique_neighborSet_inter_of_not_adj hx_ne hx_nadj
  have hno_len3 (q : G.Walk x₀ xₙ) (hq : q.IsInducedPath) : q.length ≠ 3 := fun hq3 ↦ by
    have hmem_apex : f none ∈ q.support := by
      by_contra hnot; exact hnsol (isSolvedGem_iff.mpr ⟨q, hq, hq3, hnot⟩)
    obtain ⟨r, hrf, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem_apex
    have hadj0 : G.Adj x₀ (f none) := f.map_adj_iff.mpr (gemGraph_adj_some_none n 0)
    have hadjn : G.Adj xₙ (f none) := f.map_adj_iff.mpr (gemGraph_adj_some_none n (Fin.last n))
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
    · exact hadj0.ne (by simpa using hrf)
    · rw [← hrf] at hadjn
      have := (hq.adj_getVert_iff (i := 3) (j := 1) (by omega) (by omega)).mp
        (by simpa [← hq3] using hadjn); omega
    · rw [← hrf] at hadj0
      have := (hq.adj_getVert_iff (i := 0) (j := 2) (by omega) (by omega)).mp
        (by simpa using hadj0); omega
    · have hq_end : q.getVert 3 = xₙ := by simp [← hq3]
      exact hadjn.ne (hq_end.symm.trans hrf)
  let K : Set V := {x₀, xₙ} ∪ M
  have hK_conv : G.IsLkConvex 3 K := by
    rw [isLkConvex_iff_forall_isInducedPath]
    intro u v hu hv q hq hqlen w hw
    by_cases huv_eq : u = v
    · subst huv_eq; cases q with
      | nil => rw [Walk.mem_support_nil_iff.mp hw]; exact hu
      | cons hadj r =>
        exact (((Walk.cons_isPath_iff hadj r).mp hq.isPath).2 r.end_mem_support).elim
    · by_cases huv_adj : G.Adj u v
      · rw [hq.support_eq_of_adj huv_adj] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        exact hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)
      · have hpair : (u = x₀ ∧ v = xₙ) ∨ (u = xₙ ∧ v = x₀) := by
          rcases hu with (rfl | rfl) | huM <;> rcases hv with (rfl | rfl) | hvM
          all_goals first
            | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩ | exact (huv_eq rfl).elim
            | exact (huv_adj hvM.1).elim | exact (huv_adj hvM.2).elim
            | exact (huv_adj huM.1.symm).elim | exact (huv_adj huM.2.symm).elim
            | exact (huv_adj (hM_cl huM hvM huv_eq)).elim
        have hne0 : q.length ≠ 0 := fun h0 ↦ huv_eq (Walk.eq_of_length_eq_zero h0)
        have hne1 : q.length ≠ 1 := fun h1 ↦ huv_adj (q.adj_of_length_eq_one h1)
        have hne3 : q.length ≠ 3 := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hno_len3 q hq
          · exact fun h3 ↦ hno_len3 q.reverse hq.reverse (by simpa using h3)
        have hq2 : q.length = 2 := by omega
        obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hw
        rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
        · simpa using hu
        · have hadj_u : G.Adj u (q.getVert 1) := by
            simpa using q.adj_getVert_succ (i := 0) (by omega)
          have hadj_v : G.Adj v (q.getVert 1) := by
            have h := (q.adj_getVert_succ (i := 1) (by omega)).symm
            rwa [show 1 + 1 = q.length by omega, q.getVert_length] at h
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inr ⟨hadj_u, hadj_v⟩
          · exact .inr ⟨hadj_v, hadj_u⟩
        · have hq_end : q.getVert 2 = v := by simp [← hq2]
          rw [hq_end]; exact hv
  let W : Set V := Set.range f
  have hExt_sub : G.lkExt 3 (G.lkHull 3 W) ⊆ {x₀, xₙ} := fun z hz ↦ by
    obtain ⟨hzW, hsimpW⟩ := mem_lkExt_lkHull_isSimplicial (by omega) hz
    have ⟨u, hfu⟩ := hzW
    have hiso : f.isoInduceRange u = ⟨z, hzW⟩ := Subtype.ext hfu
    rw [← hiso, f.isoInduceRange.isSimplicial_iff u, isSimplicial_gemGraph_iff (by omega)] at hsimpW
    exact hsimpW.elim (fun h ↦ hfu ▸ h ▸ Set.mem_insert x₀ {xₙ})
      fun h ↦ hfu ▸ h ▸ Set.mem_insert_of_mem x₀ (Set.mem_singleton xₙ)
  have hW_sub : W ⊆ K := by
    refine (G.subset_lkHull 3 W).trans ?_
    rw [← hG.lkHull_lkExt (G.isLkConvex_lkHull 3 W)]
    exact G.lkHull_min (hExt_sub.trans Set.subset_union_left) hK_conv
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  rcases hW_sub ⟨some i₁, rfl⟩ with (h10 | h1n) | ⟨-, hn1⟩
  · have := f.injective h10; simp [i₁, Fin.ext_iff] at this
  · have := f.injective h1n; simp [i₁, Fin.ext_iff] at this; omega
  · have hg := (gemGraph_adj_some_some n (Fin.last n) i₁).mp (f.map_adj_iff.mp hn1)
    rw [pathGraph_adj] at hg; simp only [i₁, Fin.val_last] at hg; omega

end SolvedGemNecessity

/-! ### 3. Private Subwalk and Chordal Bridge Helpers -/

section ChordalBridgeHelpers

variable {α : Type*} {H : SimpleGraph α}

private def walkSubseg {u v : α} (p : H.Walk u v) (a b : ℕ) (hab : a ≤ b) :
    H.Walk (p.getVert a) (p.getVert b) :=
  ((p.take b).drop a).copy (by rw [p.take_getVert, Nat.min_eq_right hab]) rfl

private lemma walkSubseg_isInducedPath {u v : α} {p : H.Walk u v} (hp : p.IsInducedPath)
    {a b : ℕ} (hab : a ≤ b) : (walkSubseg p a b hab).IsInducedPath := by
  rw [walkSubseg, Walk.isInducedPath_copy]; exact (hp.take b).drop a

private lemma walkSubseg_length {u v : α} (p : H.Walk u v) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ p.length) : (walkSubseg p a b hab).length = b - a := by
  simp only [walkSubseg, Walk.length_copy, Walk.drop_length, Walk.take_length]; omega

private lemma walkSubseg_getVert {u v : α} (p : H.Walk u v) {a b t : ℕ} (hab : a ≤ b)
    (ht : t ≤ b - a) : (walkSubseg p a b hab).getVert t = p.getVert (a + t) := by
  rw [walkSubseg, Walk.getVert_copy, Walk.drop_getVert, p.take_getVert,
    Nat.min_eq_right (by omega)]

private lemma walkSubseg_support_subset {u v : α} (p : H.Walk u v) {a b : ℕ} (hab : a ≤ b)
    {w : α} (hw : w ∈ (walkSubseg p a b hab).support) : w ∈ p.support := by
  rw [walkSubseg, Walk.support_copy] at hw
  exact (p.isSubwalk_take b).support_subset (((p.take b).isSubwalk_drop a).support_subset hw)

private lemma walkSubseg_mem_support_of_le {u v : α} (p : H.Walk u v) {a b r : ℕ} (hab : a ≤ b)
    (har : a ≤ r) (hrb : r ≤ b) : p.getVert r ∈ (walkSubseg p a b hab).support := by
  have hget : (walkSubseg p a b hab).getVert (r - a) = p.getVert r := by
    rw [walkSubseg_getVert p hab (by omega), show a + (r - a) = r by omega]
  rw [← hget]; exact Walk.getVert_mem_support _ _

private lemma concat_isInducedPath {a b z : α} {r : H.Walk a b} (hr : r.IsInducedPath)
    (hadj : H.Adj b z) (hz : z ∉ r.support)
    (hno : ∀ t < r.length, ¬ H.Adj (r.getVert t) z) : (r.concat hadj).IsInducedPath := by
  rw [Walk.concat_eq_append]
  refine Walk.IsInducedPath.append hr hadj.isInducedPath_toWalk
    (fun x hx y hy hxy ↦ ?_) (fun x hx hxb y hy hyb hadj_xy ↦ ?_)
  · subst hxy; simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hy
    exact hy.elim id fun hxz ↦ (hz (hxz ▸ hx)).elim
  · simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact (hyb rfl).elim
    · obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      exact hno t (lt_of_le_of_ne ht fun htl ↦ hxb (htl ▸ r.getVert_length)) hadj_xy

private lemma concat_getVert_of_le {a b z : α} (r : H.Walk a b) (hadj : H.Adj b z) {t : ℕ}
    (ht : t ≤ r.length) : (r.concat hadj).getVert t = r.getVert t := by
  simp [Walk.concat_eq_append, Walk.getVert_append', ht]

private lemma exists_fan_or_length_three_of_dist_le_three {u v : α} (hH : H.IsChordal)
    {p : H.Walk u v} (hp : p.IsInducedPath) (hplen : 4 ≤ p.length)
    (hr : H.Reachable u v) (hd : H.dist u v ≤ 3) :
    (∃ w : α, w ∉ p.support ∧ ∀ r ≤ p.length, H.Adj w (p.getVert r)) ∨
      ∃ q : H.Walk u v, q.IsInducedPath ∧ q.length = 3 := by
  obtain ⟨q, hq, hqlen⟩ := hr.exists_isInducedPath_length_eq_dist
  have hq_ge2 : 2 ≤ q.length := by
    by_contra! hlt
    rcases (show q.length = 0 ∨ q.length = 1 by omega) with hq0 | hq1
    · have heq : u = v := Walk.eq_of_length_eq_zero hq0
      have := hp.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]) (p.getVert_zero.trans (heq.trans p.getVert_length.symm)); omega
    · have := hp.length_eq_one_of_adj (q.adj_of_length_eq_one hq1); omega
  rcases (show q.length = 2 ∨ q.length = 3 by omega) with hq2 | hq3
  · let w := q.getVert 1
    have hadj0 : H.Adj u w := by simpa using q.adj_getVert_succ (i := 0) (by omega)
    have hadjn : H.Adj w v := by
      have h := q.adj_getVert_succ (i := 1) (by omega)
      rwa [show 1 + 1 = q.length by omega, q.getVert_length] at h
    have hw_not : w ∉ p.support := fun hmem ↦ by
      obtain ⟨r, hwr, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
      rw [← hwr] at hadj0 hadjn
      have hr1 : r = 1 := by
        have := (hp.adj_getVert_iff (Nat.zero_le _) hr).mp (by simpa using hadj0); omega
      rw [hr1] at hadjn
      have := (hp.adj_getVert_iff (i := 1) (j := p.length) (by omega) le_rfl).mp
        (by simpa using hadjn); omega
    refine .inl ⟨w, hw_not, fun r hr_le ↦ hH.adj_getVert_of_isInducedPath hp hw_not le_rfl
      (by rw [Walk.getVert_zero]; exact hadj0.symm)
      (by rw [Walk.getVert_length]; exact hadjn) (Nat.zero_le r) hr_le⟩
  · exact .inr ⟨q, hq, hq3⟩

private lemma y1_mem_tail_fan {u v : α} (hH : H.IsChordal) {p q : H.Walk u v}
    (hp : p.IsInducedPath) (hplen : 4 ≤ p.length) (hqlen : q.length = 3)
    (hq1 : q.getVert 1 ∈ p.support) :
    q.getVert 1 = p.getVert 1 ∧
      q.getVert 2 ∉ (walkSubseg p 1 p.length (by omega)).support ∧
      ∀ t ≤ (walkSubseg p 1 p.length (by omega)).length,
        H.Adj (q.getVert 2) ((walkSubseg p 1 p.length (by omega)).getVert t) := by
  obtain ⟨r, hq1_eq, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hq1
  have hadj01 : H.Adj (p.getVert 0) (p.getVert r) := by
    simpa [hq1_eq] using q.adj_getVert_succ (i := 0) (by omega)
  have hr1 : r = 1 := by have := (hp.adj_getVert_iff (Nat.zero_le _) hr).mp hadj01; omega
  have hy1_eq : q.getVert 1 = p.getVert 1 := hq1_eq.symm.trans (congrArg p.getVert hr1)
  have hy2_not : q.getVert 2 ∉ p.support := fun hq2 ↦ by
    obtain ⟨s, hq2_eq, hs⟩ := Walk.mem_support_iff_exists_getVert.mp hq2
    have hadj23 : H.Adj (p.getVert s) (p.getVert p.length) := by
      have h := q.adj_getVert_succ (i := 2) (by omega)
      rw [show 2 + 1 = q.length by omega, q.getVert_length, ← hq2_eq] at h; simpa using h
    have hs_eq : s = p.length - 1 := by have := (hp.adj_getVert_iff hs le_rfl).mp hadj23; omega
    have hadj12 : H.Adj (p.getVert 1) (p.getVert (p.length - 1)) := by
      have h := q.adj_getVert_succ (i := 1) (by omega); rwa [hy1_eq, ← hq2_eq, hs_eq] at h
    have := (hp.adj_getVert_iff (by omega) (by omega)).mp hadj12; omega
  let p' := walkSubseg p 1 p.length (by omega)
  have hy2_not' : q.getVert 2 ∉ p'.support :=
    fun hm ↦ hy2_not (walkSubseg_support_subset p (by omega) hm)
  have hy12 : H.Adj (q.getVert 1) (q.getVert 2) := q.adj_getVert_succ (by omega)
  have hy2_v : H.Adj (q.getVert 2) v := by
    have h := q.adj_getVert_succ (i := 2) (by omega)
    rwa [show 2 + 1 = q.length by omega, q.getVert_length] at h
  refine ⟨hy1_eq, hy2_not', fun t ht ↦ hH.adj_getVert_of_isInducedPath
    (walkSubseg_isInducedPath hp (by omega)) hy2_not' le_rfl
    (by simpa [p', walkSubseg_getVert p (by omega) (Nat.zero_le _), ← hy1_eq] using hy12.symm)
    (by rw [p'.getVert_length, p.getVert_length]; exact hy2_v) (Nat.zero_le t) ht⟩

private lemma prefix_concat_isInducedPath {u v y : α} {p : H.Walk u v} (hp : p.IsInducedPath)
    {i : ℕ} (hi : i ≤ p.length) (hy_not : y ∉ p.support)
    (hy_iff : ∀ r ≤ p.length, H.Adj y (p.getVert r) ↔ i ≤ r)
    (hadj_xi_y : H.Adj (p.getVert i) y) :
    ((walkSubseg p 0 i (Nat.zero_le i)).concat hadj_xi_y).IsInducedPath ∧
      ((walkSubseg p 0 i (Nat.zero_le i)).concat hadj_xi_y).length = i + 1 := by
  let seg := walkSubseg p 0 i (Nat.zero_le i)
  have hseg_len : seg.length = i := by simpa using walkSubseg_length p (Nat.zero_le i) hi
  refine ⟨concat_isInducedPath (walkSubseg_isInducedPath hp (Nat.zero_le i)) hadj_xi_y
    (fun hm ↦ hy_not (walkSubseg_support_subset p (Nat.zero_le i) hm)) (fun t hlt hadj ↦ ?_),
    by rw [Walk.length_concat, hseg_len]⟩
  rw [hseg_len] at hlt; rw [walkSubseg_getVert p (Nat.zero_le i) (by omega), Nat.zero_add] at hadj
  have := (hy_iff t (by omega)).mp hadj.symm; omega

private lemma left_bridge_walk_isInducedPath_and_fan {u v y₁ y₂ : α} {p : H.Walk u v}
    (hp : p.IsInducedPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length - 1)
    (hy1_not : y₁ ∉ p.support) (hy2_not : y₂ ∉ p.support) (hy12 : H.Adj y₁ y₂)
    (hy1_iff : ∀ r ≤ p.length, H.Adj y₁ (p.getVert r) ↔ r ≤ j)
    (hy2_iff : ∀ r ≤ p.length, H.Adj y₂ (p.getVert r) ↔ i ≤ r) :
    ∃ rL : H.Walk u y₂, rL.IsInducedPath ∧ rL.length = i + 1 ∧ y₁ ∉ rL.support ∧
      (∀ t ≤ rL.length, H.Adj y₁ (rL.getVert t)) ∧ ∀ t ≤ i, p.getVert t ∈ rL.support := by
  have hadj_xi_y2 : H.Adj (p.getVert i) y₂ := ((hy2_iff i (by omega)).mpr le_rfl).symm
  obtain ⟨hrL0, hrL0_len⟩ := prefix_concat_isInducedPath hp (by omega) hy2_not hy2_iff hadj_xi_y2
  let seg := walkSubseg p 0 i (Nat.zero_le i)
  let rL : H.Walk u y₂ := (seg.concat hadj_xi_y2).copy p.getVert_zero rfl
  have hrL_len : rL.length = i + 1 := by dsimp only [rL, seg]; rw [Walk.length_copy, hrL0_len]
  have hy1_not_rL : y₁ ∉ rL.support := fun hm ↦ by
    rw [Walk.support_copy, Walk.support_concat, List.mem_append, List.mem_singleton] at hm
    exact hm.elim (fun hm1 ↦ hy1_not (walkSubseg_support_subset p (Nat.zero_le i) hm1)) hy12.ne
  refine ⟨rL, (Walk.isInducedPath_copy _ _ _).mpr hrL0, hrL_len, hy1_not_rL,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hrL_len] at ht
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · rw [Walk.getVert_copy,
        concat_getVert_of_le seg hadj_xi_y2 (by rw [walkSubseg_length p _ (by omega)]; omega),
        walkSubseg_getVert p (Nat.zero_le i) (by omega), Nat.zero_add]
      exact (hy1_iff t (by omega)).mpr (by omega)
    · rw [← hrL_len, rL.getVert_length]; exact hy12
  · dsimp only [rL]
    rw [Walk.support_copy, Walk.support_concat, List.mem_append]
    exact .inl (walkSubseg_mem_support_of_le p (Nat.zero_le i) (Nat.zero_le t) ht)

private lemma reverse_bridge_iffs {u v y₁ y₂ : α} {p : H.Walk u v} {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hjn1 : j ≤ p.length - 1)
    (hy1_iff : ∀ r ≤ p.length, H.Adj y₁ (p.getVert r) ↔ r ≤ j)
    (hy2_iff : ∀ r ≤ p.length, H.Adj y₂ (p.getVert r) ↔ i ≤ r) :
    p.length - j ≤ p.length - i ∧ p.length - i ≤ p.reverse.length - 1 ∧
      (∀ s ≤ p.reverse.length, H.Adj y₂ (p.reverse.getVert s) ↔ s ≤ p.length - i) ∧
      (∀ s ≤ p.reverse.length, H.Adj y₁ (p.reverse.getVert s) ↔ p.length - j ≤ s) := by
  refine ⟨by omega, by simp; omega, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [Walk.length_reverse] at hs
    rw [Walk.getVert_reverse, hy2_iff (p.length - s) (by omega)]; omega
  · rw [Walk.length_reverse] at hs
    rw [Walk.getVert_reverse, hy1_iff (p.length - s) (by omega)]; omega

private lemma right_bridge_walk_isInducedPath_and_fan {u v y₁ y₂ : α} {p : H.Walk u v}
    (hp : p.IsInducedPath) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjn1 : j ≤ p.length - 1)
    (hy1_not : y₁ ∉ p.support) (hy2_not : y₂ ∉ p.support) (hy12 : H.Adj y₁ y₂)
    (hy1_iff : ∀ r ≤ p.length, H.Adj y₁ (p.getVert r) ↔ r ≤ j)
    (hy2_iff : ∀ r ≤ p.length, H.Adj y₂ (p.getVert r) ↔ i ≤ r) :
    ∃ rR : H.Walk v y₁, rR.IsInducedPath ∧ rR.length = p.length - j + 1 ∧ y₂ ∉ rR.support ∧
      (∀ t ≤ rR.length, H.Adj y₂ (rR.getVert t)) ∧
      ∀ t, j ≤ t → t ≤ p.length → p.getVert t ∈ rR.support := by
  obtain ⟨hij_r, hjn1_r, hy2_r, hy1_r⟩ := reverse_bridge_iffs hi1 hij hjn1 hy1_iff hy2_iff
  obtain ⟨rR, hrR, hrR_len, hy2_not_rR, hy2_fan, hrR_mem⟩ :=
    left_bridge_walk_isInducedPath_and_fan hp.reverse hij_r hjn1_r
      (by rwa [Walk.support_reverse, List.mem_reverse])
      (by rwa [Walk.support_reverse, List.mem_reverse]) hy12.symm hy2_r hy1_r
  refine ⟨rR, hrR, hrR_len, hy2_not_rR, hy2_fan, fun t hjt ht ↦ ?_⟩
  have hget : p.reverse.getVert (p.length - t) = p.getVert t := by
    rw [Walk.getVert_reverse, show p.length - (p.length - t) = t by omega]
  exact hget ▸ hrR_mem (p.length - t) (by omega)

private lemma nonempty_gemGraph_of_prefix_fan {u v y : α} {p : H.Walk u v} (hp : p.IsInducedPath)
    {k : ℕ} (hk : k ≤ p.length) (hy_not : y ∉ p.support)
    (hy_adj : ∀ r ≤ k, H.Adj y (p.getVert r)) : Nonempty (gemGraph k ↪g H) :=
  ⟨gemGraphEmbeddingOfFan (walkSubseg_isInducedPath hp (Nat.zero_le k))
    (by simpa using walkSubseg_length p (Nat.zero_le k) hk)
    (fun hm ↦ hy_not (walkSubseg_support_subset p (Nat.zero_le k) hm)) fun t ht ↦ by
      rw [walkSubseg_length p (Nat.zero_le k) hk] at ht
      rw [walkSubseg_getVert p (Nat.zero_le k) ht, Nat.zero_add]; exact hy_adj t (by omega)⟩

private lemma exists_left_shortcut_walk {u v y : α} {p : H.Walk u v} (hp : p.IsInducedPath)
    {i : ℕ} (hi : i + 2 ≤ p.length) (hy_not : y ∉ p.support)
    (hy_iff : ∀ r ≤ p.length, H.Adj y (p.getVert r) ↔ i ≤ r) :
    ∃ P' : H.Walk u v, P'.IsInducedPath ∧ P'.length = i + 2 ∧
      ∀ r ≤ i, p.getVert r ∈ P'.support := by
  have hadj_xi_y : H.Adj (p.getVert i) y := ((hy_iff i (by omega)).mpr le_rfl).symm
  have hy_v : H.Adj y v := p.getVert_length ▸ (hy_iff p.length le_rfl).mpr (by omega)
  obtain ⟨hrL, hrL_len⟩ := prefix_concat_isInducedPath hp (by omega) hy_not hy_iff hadj_xi_y
  let seg := walkSubseg p 0 i (Nat.zero_le i)
  let rL := seg.concat hadj_xi_y
  have hv_not_rL : v ∉ rL.support := fun hm ↦ by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm1 | hm2
    · obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp hm1
      rw [walkSubseg_length p (Nat.zero_le i) (by omega)] at ht_le
      rw [walkSubseg_getVert p (Nat.zero_le i) ht_le, Nat.zero_add] at ht_eq
      have := hp.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]) (ht_eq.trans p.getVert_length.symm); omega
    · exact hy_v.ne hm2.symm
  let P' : H.Walk u v := (rL.concat hy_v).copy p.getVert_zero rfl
  have hP' : P'.IsInducedPath := by
    rw [Walk.isInducedPath_copy]
    refine concat_isInducedPath hrL hy_v hv_not_rL fun t hlt hadj ↦ ?_
    rw [hrL_len] at hlt; change H.Adj ((seg.concat hadj_xi_y).getVert t) v at hadj
    rw [concat_getVert_of_le seg hadj_xi_y (by rw [walkSubseg_length p _ (by omega)]; omega),
      walkSubseg_getVert p (Nat.zero_le i) (by omega), Nat.zero_add] at hadj
    have := (hp.adj_getVert_iff (i := t) (j := p.length) (by omega) le_rfl).mp
      (by simpa using hadj); omega
  refine ⟨P', hP', by dsimp only [P']; rw [Walk.length_copy, Walk.length_concat, hrL_len],
    fun r hr_le ↦ ?_⟩
  dsimp only [P', rL]
  rw [Walk.support_copy, Walk.support_concat, List.mem_append, Walk.support_concat,
    List.mem_append]
  exact .inl (.inl (walkSubseg_mem_support_of_le p (Nat.zero_le i) (Nat.zero_le r) hr_le))

end ChordalBridgeHelpers

/-! ### 4. Claim 1 and Claim 2: Gem-Free Simplicial Paths and Capture -/

section Claim1AndClaim2

variable {V : Type*} {G : SimpleGraph V}

/-- In a finite connected chordal simple graph `G` with `G.diam ≤ 3` and no induced `n`-gem
(`gemGraph n ↪g G`) for any `4 ≤ n`, every vertex `x : V` lies on an induced path of length at most
`4` between two simplicial vertices of `G`. -/
theorem IsChordal.exists_isInducedPath_length_le_four_of_isEmpty_gemGraph [Finite V]
    (hconn : G.Connected) (hch : G.IsChordal) (hdiam : G.diam ≤ 3)
    (hgem : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (gemGraph n ↪g G)) (x : V) :
    ∃ s₁ s₂ : V, G.IsSimplicial s₁ ∧ G.IsSimplicial s₂ ∧
      ∃ p : G.Walk s₁ s₂, p.IsInducedPath ∧ p.length ≤ 4 ∧ x ∈ p.support := by
  classical
  by_cases hx_simp : G.IsSimplicial x
  · exact ⟨x, x, hx_simp, hx_simp, .nil, Walk.isInducedPath_nil x, by simp, by simp⟩
  let Pred (n : ℕ) : Prop :=
    ∃ s₁ s₂ : V, G.IsSimplicial s₁ ∧ G.IsSimplicial s₂ ∧
      ∃ p : G.Walk s₁ s₂, p.IsInducedPath ∧ p.length = n ∧ x ∈ p.support
  have hex : ∃ n, Pred n := by
    obtain ⟨s₁, s₂, -, -, hs₁, hs₂, p₀, hp₀, hxp₀, -, -⟩ :=
      hch.exists_isInducedPath_between_isSimplicial_of_not_isSimplicial hx_simp
    exact ⟨p₀.length, s₁, s₂, hs₁, hs₂, p₀, hp₀, rfl, hxp₀⟩
  let n : ℕ := Nat.find hex
  obtain ⟨x₀, xₙ, hs₀, hsₙ, p, hp, hplen, hxp⟩ := Nat.find_spec hex
  by_cases hn4 : n ≤ 4
  · exact ⟨x₀, xₙ, hs₀, hsₙ, p, hp, hplen.trans_le hn4, hxp⟩
  exfalso
  have : Nonempty V := hconn.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  rcases exists_fan_or_length_three_of_dist_le_three hch hp (by omega) (hconn x₀ xₙ)
      ((G.dist_le_diam hediam).trans hdiam) with ⟨uₙ, hu_not, hu_all⟩ | ⟨q, hq, hq3⟩
  · exact (hgem (n := n) (by omega)).false (gemGraphEmbeddingOfFan hp hplen hu_not hu_all)
  · let y₁ : V := q.getVert 1
    let y₂ : V := q.getVert 2
    by_cases hy1_in : y₁ ∈ p.support
    · obtain ⟨-, hy2_not', hy2_all⟩ := y1_mem_tail_fan hch hp (by omega) hq3 hy1_in
      exact (hgem (n := p.length - 1) (by omega)).false (gemGraphEmbeddingOfFan
        (walkSubseg_isInducedPath hp (by omega)) (walkSubseg_length p (by omega) le_rfl)
        hy2_not' hy2_all)
    · by_cases hy2_in : y₂ ∈ p.support
      · have hq_rev : q.reverse.getVert 1 ∈ p.reverse.support := by
          rw [Walk.getVert_reverse, hq3, Walk.support_reverse, List.mem_reverse]; exact hy2_in
        obtain ⟨-, hy1_not', hy1_all⟩ := y1_mem_tail_fan hch hp.reverse
          (by simpa using (show 4 ≤ p.length by omega)) (by simpa using hq3) hq_rev
        exact (hgem (n := p.reverse.length - 1) (by simp; omega)).false (gemGraphEmbeddingOfFan
          (walkSubseg_isInducedPath hp.reverse (by simp; omega))
          (walkSubseg_length p.reverse (by simp; omega) le_rfl) hy1_not' hy1_all)
      · obtain ⟨-, -, i, j, hi1, hij, hjn1, hy1_iff, hy2_iff⟩ :=
          hch.bridge_length_three_of_isInducedPath hp (by omega) hq hq3 hy1_in hy2_in
        have hy12 : G.Adj y₁ y₂ := q.adj_getVert_succ (by omega)
        obtain ⟨_, hrL, hrL_len, hy1_not_rL, hy1_fan_rL, -⟩ :=
          left_bridge_walk_isInducedPath_and_fan hp hij hjn1 hy1_in hy2_in hy12 hy1_iff hy2_iff
        obtain ⟨_, hrR, hrR_len, hy2_not_rR, hy2_fan_rR, -⟩ :=
          right_bridge_walk_isInducedPath_and_fan hp hi1 hij hjn1 hy1_in hy2_in hy12 hy1_iff hy2_iff
        obtain ⟨-, -, hy2_r, hy1_r⟩ := reverse_bridge_iffs hi1 hij hjn1 hy1_iff hy2_iff
        have hi_le2 : i ≤ 2 := by
          by_contra! hi3
          exact (hgem (n := i + 1) (by omega)).false
            (gemGraphEmbeddingOfFan hrL hrL_len hy1_not_rL hy1_fan_rL)
        have hj_ge : p.length - 2 ≤ j := by
          by_contra! hj_lt
          exact (hgem (n := p.length - j + 1) (by omega)).false
            (gemGraphEmbeddingOfFan hrR hrR_len hy2_not_rR hy2_fan_rR)
        have hj_le3 : j ≤ 3 := by
          by_contra! hj4
          obtain ⟨g⟩ := nonempty_gemGraph_of_prefix_fan hp (k := j) (by omega) hy1_in
            fun r hr ↦ (hy1_iff r (by omega)).mpr hr
          exact (hgem hj4).false g
        have hni_le3 : p.length - i ≤ 3 := by
          by_contra! hni4
          obtain ⟨g⟩ := nonempty_gemGraph_of_prefix_fan hp.reverse (k := p.length - i)
            (by simp) (by rwa [Walk.support_reverse, List.mem_reverse])
            fun s hs ↦ (hy2_r s (by simp; omega)).mpr hs
          exact (hgem hni4).false g
        obtain ⟨r, rfl, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
        by_cases hr2 : r ≤ 2
        · obtain ⟨P₁, hP₁, hP₁_len, hP₁_supp⟩ :=
            exists_left_shortcut_walk hp (i := i) (by omega) hy2_in hy2_iff
          exact Nat.find_min hex (m := 4) (by omega)
            ⟨x₀, xₙ, hs₀, hsₙ, P₁, hP₁, by omega, hP₁_supp r (by omega)⟩
        · obtain ⟨Q₂, hQ₂, hQ₂_len, hQ₂_supp⟩ :=
            exists_left_shortcut_walk hp.reverse (i := p.length - j) (by simp; omega)
              (by rwa [Walk.support_reverse, List.mem_reverse]) hy1_r
          have hmem_rev : p.getVert r ∈ Q₂.reverse.support := by
            rw [Walk.support_reverse, List.mem_reverse]
            have hget : p.reverse.getVert (p.length - r) = p.getVert r := by
              rw [Walk.getVert_reverse, show p.length - (p.length - r) = r by omega]
            exact hget ▸ hQ₂_supp (p.length - r) (by omega)
          exact Nat.find_min hex (m := 4) (by omega)
            ⟨x₀, xₙ, hs₀, hsₙ, Q₂.reverse, hQ₂.reverse, by simp [hQ₂_len]; omega, hmem_rev⟩

/-- In a finite connected chordal simple graph `G` with `G.diam ≤ 3`, if `S` is an $l^3$-convex
subset whose induced subgraph `G.induce S` contains no induced `n`-gem for any `4 ≤ n`, then every
vertex `x : ↥S` lies on an induced path in `G.induce S` of length at most `4` between two
simplicial vertices of `G.induce S`. -/
theorem IsLkConvex.exists_isInducedPath_length_le_four_of_isEmpty_gemGraph [Finite V]
    (hconn : G.Connected) (hch : G.IsChordal) (hdiam : G.diam ≤ 3) {S : Set V}
    (hS : G.IsLkConvex 3 S) (hgem : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (gemGraph n ↪g G.induce S))
    (x : ↥S) :
    ∃ s₁ s₂ : ↥S, (G.induce S).IsSimplicial s₁ ∧ (G.induce S).IsSimplicial s₂ ∧
      ∃ p : (G.induce S).Walk s₁ s₂, p.IsInducedPath ∧ p.length ≤ 4 ∧ x ∈ p.support :=
  (hch.induce S).exists_isInducedPath_length_le_four_of_isEmpty_gemGraph
    (hS.connected_induce_of_diam_le hconn hdiam ⟨x.1, x.2⟩)
    (hS.diam_induce_le_three hconn hdiam) hgem x

private lemma mem_lkIterStep_succ_of_induce_walk {S W : Set V} {m : ℕ} {a b z : ↥S}
    {r : (G.induce S).Walk a b} (hr : r.IsInducedPath) (hlen : r.length ≤ 3)
    (ha : a.1 ∈ G.lkIterStep 3 m W) (hb : b.1 ∈ G.lkIterStep 3 m W) (hz : z ∈ r.support) :
    z.1 ∈ G.lkIterStep 3 (m + 1) W := by
  let rG := r.map (Embedding.induce S).toHom
  have hzG : z.1 ∈ rG.support := by rw [Walk.support_map]; exact List.mem_map_of_mem hz
  exact mem_lkStep_iff.mpr ⟨a.1, ha, b.1, hb,
    mem_lkInterval_of_isInducedPath (hr.map_embedding (Embedding.induce S))
      ((Walk.length_map _ _).trans_le hlen) hzG⟩

private lemma mem_lkIterStep_two_of_y1_mem {S W : Set V} (hHch : (G.induce S).IsChordal)
    {s₁ s₂ : ↥S} {p q : (G.induce S).Walk s₁ s₂} (hp : p.IsInducedPath) (hp4 : p.length = 4)
    (hq3 : q.length = 3) (hy1_in : q.getVert 1 ∈ p.support)
    (hs₁_1 : s₁.1 ∈ G.lkIterStep 3 1 W) (hs₂_1 : s₂.1 ∈ G.lkIterStep 3 1 W)
    (hy₁_1 : (q.getVert 1).1 ∈ G.lkIterStep 3 1 W) {z : ↥S} (hz : z ∈ p.support) :
    z.1 ∈ G.lkIterStep 3 2 W := by
  obtain ⟨hy1_eq, -, -⟩ := y1_mem_tail_fan hHch hp (by omega) hq3 hy1_in
  obtain ⟨r, rfl, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Walk.getVert_zero]; exact G.lkIterStep_mono_step (by omega) hs₁_1
  · have hseg_len : (walkSubseg p 1 p.length (by omega)).length ≤ 3 := by
      rw [walkSubseg_length p (by omega) le_rfl, hp4]
    exact mem_lkIterStep_succ_of_induce_walk (walkSubseg_isInducedPath hp (by omega)) hseg_len
      (hy1_eq ▸ hy₁_1) (by rw [Walk.getVert_length]; exact hs₂_1)
      (walkSubseg_mem_support_of_le p (by omega) (by omega) hr_le)

/-- In a finite connected chordal simple graph `G` with `G.diam ≤ 3`, if `S` is an $l^3$-convex
subset whose induced subgraph `G.induce S` contains no induced `n`-gem for any `4 ≤ n`, then every
vertex `x ∈ S` belongs to the third $l^3$-interval iterate `G.lkIterStep 3 3 (G.lkExt 3 S)` of the
$l^3$-extreme points of `S`. -/
theorem IsLkConvex.mem_lkIterStep_three_lkExt_of_isEmpty_gemGraph [Finite V]
    (hconn : G.Connected) (hch : G.IsChordal) (hdiam : G.diam ≤ 3) {S : Set V}
    (hS : G.IsLkConvex 3 S) (hgem : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (gemGraph n ↪g G.induce S))
    {x : V} (hx : x ∈ S) :
    x ∈ G.lkIterStep 3 3 (G.lkExt 3 S) := by
  let E : Set V := G.lkExt 3 S
  let H := G.induce S
  have hHch : H.IsChordal := hch.induce S
  have hHconn : H.Connected := hS.connected_induce_of_diam_le hconn hdiam ⟨x, hx⟩
  have hHdiam : H.diam ≤ 3 := hS.diam_induce_le_three hconn hdiam
  obtain ⟨s₁, s₂, hs₁, hs₂, p, hp, hplen, hxp⟩ :=
    hS.exists_isInducedPath_length_le_four_of_isEmpty_gemGraph hconn hch hdiam hgem ⟨x, hx⟩
  have hs₁_0 : s₁.1 ∈ G.lkIterStep 3 0 E :=
    (hS.mem_lkExt_iff_isSimplicial (by omega)).mpr ⟨s₁.2, hs₁⟩
  have hs₂_0 : s₂.1 ∈ G.lkIterStep 3 0 E :=
    (hS.mem_lkExt_iff_isSimplicial (by omega)).mpr ⟨s₂.2, hs₂⟩
  rcases Nat.lt_or_eq_of_le hplen with hlt | hp4
  · exact G.lkIterStep_mono_step (j₁ := 1) (j₂ := 3) (by omega)
      (mem_lkIterStep_succ_of_induce_walk hp (by omega) hs₁_0 hs₂_0 hxp)
  · have : Nonempty ↥S := ⟨⟨x, hx⟩⟩
    have hHediam : H.ediam ≠ ⊤ := H.connected_iff_ediam_ne_top.mp hHconn
    rcases exists_fan_or_length_three_of_dist_le_three hHch hp (by omega) (hHconn s₁ s₂)
        ((H.dist_le_diam hHediam).trans hHdiam) with ⟨u₄, hu_not, hu_all⟩ | ⟨q, hq, hq3⟩
    · exact ((hgem (n := 4) (by omega)).false (gemGraphEmbeddingOfFan hp hp4 hu_not hu_all)).elim
    · let y₁ := q.getVert 1
      let y₂ := q.getVert 2
      have hs₁_1 : s₁.1 ∈ G.lkIterStep 3 1 E := G.lkIterStep_mono_step (by omega) hs₁_0
      have hs₂_1 : s₂.1 ∈ G.lkIterStep 3 1 E := G.lkIterStep_mono_step (by omega) hs₂_0
      have hy₁_1 : y₁.1 ∈ G.lkIterStep 3 1 E :=
        mem_lkIterStep_succ_of_induce_walk hq (by omega) hs₁_0 hs₂_0 (q.getVert_mem_support 1)
      have hy₂_1 : y₂.1 ∈ G.lkIterStep 3 1 E :=
        mem_lkIterStep_succ_of_induce_walk hq (by omega) hs₁_0 hs₂_0 (q.getVert_mem_support 2)
      by_cases hy1_in : y₁ ∈ p.support
      · exact G.lkIterStep_mono_step (j₁ := 2) (j₂ := 3) (by omega)
          (mem_lkIterStep_two_of_y1_mem hHch hp hp4 hq3 hy1_in hs₁_1 hs₂_1 hy₁_1 hxp)
      · by_cases hy2_in : y₂ ∈ p.support
        · have hq_rev : q.reverse.getVert 1 ∈ p.reverse.support := by
            rw [Walk.getVert_reverse, hq3, Walk.support_reverse, List.mem_reverse]; exact hy2_in
          have hy2_rev_1 : (q.reverse.getVert 1).1 ∈ G.lkIterStep 3 1 E := by
            rw [Walk.getVert_reverse, hq3]; exact hy₂_1
          have hx_rev : ⟨x, hx⟩ ∈ p.reverse.support := by
            rwa [Walk.support_reverse, List.mem_reverse]
          exact G.lkIterStep_mono_step (j₁ := 2) (j₂ := 3) (by omega)
            (mem_lkIterStep_two_of_y1_mem hHch hp.reverse (by simpa using hp4) (by simpa using hq3)
              hq_rev hs₂_1 hs₁_1 hy2_rev_1 hx_rev)
        · obtain ⟨-, -, i, j, hi1, hij, hjn1, hy1_iff, hy2_iff⟩ :=
            hHch.bridge_length_three_of_isInducedPath hp (by omega) hq hq3 hy1_in hy2_in
          have hy12 : H.Adj y₁ y₂ := q.adj_getVert_succ (by omega)
          obtain ⟨rL, hrL, hrL_len, hy1_not_rL, hy1_fan_rL, hrL_supp⟩ :=
            left_bridge_walk_isInducedPath_and_fan hp hij hjn1 hy1_in hy2_in hy12 hy1_iff hy2_iff
          obtain ⟨rR, hrR, hrR_len, hy2_not_rR, hy2_fan_rR, hrR_supp⟩ :=
            right_bridge_walk_isInducedPath_and_fan hp hi1 hij hjn1 hy1_in hy2_in hy12 hy1_iff
              hy2_iff
          have hi_le2 : i ≤ 2 := by
            by_contra! hi3
            exact (hgem (n := i + 1) (by omega)).false
              (gemGraphEmbeddingOfFan hrL hrL_len hy1_not_rL hy1_fan_rL)
          have hj_ge2 : 2 ≤ j := by
            by_contra! hj_lt
            exact (hgem (n := p.length - j + 1) (by omega)).false
              (gemGraphEmbeddingOfFan hrR hrR_len hy2_not_rR hy2_fan_rR)
          have hrL_mem2 {t : ℕ} (ht : t ≤ i) : (p.getVert t).1 ∈ G.lkIterStep 3 2 E :=
            mem_lkIterStep_succ_of_induce_walk hrL (by omega) hs₁_1 hy₂_1 (hrL_supp t ht)
          have hrR_mem2 {t : ℕ} (hjt : j ≤ t) (ht : t ≤ p.length) :
              (p.getVert t).1 ∈ G.lkIterStep 3 2 E :=
            mem_lkIterStep_succ_of_induce_walk hrR (by omega) hs₂_1 hy₁_1 (hrR_supp t hjt ht)
          obtain ⟨r, hx_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
          have hx_val : (p.getVert r).1 = x := congrArg Subtype.val hx_eq
          rw [← hx_val]
          rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with
            rfl | rfl | rfl | rfl | rfl
          · exact G.lkIterStep_mono_step (j₁ := 2) (j₂ := 3) (by omega) (hrL_mem2 (Nat.zero_le i))
          · exact G.lkIterStep_mono_step (j₁ := 2) (j₂ := 3) (by omega) (hrL_mem2 hi1)
          · have hseg13_len : (walkSubseg p 1 3 (by omega)).length ≤ 3 := by
              rw [walkSubseg_length p (by omega) (by omega)]; omega
            exact mem_lkIterStep_succ_of_induce_walk (walkSubseg_isInducedPath hp (by omega))
              hseg13_len (hrL_mem2 hi1) (hrR_mem2 (by omega) (by omega))
              (walkSubseg_mem_support_of_le p (by omega) (by omega) (by omega))
          · exact G.lkIterStep_mono_step (j₁ := 2) (j₂ := 3) (by omega)
              (hrR_mem2 (by omega) (by omega))
          · exact G.lkIterStep_mono_step (j₁ := 2) (j₂ := 3) (by omega)
              (hrR_mem2 (by omega) (by omega))

/-- In a finite connected chordal simple graph `G` with `G.diam ≤ 3`, if `S` is an $l^3$-convex
subset whose induced subgraph `G.induce S` contains no induced `n`-gem for any `4 ≤ n`, then every
vertex `x ∈ S` is captured by `G.lkExt 3 S` under iterated $l^3$-intervals. -/
theorem IsLkConvex.isLkCaptured_lkExt_of_isEmpty_gemGraph [Finite V]
    (hconn : G.Connected) (hch : G.IsChordal) (hdiam : G.diam ≤ 3) {S : Set V}
    (hS : G.IsLkConvex 3 S) (hgem : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (gemGraph n ↪g G.induce S))
    {x : V} (hx : x ∈ S) :
    G.IsLkCaptured 3 (G.lkExt 3 S) x :=
  ⟨3, hS.mem_lkIterStep_three_lkExt_of_isEmpty_gemGraph hconn hch hdiam hgem hx⟩

end Claim1AndClaim2

/-! ### 5. Claim 3 and Theorem 2: Solved Gems and the $l^3$-Convex Geometry Characterization -/

section Claim3AndTheorem2

variable {V : Type*} {G : SimpleGraph V}

private lemma fan_support_subset {α : Type*} {H : SimpleGraph α} {T : Set α}
    (hT : H.IsLkConvex 3 T) {N : ℕ}
    (hgem : ∀ ⦃l : ℕ⦄, 4 ≤ l → l < N → ∀ g : gemGraph l ↪g H,
      g (some 0) ∈ T → g (some (Fin.last l)) ∈ T → Set.range g ⊆ T)
    {a b w : α} {R : H.Walk a b} (hR : R.IsInducedPath) (hRlt : R.length < N)
    (haT : a ∈ T) (hbT : b ∈ T) (hw_notMem : w ∉ R.support)
    (hw_adj : ∀ t ≤ R.length, H.Adj w (R.getVert t)) : ∀ z ∈ R.support, z ∈ T := by
  by_cases hle : R.length ≤ 3
  · exact isLkConvex_iff_forall_isInducedPath.mp hT haT hbT hR hle
  · push Not at hle
    let g := gemGraphEmbeddingOfFan hR rfl hw_notMem hw_adj
    have hsub := hgem hle hRlt g
      (by rw [gemGraphEmbeddingOfFan_some_zero]; exact haT)
      (by rw [gemGraphEmbeddingOfFan_some_last]; exact hbT)
    exact fun z hz ↦
      hsub ((mem_range_gemGraphEmbeddingOfFan_iff hR rfl hw_notMem hw_adj).mpr (.inr hz))

private lemma support_subset_of_y1_mem {α : Type*} {H : SimpleGraph α} (hH : H.IsChordal)
    {T : Set α} (hT : H.IsLkConvex 3 T) {u v : α} {P Q : H.Walk u v}
    (hP : P.IsInducedPath) (hPlen : 4 ≤ P.length) (huT : u ∈ T) (hvT : v ∈ T)
    (hQ : Q.IsInducedPath) (hQlen : Q.length = 3) (hy1_in : Q.getVert 1 ∈ P.support)
    (hgem : ∀ ⦃l : ℕ⦄, 4 ≤ l → l < P.length → ∀ g : gemGraph l ↪g H,
      g (some 0) ∈ T → g (some (Fin.last l)) ∈ T → Set.range g ⊆ T) :
    ∀ w ∈ P.support, w ∈ T := by
  obtain ⟨hy1_eq, hy2_not', hy2_all⟩ := y1_mem_tail_fan hH hP hPlen hQlen hy1_in
  have hy1_T : P.getVert 1 ∈ T :=
    hy1_eq ▸ isLkConvex_iff_forall_isInducedPath.mp hT huT hvT hQ (by omega) _
      (Q.getVert_mem_support 1)
  have hP'_lt : (walkSubseg P 1 P.length (by omega)).length < P.length := by
    rw [walkSubseg_length P (by omega) le_rfl]; omega
  have hP'_sub := fan_support_subset hT hgem (walkSubseg_isInducedPath hP (by omega)) hP'_lt
    hy1_T (by rw [Walk.getVert_length]; exact hvT) hy2_not' hy2_all
  intro w hw
  obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Walk.getVert_zero]; exact huT
  · exact hP'_sub _ (walkSubseg_mem_support_of_le P (by omega) (by omega) hr)

private lemma support_subset_of_i_eq_one {α : Type*} {H : SimpleGraph α} {T : Set α}
    (hT : H.IsLkConvex 3 T) {u v y : α} {P : H.Walk u v} (hP : P.IsInducedPath)
    (hPlen : 4 ≤ P.length) (huT : u ∈ T) (hvT : v ∈ T) (hyT : y ∈ T) (hy_not : y ∉ P.support)
    (hy_iff : ∀ r ≤ P.length, H.Adj y (P.getVert r) ↔ 1 ≤ r)
    (hgem : ∀ ⦃l : ℕ⦄, 4 ≤ l → l < P.length → ∀ g : gemGraph l ↪g H,
      g (some 0) ∈ T → g (some (Fin.last l)) ∈ T → Set.range g ⊆ T) :
    ∀ w ∈ P.support, w ∈ T := by
  have hx01 : H.Adj u (P.getVert 1) := by simpa using P.adj_getVert_succ (i := 0) (by omega)
  have hx1_y : H.Adj (P.getVert 1) y := ((hy_iff 1 (by omega)).mpr le_rfl).symm
  have hu_ne_y : u ≠ y := fun h ↦ hy_not (by rw [← h]; exact P.start_mem_support)
  have hnadj_u_y : ¬ H.Adj u y := fun h ↦ by
    have : 1 ≤ 0 := (hy_iff 0 (Nat.zero_le _)).mp (by rw [Walk.getVert_zero]; exact h.symm); omega
  let w2 : H.Walk u y := Walk.cons hx01 (Walk.cons hx1_y .nil)
  have hw2 : w2.IsInducedPath :=
    (Walk.isInducedPath_cons_cons_nil_iff hx01 hx1_y).mpr ⟨hu_ne_y, hnadj_u_y⟩
  have hx1_T : P.getVert 1 ∈ T :=
    isLkConvex_iff_forall_isInducedPath.mp hT huT hyT hw2 (by simp [w2])
      (P.getVert 1) (by simp [w2])
  let P' := walkSubseg P 1 P.length (by omega)
  have hP'_lt : P'.length < P.length := by rw [walkSubseg_length P (by omega) le_rfl]; omega
  have hy_all (t : ℕ) (ht : t ≤ P'.length) : H.Adj y (P'.getVert t) := by
    rw [walkSubseg_length P (by omega) le_rfl] at ht; rw [walkSubseg_getVert P (by omega) ht]
    exact (hy_iff (1 + t) (by omega)).mpr (by omega)
  have hP'_sub := fan_support_subset hT hgem (walkSubseg_isInducedPath hP (by omega)) hP'_lt
    hx1_T (by rw [Walk.getVert_length]; exact hvT)
    (fun hm ↦ hy_not (walkSubseg_support_subset P (by omega) hm)) hy_all
  intro w hw
  obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Walk.getVert_zero]; exact huT
  · exact hP'_sub _ (walkSubseg_mem_support_of_le P (by omega) (by omega) hr)

private lemma support_subset_of_length_three_bridge {α : Type*} {H : SimpleGraph α}
    (hH : H.IsChordal) {T : Set α} (hT : H.IsLkConvex 3 T) {u v : α}
    {P Q : H.Walk u v} (hP : P.IsInducedPath) (hPlen : 4 ≤ P.length)
    (huT : u ∈ T) (hvT : v ∈ T) (hQ : Q.IsInducedPath) (hQlen : Q.length = 3)
    (hgem : ∀ ⦃l : ℕ⦄, 4 ≤ l → l < P.length → ∀ g : gemGraph l ↪g H,
      g (some 0) ∈ T → g (some (Fin.last l)) ∈ T → Set.range g ⊆ T) :
    ∀ w ∈ P.support, w ∈ T := by
  by_cases hy1_in : Q.getVert 1 ∈ P.support
  · exact support_subset_of_y1_mem hH hT hP hPlen huT hvT hQ hQlen hy1_in hgem
  · by_cases hy2_in : Q.getVert 2 ∈ P.support
    · have hq_rev : Q.reverse.getVert 1 ∈ P.reverse.support := by
        rw [Walk.getVert_reverse, hQlen, Walk.support_reverse, List.mem_reverse]; exact hy2_in
      have hrev := support_subset_of_y1_mem hH hT hP.reverse (by simpa using hPlen) hvT huT
        hQ.reverse (by simpa using hQlen) hq_rev (by simpa using hgem)
      exact fun w hw ↦ hrev w (by rwa [Walk.support_reverse, List.mem_reverse])
    · let y₁ := Q.getVert 1
      let y₂ := Q.getVert 2
      have hy1_T : y₁ ∈ T :=
        isLkConvex_iff_forall_isInducedPath.mp hT huT hvT hQ (by omega) y₁ (Q.getVert_mem_support 1)
      have hy2_T : y₂ ∈ T :=
        isLkConvex_iff_forall_isInducedPath.mp hT huT hvT hQ (by omega) y₂ (Q.getVert_mem_support 2)
      obtain ⟨-, -, i, j, hi1, hij, hjn1, hy1_iff, hy2_iff⟩ :=
        hH.bridge_length_three_of_isInducedPath hP (by omega) hQ hQlen hy1_in hy2_in
      by_cases hi_eq1 : i = 1
      · exact support_subset_of_i_eq_one hT hP hPlen huT hvT hy2_T hy2_in (hi_eq1 ▸ hy2_iff) hgem
      · by_cases hj_eq : j = P.length - 1
        · obtain ⟨-, -, -, hy1_r⟩ := reverse_bridge_iffs hi1 hij hjn1 hy1_iff hy2_iff
          have hrev := support_subset_of_i_eq_one hT hP.reverse (by simpa using hPlen) hvT huT
            hy1_T (by rwa [Walk.support_reverse, List.mem_reverse])
            (by simpa [hj_eq, show P.length - (P.length - 1) = 1 by omega] using hy1_r)
            (by simpa using hgem)
          exact fun w hw ↦ hrev w (by rwa [Walk.support_reverse, List.mem_reverse])
        · have hy12 : H.Adj y₁ y₂ := Q.adj_getVert_succ (by omega)
          obtain ⟨rL, hrL, hrL_len, hy1_not_rL, hy1_fan_rL, hrL_supp⟩ :=
            left_bridge_walk_isInducedPath_and_fan hP hij hjn1 hy1_in hy2_in hy12 hy1_iff hy2_iff
          obtain ⟨rR, hrR, hrR_len, hy2_not_rR, hy2_fan_rR, hrR_supp⟩ :=
            right_bridge_walk_isInducedPath_and_fan hP hi1 hij hjn1 hy1_in hy2_in hy12 hy1_iff
              hy2_iff
          have hL_sub := fan_support_subset hT hgem hrL (by omega) huT hy2_T hy1_not_rL hy1_fan_rL
          have hR_sub := fan_support_subset hT hgem hrR (by omega) hvT hy1_T hy2_not_rR hy2_fan_rR
          let rM := walkSubseg P i j hij
          have hrM_lt : rM.length < P.length := by rw [walkSubseg_length P hij (by omega)]; omega
          have hy1_fan_rM (t : ℕ) (ht : t ≤ rM.length) : H.Adj y₁ (rM.getVert t) := by
            rw [walkSubseg_length P hij (by omega)] at ht; rw [walkSubseg_getVert P hij ht]
            exact (hy1_iff (i + t) (by omega)).mpr (by omega)
          have hM_sub := fan_support_subset hT hgem (walkSubseg_isInducedPath hP hij) hrM_lt
            (hL_sub _ (hrL_supp i le_rfl)) (hR_sub _ (hrR_supp j le_rfl (by omega)))
            (fun hm ↦ hy1_in (walkSubseg_support_subset P hij hm)) hy1_fan_rM
          intro w hw
          obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hw
          by_cases hri : r ≤ i
          · exact hL_sub _ (hrL_supp r hri)
          · by_cases hrj : r ≤ j
            · exact hM_sub _ (walkSubseg_mem_support_of_le P hij (by omega) hrj)
            · exact hR_sub _ (hrR_supp r (by omega) hr)

/-- In any chordal simple graph `G` (on an arbitrary vertex type `V`) in which every induced `m`-gem
(`4 ≤ m`) is solved, if `T` is $l^3$-convex and contains the two simplicial spine endpoints
`f (some 0)` and `f (some (Fin.last n))` of an induced `n`-gem `f : gemGraph n ↪g G` (`4 ≤ n`),
then `Set.range f ⊆ T`. -/
theorem IsChordal.range_gemGraph_subset_of_isLkConvex (hch : G.IsChordal)
    (hsol : ∀ ⦃m : ℕ⦄, 4 ≤ m → ∀ g : gemGraph m ↪g G, G.IsSolvedGem g) {T : Set V}
    (hT : G.IsLkConvex 3 T) {n : ℕ} (hn : 4 ≤ n) (f : gemGraph n ↪g G)
    (h0 : f (some 0) ∈ T) (hl : f (some (Fin.last n)) ∈ T) : Set.range f ⊆ T := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨Q, hQ, hQlen, -⟩ := isSolvedGem_iff.mp (hsol hn f)
    let P := gemGraphSpineWalk f
    have hP : P.IsInducedPath := isInducedPath_gemGraphSpineWalk f
    have hPlen : P.length = n := length_gemGraphSpineWalk f
    have hPsupp : ∀ w ∈ P.support, w ∈ T :=
      support_subset_of_length_three_bridge hch hT hP (by omega) h0 hl hQ hQlen
        fun l hl4 hlt g hg0 hgl ↦ ih l (hPlen ▸ hlt) hl4 g hg0 hgl
    rintro _ ⟨(_ | k), rfl⟩
    · have hadj0 : G.Adj (f (some 0)) (f none) := f.map_adj_iff.mpr (gemGraph_adj_some_none n 0)
      have hadjn : G.Adj (f none) (f (some (Fin.last n))) :=
        f.map_adj_iff.mpr (gemGraph_adj_none_some n (Fin.last n))
      have hne0n : f (some 0) ≠ f (some (Fin.last n)) :=
        f.injective.ne (by simp [Fin.ext_iff]; omega)
      have hnadj0n : ¬ G.Adj (f (some 0)) (f (some (Fin.last n))) := fun hadj ↦ by
        have hg := (gemGraph_adj_some_some n 0 (Fin.last n)).mp (f.map_adj_iff.mp hadj)
        rw [pathGraph_adj] at hg; simp only [Fin.val_zero, Fin.val_last] at hg; omega
      let wApex : G.Walk (f (some 0)) (f (some (Fin.last n))) :=
        Walk.cons hadj0 (Walk.cons hadjn .nil)
      have hwApex : wApex.IsInducedPath :=
        (Walk.isInducedPath_cons_cons_nil_iff hadj0 hadjn).mpr ⟨hne0n, hnadj0n⟩
      exact isLkConvex_iff_forall_isInducedPath.mp hT h0 hl hwApex (by simp [wApex])
        (f none) (by simp [wApex])
    · exact getVert_gemGraphSpineWalk_fin f k ▸ hPsupp _ (P.getVert_mem_support k.val)

/-- In any chordal simple graph `G` in which every induced `m`-gem (`4 ≤ m`) is solved, if `W`
captures the two simplicial spine endpoints `f (some 0)` and `f (some (Fin.last n))` of an induced
`n`-gem `f : gemGraph n ↪g G` (`4 ≤ n`) under iterated $l^3$-intervals, then `W` captures every
vertex `f u` of the gem. -/
theorem IsChordal.isLkCaptured_of_gemGraph (hch : G.IsChordal)
    (hsol : ∀ ⦃m : ℕ⦄, 4 ≤ m → ∀ g : gemGraph m ↪g G, G.IsSolvedGem g) {W : Set V} {n : ℕ}
    (hn : 4 ≤ n) (f : gemGraph n ↪g G) (h0 : G.IsLkCaptured 3 W (f (some 0)))
    (hl : G.IsLkCaptured 3 W (f (some (Fin.last n)))) (u : Option (Fin (n + 1))) :
    G.IsLkCaptured 3 W (f u) := by
  rw [isLkCaptured_iff_mem_lkHull] at h0 hl ⊢
  exact hch.range_gemGraph_subset_of_isLkConvex hsol (G.isLkConvex_lkHull 3 W) hn f h0 hl ⟨u, rfl⟩

/-- In a chordal simple graph `G` in which every induced `m`-gem (`4 ≤ m`) is solved, if `S` is an
$l^3$-convex subset and `f : gemGraph n ↪g G.induce S` (`4 ≤ n`) is an induced `n`-gem in
`G.induce S` whose simplicial spine endpoints are captured in `G.induce S` by
`(G.induce S).lkExt 3 Set.univ`, then every vertex `f u` of `f` is captured in `G.induce S` by
`(G.induce S).lkExt 3 Set.univ`. -/
theorem IsLkConvex.induce_isLkCaptured_lkExt_of_gemGraph (hch : G.IsChordal)
    (hsol : ∀ ⦃m : ℕ⦄, 4 ≤ m → ∀ g : gemGraph m ↪g G, G.IsSolvedGem g) {S : Set V}
    (hS : G.IsLkConvex 3 S) {n : ℕ} (hn : 4 ≤ n) (f : gemGraph n ↪g G.induce S)
    (h0 : (G.induce S).IsLkCaptured 3 ((G.induce S).lkExt 3 Set.univ) (f (some 0)))
    (hl : (G.induce S).IsLkCaptured 3 ((G.induce S).lkExt 3 Set.univ) (f (some (Fin.last n))))
    (u : Option (Fin (n + 1))) :
    (G.induce S).IsLkCaptured 3 ((G.induce S).lkExt 3 Set.univ) (f u) :=
  (hch.induce S).isLkCaptured_of_gemGraph
    (fun _ hm g ↦ (hS.isSolvedGem_induce_iff g).mpr (hsol hm ((Embedding.induce S).comp g)))
    hn f h0 hl u

/-- On a finite vertex type `V`, if `G` is chordal, every reachable pair of vertices in `G` has
distance at most `3`, and every induced `n`-gem (`4 ≤ n`) in `G` is solved, then `G` is an
$l^3$-convex geometry. -/
theorem IsChordal.isLkConvexGeometry_three_of_dist_le [Finite V] (hch : G.IsChordal)
    (hdist : ∀ ⦃u v : V⦄, G.Reachable u v → G.dist u v ≤ 3)
    (hsol : ∀ ⦃n : ℕ⦄, 4 ≤ n → ∀ f : gemGraph n ↪g G, G.IsSolvedGem f) :
    G.IsLkConvexGeometry 3 := by
  rw [isLkConvexGeometry_iff]; intro S hS
  refine Set.Subset.antisymm (G.lkHull_min (G.lkExt_subset 3 S) hS) fun x hx ↦ ?_
  let T : Set V := G.lkHull 3 (G.lkExt 3 S)
  have hT : G.IsLkConvex 3 T := G.isLkConvex_lkHull 3 (G.lkExt 3 S)
  obtain ⟨s₁, s₂, hs₁, hs₂, p₀, hp₀, hx₀⟩ :=
    (hch.induce S).exists_isInducedPath_between_isSimplicial ⟨x, hx⟩
  have hs₁_T : s₁.1 ∈ T :=
    G.subset_lkHull 3 (G.lkExt 3 S) ((hS.mem_lkExt_iff_isSimplicial (by omega)).mpr ⟨s₁.2, hs₁⟩)
  have hs₂_T : s₂.1 ∈ T :=
    G.subset_lkHull 3 (G.lkExt 3 S) ((hS.mem_lkExt_iff_isSimplicial (by omega)).mpr ⟨s₂.2, hs₂⟩)
  let P := p₀.map (Embedding.induce S).toHom
  have hP : P.IsInducedPath := hp₀.map_embedding (Embedding.induce S)
  have hxP : x ∈ P.support := by rw [Walk.support_map, List.mem_map]; exact ⟨⟨x, hx⟩, hx₀, rfl⟩
  by_cases hPlen : P.length ≤ 3
  · exact isLkConvex_iff_forall_isInducedPath.mp hT hs₁_T hs₂_T hP hPlen x hxP
  · push Not at hPlen
    rcases exists_fan_or_length_three_of_dist_le_three hch hP hPlen ⟨P⟩ (hdist ⟨P⟩) with
      ⟨uₙ, hu_not, hu_all⟩ | ⟨Q, hQ, hQ3⟩
    · let f := gemGraphEmbeddingOfFan hP rfl hu_not hu_all
      have hsub := hch.range_gemGraph_subset_of_isLkConvex hsol hT hPlen f
        (by rw [gemGraphEmbeddingOfFan_some_zero]; exact hs₁_T)
        (by rw [gemGraphEmbeddingOfFan_some_last]; exact hs₂_T)
      exact hsub ((mem_range_gemGraphEmbeddingOfFan_iff hP rfl hu_not hu_all).mpr (.inr hxP))
    · exact support_subset_of_length_three_bridge hch hT hP hPlen hs₁_T hs₂_T hQ hQ3
        (fun _ hl _ g hg0 hgl ↦ hch.range_gemGraph_subset_of_isLkConvex hsol hT hl g hg0 hgl)
        x hxP

/-- In a finite connected chordal simple graph `G` with `G.diam ≤ 3`, if every induced `n`-gem
(`4 ≤ n`) in `G` is solved, then `G` is an $l^3$-convex geometry. -/
theorem IsChordal.isLkConvexGeometry_three [Finite V] (hconn : G.Connected) (hch : G.IsChordal)
    (hdiam : G.diam ≤ 3)
    (hsol : ∀ ⦃n : ℕ⦄, 4 ≤ n → ∀ f : gemGraph n ↪g G, G.IsSolvedGem f) :
    G.IsLkConvexGeometry 3 := by
  have : Nonempty V := hconn.nonempty
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  exact hch.isLkConvexGeometry_three_of_dist_le
    (fun _ _ _ ↦ (G.dist_le_diam hediam).trans hdiam) hsol

/-- Characterization of finite connected $l^3$-convex geometries: a finite connected simple graph
`G` is an $l^3$-convex geometry if and only if `G` is chordal, `G.diam ≤ 3`, and every induced
`n`-gem (`4 ≤ n`) in `G` is solved. -/
theorem isLkConvexGeometry_three_iff [Finite V] (hconn : G.Connected) :
    G.IsLkConvexGeometry 3 ↔
      G.IsChordal ∧ G.diam ≤ 3 ∧
        ∀ ⦃n : ℕ⦄, 4 ≤ n → ∀ f : gemGraph n ↪g G, G.IsSolvedGem f :=
  ⟨fun hG ↦ ⟨hG.isChordal (by omega), hG.diam_le (by omega) hconn,
      fun _ hn f ↦ hG.isSolvedGem hn f⟩,
    fun ⟨hch, hdiam, hsol⟩ ↦ hch.isLkConvexGeometry_three hconn hdiam hsol⟩

/-- Characterization of arbitrary finite $l^3$-convex geometries (without assuming connectivity):
a finite simple graph `G` is an $l^3$-convex geometry if and only if `G` is chordal, every reachable
pair of vertices in `G` has distance at most `3`, and every induced `n`-gem (`4 ≤ n`) in `G` is
solved. -/
theorem isLkConvexGeometry_three_iff_dist_le [Finite V] :
    G.IsLkConvexGeometry 3 ↔
      G.IsChordal ∧ (∀ ⦃u v : V⦄, G.Reachable u v → G.dist u v ≤ 3) ∧
        ∀ ⦃n : ℕ⦄, 4 ≤ n → ∀ f : gemGraph n ↪g G, G.IsSolvedGem f :=
  ⟨fun hG ↦ ⟨hG.isChordal (by omega), fun _ _ hr ↦ hG.dist_le (by omega) hr,
      fun _ hn f ↦ hG.isSolvedGem hn f⟩,
    fun ⟨hch, hdist, hsol⟩ ↦ hch.isLkConvexGeometry_three_of_dist_le hdist hsol⟩

end Claim3AndTheorem2

/-! ### 6. Hypothesis-Sharpness Witnesses -/

section WitnessesAndSharpness

private lemma pathGraph_val_le_add_length {m : ℕ} {a b : Fin m} (w : (pathGraph m).Walk a b) :
    b.val ≤ a.val + w.length := by
  induction w with
  | nil => exact le_rfl
  | cons h _ ih => rw [pathGraph_adj] at h; simp only [Walk.length_cons]; omega

private lemma not_pathGraph_triangle {m : ℕ} {a b c : Fin m} (h01 : (pathGraph m).Adj a b)
    (h12 : (pathGraph m).Adj b c) (h20 : (pathGraph m).Adj c a) : False := by
  rw [pathGraph_adj] at h01 h12 h20; omega

private lemma isEmpty_gemGraph_pathGraph {m n : ℕ} (hn : 1 ≤ n) :
    IsEmpty (gemGraph n ↪g pathGraph m) :=
  ⟨fun f ↦ not_pathGraph_triangle (f.map_adj_iff.mpr (gemGraph_adj_none_some n 0))
    (f.map_adj_iff.mpr ((gemGraph_adj_some_some n 0 ⟨1, by omega⟩).mpr
      (pathGraph_adj.mpr (.inl rfl))))
    (f.map_adj_iff.mpr (gemGraph_adj_some_none n ⟨1, by omega⟩))⟩

/-- Sharpness of `G.diam ≤ 3` in `SimpleGraph.isLkConvexGeometry_three_iff`: the `5`-vertex path
`pathGraph 5` is connected, chordal, and contains no induced `n`-gem for `4 ≤ n`, yet has
`diam = 4` and is not an $l^3$-convex geometry. -/
theorem not_isLkConvexGeometry_three_pathGraph_five :
    (pathGraph 5).Connected ∧ (pathGraph 5).IsChordal ∧
      (∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (gemGraph n ↪g pathGraph 5)) ∧
      (pathGraph 5).diam = 4 ∧ ¬ (pathGraph 5).IsLkConvexGeometry 3 := by
  have hconn : (pathGraph 5).Connected := connected_pathGraph_add_one 4
  have hdist_le (a b : Fin 5) : (pathGraph 5).dist a b ≤ 4 := by
    have step {x y : Fin 5} (hxy : x.val ≤ y.val) : (pathGraph 5).dist x y ≤ 4 := by
      have hd := dist_le (walkSubseg (Embedding.refl : pathGraph 5 ↪g pathGraph 5).toInducedPath
        x.val y.val hxy)
      rw [walkSubseg_length _ hxy (by rw [Embedding.length_toInducedPath]; omega),
        Embedding.getVert_toInducedPath_fin, Embedding.getVert_toInducedPath_fin] at hd
      exact (hd : (pathGraph 5).dist x y ≤ _).trans (by have := y.isLt; omega)
    exact (le_total a.val b.val).elim step fun hba ↦ by rw [dist_comm]; exact step hba
  have hediam : (pathGraph 5).ediam ≠ ⊤ := (pathGraph 5).connected_iff_ediam_ne_top.mp hconn
  obtain ⟨u, v, huv⟩ := (pathGraph 5).exists_dist_eq_diam
  obtain ⟨w04, hw04⟩ := (hconn 0 (Fin.last 4)).exists_walk_length_eq_dist
  have hdist04 : 4 ≤ (pathGraph 5).dist 0 (Fin.last 4) := by
    have h := pathGraph_val_le_add_length w04
    simp only [Fin.val_last, Fin.val_zero, Nat.zero_add, hw04] at h; exact h
  have hdiam : (pathGraph 5).diam = 4 :=
    le_antisymm (huv ▸ hdist_le u v) (hdist04.trans ((pathGraph 5).dist_le_diam hediam))
  refine ⟨hconn, (isAcyclic_pathGraph 5).isChordal,
    fun _ hn ↦ isEmpty_gemGraph_pathGraph (by omega), hdiam, fun hG ↦ ?_⟩
  have := hG.diam_le (by omega) hconn; omega

private lemma gemGraph_val_le_add_length_of_notMem_none {n : ℕ} {u v : Option (Fin (n + 1))}
    (w : (gemGraph n).Walk u v) (hnot : none ∉ w.support) :
    ∀ i j : Fin (n + 1), u = some i → v = some j → j.val ≤ i.val + w.length := by
  induction w with
  | nil => intro _ _ hi hj; cases Option.some.inj (hi.symm.trans hj); exact le_rfl
  | @cons _ y _ hadj w ih =>
    intro i j hi hj; subst hi; rw [Walk.support_cons, List.mem_cons, not_or] at hnot
    cases y with
    | none => exact (hnot.2 w.start_mem_support).elim
    | some k =>
      have hk := pathGraph_adj.mp ((gemGraph_adj_some_some n i k).mp hadj)
      have hrec := ih hnot.2 k j rfl hj; simp only [Walk.length_cons]; omega

/-- Sharpness of the solved-gem condition in `SimpleGraph.isLkConvexGeometry_three_iff`: the
`6`-vertex gem `gemGraph 4` is connected and chordal with `diam = 2`, yet its identity embedding is
unsolved and `gemGraph 4` is not an $l^3$-convex geometry. -/
theorem not_isLkConvexGeometry_three_gemGraph_four :
    (gemGraph 4).Connected ∧ (gemGraph 4).IsChordal ∧ (gemGraph 4).diam = 2 ∧
      ¬ (gemGraph 4).IsSolvedGem (Embedding.refl : gemGraph 4 ↪g gemGraph 4) ∧
      ¬ (gemGraph 4).IsLkConvexGeometry 3 := by
  have hconn : (gemGraph 4).Connected := connected_gemGraph 4
  have hu : (gemGraph 4).IsUniversal none := isUniversal_gemGraph_none 4
  have hnadj : ¬ (gemGraph 4).Adj (some 0) (some (Fin.last 4)) := by
    rw [gemGraph_adj_some_some, pathGraph_adj]; decide
  have hdist_le (a b : Option (Fin 5)) : (gemGraph 4).dist a b ≤ 2 := by
    by_cases ha : none = a
    · rw [← ha]; by_cases hb : none = b
      · rw [← hb, dist_self]; omega
      · exact (dist_le (hu hb).toWalk).trans (by rw [Adj.length_toWalk]; omega)
    · by_cases hb : none = b
      · rw [← hb]; exact (dist_le (hu ha).symm.toWalk).trans (by rw [Adj.length_toWalk]; omega)
      · exact dist_le (Walk.cons (hu ha).symm (Walk.cons (hu hb) .nil))
  obtain ⟨a, b, hab⟩ := (gemGraph 4).exists_dist_eq_diam
  have hdiam_le : (gemGraph 4).diam ≤ 2 := hab ▸ hdist_le a b
  have hne0 : (gemGraph 4).diam ≠ 0 :=
    (gemGraph 4).diam_ne_zero_of_ediam_ne_top ((gemGraph 4).connected_iff_ediam_ne_top.mp hconn)
  have hne1 : (gemGraph 4).diam ≠ 1 := mt (gemGraph 4).diam_eq_one.mp
    (ne_top_iff_exists_not_adj.mpr ⟨some 0, some (Fin.last 4), by decide, hnadj⟩)
  have hnot_sol : ¬ (gemGraph 4).IsSolvedGem (Embedding.refl : gemGraph 4 ↪g gemGraph 4) := by
    rintro ⟨q, -, hqlen, hnone⟩
    have hbound := gemGraph_val_le_add_length_of_notMem_none q hnone 0 (Fin.last 4) rfl rfl
    simp only [Fin.val_last, Fin.val_zero, Nat.zero_add, hqlen] at hbound; omega
  exact ⟨hconn, isChordal_gemGraph 4, by omega, hnot_sol,
    fun hG ↦ hnot_sol (hG.isSolvedGem (by omega) Embedding.refl)⟩

private lemma sum_pathGraph_val_le_add_length {m : ℕ} {H : SimpleGraph (Fin 1)}
    {u x : Fin m ⊕ Fin 1} (w : ((pathGraph m) ⊕g H).Walk u x) :
    ∀ a : Fin m, u = .inl a →
      (∀ b : Fin m, x = .inl b → b.val ≤ a.val + w.length) ∧ ∀ c : Fin 1, x ≠ .inr c := by
  induction w with
  | nil =>
    intro a hu; subst hu
    exact ⟨fun _ hb ↦ by cases Sum.inl.inj hb; exact le_rfl, fun _ h ↦ nomatch h⟩
  | @cons _ y _ hadj w ih =>
    intro a hu; subst hu; rcases y with a' | c
    · have haa' := pathGraph_adj.mp (sum_adj_inl.mp hadj)
      obtain ⟨ih1, ih2⟩ := ih a' rfl
      exact ⟨fun b hb ↦ (ih1 b hb).trans (by simp only [Walk.length_cons]; omega), ih2⟩
    · exact (not_adj_sum_inl_inr a c hadj).elim

/-- Sharpness of `G.Connected` in `SimpleGraph.isLkConvexGeometry_three_iff`: the disconnected
finite graph `(pathGraph 5) ⊕g (⊤ : SimpleGraph (Fin 1))` is chordal, contains no induced `n`-gem
for `4 ≤ n`, and has Mathlib `diam = 0 ≤ 3`, yet is not an $l^3$-convex geometry because its
`pathGraph 5` component contains reachable vertices at distance `4`. -/
theorem not_isLkConvexGeometry_three_sum_pathGraph_five :
    ¬ ((pathGraph 5) ⊕g (⊤ : SimpleGraph (Fin 1))).Connected ∧
      ((pathGraph 5) ⊕g (⊤ : SimpleGraph (Fin 1))).IsChordal ∧
      (∀ ⦃n : ℕ⦄, 4 ≤ n →
        IsEmpty (gemGraph n ↪g ((pathGraph 5) ⊕g (⊤ : SimpleGraph (Fin 1))))) ∧
      ((pathGraph 5) ⊕g (⊤ : SimpleGraph (Fin 1))).diam = 0 ∧
      ¬ ((pathGraph 5) ⊕g (⊤ : SimpleGraph (Fin 1))).IsLkConvexGeometry 3 := by
  let G₅ := (pathGraph 5) ⊕g (⊤ : SimpleGraph (Fin 1))
  have hnot_conn : ¬ G₅.Connected := fun hconn ↦
    let ⟨w⟩ := hconn (.inl 0) (.inr 0)
    (sum_pathGraph_val_le_add_length w 0 rfl).2 0 rfl
  have hnadj_inr (v : Fin 1) (z : Fin 5 ⊕ Fin 1) : ¬ G₅.Adj (.inr v) z := by
    rcases z with u | v'
    · exact fun h ↦ not_adj_sum_inl_inr u v h.symm
    · exact fun h ↦ (sum_adj_inr.mp h).ne (Subsingleton.elim v v')
  have hgem : ∀ ⦃n : ℕ⦄, 4 ≤ n → IsEmpty (gemGraph n ↪g G₅) := fun n hn ↦ ⟨fun f ↦ by
    let i₁ : Fin (n + 1) := ⟨1, by omega⟩
    have h01 : G₅.Adj (f none) (f (some 0)) := f.map_adj_iff.mpr (gemGraph_adj_none_some n 0)
    have h12 : G₅.Adj (f (some 0)) (f (some i₁)) :=
      f.map_adj_iff.mpr ((gemGraph_adj_some_some n 0 i₁).mpr (pathGraph_adj.mpr (.inl rfl)))
    have h20 : G₅.Adj (f (some i₁)) (f none) := f.map_adj_iff.mpr (gemGraph_adj_some_none n i₁)
    rcases ha : f none with a | v; swap; · exact hnadj_inr v _ (ha ▸ h01)
    rcases hb : f (some 0) with b | v; swap; · exact hnadj_inr v _ (hb ▸ h12)
    rcases hc : f (some i₁) with c | v; swap; · exact hnadj_inr v _ (hc ▸ h20)
    exact not_pathGraph_triangle (sum_adj_inl.mp (ha ▸ hb ▸ h01))
      (sum_adj_inl.mp (hb ▸ hc ▸ h12)) (sum_adj_inl.mp (hc ▸ ha ▸ h20))⟩
  refine ⟨hnot_conn, (isAcyclic_pathGraph 5).isChordal.sum isChordal_top, hgem,
    G₅.diam_eq_zero_of_not_connected hnot_conn, fun hG ↦ ?_⟩
  obtain ⟨w5⟩ := connected_pathGraph_add_one 4 0 (Fin.last 4)
  have hreach : G₅.Reachable (.inl 0) (.inl (Fin.last 4)) :=
    ⟨w5.map (Embedding.sumInl : pathGraph 5 ↪g G₅).toHom⟩
  obtain ⟨wMin, hwMin⟩ := hreach.exists_walk_length_eq_dist
  have hdist4 : 4 ≤ G₅.dist (.inl 0) (.inl (Fin.last 4)) := by
    have h := (sum_pathGraph_val_le_add_length wMin 0 rfl).1 (Fin.last 4) rfl
    simp only [Fin.val_last, Fin.val_zero, Nat.zero_add, hwMin] at h; exact h
  have hle3 : G₅.dist (.inl 0) (.inl (Fin.last 4)) ≤ 3 := hG.dist_le (by omega) hreach
  omega

end WitnessesAndSharpness

end SimpleGraph
