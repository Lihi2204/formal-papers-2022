module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harigovind V R, Pramod P Nair, "On The
   Diameter of Pancake Graphs", arXiv:2204.08184, https://arxiv.org/abs/2204.08184. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08184.SpanningTrees

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Diameter-Bounding Method, Shortest-Path Trees, and Construction of `M` (`Erratum 2`)

Formalizes the Proposed Method and Theoretical Validity sections of Harigovind V R and Pramod P
Nair, *On The Diameter of Pancake Graphs* (`arXiv:2204.08184v1`, `Harigovind.tex` lines 121--154),
together with Erratum 2 on the `Construction of M` (`Harigovind.tex` lines 133--148) and its
exact set-theoretic repairs:

1. **Far vertex set `M` and shortest-path tree family (`Dijkstra` / BFS)**:
   defines `farVertexSet n = {u | (pancakeGraph (n - 1)).diam ≤ (pancakeGraph n).dist 1 u}`,
   proves nonemptiness (`farVertexSet_nonempty`), constructs exact shortest-path spanning trees
   `shortestPathTree G hG r` for any finite connected graph `G` (`isSpanningTree_shortestPathTree`,
   `dist_shortestPathTree_eq`, `exists_shortestPathTree`), and proves that the family
   `shortestPathTreeFamily n` rooted at `farVertexSet n` realizes all distances on
   `farVertexSet n` (`iInf_dist_shortestPathTreeFamily_eq`).
2. **Diameter bound `d_n` and Line 149 validity theorems**:
   defines `farSetDiam n` (`d_n`), verifies its agreement with both `shortestPathTreeFamily n` and
   any path-covering tree family on `farVertexSet n` via Proposition 2
   (`farSetDiam_eq_sSup_of_isPathCoveringOn`), establishes Equation (7)
   (`diam_pancakeGraph_le_add_farSetDiam`), proves that disconnectedness of the induced subgraph on
   `farVertexSet n` forces `diam(P_n) = diam(P_{n-1})`
   (`diam_pancakeGraph_eq_pred_of_induce_eq_bot`), and proves the induced longest-path upper bound
   (`diam_pancakeGraph_le_add_of_forall_induce_path_length_le`).
3. **Construction of `M` (`Erratum 2`) and sharp repairs**:
   formalizes both parenthesizations of Step 4 (`constructedMethodSetUnion` for `(S \ B) ∪ C` and
   `constructedMethodSetCompl` for `S \ (B ∪ C)`), proves that both fail to equal
   `farVertexSet 6` (`erratum2_construction_ne_farVertexSet_six`), and proves the two exact repairs
   valid for all `n : ℕ` (`farVertexSet_eq_compl_ball` and
   `farVertexSet_eq_compl_nonbacktrackWords`), followed by non-vacuity checks on `n = 2..6`.

## Main declarations

* `Papers.arxiv_2204_08184.farVertexSet`, `Papers.arxiv_2204_08184.farVertexSet_nonempty`.
* `Papers.arxiv_2204_08184.spParent`, `Papers.arxiv_2204_08184.spParent_spec`,
  `Papers.arxiv_2204_08184.shortestPathTree`,
  `Papers.arxiv_2204_08184.isSpanningTree_shortestPathTree`,
  `Papers.arxiv_2204_08184.dist_shortestPathTree_eq`,
  `Papers.arxiv_2204_08184.exists_shortestPathTree`,
  `Papers.arxiv_2204_08184.shortestPathTreeFamily`.
* `Papers.arxiv_2204_08184.farSetDiam`,
  `Papers.arxiv_2204_08184.farSetDiam_eq_sSup_shortestPathTreeFamily`,
  `Papers.arxiv_2204_08184.farSetDiam_eq_sSup_of_isPathCoveringOn`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_le_add_farSetDiam`.
* `Papers.arxiv_2204_08184.farInducedMaxPathLen`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_eq_pred_of_induce_eq_bot`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_le_add_of_forall_induce_path_length_le`,
  `Papers.arxiv_2204_08184.diam_pancakeGraph_le_add_farInducedMaxPathLen`.
* `Papers.arxiv_2204_08184.nbFlipWordsOfLen`,
  `Papers.arxiv_2204_08184.pathIntermediatesFrom`,
  `Papers.arxiv_2204_08184.pathEndpointsFrom`,
  `Papers.arxiv_2204_08184.methodStepSet`, `Papers.arxiv_2204_08184.methodLoop`,
  `Papers.arxiv_2204_08184.constructedMethodSetUnion`,
  `Papers.arxiv_2204_08184.constructedMethodSetCompl`,
  `Papers.arxiv_2204_08184.erratum2_union_witness`,
  `Papers.arxiv_2204_08184.erratum2_compl_witness`,
  `Papers.arxiv_2204_08184.erratum2_construction_ne_farVertexSet_six`,
  `Papers.arxiv_2204_08184.farVertexSet_eq_compl_ball`,
  `Papers.arxiv_2204_08184.farVertexSet_eq_compl_nonbacktrackWords`.
* `Papers.arxiv_2204_08184.nonvacuity_small_orders`,
  `Papers.arxiv_2204_08184.one_le_farInducedMaxPathLen_four`.

## Source correspondence

Corresponds to `Harigovind.tex` (`arXiv:2204.08184v1`):
* Proposed Method Steps 1--6 (lines 121--130): `farVertexSet`, `farInducedMaxPathLen`,
  `shortestPathTreeFamily`, `farSetDiam`, `farSetDiam_eq_sSup_of_isPathCoveringOn`,
  `diam_pancakeGraph_le_add_farSetDiam`.
* Construction of `M` Steps 1--12 (lines 133--148): `constructedMethodSetUnion`,
  `constructedMethodSetCompl`, `erratum2_construction_ne_farVertexSet_six`,
  `farVertexSet_eq_compl_ball`, `farVertexSet_eq_compl_nonbacktrackWords`.
* Theoretical Validity & Eq. (7) (lines 149--152): `diam_pancakeGraph_eq_pred_of_induce_eq_bot`,
  `diam_pancakeGraph_le_add_of_forall_induce_path_length_le`,
  `diam_pancakeGraph_le_add_farInducedMaxPathLen`, `diam_pancakeGraph_le_add_farSetDiam`.

## Formalization Notes

* **Erratum 2 (Construction of `M`, `Harigovind.tex` lines 133--148)**:
  On `n = 6` (`diam(P_5) = 5`, `q = 1`, `r = 0`), the step `S¹ = S_n \ B₁ ∪ C₁` yields neither
  reading of `farVertexSet 6`: `(S_6 \ B₁) ∪ C₁` includes `prefixRevProd 6 [2, 3, 2, 3, 2] = r₃`
  (distance `1 < 5`), whereas `S_6 \ (B₁ ∪ C₁)` excludes `prefixRevProd 6 [2, 3, 5, 3, 2]`
  (linear breakpoints `5 ≤ dist`, hence in `farVertexSet 6`). Both are repaired globally by
  `farVertexSet_eq_compl_ball` and `farVertexSet_eq_compl_nonbacktrackWords`.
-/

public section

namespace Papers.arxiv_2204_08184

open SimpleGraph Equiv.Perm

/-! ### 1. Far Vertex Set `M` and Shortest-Path Spanning Trees (`Dijkstra` / BFS) -/

section ShortestPathTrees

/-- The set `M` of permutations in `S_n` whose distance from the identity permutation `1` in
`pancakeGraph n` is at least `(pancakeGraph (n - 1)).diam`. -/
@[expose]
def farVertexSet (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {u : Equiv.Perm (Fin n) | (pancakeGraph (n - 1)).diam ≤ (pancakeGraph n).dist 1 u}

/-- Definitional expansion of `farVertexSet`. -/
theorem farVertexSet_def (n : ℕ) :
    farVertexSet n =
      {u : Equiv.Perm (Fin n) | (pancakeGraph (n - 1)).diam ≤ (pancakeGraph n).dist 1 u} := rfl

@[simp, grind =]
theorem mem_farVertexSet_iff {n : ℕ} {u : Equiv.Perm (Fin n)} :
    u ∈ farVertexSet n ↔ (pancakeGraph (n - 1)).diam ≤ (pancakeGraph n).dist 1 u := Iff.rfl

/-- `farVertexSet n` is nonempty for every `n : ℕ`. -/
theorem farVertexSet_nonempty (n : ℕ) : (farVertexSet n).Nonempty := by
  obtain ⟨u, hu⟩ := exists_dist_one_eq_diam_pancakeGraph n
  refine ⟨u, ?_⟩
  rw [mem_farVertexSet_iff, dist_comm, hu]
  exact diam_pancakeGraph_pred_le n

private lemma exists_dist_pred_neighbor {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (r v : V) (hv : v ≠ r) :
    ∃ u : V, G.Adj u v ∧ G.dist r u + 1 = G.dist r v := by
  obtain ⟨p, hp⟩ := (hG r v).exists_walk_length_eq_dist
  cases hrev : p.reverse with
  | nil =>
    exfalso
    have hlen : p.length = 0 := by
      rw [← Walk.length_reverse, hrev, Walk.length_nil]
    cases p with
    | nil => exact hv rfl
    | cons _ _ => simp at hlen
  | @cons _ u _ hvu q =>
    refine ⟨u, hvu.symm, ?_⟩
    have hq_len : q.length + 1 = G.dist r v := by
      have hrl : p.reverse.length = p.length := Walk.length_reverse p
      rw [hrev, Walk.length_cons] at hrl
      exact hrl.trans hp
    have hle_u : G.dist r u ≤ q.length := by
      rw [dist_comm]
      exact G.dist_le q
    have htri : G.dist r v ≤ G.dist r u + 1 := by
      have ht := hG.dist_triangle (u := r) (v := u) (w := v)
      rwa [dist_eq_one_iff_adj.mpr hvu.symm] at ht
    omega

/-- Chosen parent of `v` on a shortest path from `r` in a connected graph `G` (taking `r` to `r`,
and mapping `v ≠ r` to an adjacent neighbor at distance `G.dist r v - 1`). -/
noncomputable def spParent {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (r v : V) : V :=
  let _ : Decidable (v = r) := Classical.propDecidable _
  if hv : v = r then r else Classical.choose (exists_dist_pred_neighbor hG r v hv)

/-- At the root `r`, `spParent hG r r = r`. -/
@[simp]
theorem spParent_self {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    spParent hG r r = r := by
  classical
  simp [spParent]

/-- For every `v ≠ r`, `spParent hG r v` is adjacent to `v` in `G` and lies one step closer to
`r`. -/
theorem spParent_spec {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {r v : V} (hv : v ≠ r) :
    G.Adj (spParent hG r v) v ∧ G.dist r (spParent hG r v) + 1 = G.dist r v := by
  classical
  simpa [spParent, hv] using Classical.choose_spec (exists_dist_pred_neighbor hG r v hv)

/-- Shortest-path spanning tree (BFS/Dijkstra tree) rooted at `r` in a connected graph `G`,
connecting every `v ≠ r` to a predecessor `spParent hG r v` at distance `G.dist r v - 1`. -/
@[expose]
noncomputable def shortestPathTree {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (r : V) : G.Subgraph where
  verts := Set.univ
  Adj x y := (x ≠ r ∧ spParent hG r x = y) ∨ (y ≠ r ∧ spParent hG r y = x)
  adj_sub := by
    rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact (spParent_spec hG hx).1.symm
    · exact (spParent_spec hG hy).1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ or_comm.mp h⟩

/-- Definitional expansion of `shortestPathTree`. -/
theorem shortestPathTree_def {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (r : V) :
    shortestPathTree G hG r =
      { verts := Set.univ
        Adj := fun x y ↦ (x ≠ r ∧ spParent hG r x = y) ∨ (y ≠ r ∧ spParent hG r y = x)
        adj_sub := (shortestPathTree G hG r).adj_sub
        edge_vert := (shortestPathTree G hG r).edge_vert
        symm := (shortestPathTree G hG r).symm } := rfl

@[simp, grind =]
theorem shortestPathTree_verts {V : Type*} (G : SimpleGraph V) (hG : G.Connected) (r : V) :
    (shortestPathTree G hG r).verts = Set.univ := rfl

@[simp, grind =]
theorem shortestPathTree_adj {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (r x y : V) :
    (shortestPathTree G hG r).Adj x y ↔
      (x ≠ r ∧ spParent hG r x = y) ∨ (y ≠ r ∧ spParent hG r y = x) := Iff.rfl

private lemma shortestPathTree_dist_le_and_reachable {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (r : V) :
    ∀ (d : ℕ) (v : V), G.dist r v = d →
      (shortestPathTree G hG r).spanningCoe.Reachable r v ∧
        (shortestPathTree G hG r).spanningCoe.dist r v ≤ d := by
  intro d
  induction d with
  | zero =>
    intro v hv
    have hvr : v = r := ((hG.dist_eq_zero_iff).mp hv).symm
    subst v
    exact ⟨Reachable.refl r, by simp⟩
  | succ d ih =>
    intro v hv
    have hvne : v ≠ r := by
      rintro rfl
      simp at hv
    have hspec := spParent_spec hG hvne
    have hpd : G.dist r (spParent hG r v) = d := by omega
    obtain ⟨hreach, hle⟩ := ih (spParent hG r v) hpd
    have hadj : (shortestPathTree G hG r).spanningCoe.Adj (spParent hG r v) v :=
      Or.inr ⟨hvne, rfl⟩
    refine ⟨hreach.trans hadj.reachable, ?_⟩
    have htri := Reachable.dist_triangle_left hreach v
    have h1 : (shortestPathTree G hG r).spanningCoe.dist (spParent hG r v) v = 1 :=
      dist_eq_one_iff_adj.mpr hadj
    omega

private lemma shortestPathTree_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (r : V) :
    (shortestPathTree G hG r).spanningCoe.Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨r⟩ }
  have hu := (shortestPathTree_dist_le_and_reachable hG r (G.dist r u) u rfl).1
  have hv := (shortestPathTree_dist_le_and_reachable hG r (G.dist r v) v rfl).1
  exact hu.symm.trans hv

private lemma shortestPathTree_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (r : V) :
    (shortestPathTree G hG r).spanningCoe.IsAcyclic := by
  classical
  intro x c hc
  let S : Finset V := c.support.toFinset
  have hS : S.Nonempty := ⟨x, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨z, hzS, hmax⟩ := Finset.exists_max_image S (fun w ↦ G.dist r w) hS
  have hz : z ∈ c.support := List.mem_toFinset.mp hzS
  let c' := c.rotate z hz
  have hc' : c'.IsCycle := hc.rotate hz
  let a := c'.snd
  let b := c'.penultimate
  have hne : a ≠ b := hc'.snd_ne_penultimate
  have hadj_a : (shortestPathTree G hG r).spanningCoe.Adj z a := c'.adj_snd hc'.not_nil
  have hadj_b : (shortestPathTree G hG r).spanningCoe.Adj z b :=
    (c'.adj_penultimate hc'.not_nil).symm
  have ha_mem : a ∈ c.support := by
    rw [← Walk.mem_support_rotate_iff c z hz]
    exact List.mem_of_mem_tail (Walk.snd_mem_tail_support hc'.not_nil)
  have hb_mem : b ∈ c.support := by
    rw [← Walk.mem_support_rotate_iff c z hz]
    exact Walk.getVert_mem_support c' (c'.length - 1)
  have hle_a : G.dist r a ≤ G.dist r z := hmax a (List.mem_toFinset.mpr ha_mem)
  have hle_b : G.dist r b ≤ G.dist r z := hmax b (List.mem_toFinset.mpr hb_mem)
  have hparent_of (y : V) (hadj : (shortestPathTree G hG r).spanningCoe.Adj z y)
      (hle : G.dist r y ≤ G.dist r z) : spParent hG r z = y := by
    rcases hadj with ⟨_, rfl⟩ | ⟨hy, rfl⟩
    · rfl
    · have hspec := spParent_spec hG hy
      omega
  exact hne ((hparent_of a hadj_a hle_a).symm.trans (hparent_of b hadj_b hle_b))

/-- `shortestPathTree G hG r` is a spanning tree of `G`. -/
theorem isSpanningTree_shortestPathTree {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (r : V) :
    IsSpanningTree (shortestPathTree G hG r) := by
  have hspan : (shortestPathTree G hG r).IsSpanning := Set.mem_univ
  refine ⟨hspan, ?_⟩
  exact ((shortestPathTree G hG r).spanningCoeEquivCoeOfSpanning hspan).isTree_iff.mp
    ⟨shortestPathTree_connected hG r, shortestPathTree_isAcyclic hG r⟩

/-- Distances from the root `r` in `shortestPathTree G hG r` equal distances from `r` in `G`. -/
theorem dist_shortestPathTree_eq {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (r v : V) :
    (shortestPathTree G hG r).spanningCoe.dist r v = G.dist r v := by
  refine le_antisymm (shortestPathTree_dist_le_and_reachable hG r (G.dist r v) v rfl).2 ?_
  exact (shortestPathTree_connected hG r r v).dist_anti (Subgraph.spanningCoe_le _)

/-- Every connected graph admits a shortest-path spanning tree rooted at any vertex `r`. -/
theorem exists_shortestPathTree {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (r : V) :
    ∃ T : G.Subgraph, IsSpanningTree T ∧ ∀ v : V, T.spanningCoe.dist r v = G.dist r v :=
  ⟨shortestPathTree G hG r, isSpanningTree_shortestPathTree hG r, dist_shortestPathTree_eq hG r⟩

/-- The family of shortest-path spanning trees of `pancakeGraph n` rooted at every vertex of
`farVertexSet n`. -/
@[expose]
noncomputable def shortestPathTreeFamily (n : ℕ) : Set (pancakeGraph n).Subgraph :=
  {T | ∃ r ∈ farVertexSet n, T = shortestPathTree (pancakeGraph n) (connected_pancakeGraph n) r}

/-- Definitional expansion of `shortestPathTreeFamily`. -/
theorem shortestPathTreeFamily_def (n : ℕ) :
    shortestPathTreeFamily n =
      {T | ∃ r ∈ farVertexSet n,
        T = shortestPathTree (pancakeGraph n) (connected_pancakeGraph n) r} := rfl

@[simp, grind =]
theorem mem_shortestPathTreeFamily_iff {n : ℕ} {T : (pancakeGraph n).Subgraph} :
    T ∈ shortestPathTreeFamily n ↔
      ∃ r ∈ farVertexSet n,
        T = shortestPathTree (pancakeGraph n) (connected_pancakeGraph n) r := Iff.rfl

/-- Every member of `shortestPathTreeFamily n` is a spanning tree of `pancakeGraph n`. -/
theorem isSpanningTree_mem_shortestPathTreeFamily {n : ℕ}
    {T : (pancakeGraph n).Subgraph} (hT : T ∈ shortestPathTreeFamily n) :
    IsSpanningTree T := by
  rcases hT with ⟨r, _, rfl⟩
  exact isSpanningTree_shortestPathTree (connected_pancakeGraph n) r

/-- Distance minimization over `shortestPathTreeFamily n` recovers `(pancakeGraph n).dist x y`
for all `x ∈ farVertexSet n` and `y ∈ S_n`. -/
theorem iInf_dist_shortestPathTreeFamily_eq (n : ℕ) {x : Equiv.Perm (Fin n)}
    (hx : x ∈ farVertexSet n) (y : Equiv.Perm (Fin n)) :
    sInf {d : ℕ | ∃ T ∈ shortestPathTreeFamily n, T.spanningCoe.dist x y = d} =
      (pancakeGraph n).dist x y := by
  let T₀ := shortestPathTree (pancakeGraph n) (connected_pancakeGraph n) x
  have hT₀ : T₀ ∈ shortestPathTreeFamily n := ⟨x, hx, rfl⟩
  have hdist₀ : T₀.spanningCoe.dist x y = (pancakeGraph n).dist x y :=
    dist_shortestPathTree_eq (connected_pancakeGraph n) x y
  apply le_antisymm
  · exact Nat.sInf_le ⟨T₀, hT₀, hdist₀⟩
  · refine le_csInf ⟨(pancakeGraph n).dist x y, T₀, hT₀, hdist₀⟩ ?_
    rintro d ⟨T, hT, rfl⟩
    exact ((isSpanningTree_mem_shortestPathTreeFamily hT).spanningCoe_isTree.connected
      x y).dist_anti (Subgraph.spanningCoe_le T)

end ShortestPathTrees

/-! ### 2. `d_n` (`farSetDiam`), Equation (7), and Line 149 Validity Theorems -/

section DiameterBoundAndLine149

private lemma geodesic_getVert_dist_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hgeo : p.length = G.dist u v) {k : ℕ} (hk : k ≤ p.length) :
    G.dist u (p.getVert k) = k ∧ G.dist (p.getVert k) v = p.length - k := by
  have h1 : G.dist u (p.getVert k) ≤ k := by
    calc
      G.dist u (p.getVert k) ≤ (p.take k).length := G.dist_le (p.take k)
      _ = k ⊓ p.length := Walk.take_length p k
      _ ≤ k := min_le_left _ _
  have h2 : G.dist (p.getVert k) v ≤ p.length - k := by
    simpa [Walk.drop_length] using G.dist_le (p.drop k)
  have htri : G.dist u v ≤ G.dist u (p.getVert k) + G.dist (p.getVert k) v :=
    (p.drop k).reachable.dist_triangle_right u
  omega

/-- The diameter `d_n` of the vertex subset `farVertexSet n` with respect to the ambient graph
metric `(pancakeGraph n).dist`. -/
@[expose]
noncomputable def farSetDiam (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ x ∈ farVertexSet n, ∃ y ∈ farVertexSet n, (pancakeGraph n).dist x y = d}

/-- Definitional expansion of `farSetDiam`. -/
theorem farSetDiam_def (n : ℕ) :
    farSetDiam n =
      sSup {d : ℕ | ∃ x ∈ farVertexSet n, ∃ y ∈ farVertexSet n, (pancakeGraph n).dist x y = d} :=
  rfl

/-- `farSetDiam n` equals the supremum over `x, y ∈ farVertexSet n` of the shortest-path-tree
minimum distances over `shortestPathTreeFamily n`. -/
theorem farSetDiam_eq_sSup_shortestPathTreeFamily (n : ℕ) :
    farSetDiam n =
      sSup {d : ℕ | ∃ x ∈ farVertexSet n, ∃ y ∈ farVertexSet n,
        sInf {k : ℕ | ∃ T ∈ shortestPathTreeFamily n, T.spanningCoe.dist x y = k} = d} := by
  rw [farSetDiam_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, iInf_dist_shortestPathTreeFamily_eq n hx y⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, (iInf_dist_shortestPathTreeFamily_eq n hx y).symm⟩

/-- For any path-covering collection `𝒮` on `farVertexSet n`, `farSetDiam n` equals the supremum of
`sInf {S.spanningCoe.dist x y | S ∈ 𝒮}` over `x, y ∈ farVertexSet n`. -/
theorem farSetDiam_eq_sSup_of_isPathCoveringOn {n : ℕ}
    {𝒮 : Set (pancakeGraph n).Subgraph}
    (hcov : IsPathCoveringOn (pancakeGraph n) (farVertexSet n) 𝒮) :
    farSetDiam n =
      sSup {d : ℕ | ∃ x ∈ farVertexSet n, ∃ y ∈ farVertexSet n,
        sInf {k : ℕ | ∃ S ∈ 𝒮, S.spanningCoe.dist x y = k} = d} := by
  rw [farSetDiam_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, iInf_dist_eq_dist_of_isPathCoveringOn hcov hx hy⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, (iInf_dist_eq_dist_of_isPathCoveringOn hcov hx hy).symm⟩

/-- Upper bound `(pancakeGraph n).diam ≤ (pancakeGraph (n - 1)).diam + farSetDiam n` for every
`n : ℕ`. -/
theorem diam_pancakeGraph_le_add_farSetDiam (n : ℕ) :
    (pancakeGraph n).diam ≤ (pancakeGraph (n - 1)).diam + farSetDiam n := by
  obtain ⟨w, hw_dist⟩ := exists_dist_one_eq_diam_pancakeGraph n
  rw [dist_comm] at hw_dist
  obtain ⟨p, hp_len⟩ := (connected_pancakeGraph n 1 w).exists_walk_length_eq_dist
  have hd_le : (pancakeGraph (n - 1)).diam ≤ p.length := by
    rw [hp_len, hw_dist]
    exact diam_pancakeGraph_pred_le n
  have hgeo := geodesic_getVert_dist_eq p hp_len hd_le
  set x := p.getVert (pancakeGraph (n - 1)).diam
  have hx_mem : x ∈ farVertexSet n := by
    rw [mem_farVertexSet_iff, hgeo.1]
  have hw_mem : w ∈ farVertexSet n := by
    rw [mem_farVertexSet_iff, hw_dist]
    exact diam_pancakeGraph_pred_le n
  have hbdd : BddAbove
      {d : ℕ | ∃ a ∈ farVertexSet n, ∃ b ∈ farVertexSet n, (pancakeGraph n).dist a b = d} := by
    refine ⟨(pancakeGraph n).diam, ?_⟩
    rintro d ⟨a, _, b, _, rfl⟩
    exact dist_le_diam (ediam_pancakeGraph_ne_top n)
  have hxw_le : (pancakeGraph n).dist x w ≤ farSetDiam n :=
    le_csSup hbdd ⟨x, hx_mem, w, hw_mem, rfl⟩
  omega

/-- If the induced subgraph of `pancakeGraph n` on `farVertexSet n` is edgeless (`⊥`), then
`(pancakeGraph n).diam = (pancakeGraph (n - 1)).diam`. -/
theorem diam_pancakeGraph_eq_pred_of_induce_eq_bot (n : ℕ)
    (hbot : (pancakeGraph n).induce (farVertexSet n) = ⊥) :
    (pancakeGraph n).diam = (pancakeGraph (n - 1)).diam := by
  have hge := diam_pancakeGraph_pred_le n
  by_contra hne
  have hlt : (pancakeGraph (n - 1)).diam < (pancakeGraph n).diam := by omega
  obtain ⟨w, hw_dist⟩ := exists_dist_one_eq_diam_pancakeGraph n
  rw [dist_comm] at hw_dist
  obtain ⟨p, hp_len⟩ := (connected_pancakeGraph n 1 w).exists_walk_length_eq_dist
  set d₀ := (pancakeGraph (n - 1)).diam
  have hd0 : d₀ + 1 ≤ p.length := by omega
  have h0 := geodesic_getVert_dist_eq p hp_len (by omega : d₀ ≤ p.length)
  have h1 := geodesic_getVert_dist_eq p hp_len hd0
  have hx_mem : p.getVert d₀ ∈ farVertexSet n := by rw [mem_farVertexSet_iff, h0.1]
  have hy_mem : p.getVert (d₀ + 1) ∈ farVertexSet n := by
    rw [mem_farVertexSet_iff, h1.1]; omega
  have hadj : (pancakeGraph n).Adj (p.getVert d₀) (p.getVert (d₀ + 1)) :=
    p.adj_getVert_succ hd0
  have hind : ((pancakeGraph n).induce (farVertexSet n)).Adj
      ⟨p.getVert d₀, hx_mem⟩ ⟨p.getVert (d₀ + 1), hy_mem⟩ :=
    induce_adj.mpr hadj
  rw [hbot] at hind
  exact hind

/-- If every simple path in the induced subgraph of `pancakeGraph n` on `farVertexSet n` has length
at most `L`, then `(pancakeGraph n).diam ≤ (pancakeGraph (n - 1)).diam + L`. -/
theorem diam_pancakeGraph_le_add_of_forall_induce_path_length_le (n L : ℕ)
    (hL : ∀ (a b : farVertexSet n)
      (q : ((pancakeGraph n).induce (farVertexSet n)).Walk a b), q.IsPath → q.length ≤ L) :
    (pancakeGraph n).diam ≤ (pancakeGraph (n - 1)).diam + L := by
  obtain ⟨w, hw_dist⟩ := exists_dist_one_eq_diam_pancakeGraph n
  rw [dist_comm] at hw_dist
  obtain ⟨p, hp_len⟩ := (connected_pancakeGraph n 1 w).exists_walk_length_eq_dist
  have hp_path : p.IsPath := p.isPath_of_length_eq_dist hp_len
  set d₀ := (pancakeGraph (n - 1)).diam
  have hd₀ : d₀ ≤ p.length := by
    rw [hp_len, hw_dist]
    exact diam_pancakeGraph_pred_le n
  let tail := p.drop d₀
  have htail_mem : ∀ z ∈ tail.support, z ∈ farVertexSet n := by
    intro z hz
    obtain ⟨t, htz, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    rw [Walk.drop_length] at ht
    rw [← htz, Walk.drop_getVert p d₀ t, mem_farVertexSet_iff,
      (geodesic_getVert_dist_eq p hp_len (by omega)).1]
    omega
  let q := tail.induce (farVertexSet n) htail_mem
  have htail_path : tail.IsPath := hp_path.drop d₀
  have hq_path : q.IsPath := by
    have hmap : q.map (Embedding.induce (farVertexSet n)).toHom = tail := Walk.map_induce tail _
    exact Walk.IsPath.of_map (hmap.symm ▸ htail_path)
  have hq_len : q.length = p.length - d₀ := by
    have hmap : q.map (Embedding.induce (farVertexSet n)).toHom = tail := Walk.map_induce tail _
    have h1 : q.length = tail.length := by
      have hml := congrArg Walk.length hmap
      rw [Walk.length_map] at hml
      exact hml
    exact h1.trans (Walk.drop_length p d₀)
  have hle := hL _ _ q hq_path
  omega

/-- The maximum length of a simple path in the induced subgraph
`(pancakeGraph n).induce (farVertexSet n)`. -/
@[expose]
noncomputable def farInducedMaxPathLen (n : ℕ) : ℕ :=
  sSup {l : ℕ | ∃ (a b : farVertexSet n)
    (q : ((pancakeGraph n).induce (farVertexSet n)).Walk a b), q.IsPath ∧ q.length = l}

/-- Definitional expansion of `farInducedMaxPathLen`. -/
theorem farInducedMaxPathLen_def (n : ℕ) :
    farInducedMaxPathLen n =
      sSup {l : ℕ | ∃ (a b : farVertexSet n)
        (q : ((pancakeGraph n).induce (farVertexSet n)).Walk a b), q.IsPath ∧ q.length = l} :=
  rfl

/-- Upper bound `(pancakeGraph n).diam ≤ (pancakeGraph (n - 1)).diam + farInducedMaxPathLen n`. -/
theorem diam_pancakeGraph_le_add_farInducedMaxPathLen (n : ℕ) :
    (pancakeGraph n).diam ≤ (pancakeGraph (n - 1)).diam + farInducedMaxPathLen n := by
  refine diam_pancakeGraph_le_add_of_forall_induce_path_length_le n (farInducedMaxPathLen n) ?_
  intro a b q hq
  refine le_csSup ?_ ⟨a, b, q, hq, rfl⟩
  refine ⟨Fintype.card (Equiv.Perm (Fin n)), ?_⟩
  rintro l ⟨x, y, r, hr, rfl⟩
  let emb := Embedding.induce (G := pancakeGraph n) (farVertexSet n)
  have hrmap : (r.map emb.toHom).IsPath := hr.map emb.injective
  have hnd := hrmap.support_nodup.length_le_card
  rw [Walk.length_support, Walk.length_map] at hnd
  omega

end DiameterBoundAndLine149

/-! ### 3. Construction of `M` (`Erratum 2`), Sharp Repairs, and Small-Order Non-Vacuity -/

section ConstructionOfMAndRepairs

/-- The set `F_k(n)` of all `k`-length non-backtracking flip words in `S_n`. -/
@[expose]
def nbFlipWordsOfLen (n k : ℕ) : Set (List ℕ) :=
  {L : List ℕ | IsFlipWord n L ∧ L.IsChain (· ≠ ·) ∧ L.length = k}

/-- Definitional expansion of `nbFlipWordsOfLen`. -/
theorem nbFlipWordsOfLen_def (n k : ℕ) :
    nbFlipWordsOfLen n k = {L : List ℕ | IsFlipWord n L ∧ L.IsChain (· ≠ ·) ∧ L.length = k} :=
  rfl

@[simp, grind =]
theorem mem_nbFlipWordsOfLen_iff {n k : ℕ} {L : List ℕ} :
    L ∈ nbFlipWordsOfLen n k ↔ IsFlipWord n L ∧ L.IsChain (· ≠ ·) ∧ L.length = k := Iff.rfl

/-- All intermediate vertices strictly before the endpoint along paths of length `k` from
`nbFlipWordsOfLen n k` starting at vertices in `R`. -/
@[expose]
def pathIntermediatesFrom (n k : ℕ) (R : Set (Equiv.Perm (Fin n))) :
    Set (Equiv.Perm (Fin n)) :=
  {u | ∃ r ∈ R, ∃ L ∈ nbFlipWordsOfLen n k, ∃ t < k, r * prefixRevProd n (L.take t) = u}

/-- Definitional expansion of `pathIntermediatesFrom`. -/
theorem pathIntermediatesFrom_def (n k : ℕ) (R : Set (Equiv.Perm (Fin n))) :
    pathIntermediatesFrom n k R =
      {u | ∃ r ∈ R, ∃ L ∈ nbFlipWordsOfLen n k, ∃ t < k, r * prefixRevProd n (L.take t) = u} :=
  rfl

@[simp, grind =]
theorem mem_pathIntermediatesFrom_iff {n k : ℕ} {R : Set (Equiv.Perm (Fin n))}
    {u : Equiv.Perm (Fin n)} :
    u ∈ pathIntermediatesFrom n k R ↔
      ∃ r ∈ R, ∃ L ∈ nbFlipWordsOfLen n k, ∃ t < k, r * prefixRevProd n (L.take t) = u :=
  Iff.rfl

/-- All endpoint vertices reached along paths of length `k` from `nbFlipWordsOfLen n k` starting at
vertices in `R`. -/
@[expose]
def pathEndpointsFrom (n k : ℕ) (R : Set (Equiv.Perm (Fin n))) :
    Set (Equiv.Perm (Fin n)) :=
  {u | ∃ r ∈ R, ∃ L ∈ nbFlipWordsOfLen n k, r * prefixRevProd n L = u}

/-- Definitional expansion of `pathEndpointsFrom`. -/
theorem pathEndpointsFrom_def (n k : ℕ) (R : Set (Equiv.Perm (Fin n))) :
    pathEndpointsFrom n k R =
      {u | ∃ r ∈ R, ∃ L ∈ nbFlipWordsOfLen n k, r * prefixRevProd n L = u} := rfl

@[simp, grind =]
theorem mem_pathEndpointsFrom_iff {n k : ℕ} {R : Set (Equiv.Perm (Fin n))}
    {u : Equiv.Perm (Fin n)} :
    u ∈ pathEndpointsFrom n k R ↔
      ∃ r ∈ R, ∃ L ∈ nbFlipWordsOfLen n k, r * prefixRevProd n L = u := Iff.rfl

/-- One stage `⋂ r ∈ R, S_n \ B_r ∪ C_r` over seed set `R` and word length `k`, parameterized by
parenthesization (`useUnion = true` for `(S_n \ B) ∪ C`, `false` for `S_n \ (B ∪ C)`). -/
@[expose]
noncomputable def methodStepSet (n k : ℕ) (useUnion : Bool)
    (R : Set (Equiv.Perm (Fin n))) : Set (Equiv.Perm (Fin n)) :=
  ⋂ r ∈ R,
    let B := pathIntermediatesFrom n k {r}
    let C := pathEndpointsFrom n k {r}
    if useUnion then (Set.univ \ B) ∪ C else Set.univ \ (B ∪ C)

/-- Definitional expansion of `methodStepSet`. -/
theorem methodStepSet_def (n k : ℕ) (useUnion : Bool) (R : Set (Equiv.Perm (Fin n))) :
    methodStepSet n k useUnion R =
      ⋂ r ∈ R,
        let B := pathIntermediatesFrom n k {r}
        let C := pathEndpointsFrom n k {r}
        if useUnion then (Set.univ \ B) ∪ C else Set.univ \ (B ∪ C) := rfl

@[simp, grind =]
theorem mem_methodStepSet_iff {n k : ℕ} {useUnion : Bool}
    {R : Set (Equiv.Perm (Fin n))} {u : Equiv.Perm (Fin n)} :
    u ∈ methodStepSet n k useUnion R ↔
      ∀ r ∈ R,
        if useUnion then u ∉ pathIntermediatesFrom n k {r} ∨ u ∈ pathEndpointsFrom n k {r}
        else u ∉ pathIntermediatesFrom n k {r} ∧ u ∉ pathEndpointsFrom n k {r} := by
  simp only [methodStepSet_def, Set.mem_iInter]
  refine forall₂_congr fun r _ ↦ ?_
  cases useUnion <;> simp

/-- Iterative `5`-flip-word elimination state `(C_j, S^j)` starting from `({1}, Set.univ)` at
`j = 0`. -/
@[expose]
noncomputable def methodLoop (n : ℕ) (useUnion : Bool) :
    ℕ → Set (Equiv.Perm (Fin n)) × Set (Equiv.Perm (Fin n))
  | 0 => ({1}, Set.univ)
  | j + 1 =>
    let (R, S) := methodLoop n useUnion j
    (pathEndpointsFrom n 5 R, S ∩ methodStepSet n 5 useUnion R)

@[simp]
theorem methodLoop_zero (n : ℕ) (useUnion : Bool) :
    methodLoop n useUnion 0 = ({1}, Set.univ) := rfl

@[simp]
theorem methodLoop_succ (n : ℕ) (useUnion : Bool) (j : ℕ) :
    methodLoop n useUnion (j + 1) =
      (pathEndpointsFrom n 5 (methodLoop n useUnion j).1,
        (methodLoop n useUnion j).2 ∩ methodStepSet n 5 useUnion (methodLoop n useUnion j).1) :=
  rfl

/-- Candidate far-vertex set obtained from `methodLoop` under the left-associative reading
`S_n \ B ∪ C = (S_n \ B) ∪ C`. -/
@[expose]
noncomputable def constructedMethodSetUnion (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  let q := (pancakeGraph (n - 1)).diam / 5
  let r := (pancakeGraph (n - 1)).diam % 5
  let (Cq, Sq) := methodLoop n true q
  Sq ∩ methodStepSet n r true Cq

/-- Definitional expansion of `constructedMethodSetUnion`. -/
theorem constructedMethodSetUnion_def (n : ℕ) :
    constructedMethodSetUnion n =
      (methodLoop n true ((pancakeGraph (n - 1)).diam / 5)).2 ∩
        methodStepSet n ((pancakeGraph (n - 1)).diam % 5) true
          (methodLoop n true ((pancakeGraph (n - 1)).diam / 5)).1 := rfl

/-- Membership characterization for `constructedMethodSetUnion`. -/
theorem mem_constructedMethodSetUnion_iff {n : ℕ} {u : Equiv.Perm (Fin n)} :
    u ∈ constructedMethodSetUnion n ↔
      u ∈ (methodLoop n true ((pancakeGraph (n - 1)).diam / 5)).2 ∧
        u ∈ methodStepSet n ((pancakeGraph (n - 1)).diam % 5) true
          (methodLoop n true ((pancakeGraph (n - 1)).diam / 5)).1 := by
  rw [constructedMethodSetUnion_def, Set.mem_inter_iff]

/-- Candidate far-vertex set obtained from `methodLoop` under the complement-union reading
`S_n \ B ∪ C = S_n \ (B ∪ C)`. -/
@[expose]
noncomputable def constructedMethodSetCompl (n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  let q := (pancakeGraph (n - 1)).diam / 5
  let r := (pancakeGraph (n - 1)).diam % 5
  let (Cq, Sq) := methodLoop n false q
  Sq ∩ methodStepSet n r false Cq

/-- Definitional expansion of `constructedMethodSetCompl`. -/
theorem constructedMethodSetCompl_def (n : ℕ) :
    constructedMethodSetCompl n =
      (methodLoop n false ((pancakeGraph (n - 1)).diam / 5)).2 ∩
        methodStepSet n ((pancakeGraph (n - 1)).diam % 5) false
          (methodLoop n false ((pancakeGraph (n - 1)).diam / 5)).1 := rfl

/-- Membership characterization for `constructedMethodSetCompl`. -/
theorem mem_constructedMethodSetCompl_iff {n : ℕ} {u : Equiv.Perm (Fin n)} :
    u ∈ constructedMethodSetCompl n ↔
      u ∈ (methodLoop n false ((pancakeGraph (n - 1)).diam / 5)).2 ∧
        u ∈ methodStepSet n ((pancakeGraph (n - 1)).diam % 5) false
          (methodLoop n false ((pancakeGraph (n - 1)).diam / 5)).1 := by
  rw [constructedMethodSetCompl_def, Set.mem_inter_iff]

/-- Under the left-associative reading `(S_6 \ B₁) ∪ C₁`, `prefixRevProd 6 [2, 3, 2, 3, 2]` equals
`prefixRev 6 3` and belongs to `constructedMethodSetUnion 6` even though it has distance `1 < 5`
from `1` and therefore lies outside `farVertexSet 6`. -/
theorem erratum2_union_witness :
    prefixRevProd 6 [2, 3, 2, 3, 2] ∈ constructedMethodSetUnion 6 ∧
      prefixRevProd 6 [2, 3, 2, 3, 2] ∉ farVertexSet 6 := by
  have hd5 : (pancakeGraph 5).diam = 5 := diam_pancakeGraph_five
  have hw1_word : [2, 3, 2, 3, 2] ∈ nbFlipWordsOfLen 6 5 := by
    refine ⟨by decide, ?_, rfl⟩
    simp [List.isChain_cons_cons]
  let w₁ : Equiv.Perm (Fin 6) := prefixRevProd 6 [2, 3, 2, 3, 2]
  have hw1_eq : w₁ = prefixRev 6 3 := by
    ext i
    fin_cases i <;> decide
  have hw1_not : w₁ ∉ farVertexSet 6 := by
    rw [mem_farVertexSet_iff, hd5, hw1_eq]
    have hadj : (pancakeGraph 6).Adj 1 (prefixRev 6 3) :=
      pancakeGraph_adj.mpr ⟨3, by omega, by omega, (one_mul _).symm⟩
    have h1 : (pancakeGraph 6).dist 1 (prefixRev 6 3) = 1 := dist_eq_one_iff_adj.mpr hadj
    omega
  have hw1_in_C1 : w₁ ∈ pathEndpointsFrom 6 5 {(1 : Equiv.Perm (Fin 6))} :=
    ⟨1, Set.mem_singleton 1, [2, 3, 2, 3, 2], hw1_word, one_mul w₁⟩
  refine ⟨?_, hw1_not⟩
  rw [mem_constructedMethodSetUnion_iff, show (6 - 1 : ℕ) = 5 from rfl, hd5,
    show (5 / 5 : ℕ) = 1 from rfl, show (5 % 5 : ℕ) = 0 from rfl, methodLoop_succ, methodLoop_zero]
  refine ⟨⟨Set.mem_univ _, ?_⟩, ?_⟩
  · simp only [mem_methodStepSet_iff, Set.mem_singleton_iff, forall_eq, ↓reduceIte]
    exact Or.inr hw1_in_C1
  · simp only [mem_methodStepSet_iff, ↓reduceIte]
    intro c _
    left
    rintro ⟨_, _, _, _, _, ht, _⟩
    exact Nat.not_lt_zero _ ht

/-- Under the complement-union reading `S_6 \ (B₁ ∪ C₁)`, `prefixRevProd 6 [2, 3, 5, 3, 2]` has `5`
linear breakpoints and lies in `farVertexSet 6`, yet is excluded from `constructedMethodSetCompl 6`.
-/
theorem erratum2_compl_witness :
    prefixRevProd 6 [2, 3, 5, 3, 2] ∉ constructedMethodSetCompl 6 ∧
      prefixRevProd 6 [2, 3, 5, 3, 2] ∈ farVertexSet 6 := by
  have hd5 : (pancakeGraph 5).diam = 5 := diam_pancakeGraph_five
  have hw2_word : [2, 3, 5, 3, 2] ∈ nbFlipWordsOfLen 6 5 := by
    refine ⟨by decide, ?_, rfl⟩
    simp [List.isChain_cons_cons]
  let w₂ : Equiv.Perm (Fin 6) := prefixRevProd 6 [2, 3, 5, 3, 2]
  have hw2_mem : w₂ ∈ farVertexSet 6 := by
    rw [mem_farVertexSet_iff, hd5]
    have hbp : linearBreakpoints 6 w₂ = 5 := by decide
    exact hbp ▸ linearBreakpoints_le_dist_one 6 w₂
  have hw2_in_C1 : w₂ ∈ pathEndpointsFrom 6 5 {(1 : Equiv.Perm (Fin 6))} :=
    ⟨1, Set.mem_singleton 1, [2, 3, 5, 3, 2], hw2_word, one_mul w₂⟩
  refine ⟨?_, hw2_mem⟩
  intro hw2_in
  rw [mem_constructedMethodSetCompl_iff, show (6 - 1 : ℕ) = 5 from rfl, hd5,
    show (5 / 5 : ℕ) = 1 from rfl, show (5 % 5 : ℕ) = 0 from rfl, methodLoop_succ, methodLoop_zero]
    at hw2_in
  have hC := hw2_in.1.2
  simp only [mem_methodStepSet_iff, Set.mem_singleton_iff, forall_eq, Bool.false_eq_true,
    ↓reduceIte] at hC
  exact hC.2 hw2_in_C1

/-- Neither `constructedMethodSetUnion 6` nor `constructedMethodSetCompl 6` equals
`farVertexSet 6`. -/
theorem erratum2_construction_ne_farVertexSet_six :
    constructedMethodSetUnion 6 ≠ farVertexSet 6 ∧
      constructedMethodSetCompl 6 ≠ farVertexSet 6 := by
  constructor
  · intro heq
    exact erratum2_union_witness.2 (heq ▸ erratum2_union_witness.1)
  · intro heq
    exact erratum2_compl_witness.1 (heq.symm ▸ erratum2_compl_witness.2)

/-- For every `n : ℕ`, `farVertexSet n` equals the complement of the open graph ball of radius
`(pancakeGraph (n - 1)).diam` centered at `1`. -/
theorem farVertexSet_eq_compl_ball (n : ℕ) :
    farVertexSet n = ((pancakeGraph n).ball 1 ((pancakeGraph (n - 1)).diam : ℕ∞))ᶜ := by
  ext u
  rw [mem_farVertexSet_iff, Set.mem_compl_iff, mem_ball,
    ← (connected_pancakeGraph n u 1).coe_dist_eq_edist, Nat.cast_lt, dist_comm]
  omega

private lemma exists_nonbacktrack_flipWord_of_isPath {n : ℕ} :
    ∀ {u v : Equiv.Perm (Fin n)} (p : (pancakeGraph n).Walk u v), p.IsPath →
      ∃ L : List ℕ, IsFlipWord n L ∧ L.IsChain (· ≠ ·) ∧ L.length = p.length ∧
        (∀ t ≤ p.length, p.getVert t = u * prefixRevProd n (L.take t)) ∧
        u * prefixRevProd n L = v
  | u, _, .nil, _ =>
    ⟨[], isFlipWord_nil n, .nil, rfl, fun t ht ↦ by
      have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
      subst ht0
      simp, by simp⟩
  | u, v, .cons hadj q, hp => by
    obtain ⟨k, hk2, hkn, hweq⟩ := pancakeGraph_adj.mp hadj
    obtain ⟨L, hword, hchain, hlen, hget, hprod⟩ :=
      exists_nonbacktrack_flipWord_of_isPath q hp.of_cons
    refine ⟨k :: L, isFlipWord_cons.mpr ⟨⟨hk2, hkn⟩, hword⟩, ?_, by simp [hlen], ?_, ?_⟩
    · cases L with
      | nil => exact .singleton k
      | cons a rest =>
        rw [List.isChain_cons_cons]
        refine ⟨?_, hchain⟩
        intro hka
        subst hka
        have hlen1 : 1 ≤ q.length := by simp at hlen; omega
        have hq1 := hget 1 hlen1
        have hq1' : q.getVert 1 = u := by
          refine hq1.trans ?_
          rw [hweq]
          simp [mul_assoc, prefixRev_sq]
        have hmem_u : q.getVert 1 ∈ q.support := Walk.getVert_mem_support q 1
        rw [hq1'] at hmem_u
        exact (List.nodup_cons.mp hp.support_nodup).1 hmem_u
    · intro t ht
      cases t with
      | zero => simp
      | succ s =>
        rw [Walk.getVert_cons_succ, hget s (Nat.le_of_succ_le_succ ht), hweq,
          List.take_succ_cons, prefixRevProd_cons, mul_assoc]
    · rw [prefixRevProd_cons, ← mul_assoc, ← hweq]
      exact hprod

/-- For every `n : ℕ`, `farVertexSet n` equals the complement of the set of permutations reached
from `1` by non-backtracking flip words of length strictly less than `(pancakeGraph (n - 1)).diam`.
-/
theorem farVertexSet_eq_compl_nonbacktrackWords (n : ℕ) :
    farVertexSet n =
      {u : Equiv.Perm (Fin n) |
        ∃ L : List ℕ, IsFlipWord n L ∧ L.IsChain (· ≠ ·) ∧
          L.length < (pancakeGraph (n - 1)).diam ∧ prefixRevProd n L = u}ᶜ := by
  ext u
  rw [mem_farVertexSet_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · rintro hge ⟨L, hword, _, hlt, rfl⟩
    obtain ⟨p, hp⟩ :=
      (exists_walk_length_eq_pancakeGraph_iff_flipWord (u := 1)
        (v := prefixRevProd n L)).mpr ⟨L, rfl, hword, by simp⟩
    have hle : (pancakeGraph n).dist 1 (prefixRevProd n L) ≤ L.length := by
      rw [← hp]
      exact SimpleGraph.dist_le p
    omega
  · intro hno
    by_contra hlt
    push Not at hlt
    obtain ⟨p, hp_len⟩ := (connected_pancakeGraph n 1 u).exists_walk_length_eq_dist
    have hp_path : p.IsPath := p.isPath_of_length_eq_dist hp_len
    obtain ⟨L, hword, hchain, hL_len, _, hprod⟩ := exists_nonbacktrack_flipWord_of_isPath p hp_path
    rw [one_mul] at hprod
    exact hno ⟨L, hword, hchain, by omega, hprod⟩

/-- Concrete non-vacuity and instantiation checks on `pancakeGraph n` for `n = 2, 3, 4, 5, 6`:
* `farVertexSet n` is concretely inhabited for `n = 2, 3, 4, 5, 6`;
* `farSetDiam 2 = 1`, `0 < farSetDiam 4`, and `farSetDiam_eq_sSup_of_isPathCoveringOn` holds for
  `{T | IsSpanningTree T}` on `farVertexSet 4`;
* concrete instances of `shortestPathTree` and `shortestPathTreeFamily 4` witness the path-covering
  and shortest-path-tree distance characterizations. -/
theorem nonvacuity_small_orders :
    (prefixRev 2 2 ∈ farVertexSet 2 ∧
      prefixRevProd 3 [2, 3, 2] ∈ farVertexSet 3 ∧
      prefixRevProd 4 [2, 4, 3, 2] ∈ farVertexSet 4 ∧
      prefixRevProd 5 [2, 3, 5, 3, 2] ∈ farVertexSet 5 ∧
      prefixRevProd 6 [2, 3, 5, 3, 2] ∈ farVertexSet 6) ∧
      farSetDiam 2 = 1 ∧ 0 < farSetDiam 4 ∧
      (let 𝒮 : Set (pancakeGraph 4).Subgraph := {T | IsSpanningTree T}
       IsPathCoveringOn (pancakeGraph 4) (farVertexSet 4) 𝒮 ∧
       shortestPathTree (pancakeGraph 4) (connected_pancakeGraph 4)
         (prefixRevProd 4 [2, 4, 3, 2]) ∈ shortestPathTreeFamily 4 ∧
       farSetDiam 4 =
         sSup {d : ℕ | ∃ x ∈ farVertexSet 4, ∃ y ∈ farVertexSet 4,
           sInf {k : ℕ | ∃ S ∈ 𝒮, S.spanningCoe.dist x y = k} = d}) := by
  have hd1 : (pancakeGraph 1).diam = 0 := SimpleGraph.diam_eq_zero.mpr (Or.inr inferInstance)
  have hd2 : (pancakeGraph 2).diam = 1 := diam_pancakeGraph_two
  have hd3 : (pancakeGraph 3).diam = 3 := diam_pancakeGraph_three
  have hd4 : (pancakeGraph 4).diam = 4 := diam_pancakeGraph_four
  have hd5 : (pancakeGraph 5).diam = 5 := diam_pancakeGraph_five
  have h2 : prefixRev 2 2 ∈ farVertexSet 2 := by
    rw [mem_farVertexSet_iff, show (2 - 1 : ℕ) = 1 from rfl, hd1]
    exact Nat.zero_le _
  have h3 : prefixRevProd 3 [2, 3, 2] ∈ farVertexSet 3 := by
    rw [mem_farVertexSet_iff, show (3 - 1 : ℕ) = 2 from rfl, hd2]
    have hbp : linearBreakpoints 3 (prefixRevProd 3 [2, 3, 2]) = 2 := by decide
    have hle := hbp ▸ linearBreakpoints_le_dist_one 3 (prefixRevProd 3 [2, 3, 2])
    omega
  have h4 : prefixRevProd 4 [2, 4, 3, 2] ∈ farVertexSet 4 := by
    rw [mem_farVertexSet_iff, show (4 - 1 : ℕ) = 3 from rfl, hd3]
    have hbp : linearBreakpoints 4 (prefixRevProd 4 [2, 4, 3, 2]) = 4 := by decide
    have hle := hbp ▸ linearBreakpoints_le_dist_one 4 (prefixRevProd 4 [2, 4, 3, 2])
    omega
  have h5 : prefixRevProd 5 [2, 3, 5, 3, 2] ∈ farVertexSet 5 := by
    rw [mem_farVertexSet_iff, show (5 - 1 : ℕ) = 4 from rfl, hd4]
    have hbp : linearBreakpoints 5 (prefixRevProd 5 [2, 3, 5, 3, 2]) = 5 := by decide
    have hle := hbp ▸ linearBreakpoints_le_dist_one 5 (prefixRevProd 5 [2, 3, 5, 3, 2])
    omega
  have h6 : prefixRevProd 6 [2, 3, 5, 3, 2] ∈ farVertexSet 6 := by
    rw [mem_farVertexSet_iff, show (6 - 1 : ℕ) = 5 from rfl, hd5]
    have hbp : linearBreakpoints 6 (prefixRevProd 6 [2, 3, 5, 3, 2]) = 5 := by decide
    exact hbp ▸ linearBreakpoints_le_dist_one 6 (prefixRevProd 6 [2, 3, 5, 3, 2])
  have hfd2 : farSetDiam 2 = 1 := by
    have h1_mem : (1 : Equiv.Perm (Fin 2)) ∈ farVertexSet 2 := by
      rw [mem_farVertexSet_iff, show (2 - 1 : ℕ) = 1 from rfl, hd1]
      exact Nat.zero_le _
    have hdist2 : (pancakeGraph 2).dist 1 (prefixRev 2 2) = 1 :=
      dist_eq_one_iff_adj.mpr (pancakeGraph_adj.mpr ⟨2, by omega, by omega, (one_mul _).symm⟩)
    have hbdd : BddAbove
        {d : ℕ | ∃ a ∈ farVertexSet 2, ∃ b ∈ farVertexSet 2, (pancakeGraph 2).dist a b = d} := by
      refine ⟨1, ?_⟩
      rintro d ⟨a, _, b, _, rfl⟩
      exact (dist_le_diam (ediam_pancakeGraph_ne_top 2)).trans hd2.le
    apply le_antisymm
    · exact csSup_le ⟨1, 1, h1_mem, prefixRev 2 2, h2, hdist2⟩ fun d ⟨a, _, b, _, hd⟩ ↦ by
        rw [← hd]
        exact (dist_le_diam (ediam_pancakeGraph_ne_top 2)).trans hd2.le
    · exact le_csSup hbdd ⟨1, h1_mem, prefixRev 2 2, h2, hdist2⟩
  have hfd4 : 0 < farSetDiam 4 := by
    have h4' : prefixRevProd 4 [2, 3, 2, 4] ∈ farVertexSet 4 := by
      rw [mem_farVertexSet_iff, show (4 - 1 : ℕ) = 3 from rfl, hd3]
      have hbp : linearBreakpoints 4 (prefixRevProd 4 [2, 3, 2, 4]) = 3 := by decide
      exact hbp ▸ linearBreakpoints_le_dist_one 4 (prefixRevProd 4 [2, 3, 2, 4])
    have hne : prefixRevProd 4 [2, 4, 3, 2] ≠ prefixRevProd 4 [2, 3, 2, 4] := by
      intro heq
      have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) heq
      revert h0
      decide
    have hpos : 0 < (pancakeGraph 4).dist (prefixRevProd 4 [2, 4, 3, 2])
        (prefixRevProd 4 [2, 3, 2, 4]) :=
      (connected_pancakeGraph 4).pos_dist_of_ne hne
    have hbdd : BddAbove
        {d : ℕ | ∃ a ∈ farVertexSet 4, ∃ b ∈ farVertexSet 4, (pancakeGraph 4).dist a b = d} := by
      refine ⟨4, ?_⟩
      rintro d ⟨a, _, b, _, rfl⟩
      exact (dist_le_diam (ediam_pancakeGraph_ne_top 4)).trans hd4.le
    have hle := le_csSup hbdd ⟨prefixRevProd 4 [2, 4, 3, 2], h4,
      prefixRevProd 4 [2, 3, 2, 4], h4', rfl⟩
    rw [farSetDiam_def]
    omega
  have hall := isPathCovering_allSpanningTrees (connected_pancakeGraph 4)
  have hcov4 : IsPathCoveringOn (pancakeGraph 4) (farVertexSet 4) {T | IsSpanningTree T} :=
    ⟨hall.1, fun _ _ _ _ p hp ↦ hall.2 (Set.mem_univ _) (Set.mem_univ _) p hp⟩
  exact ⟨⟨h2, h3, h4, h5, h6⟩, hfd2, hfd4, hcov4, ⟨_, h4, rfl⟩,
    farSetDiam_eq_sSup_of_isPathCoveringOn hcov4⟩

/-- Concrete non-vacuity witness for `farInducedMaxPathLen`: on `pancakeGraph 4`, the adjacent
pair `prefixRevProd 4 [2, 4, 3]` and `prefixRevProd 4 [2, 4, 3, 2]` both lie in
`farVertexSet 4`, so `1 ≤ farInducedMaxPathLen 4`. -/
theorem one_le_farInducedMaxPathLen_four : 1 ≤ farInducedMaxPathLen 4 := by
  let u : Equiv.Perm (Fin 4) := prefixRevProd 4 [2, 4, 3]
  let w : Equiv.Perm (Fin 4) := prefixRevProd 4 [2, 4, 3, 2]
  have hwu : w = u * prefixRev 4 2 := by
    simp only [u, w, prefixRevProd_cons, prefixRevProd_nil, mul_one, mul_assoc]
  have hadj : (pancakeGraph 4).Adj u w :=
    pancakeGraph_adj.mpr ⟨2, by omega, by omega, hwu.symm⟩
  have hw_dist : 4 ≤ (pancakeGraph 4).dist 1 w := by
    have hbp : linearBreakpoints 4 w = 4 := by decide
    have hle := linearBreakpoints_le_dist_one 4 w
    omega
  have hu_dist : 3 ≤ (pancakeGraph 4).dist 1 u := by
    have htri := (connected_pancakeGraph 4).dist_triangle (u := 1) (v := u) (w := w)
    rw [dist_eq_one_iff_adj.mpr hadj] at htri
    omega
  have hd3 : (pancakeGraph 3).diam = 3 := diam_pancakeGraph_three
  have hu_mem : u ∈ farVertexSet 4 := by
    rw [mem_farVertexSet_iff, show (4 - 1 : ℕ) = 3 from rfl, hd3]
    exact hu_dist
  have hw_mem : w ∈ farVertexSet 4 := by
    rw [mem_farVertexSet_iff, show (4 - 1 : ℕ) = 3 from rfl, hd3]
    omega
  let a : farVertexSet 4 := ⟨u, hu_mem⟩
  let b : farVertexSet 4 := ⟨w, hw_mem⟩
  have hind_adj : ((pancakeGraph 4).induce (farVertexSet 4)).Adj a b :=
    induce_adj.mpr hadj
  have hab_ne : a ≠ b := by
    intro heq
    have huw : u = w := congrArg Subtype.val heq
    rw [huw] at hadj
    exact (pancakeGraph 4).loopless.irrefl w hadj
  let q : ((pancakeGraph 4).induce (farVertexSet 4)).Walk a b :=
    Walk.cons hind_adj Walk.nil
  have hq_path : q.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simpa using hab_ne)
  have hbdd : BddAbove {l : ℕ | ∃ (x y : farVertexSet 4)
      (r : ((pancakeGraph 4).induce (farVertexSet 4)).Walk x y),
      r.IsPath ∧ r.length = l} := by
    refine ⟨Fintype.card (Equiv.Perm (Fin 4)), ?_⟩
    rintro l ⟨x, y, r, hr, rfl⟩
    let emb := Embedding.induce (G := pancakeGraph 4) (farVertexSet 4)
    have hrmap : (r.map emb.toHom).IsPath := hr.map emb.injective
    have hnd := hrmap.support_nodup.length_le_card
    rw [Walk.length_support, Walk.length_map] at hnd
    omega
  exact le_csSup hbdd ⟨a, b, q, hq_path, rfl⟩

end ConstructionOfMAndRepairs

end Papers.arxiv_2204_08184
