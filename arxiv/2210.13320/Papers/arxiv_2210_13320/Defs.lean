module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Daga, "Edge-Cuts and Rooted Spanning
   Trees", arXiv:2210.13320v1, https://arxiv.org/abs/2210.13320. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Data.Finset.SymmDiffFold

/-!
# Core Definitions for Edge-Cuts and Rooted Spanning Trees (`arXiv:2210.13320`)

Shared definitions and basic `@[simp]` / `_def` lemmas for Mohit Daga's *"Edge-Cuts and Rooted
Spanning Trees"* (`arXiv:2210.13320v1`), wired directly to canonical `Mathlib` and `PaperLib`
carriers (`SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsTree.IsAncestor`,
`SimpleGraph.IsTree.IsDescendant`, `SimpleGraph.IsTree.sector`, `SimpleGraph.IsTree.ancestorFinset`,
`SimpleGraph.IsTree.treeParent`, `SimpleGraph.vertexLength`, `SimpleGraph.edgeBoundaryFinset`,
`Finset.symmDiffFold`, and `Finset.inf'`).

## Formalization notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2210_13320

section DescFinset

variable {V : Type*} [Fintype V]

/-- The finset `v^{\downarrow T}` of descendants of `v` (including `v` itself) in a rooted tree
`(T, r)`. -/
@[expose] noncomputable def descFinset {T : SimpleGraph V} (hT : T.IsTree) (r v : V)
  : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ hT.IsDescendant r u v

/-- Definitional expansion of `descFinset`. -/
theorem descFinset_def {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    descFinset hT r v = @Finset.filter V (fun u ↦ hT.IsDescendant r u v)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_descFinset_iff {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    u ∈ descFinset hT r v ↔ hT.IsAncestor r v u := by
  classical
  rw [descFinset_def, Finset.mem_filter]
  simp [IsTree.isDescendant_def]

theorem mem_descFinset_iff_isDescendant {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    u ∈ descFinset hT r v ↔ hT.IsDescendant r u v := by
  rw [mem_descFinset_iff, IsTree.isDescendant_def]

@[simp, norm_cast]
theorem coe_descFinset {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    (descFinset hT r v : Set V) = hT.sector r v := by
  ext u
  simp

/-- Every vertex `v` belongs to its own descendant set `v^{\downarrow T}`. -/
theorem self_mem_descFinset {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    v ∈ descFinset hT r v :=
  (mem_descFinset_iff hT).mpr (hT.isAncestor_refl r v)

@[simp]
theorem descFinset_root {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    descFinset hT r r = Finset.univ := by
  ext u
  simp

/-- If `u` is an ancestor of `v` in `(T, r)`, then `v^{\downarrow T} ⊆ u^{\downarrow T}`. -/
theorem descFinset_subset_of_isAncestor {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : hT.IsAncestor r u v) : descFinset hT r v ⊆ descFinset hT r u := fun _ hw ↦
  (mem_descFinset_iff hT).mpr (hT.isAncestor_trans h ((mem_descFinset_iff hT).mp hw))

/-- If `u` is a strict ancestor of `v` in `(T, r)`, then `v^{\downarrow T} ⊂ u^{\downarrow T}`. -/
theorem descFinset_ssubset_of_isAncestor_ne {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : hT.IsAncestor r u v) (hne : u ≠ v) : descFinset hT r v ⊂ descFinset hT r u := by
  rw [Finset.ssubset_iff_of_subset (descFinset_subset_of_isAncestor hT h)]
  refine ⟨u, self_mem_descFinset hT r u, fun hu ↦ hne (hT.isAncestor_antisymm h ?_)⟩
  exact (mem_descFinset_iff hT).mp hu

/-- Two vertices `u, v` are *independent* with respect to the rooted tree `(T, r)`, written
`u ⊥_T v`, if `u^{\downarrow T} ∩ v^{\downarrow T} = ∅`. -/
def TreeIndep {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) : Prop :=
  Disjoint (descFinset hT r u) (descFinset hT r v)

/-- Definitional expansion of `TreeIndep`. -/
theorem treeIndep_def {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    TreeIndep hT r u v ↔ Disjoint (descFinset hT r u) (descFinset hT r v) := Iff.rfl

@[simp, grind =]
theorem treeIndep_iff {T : SimpleGraph V} (hT : T.IsTree) {r u v : V} :
    TreeIndep hT r u v ↔ Disjoint (descFinset hT r u) (descFinset hT r v) := Iff.rfl

/-- Tree independence is symmetric. -/
theorem treeIndep_symm {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (h : TreeIndep hT r u v) : TreeIndep hT r v u :=
  h.symm

end DescFinset

section TreeEdge

variable {V : Type*}

/-- The tree edge `e_T(v) = s(\pi_T(v), v)` connecting a non-root vertex `v` to its parent
`\pi_T(v)` in `(T, r)`. -/
@[expose] noncomputable def treeEdge {T : SimpleGraph V} (hT : T.IsTree) (r v : V) : Sym2 V :=
  s(hT.treeParent r v, v)

/-- Definitional expansion of `treeEdge`. -/
theorem treeEdge_def {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    treeEdge hT r v = s(hT.treeParent r v, v) := rfl

/-- For every non-root vertex `v ≠ r`, `treeEdge hT r v` is an edge of `T`. -/
theorem treeEdge_mem_edgeFinset {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) {r v : V} (hv : v ≠ r) :
    treeEdge hT r v ∈ T.edgeFinset := by
  rw [treeEdge_def, mem_edgeFinset, mem_edgeSet]
  exact hT.adj_treeParent hv

/-- The parent-edge map `v ↦ e_T(v)` is injective on `V \ {r}`. -/
theorem treeEdge_eq_iff {T : SimpleGraph V} (hT : T.IsTree) {r u v : V}
    (hu : u ≠ r) (hv : v ≠ r) :
    treeEdge hT r u = treeEdge hT r v ↔ u = v := by
  constructor
  · intro heq
    rw [treeEdge_def, treeEdge_def, Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨hpu, hpv⟩
    · rfl
    · have hc1 : hT.IsChild r v u := by
        rw [← hpu]
        exact hT.isChild_treeParent hu
      have hc2 : hT.IsChild r u v := by
        rw [hpv]
        exact hT.isChild_treeParent hv
      have hl1 := hc1.vertexLength_eq
      have hl2 := hc2.vertexLength_eq
      omega
  · rintro rfl
    rfl

/-- Any subset `S` whose `treeEdge` image equals `E(T) \cap \delta(A)` automatically excludes the
root `r`, because `treeEdge hT r r = s(r, r) \notin E(T)`. -/
theorem subset_erase_root_of_inter_eq_image_treeEdge
    {G T : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : V) (A S : Finset V)
    (hcut : T.edgeFinset ∩ G.edgeBoundaryFinset A = S.image (treeEdge hT r)) :
    S ⊆ Finset.univ.erase r := by
  intro x hx
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
  intro hxr
  subst hxr
  have hmem : treeEdge hT x x ∈ T.edgeFinset ∩ G.edgeBoundaryFinset A := by
    rw [hcut]
    exact Finset.mem_image_of_mem _ hx
  have hadj : T.Adj x x := by
    simpa [treeEdge_def] using (Finset.mem_inter.mp hmem).1
  exact T.ne_of_adj hadj rfl

end TreeEdge

section GammaDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-wise tree `\gamma`-value
`\gamma(x_1^{\downarrow T}, \ldots, x_k^{\downarrow T}) =`
`|\bigcap_{x \in S} \delta(x^{\downarrow T})|` for `S ⊆ V` relative to `(T, r)`. -/
@[expose] noncomputable def treeGamma (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (S : Finset V) : ℕ :=
  if hS : S.Nonempty then
    (S.inf' hS fun x ↦ G.edgeBoundaryFinset (descFinset hT r x)).card
  else 0

/-- Definitional expansion of `treeGamma`. -/
theorem treeGamma_def (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (S : Finset V) :
    treeGamma G hT r S =
      if hS : S.Nonempty then
        (S.inf' hS fun x ↦ G.edgeBoundaryFinset (descFinset hT r x)).card
      else 0 := rfl

@[simp]
theorem treeGamma_empty (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    treeGamma G hT r ∅ = 0 := by
  rw [treeGamma_def, dite_eq_right]
  intro h
  exact absurd h Finset.not_nonempty_empty

theorem treeGamma_of_nonempty (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {S : Finset V} (hS : S.Nonempty) :
    treeGamma G hT r S =
      (S.inf' hS fun x ↦ G.edgeBoundaryFinset (descFinset hT r x)).card := by
  rw [treeGamma_def, dite_eq_left]

/-- The 1-respecting subtree cut size `|\delta(x^{\downarrow T})|`. -/
@[expose] noncomputable def singleGamma (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) : ℕ :=
  (G.edgeBoundaryFinset (descFinset hT r x)).card

/-- Definitional expansion of `singleGamma`. -/
theorem singleGamma_def (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) :
    singleGamma G hT r x = (G.edgeBoundaryFinset (descFinset hT r x)).card := rfl

/-- The pairwise subtree cut intersection size
`\gamma(x^{\downarrow T}, y^{\downarrow T}) =`
`|\delta(x^{\downarrow T}) \cap \delta(y^{\downarrow T})|`. -/
@[expose] noncomputable def pairGamma (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r x y : V) : ℕ :=
  (G.edgeBoundaryFinset (descFinset hT r x) ∩ G.edgeBoundaryFinset (descFinset hT r y)).card

/-- Definitional expansion of `pairGamma`. -/
theorem pairGamma_def (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r x y : V) :
    pairGamma G hT r x y =
      (G.edgeBoundaryFinset (descFinset hT r x) ∩
        G.edgeBoundaryFinset (descFinset hT r y)).card := rfl

@[simp]
theorem treeGamma_singleton (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) :
    treeGamma G hT r {x} = singleGamma G hT r x := by
  rw [treeGamma_of_nonempty _ _ _ (Finset.singleton_nonempty x), Finset.inf'_singleton,
    singleGamma_def]

@[simp]
theorem treeGamma_pair (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r x y : V) :
    treeGamma G hT r {x, y} = pairGamma G hT r x y := by
  rw [treeGamma_of_nonempty _ _ _ (Finset.insert_nonempty x {y}),
    Finset.inf'_insert (Finset.singleton_nonempty y), Finset.inf'_singleton, pairGamma_def]

/-- Symmetry of `pairGamma`. -/
theorem pairGamma_comm (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r x y : V) :
    pairGamma G hT r x y = pairGamma G hT r y x := by
  rw [pairGamma_def, pairGamma_def, Finset.inter_comm]

/-- Diagonal evaluation of `pairGamma`. -/
theorem pairGamma_self (G : SimpleGraph V) [DecidableRel G.Adj] {T : SimpleGraph V}
    (hT : T.IsTree) (r x : V) :
    pairGamma G hT r x x = singleGamma G hT r x := by
  rw [pairGamma_def, singleGamma_def, Finset.inter_self]

end GammaDefs

end Papers.arxiv_2210_13320

end
