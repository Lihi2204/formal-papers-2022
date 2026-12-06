module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02599.BipartitePermutation
public import Papers.arxiv_2202_02599.Convex

/-!
# Biconvex Bipartite Orderings, Extremal Anchors, and the Bipartite Permutation Core

This module formalizes biconvex bipartite orderings, biconvex bipartite graphs, extremal anchor
indices $x_L, x_R$, the core induced subgraph $G_p = G[X_p \cup Y]$, Yu and Chen's lemma, and
Abbas and Stewart's lemma from Section 2.2 of Gómez and Gutiérrez, *Path eccentricity of graphs*
(`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **Biconvex orderings and biconvex bipartite graphs**: `IsBiconvexOrdering`,
  `isBiconvexOrdering_def`, `isBiconvexOrdering_iff`, `IsBiconvexOrdering.symm`,
  `IsBiconvexOrdering.revX`, `IsBiconvexOrdering.revY`, `IsBiconvexOrdering.rev`,
  `IsBiconvexOrdering.map_iso`, `IsStrongBipartiteOrdering.isBiconvexOrdering`,
  `IsBiconvexBipartite`, `isBiconvexBipartite_def`, `isBiconvexBipartite_iff`,
  `IsBiconvexBipartite.isConvexBipartite`, `IsBipartitePermutationGraph.isBiconvexBipartite`,
  `iso_isBiconvexBipartite_iff`, `isBiconvexBipartite_completeBipartiteGraph`.
- **Extremal anchors $x_L, x_R$, induced subgraph $G_p$, Yu–Chen lemma, and Abbas–Stewart lemma**:
  `IsMaximalXNeighborhood`, `anchorLIdx`, `anchorRIdx`, `anchorLIdx_le_anchorRIdx_of_revX`,
  `biconvexCoreX`, `biconvexCoreVerts`, `biconvexCoreGraph`, `biconvexCoreGraph_connected`,
  `biconvexCore_isStrongBipartiteOrdering`, `lem_yu`, `lem_lorna`.

## Source correspondence

- `convex.tex` lines 138–150 (biconvex orderings, biconvex graphs, containment of bipartite
  permutation graphs): `IsBiconvexOrdering`, `IsBiconvexBipartite`,
  `IsStrongBipartiteOrdering.isBiconvexOrdering`,
  `IsBipartitePermutationGraph.isBiconvexBipartite`.
- `convex.tex` lines 363–376: `IsMaximalXNeighborhood`, `anchorLIdx`,
  `anchorRIdx`, `anchorLIdx_le_anchorRIdx_of_revX`, `biconvexCoreGraph`, `lem_yu`.
- `convex.tex` lines 381–391 (Lemma 2, Abbas–Stewart):
  `biconvexCore_neighborSet_subset_left`, `biconvexCore_neighborSet_subset_right`,
  `biconvexCore_isStrongBipartiteOrdering`, `lem_lorna`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### 1. Biconvex Orderings and Biconvex Bipartite Graphs -/

section BiconvexDefs

variable {V W : Type*}

/-- A pair of linear orderings `xOrd : Fin n ≃ ↑X` and `yOrd : Fin m ≃ ↑Y` is a **biconvex
ordering** of `G` with respect to `(X, Y)` if `xOrd` is a convex ordering of `X` and `yOrd` is a
convex ordering of `Y`. -/
def IsBiconvexOrdering (G : SimpleGraph V) (X Y : Set V) {n m : ℕ}
    (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) : Prop :=
  IsConvexOrdering G X Y xOrd ∧ IsConvexOrdering G Y X yOrd

/-- Definitional expansion of `IsBiconvexOrdering`. -/
theorem isBiconvexOrdering_def (G : SimpleGraph V) (X Y : Set V) {n m : ℕ}
    (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) :
    IsBiconvexOrdering G X Y xOrd yOrd =
      (IsConvexOrdering G X Y xOrd ∧ IsConvexOrdering G Y X yOrd) := by rfl

/-- Logical characterization of `IsBiconvexOrdering`. -/
@[simp, grind =]
theorem isBiconvexOrdering_iff {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} :
    IsBiconvexOrdering G X Y xOrd yOrd ↔
      IsConvexOrdering G X Y xOrd ∧ IsConvexOrdering G Y X yOrd := by rfl

/-- Underlying `IsBipartiteWith X Y` witness of a biconvex ordering. -/
theorem IsBiconvexOrdering.isBipartiteWith {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} (h : IsBiconvexOrdering G X Y xOrd yOrd) :
    G.IsBipartiteWith X Y := h.1.isBipartiteWith

/-- Covering property `X ∪ Y = Set.univ` of a biconvex ordering. -/
theorem IsBiconvexOrdering.union_eq_univ {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} (h : IsBiconvexOrdering G X Y xOrd yOrd) :
    X ∪ Y = Set.univ := h.1.union_eq_univ

/-- Swapping `(X, xOrd)` and `(Y, yOrd)` preserves biconvex orderings. -/
theorem IsBiconvexOrdering.symm {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} (h : IsBiconvexOrdering G X Y xOrd yOrd) :
    IsBiconvexOrdering G Y X yOrd xOrd := ⟨h.2, h.1⟩

/-- Reversing `xOrd` alone preserves biconvex orderings. -/
theorem IsBiconvexOrdering.revX {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} (h : IsBiconvexOrdering G X Y xOrd yOrd) :
    IsBiconvexOrdering G X Y (Fin.revPerm.trans xOrd) yOrd := ⟨h.1.rev, h.2⟩

/-- Reversing `yOrd` alone preserves biconvex orderings. -/
theorem IsBiconvexOrdering.revY {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} (h : IsBiconvexOrdering G X Y xOrd yOrd) :
    IsBiconvexOrdering G X Y xOrd (Fin.revPerm.trans yOrd) := ⟨h.1, h.2.rev⟩

/-- Simultaneously reversing both `xOrd` and `yOrd` preserves biconvex orderings. -/
theorem IsBiconvexOrdering.rev {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} (h : IsBiconvexOrdering G X Y xOrd yOrd) :
    IsBiconvexOrdering G X Y (Fin.revPerm.trans xOrd) (Fin.revPerm.trans yOrd) :=
  ⟨h.1.rev, h.2.rev⟩

/-- Transporting a biconvex ordering along a graph isomorphism `e : G ≃g H`. -/
theorem IsBiconvexOrdering.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {X Y : Set V} {n m : ℕ} {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (h : IsBiconvexOrdering G X Y xOrd yOrd) :
    IsBiconvexOrdering H (e '' X) (e '' Y) (xOrd.trans (Equiv.Set.image e.toEquiv X e.injective))
      (yOrd.trans (Equiv.Set.image e.toEquiv Y e.injective)) :=
  ⟨h.1.map_iso e, h.2.map_iso e⟩

/-- Every strong bipartite ordering is a biconvex ordering. -/
theorem IsStrongBipartiteOrdering.isBiconvexOrdering {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} (hS : IsStrongBipartiteOrdering G X Y xOrd yOrd) :
    IsBiconvexOrdering G X Y xOrd yOrd := by
  rw [isBiconvexOrdering_iff, isConvexOrdering_iff, isConvexOrdering_iff]
  refine ⟨⟨hS.bipartite, hS.cover, fun y hy i j k hij hjk hi hk ↦ ?_⟩,
    ⟨hS.bipartite.symm, Set.union_comm X Y ▸ hS.cover, fun x hx a b c hab hbc ha hc ↦ ?_⟩⟩
  · obtain ⟨a, rfl⟩ := mem_xOrd_of_mem yOrd hy; exact (hS.xConvex hij hjk hi.symm hk.symm).symm
  · obtain ⟨i, rfl⟩ := mem_xOrd_of_mem xOrd hx; exact hS.yConvex hab hbc ha hc

/-- A simple graph `G` is a **biconvex bipartite graph** if it admits a covering bipartition
`(X, Y)` that is both $X$-convex and $Y$-convex. -/
def IsBiconvexBipartite (G : SimpleGraph V) : Prop :=
  ∃ X Y : Set V, IsPartConvex G X Y ∧ IsPartConvex G Y X

/-- Definitional expansion of `IsBiconvexBipartite`. -/
theorem isBiconvexBipartite_def (G : SimpleGraph V) :
    IsBiconvexBipartite G = ∃ X Y : Set V, IsPartConvex G X Y ∧ IsPartConvex G Y X := by rfl

/-- Logical characterization of `IsBiconvexBipartite`. -/
@[simp, grind =]
theorem isBiconvexBipartite_iff {G : SimpleGraph V} :
    IsBiconvexBipartite G ↔ ∃ X Y : Set V, IsPartConvex G X Y ∧ IsPartConvex G Y X := by rfl

/-- Every biconvex ordering witnesses that `G` is biconvex bipartite. -/
theorem IsBiconvexOrdering.isBiconvexBipartite {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y} (h : IsBiconvexOrdering G X Y xOrd yOrd) :
    IsBiconvexBipartite G :=
  ⟨X, Y, isPartConvex_iff.mpr ⟨n, xOrd, h.1⟩, isPartConvex_iff.mpr ⟨m, yOrd, h.2⟩⟩

/-- Every biconvex bipartite graph is a convex bipartite graph. -/
theorem IsBiconvexBipartite.isConvexBipartite {G : SimpleGraph V} (h : IsBiconvexBipartite G) :
    IsConvexBipartite G := by obtain ⟨X, Y, hXY, _⟩ := h; exact hXY.isConvexBipartite

/-- Graph isomorphisms preserve and reflect `IsBiconvexBipartite`. -/
theorem iso_isBiconvexBipartite_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsBiconvexBipartite G ↔ IsBiconvexBipartite H :=
  ⟨fun ⟨X, Y, h1, h2⟩ ↦ ⟨e '' X, e '' Y, h1.map_iso e, h2.map_iso e⟩,
    fun ⟨X', Y', h1', h2'⟩ ↦ ⟨e.symm '' X', e.symm '' Y', h1'.map_iso e.symm, h2'.map_iso e.symm⟩⟩

/-- Every finite connected bipartite permutation graph is biconvex bipartite. -/
theorem IsBipartitePermutationGraph.isBiconvexBipartite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsBipartitePermutationGraph G) :
    IsBiconvexBipartite G := by
  obtain ⟨X, Y, n, m, xOrd, yOrd, hS⟩ :=
    (spinrad_bipartitePermutation_iff_strongOrdering_of_connected hconn).mp hG
  exact hS.isBiconvexOrdering.isBiconvexBipartite

/-- Every complete bipartite graph with finite parts is biconvex bipartite. -/
theorem isBiconvexBipartite_completeBipartiteGraph (α β : Type*) [Finite α] [Finite β] :
    IsBiconvexBipartite (completeBipartiteGraph α β) := by
  refine ⟨Set.range (Sum.inl : α → α ⊕ β), Set.range (Sum.inr : β → α ⊕ β),
    isPartConvex_completeBipartiteGraph α β, isPartConvex_iff.mpr ?_⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  let yOrd : Fin m ≃ ↑(Set.range (Sum.inr : β → α ⊕ β)) :=
    e.symm.trans (Equiv.ofInjective Sum.inr Sum.inr_injective)
  refine ⟨m, yOrd, isConvexOrdering_iff.mpr ⟨(IsBipartiteWith.completeBipartiteGraph α β).symm,
    by ext (a | b) <;> simp, by rintro _ ⟨a, rfl⟩ _ _ _ _ _ _ _; simp [yOrd]⟩⟩

end BiconvexDefs

/-! ### 2. Extremal Anchors, Core Subgraph $G_p$, Yu–Chen Lemma, and Abbas–Stewart Lemma -/

section BiconvexCore

variable {V : Type*}

/-- A vertex `(xOrd i).1` in `X` has an **inclusion-maximal neighborhood** among `X`-vertices if no
other `(xOrd j).1` strictly contains `G.neighborSet (xOrd i).1`. -/
def IsMaximalXNeighborhood (G : SimpleGraph V) {X : Set V} {n : ℕ}
    (xOrd : Fin n ≃ ↑X) (i : Fin n) : Prop :=
  ∀ j : Fin n, ¬ (G.neighborSet (xOrd i).1 ⊂ G.neighborSet (xOrd j).1)

private theorem isMaximalXNeighborhood_rev_iff {G : SimpleGraph V} {X : Set V} {n : ℕ}
    (xOrd : Fin n ≃ ↑X) (i : Fin n) :
    IsMaximalXNeighborhood G (Fin.revPerm.trans xOrd) i ↔ IsMaximalXNeighborhood G xOrd i.rev :=
  ⟨fun h j ↦ by simpa using h j.rev, fun h j ↦ by simpa using h j.rev⟩

private theorem exists_maximal_adj_zero {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd) :
    ∃ i : Fin n, G.Adj (xOrd i).1 (yOrd 0).1 ∧ IsMaximalXNeighborhood G xOrd i := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_adj_xOrd_of_mem_right hconn hbic.1 (NeZero.pos n) (yOrd 0).2
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ G.Adj (xOrd i).1 (yOrd 0).1)
  obtain ⟨i, hiS, himax⟩ := S.exists_max_image (fun i ↦ (rightNeighborIdx G yOrd (xOrd i).1).1)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀.symm⟩⟩
  have hadj_i0 : G.Adj (xOrd i).1 (yOrd 0).1 := (Finset.mem_filter.mp hiS).2
  refine ⟨i, hadj_i0, fun j hssub ↦ ?_⟩
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hssub.1 hadj_i0⟩
  have hle_r := Fin.le_iff_val_le_val.mpr (himax j hjS)
  obtain ⟨w, hwj, hwi⟩ := Set.exists_of_ssubset hssub
  obtain ⟨b, rfl⟩ := mem_xOrd_of_mem yOrd (hbic.isBipartiteWith.mem_of_mem_adj (xOrd j).2 hwj)
  have hadj_ir : G.Adj (xOrd i).1 (yOrd (rightNeighborIdx G yOrd (xOrd i).1)).1 := by
    rw [← rightNeighbor_def]; exact adj_rightNeighbor_of_mem hconn hbic.2 (xOrd i).2
  exact hwi (hbic.2.adj_of_le (xOrd i).2 (Fin.zero_le b)
    ((le_rightNeighborIdx (xOrd := yOrd) hwj).trans hle_r) hadj_i0 hadj_ir)

private theorem exists_maximal_adj_last {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd) :
    ∃ i : Fin n, G.Adj (xOrd i).1 (yOrd ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩).1 ∧
      IsMaximalXNeighborhood G xOrd i := by
  obtain ⟨i, hadj, hmax⟩ := exists_maximal_adj_zero hconn hbic.revY
  have hrev0 : (Fin.revPerm (0 : Fin m)) = ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ := by
    ext; simp [Fin.rev]
  exact ⟨i, by simpa [hrev0] using hadj, hmax⟩

private theorem sInf_anchorL_lt (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) :
    sInf (Fin.val '' {i : Fin n |
      G.Adj (xOrd i).1 (yOrd 0).1 ∧ IsMaximalXNeighborhood G xOrd i}) < n := by
  let cand := {i : Fin n | G.Adj (xOrd i).1 (yOrd 0).1 ∧ IsMaximalXNeighborhood G xOrd i}
  rcases cand.eq_empty_or_nonempty with hemp | ⟨i, hi⟩
  · change sInf (Fin.val '' cand) < n
    rw [hemp, Set.image_empty, Nat.sInf_empty]; exact NeZero.pos n
  · have hmem : i.val ∈ Fin.val '' cand := ⟨i, hi, rfl⟩
    exact (Nat.sInf_le hmem).trans_lt i.isLt

private theorem sSup_anchorR_lt (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) :
    sSup (Fin.val '' {i : Fin n |
      G.Adj (xOrd i).1 (yOrd ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩).1 ∧
        IsMaximalXNeighborhood G xOrd i}) < n := by
  let cand := {i : Fin n |
    G.Adj (xOrd i).1 (yOrd ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩).1 ∧
      IsMaximalXNeighborhood G xOrd i}
  rcases cand.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · change sSup (Fin.val '' cand) < n
    rw [hemp, Set.image_empty, csSup_empty]; exact NeZero.pos n
  · have hle : sSup (Fin.val '' cand) ≤ n - 1 :=
      csSup_le ⟨i₀.val, i₀, hi₀, rfl⟩ fun _ ⟨i, _, h⟩ ↦ h ▸ Nat.le_sub_one_of_lt i.isLt
    exact hle.trans_lt (Nat.sub_lt (NeZero.pos n) Nat.one_pos)

/-- Left extremal anchor index $L \in \mathrm{Fin}\,n$: the smallest index `i` adjacent to `y_0`
whose neighborhood in `G` is inclusion-maximal among `X`-vertices. -/
noncomputable def anchorLIdx (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) : Fin n :=
  ⟨sInf (Fin.val '' {i : Fin n | G.Adj (xOrd i).1 (yOrd 0).1 ∧ IsMaximalXNeighborhood G xOrd i}),
    sInf_anchorL_lt G xOrd yOrd⟩

/-- Right extremal anchor index $R \in \mathrm{Fin}\,n$: the largest index `i` adjacent to
`y_{m - 1}` whose neighborhood in `G` is inclusion-maximal among `X`-vertices. -/
noncomputable def anchorRIdx (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) : Fin n :=
  ⟨sSup (Fin.val '' {i : Fin n |
    G.Adj (xOrd i).1 (yOrd ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩).1 ∧
      IsMaximalXNeighborhood G xOrd i}), sSup_anchorR_lt G xOrd yOrd⟩

/-- In a connected biconvex graph, `anchorLIdx` is adjacent to `y_0` and has an inclusion-maximal
`X`-neighborhood, and is minimal among such indices. -/
theorem anchorLIdx_spec {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd) :
    G.Adj (xOrd (anchorLIdx G xOrd yOrd)).1 (yOrd 0).1 ∧
      IsMaximalXNeighborhood G xOrd (anchorLIdx G xOrd yOrd) ∧
      ∀ i : Fin n, G.Adj (xOrd i).1 (yOrd 0).1 → IsMaximalXNeighborhood G xOrd i →
        anchorLIdx G xOrd yOrd ≤ i := by
  obtain ⟨i₀, hi₀⟩ := exists_maximal_adj_zero hconn hbic
  let cand := {i : Fin n | G.Adj (xOrd i).1 (yOrd 0).1 ∧ IsMaximalXNeighborhood G xOrd i}
  rcases Nat.sInf_mem (⟨i₀.val, i₀, hi₀, rfl⟩ : (Fin.val '' cand).Nonempty) with
    ⟨i, ⟨hadj, hmax⟩, hval⟩
  have heq : anchorLIdx G xOrd yOrd = i := Fin.ext hval.symm
  exact ⟨heq ▸ hadj, heq ▸ hmax, fun j hj1 hj2 ↦
    Fin.le_iff_val_le_val.mpr (Nat.sInf_le ⟨j, ⟨hj1, hj2⟩, rfl⟩)⟩

/-- In a connected biconvex graph, `anchorRIdx` is adjacent to `y_{m - 1}` and has an
inclusion-maximal `X`-neighborhood, and is maximal among such indices. -/
theorem anchorRIdx_spec {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd) :
    G.Adj (xOrd (anchorRIdx G xOrd yOrd)).1
        (yOrd ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩).1 ∧
      IsMaximalXNeighborhood G xOrd (anchorRIdx G xOrd yOrd) ∧
      ∀ i : Fin n, G.Adj (xOrd i).1 (yOrd ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩).1 →
        IsMaximalXNeighborhood G xOrd i → i ≤ anchorRIdx G xOrd yOrd := by
  obtain ⟨i₀, hi₀⟩ := exists_maximal_adj_last hconn hbic
  let cand := {i : Fin n |
    G.Adj (xOrd i).1 (yOrd ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩).1 ∧
      IsMaximalXNeighborhood G xOrd i}
  have hbdd : BddAbove (Fin.val '' cand) := (Set.toFinite _).bddAbove
  rcases Nat.sSup_mem (⟨i₀.val, i₀, hi₀, rfl⟩ : (Fin.val '' cand).Nonempty) hbdd with
    ⟨i, ⟨hadj, hmax⟩, hval⟩
  have heq : anchorRIdx G xOrd yOrd = i := Fin.ext hval.symm
  exact ⟨heq ▸ hadj, heq ▸ hmax, fun j hj1 hj2 ↦
    Fin.le_iff_val_le_val.mpr (le_csSup hbdd ⟨j, ⟨hj1, hj2⟩, rfl⟩)⟩

/-- If `anchorRIdx < anchorLIdx`, reversing `xOrd` flips the anchors so
`anchorLIdx ≤ anchorRIdx`. -/
theorem anchorLIdx_le_anchorRIdx_of_revX {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hlt : anchorRIdx G xOrd yOrd < anchorLIdx G xOrd yOrd) :
    anchorLIdx G (Fin.revPerm.trans xOrd) yOrd ≤ anchorRIdx G (Fin.revPerm.trans xOrd) yOrd := by
  obtain ⟨hadjL, hmaxL, _⟩ := anchorLIdx_spec hconn hbic
  obtain ⟨hadjR, hmaxR, _⟩ := anchorRIdx_spec hconn hbic
  obtain ⟨_, _, hminL'⟩ := anchorLIdx_spec hconn hbic.revX
  obtain ⟨_, _, hmaxR'⟩ := anchorRIdx_spec hconn hbic.revX
  have hL' := hminL' (anchorLIdx G xOrd yOrd).rev (by simpa using hadjL)
    ((isMaximalXNeighborhood_rev_iff xOrd _).mpr (by simpa using hmaxL))
  have hR' := hmaxR' (anchorRIdx G xOrd yOrd).rev (by simpa using hadjR)
    ((isMaximalXNeighborhood_rev_iff xOrd _).mpr (by simpa using hmaxR))
  exact hL'.trans ((Fin.rev_lt_rev.mpr hlt).le.trans hR')

/-- Simultaneously reversing `xOrd` and `yOrd` maps `anchorLIdx` to `(anchorRIdx).rev` and
`anchorRIdx` to `(anchorLIdx).rev`. -/
theorem anchor_rev_eq {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd) :
    anchorLIdx G (Fin.revPerm.trans xOrd) (Fin.revPerm.trans yOrd) = (anchorRIdx G xOrd yOrd).rev ∧
      anchorRIdx G (Fin.revPerm.trans xOrd) (Fin.revPerm.trans yOrd) =
        (anchorLIdx G xOrd yOrd).rev := by
  obtain ⟨hadjL, hmaxL, hminL⟩ := anchorLIdx_spec hconn hbic
  obtain ⟨hadjR, hmaxR, hmaxR_le⟩ := anchorRIdx_spec hconn hbic
  obtain ⟨hadjL', hmaxL', hminL'⟩ := anchorLIdx_spec hconn hbic.rev
  obtain ⟨hadjR', hmaxR', hmaxR_le'⟩ := anchorRIdx_spec hconn hbic.rev
  have hy0_rev : (Fin.revPerm (0 : Fin m)) = ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ := by
    ext; simp [Fin.rev]
  have hylast_rev : (Fin.revPerm (⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ : Fin m)) = 0 := by
    ext; simp [Fin.rev]; have := NeZero.pos m; omega
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact hminL' _ (by simpa [hy0_rev] using hadjR)
      (by rw [isMaximalXNeighborhood_rev_iff, Fin.rev_rev]; exact hmaxR)
  · rw [← Fin.rev_le_rev, Fin.rev_rev]
    exact hmaxR_le _ (by simpa [hy0_rev] using hadjL')
      ((isMaximalXNeighborhood_rev_iff xOrd _).mp hmaxL')
  · rw [← Fin.rev_le_rev, Fin.rev_rev]
    exact hminL _ (by simpa [hylast_rev] using hadjR')
      ((isMaximalXNeighborhood_rev_iff xOrd _).mp hmaxR')
  · exact hmaxR_le' _ (by simpa [hylast_rev] using hadjL)
      (by rw [isMaximalXNeighborhood_rev_iff, Fin.rev_rev]; exact hmaxL)

private lemma exists_adj_boundary_walk {G : SimpleGraph V} {U : Set V} {a b : V}
    (W : G.Walk a b) (ha : a ∈ U) (hb : b ∉ U) : ∃ u ∈ U, ∃ v ∉ U, G.Adj u v := by
  induction W with
  | nil => exact absurd ha hb
  | @cons x y _ hxy _ ih => by_cases hy : y ∈ U; exacts [ih hy hb, ⟨x, ha, y, hy, hxy⟩]

private lemma exists_adj_lt_of_side {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (mid : Fin n) (b : Fin m) (side : Fin n → Prop)
    (hside_not : ∀ k : Fin n, side k → ¬ G.Adj (xOrd k).1 (yOrd b).1)
    (hbetween : ∀ k₁ k₂ : Fin n, side k₁ → ¬ side k₂ →
      (k₁ ≤ mid ∧ mid ≤ k₂) ∨ (k₂ ≤ mid ∧ mid ≤ k₁))
    {k₀ : Fin n} (hk₀ : side k₀) (hk₀_lt : ∀ c : Fin m, G.Adj (xOrd k₀).1 (yOrd c).1 → c < b) :
    ∃ c : Fin m, c < b ∧ G.Adj (xOrd mid).1 (yOrd c).1 := by
  let U : Set V := {x : V | ∃ k : Fin n, side k ∧
      (∀ c : Fin m, G.Adj (xOrd k).1 (yOrd c).1 → c < b) ∧ x = (xOrd k).1} ∪
    {y : V | ∃ c : Fin m, c < b ∧ (∃ k : Fin n, side k ∧ G.Adj (xOrd k).1 (yOrd c).1) ∧
      y = (yOrd c).1}
  have hbU : (yOrd b).1 ∉ U := by
    rintro (⟨k, _, _, heq⟩ | ⟨c, hcb, _, heq⟩)
    · exact Set.disjoint_left.mp hbic.isBipartiteWith.disjoint (heq.symm ▸ (xOrd k).2) (yOrd b).2
    · exact lt_irrefl b ((yOrd.injective (Subtype.ext heq)) ▸ hcb)
  obtain ⟨W⟩ := hconn (xOrd k₀).1 (yOrd b).1
  obtain ⟨u, huU, v, hvU, hadj⟩ := exists_adj_boundary_walk W (Or.inl ⟨k₀, hk₀, hk₀_lt, rfl⟩) hbU
  rcases huU with ⟨k, hsk, hk_lt, rfl⟩ | ⟨c, hcb, ⟨k₁, hsk₁, hadj_k₁⟩, rfl⟩
  · obtain ⟨c, rfl⟩ := mem_xOrd_of_mem yOrd (hbic.isBipartiteWith.mem_of_mem_adj (xOrd k).2 hadj)
    exact absurd (Or.inr ⟨c, hk_lt c hadj, ⟨k, hsk, hadj⟩, rfl⟩) hvU
  · obtain ⟨k₂, rfl⟩ := mem_xOrd_of_mem xOrd
      (hbic.isBipartiteWith.mem_of_mem_adj' (yOrd c).2 hadj.symm)
    have hnot_sk₂ : ¬ side k₂ := fun hsk₂ ↦ by
      have hex_ge : ∃ d : Fin m, b ≤ d ∧ G.Adj (xOrd k₂).1 (yOrd d).1 := by
        by_contra hno; push Not at hno
        exact hvU (Or.inl ⟨k₂, hsk₂, fun d hd ↦ lt_of_not_ge fun hge ↦ hno d hge hd, rfl⟩)
      obtain ⟨d, hbd, hadj_d⟩ := hex_ge
      exact hside_not k₂ hsk₂ (hbic.2.adj_of_le (xOrd k₂).2 hcb.le hbd hadj.symm hadj_d)
    rcases hbetween k₁ k₂ hsk₁ hnot_sk₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨c, hcb, (hbic.1.adj_of_le (yOrd c).2 h1 h2 hadj_k₁.symm hadj).symm⟩
    · exact ⟨c, hcb, (hbic.1.adj_of_le (yOrd c).2 h1 h2 hadj hadj_k₁.symm).symm⟩

/-- **Abbas–Stewart nested left-tail lemma**: when `anchorLIdx ≤ anchorRIdx`, for every
`i ≤ j ≤ anchorLIdx`, `G.neighborSet (xOrd i).1 ⊆ G.neighborSet (xOrd j).1`. -/
theorem biconvexCore_neighborSet_subset_left {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    {i j : Fin n} (hij : i ≤ j) (hjL : j ≤ anchorLIdx G xOrd yOrd) :
    G.neighborSet (xOrd i).1 ⊆ G.neighborSet (xOrd j).1 := by
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · exact Set.Subset.rfl
  intro w hwi
  obtain ⟨b, rfl⟩ := mem_xOrd_of_mem yOrd (hbic.isBipartiteWith.mem_of_mem_adj (xOrd i).2 hwi)
  change G.Adj (xOrd j).1 (yOrd b).1; by_contra hnot_jb
  have hside_not : ∀ k : Fin n, j ≤ k → ¬ G.Adj (xOrd k).1 (yOrd b).1 := fun k hjk hkb ↦
    hnot_jb (hbic.1.adj_of_le (yOrd b).2 hij_lt.le hjk hwi.symm hkb.symm).symm
  have hbetween : ∀ k₁ k₂ : Fin n, j ≤ k₁ → ¬ j ≤ k₂ →
      (k₁ ≤ j ∧ j ≤ k₂) ∨ (k₂ ≤ j ∧ j ≤ k₁) := fun _ _ hk₁ hk₂ ↦ Or.inr ⟨le_of_not_ge hk₂, hk₁⟩
  obtain ⟨hadjL, _, _⟩ := anchorLIdx_spec hconn hbic
  obtain ⟨hadjR, _, _⟩ := anchorRIdx_spec hconn hbic
  have hL_lt : ∀ c : Fin m, G.Adj (xOrd (anchorLIdx G xOrd yOrd)).1 (yOrd c).1 → c < b :=
    fun c hLc ↦ lt_of_not_ge fun hbc ↦
      hside_not _ hjL (hbic.2.adj_of_le (xOrd _).2 (Fin.zero_le b) hbc hadjL hLc)
  obtain ⟨c₁, hc₁, hadj_jc₁⟩ :=
    exists_adj_lt_of_side hconn hbic j b (fun k ↦ j ≤ k) hside_not hbetween hjL hL_lt
  have hside_not_rev : ∀ k : Fin n, j ≤ k →
      ¬ G.Adj (xOrd k).1 ((Fin.revPerm.trans yOrd) b.rev).1 := fun k hjk ↦ by
    simpa using hside_not k hjk
  have hy0_rev : (Fin.revPerm (0 : Fin m)) = ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ := by
    ext; simp [Fin.rev]
  have hadjR_rev : G.Adj (xOrd (anchorRIdx G xOrd yOrd)).1 ((Fin.revPerm.trans yOrd) 0).1 := by
    simpa [hy0_rev] using hadjR
  have hR_lt_rev : ∀ c : Fin m,
      G.Adj (xOrd (anchorRIdx G xOrd yOrd)).1 ((Fin.revPerm.trans yOrd) c).1 → c < b.rev :=
    fun c hRc ↦ lt_of_not_ge fun hbc ↦ hside_not_rev _ (hjL.trans hLR)
      (hbic.revY.2.adj_of_le (xOrd _).2 (Fin.zero_le b.rev) hbc hadjR_rev hRc)
  obtain ⟨c₂_rev, hc₂_rev, hadj_jc₂⟩ := exists_adj_lt_of_side hconn hbic.revY j b.rev
    (fun k ↦ j ≤ k) hside_not_rev hbetween (hjL.trans hLR) hR_lt_rev
  exact hnot_jb (hbic.2.adj_of_le (xOrd j).2 hc₁.le (by simpa using (Fin.rev_lt_rev.mpr hc₂_rev).le)
    hadj_jc₁ (by simpa using hadj_jc₂))

/-- **Abbas–Stewart nested right-tail lemma**: when `anchorLIdx ≤ anchorRIdx`, for every
`anchorRIdx ≤ j ≤ i`, `G.neighborSet (xOrd i).1 ⊆ G.neighborSet (xOrd j).1`. -/
theorem biconvexCore_neighborSet_subset_right {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    {j i : Fin n} (hRj : anchorRIdx G xOrd yOrd ≤ j) (hji : j ≤ i) :
    G.neighborSet (xOrd i).1 ⊆ G.neighborSet (xOrd j).1 := by
  obtain ⟨hLrev, hRrev⟩ := anchor_rev_eq hconn hbic
  have hLR' : anchorLIdx G (Fin.revPerm.trans xOrd) (Fin.revPerm.trans yOrd) ≤
      anchorRIdx G (Fin.revPerm.trans xOrd) (Fin.revPerm.trans yOrd) := by
    rw [hLrev, hRrev]; exact Fin.rev_le_rev.mpr hLR
  have hjL' : j.rev ≤ anchorLIdx G (Fin.revPerm.trans xOrd) (Fin.revPerm.trans yOrd) := by
    rw [hLrev]; exact Fin.rev_le_rev.mpr hRj
  simpa using biconvexCore_neighborSet_subset_left hconn hbic.rev hLR' (Fin.rev_le_rev.mpr hji) hjL'

private theorem biconvexCore_half_cross {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd) {i k : Fin n} {a c : Fin m}
    (hLi : anchorLIdx G xOrd yOrd ≤ i) (hik : i ≤ k) (hac : a ≤ c)
    (hic : G.Adj (xOrd i).1 (yOrd c).1) (hka : G.Adj (xOrd k).1 (yOrd a).1) :
    G.Adj (xOrd i).1 (yOrd a).1 := by
  rcases eq_or_lt_of_le hik with rfl | hik_lt; · exact hka
  rcases eq_or_lt_of_le hac with rfl | hac_lt; · exact hic
  by_contra hnot_ia
  have hside_not : ∀ s : Fin n, s ≤ i → ¬ G.Adj (xOrd s).1 (yOrd a).1 := fun s hsi hsa ↦
    hnot_ia (hbic.1.adj_of_le (yOrd a).2 hsi hik_lt.le hsa.symm hka.symm).symm
  obtain ⟨hadjL, _, _⟩ := anchorLIdx_spec hconn hbic
  have hL_lt : ∀ d : Fin m, G.Adj (xOrd (anchorLIdx G xOrd yOrd)).1 (yOrd d).1 → d < a :=
    fun d hLd ↦ lt_of_not_ge fun had ↦
      hside_not _ hLi (hbic.2.adj_of_le (xOrd _).2 (Fin.zero_le a) had hadjL hLd)
  obtain ⟨d, hda, hadj_id⟩ := exists_adj_lt_of_side hconn hbic i a (fun s ↦ s ≤ i) hside_not
    (fun _ _ hk₁ hk₂ ↦ Or.inl ⟨hk₁, le_of_not_ge hk₂⟩) hLi hL_lt
  exact hnot_ia (hbic.2.adj_of_le (xOrd i).2 hda.le hac_lt.le hadj_id hic)

/-- Cross-closure $(\star)$ on the core interval `[anchorLIdx, anchorRIdx]` in a connected biconvex
graph. -/
theorem biconvexCore_cross {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd) {i k : Fin n} {a c : Fin m}
    (hLi : anchorLIdx G xOrd yOrd ≤ i) (hik : i ≤ k) (hkR : k ≤ anchorRIdx G xOrd yOrd)
    (hac : a ≤ c) (hic : G.Adj (xOrd i).1 (yOrd c).1) (hka : G.Adj (xOrd k).1 (yOrd a).1) :
    G.Adj (xOrd i).1 (yOrd a).1 ∧ G.Adj (xOrd k).1 (yOrd c).1 := by
  refine ⟨biconvexCore_half_cross hconn hbic hLi hik hac hic hka, ?_⟩
  obtain ⟨hLrev, _⟩ := anchor_rev_eq hconn hbic
  have hLk' : anchorLIdx G (Fin.revPerm.trans xOrd) (Fin.revPerm.trans yOrd) ≤ k.rev := by
    rw [hLrev]; exact Fin.rev_le_rev.mpr hkR
  simpa using biconvexCore_half_cross hconn hbic.rev hLk' (Fin.rev_le_rev.mpr hik)
    (Fin.rev_le_rev.mpr hac) (by simpa using hka) (by simpa using hic)

/-- Core $X$-subset $X_p = \{ (\mathrm{xOrd}\,i).1 : L \le i \le R \}$. -/
@[expose]
def biconvexCoreX (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) : Set V :=
  {v : V | ∃ i : Fin n, anchorLIdx G xOrd yOrd ≤ i ∧ i ≤ anchorRIdx G xOrd yOrd ∧ v = (xOrd i).1}

/-- Vertex set $X_p \cup Y$ of the core induced subgraph $G_p$. -/
@[expose]
def biconvexCoreVerts (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) : Set V :=
  biconvexCoreX G xOrd yOrd ∪ Y

/-- Core induced subgraph $G_p = G[X_p \cup Y]$ of a biconvex graph. -/
@[expose]
def biconvexCoreGraph (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) :
    SimpleGraph ↑(biconvexCoreVerts G xOrd yOrd) :=
  G.induce (biconvexCoreVerts G xOrd yOrd)

/-- Adjacency in `biconvexCoreGraph` coincides with adjacency in `G` on underlying vertices. -/
@[simp]
theorem biconvexCoreGraph_adj {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    {u v : ↑(biconvexCoreVerts G xOrd yOrd)} :
    (biconvexCoreGraph G xOrd yOrd).Adj u v ↔ G.Adj u.1 v.1 := by rfl

/-- Left part of `biconvexCoreGraph` inside the subtype `↑(biconvexCoreVerts G xOrd yOrd)`. -/
@[expose]
def biconvexCorePartX (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) :
    Set ↑(biconvexCoreVerts G xOrd yOrd) := {w | w.1 ∈ biconvexCoreX G xOrd yOrd}

/-- Right part of `biconvexCoreGraph` inside the subtype `↑(biconvexCoreVerts G xOrd yOrd)`. -/
@[expose]
def biconvexCorePartY (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) :
    Set ↑(biconvexCoreVerts G xOrd yOrd) := {w | w.1 ∈ Y}

/-- Cardinality `(anchorRIdx).val - (anchorLIdx).val + 1` of `biconvexCorePartX`. -/
@[expose]
noncomputable def biconvexCoreCardX (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) : ℕ :=
  (anchorRIdx G xOrd yOrd).1 - (anchorLIdx G xOrd yOrd).1 + 1

/-- Definitional expansion of `biconvexCoreCardX`. -/
theorem biconvexCoreCardX_def (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) :
    biconvexCoreCardX G xOrd yOrd =
      (anchorRIdx G xOrd yOrd).1 - (anchorLIdx G xOrd yOrd).1 + 1 := by rfl

/-- Order-preserving enumeration of `biconvexCorePartX` when `anchorLIdx ≤ anchorRIdx`. -/
noncomputable def biconvexCoreXOrd {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd) :
    Fin (biconvexCoreCardX G xOrd yOrd) ≃ ↑(biconvexCorePartX G xOrd yOrd) where
  toFun t :=
    let idx : Fin n := ⟨(anchorLIdx G xOrd yOrd).1 + t.1, by
      have ht := t.isLt; dsimp [biconvexCoreCardX] at ht
      have : (anchorLIdx G xOrd yOrd).1 ≤ (anchorRIdx G xOrd yOrd).1 := hLR
      have := (anchorRIdx G xOrd yOrd).isLt; omega⟩
    have hmemX : (xOrd idx).1 ∈ biconvexCoreX G xOrd yOrd :=
      ⟨idx, Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _), Fin.le_iff_val_le_val.mpr (by
        have ht := t.isLt; dsimp [biconvexCoreCardX] at ht
        have : (anchorLIdx G xOrd yOrd).1 ≤ (anchorRIdx G xOrd yOrd).1 := hLR
        dsimp [idx]; omega), rfl⟩
    ⟨⟨(xOrd idx).1, Or.inl hmemX⟩, hmemX⟩
  invFun w :=
    let i : Fin n := xOrd.symm ⟨w.1.1, by
      rcases w.2 with ⟨i', _, _, heq⟩; rw [heq]; exact (xOrd i').2⟩
    ⟨i.1 - (anchorLIdx G xOrd yOrd).1, by
      rcases w.2 with ⟨i', hLi', hi'R, heq⟩
      have hi_eq : i = i' := by apply xOrd.injective; ext; simpa [i] using heq
      have h1 : (anchorLIdx G xOrd yOrd).1 ≤ i.1 := hi_eq ▸ hLi'
      have h2 : i.1 ≤ (anchorRIdx G xOrd yOrd).1 := hi_eq ▸ hi'R
      dsimp [biconvexCoreCardX]; omega⟩
  left_inv t := by ext; simp only [Subtype.coe_eta, Equiv.symm_apply_apply]; omega
  right_inv w := by
    rcases w with ⟨⟨v, hvS⟩, hwX⟩
    rcases hwX with ⟨i, hLi, hiR, hv⟩
    have hv' : v = (xOrd i).1 := hv
    have hvX : v ∈ X := by rw [hv']; exact (xOrd i).2
    apply Subtype.ext; apply Subtype.ext
    have hi_eq : xOrd.symm ⟨v, hvX⟩ = i := by apply xOrd.injective; ext; simp [hv']
    have h1 : (anchorLIdx G xOrd yOrd).1 ≤ i.1 := hLi
    change (xOrd ⟨(anchorLIdx G xOrd yOrd).1 +
      ((xOrd.symm ⟨v, hvX⟩).1 - (anchorLIdx G xOrd yOrd).1), _⟩).1 = v
    simp only [hi_eq, Nat.add_sub_of_le h1, Fin.eta]; exact hv'.symm

/-- Underlying `V`-vertex of `biconvexCoreXOrd hLR t`. -/
@[simp]
theorem biconvexCoreXOrd_coe_val {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd)
    (t : Fin (biconvexCoreCardX G xOrd yOrd)) :
    ((biconvexCoreXOrd hLR t).1).1 =
      (xOrd ⟨(anchorLIdx G xOrd yOrd).1 + t.1, by
        have ht := t.isLt; dsimp [biconvexCoreCardX] at ht
        have : (anchorLIdx G xOrd yOrd).1 ≤ (anchorRIdx G xOrd yOrd).1 := hLR
        have := (anchorRIdx G xOrd yOrd).isLt; omega⟩).1 := by rfl

/-- The last index of `biconvexCoreXOrd hLR` maps to `(xOrd (anchorRIdx G xOrd yOrd)).1`. -/
theorem biconvexCoreXOrd_last_coe_val {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd) :
    ((biconvexCoreXOrd hLR ⟨biconvexCoreCardX G xOrd yOrd - 1,
      Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩).1).1 =
      (xOrd (anchorRIdx G xOrd yOrd)).1 := by
  have hle : (anchorLIdx G xOrd yOrd).1 ≤ (anchorRIdx G xOrd yOrd).1 := hLR
  have hidx : (⟨(anchorLIdx G xOrd yOrd).1 + (biconvexCoreCardX G xOrd yOrd - 1),
      by have := (anchorRIdx G xOrd yOrd).isLt; rw [biconvexCoreCardX_def]; omega⟩ : Fin n) =
      anchorRIdx G xOrd yOrd := by
    ext; simp [biconvexCoreCardX_def]; omega
  simpa [biconvexCoreXOrd_coe_val] using congrArg (fun idx ↦ (xOrd idx).1) hidx

/-- Enumeration of `biconvexCorePartY` induced by `yOrd`. -/
noncomputable def biconvexCoreYOrd (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) :
    Fin m ≃ ↑(biconvexCorePartY G xOrd yOrd) where
  toFun b := ⟨⟨(yOrd b).1, Or.inr (yOrd b).2⟩, (yOrd b).2⟩
  invFun w := yOrd.symm ⟨w.1.1, w.2⟩
  left_inv b := by
    apply yOrd.injective; ext
    change (yOrd (yOrd.symm ⟨(yOrd b).1, (yOrd b).2⟩)).1 = (yOrd b).1; simp
  right_inv w := by
    rcases w with ⟨⟨v, hvS⟩, hvY⟩; apply Subtype.ext; apply Subtype.ext
    change (yOrd (yOrd.symm ⟨v, hvY⟩)).1 = v; simp

/-- Underlying `V`-vertex of `biconvexCoreYOrd G xOrd yOrd b`. -/
@[simp]
theorem biconvexCoreYOrd_coe_val (G : SimpleGraph V) {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y) (b : Fin m) :
    ((biconvexCoreYOrd G xOrd yOrd b).1).1 = (yOrd b).1 := by rfl

/-- When `anchorLIdx ≤ anchorRIdx`, the core induced subgraph `G_p` is connected. -/
theorem biconvexCoreGraph_connected {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd) :
    (biconvexCoreGraph G xOrd yOrd).Connected := by
  let S_p := biconvexCoreVerts G xOrd yOrd
  let L := anchorLIdx G xOrd yOrd; let R := anchorRIdx G xOrd yOrd
  have hxL_mem : (xOrd L).1 ∈ S_p := Or.inl ⟨L, le_rfl, hLR, rfl⟩
  have hxR_mem : (xOrd R).1 ∈ S_p := Or.inl ⟨R, hLR, le_rfl, rfl⟩
  let r : V → ↑S_p := fun v ↦ by
    classical
    exact if hv : v ∈ S_p then ⟨v, hv⟩ else
      have hvX : v ∈ X := (hbic.union_eq_univ ▸ Set.mem_univ v).resolve_right (hv ∘ Or.inr)
      if xOrd.symm ⟨v, hvX⟩ < L then ⟨(xOrd L).1, hxL_mem⟩ else ⟨(xOrd R).1, hxR_mem⟩
  have hr_self : ∀ u : ↑S_p, r u.1 = u := fun ⟨u, hu⟩ ↦ by simp [r, hu]
  have hr_adj : ∀ {u v : V}, G.Adj u v →
      (biconvexCoreGraph G xOrd yOrd).Reachable (r u) (r v) := fun {u v} huv ↦ by
    suffices h1 : ∀ {a b : V}, a ∈ X → b ∈ Y → G.Adj a b →
        (biconvexCoreGraph G xOrd yOrd).Adj (r a) (r b) by
      rcases hbic.isBipartiteWith.mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
      · exact (h1 huX hvY huv).reachable
      · exact (h1 hvX huY huv.symm).symm.reachable
    intro a b haX hbY hab
    have hrb : r b = ⟨b, Or.inr hbY⟩ := by simp [r, show b ∈ S_p from Or.inr hbY]
    rw [hrb]; by_cases haS : a ∈ S_p
    · have hra : r a = ⟨a, haS⟩ := by simp [r, haS]
      rw [hra]; exact hab
    · obtain ⟨i, rfl⟩ := mem_xOrd_of_mem xOrd haX
      have hnot_range : ¬ (L ≤ i ∧ i ≤ R) := fun ⟨h1, h2⟩ ↦ haS (Or.inl ⟨i, h1, h2, rfl⟩)
      by_cases hiL : i < L
      · have hra : r (xOrd i).1 = ⟨(xOrd L).1, hxL_mem⟩ := by simp [r, haS, Subtype.coe_eta, hiL]
        rw [hra]; exact biconvexCore_neighborSet_subset_left hconn hbic hLR hiL.le le_rfl hab
      · have hRi : R ≤ i := le_of_lt (lt_of_not_ge fun hiR ↦ hnot_range ⟨le_of_not_gt hiL, hiR⟩)
        have hra : r (xOrd i).1 = ⟨(xOrd R).1, hxR_mem⟩ := by simp [r, haS, Subtype.coe_eta, hiL]
        rw [hra]; exact biconvexCore_neighborSet_subset_right hconn hbic hLR le_rfl hRi hab
  have : Nonempty ↑S_p := ⟨⟨(xOrd L).1, hxL_mem⟩⟩
  refine ⟨fun a b ↦ ?_⟩; obtain ⟨W⟩ := hconn a.1 b.1
  have hwalk : ∀ {u v : V} (_ : G.Walk u v),
      (biconvexCoreGraph G xOrd yOrd).Reachable (r u) (r v) := fun Q ↦ by
    induction Q with
    | nil => exact .rfl
    | cons hxy _ ih => exact (hr_adj hxy).trans ih
  rw [← hr_self a, ← hr_self b]; exact hwalk W

/-- **Abbas–Stewart strong ordering of $G_p$**: when `anchorLIdx ≤ anchorRIdx`,
`(biconvexCoreXOrd hLR, biconvexCoreYOrd G xOrd yOrd)` is a strong bipartite ordering of
`biconvexCoreGraph G xOrd yOrd`. -/
theorem biconvexCore_isStrongBipartiteOrdering {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd) :
    IsStrongBipartiteOrdering (biconvexCoreGraph G xOrd yOrd)
      (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd)
      (biconvexCoreXOrd hLR) (biconvexCoreYOrd G xOrd yOrd) := by
  have hbip_p : (biconvexCoreGraph G xOrd yOrd).IsBipartiteWith
      (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd) := by
    refine ⟨Set.disjoint_left.mpr fun w ⟨i, _, _, heq⟩ hwY ↦
      Set.disjoint_left.mp hbic.isBipartiteWith.disjoint
        (by rw [heq]; exact (xOrd i).2) hwY, fun u v hadj ↦ ?_⟩
    rw [biconvexCoreGraph_adj] at hadj
    rcases u.2 with ⟨i, hLi, hiR, hu⟩ | huY <;> rcases v.2 with ⟨j, hLj, hjR, hv⟩ | hvY
    · have huX : u.1 ∈ X := by rw [hu]; exact (xOrd i).2
      have hvX : v.1 ∈ X := by rw [hv]; exact (xOrd j).2
      exact False.elim (Set.disjoint_left.mp hbic.isBipartiteWith.disjoint hvX
        (hbic.isBipartiteWith.mem_of_mem_adj huX hadj))
    · exact Or.inl ⟨⟨i, hLi, hiR, hu⟩, hvY⟩
    · exact Or.inr ⟨huY, ⟨j, hLj, hjR, hv⟩⟩
    · exact False.elim (Set.disjoint_left.mp hbic.isBipartiteWith.disjoint
        (hbic.isBipartiteWith.mem_of_mem_adj' huY hadj.symm) hvY)
  have hcov_p : biconvexCorePartX G xOrd yOrd ∪ biconvexCorePartY G xOrd yOrd = Set.univ := by
    ext w; simp only [Set.mem_union, Set.mem_univ, iff_true]; exact w.2
  have hconn_p := biconvexCoreGraph_connected hconn hbic hLR
  have hnoIso : ∀ w : ↑(biconvexCoreVerts G xOrd yOrd),
      ∃ z : ↑(biconvexCoreVerts G xOrd yOrd), (biconvexCoreGraph G xOrd yOrd).Adj w z := fun w ↦ by
    let x₀ := biconvexCoreXOrd hLR ⟨0, Nat.succ_pos _⟩
    let y₀ := biconvexCoreYOrd G xOrd yOrd 0
    by_cases hwx : w = x₀.1
    · refine exists_adj_of_ne hconn_p (v := y₀.1) fun hwy ↦ ?_
      exact Set.disjoint_left.mp hbip_p.disjoint x₀.2 (by rw [← hwx, hwy]; exact y₀.2)
    · exact exists_adj_of_ne hconn_p hwx
  refine IsStrongBipartiteOrdering.of_forall_exists_adj hbip_p hcov_p hnoIso fun t₁ t₂ a c ht hac
    htc hka ↦ ?_
  let i₁ : Fin n := ⟨(anchorLIdx G xOrd yOrd).1 + t₁.1, by
    have := t₁.isLt; dsimp [biconvexCoreCardX] at this
    have : (anchorLIdx G xOrd yOrd).1 ≤ (anchorRIdx G xOrd yOrd).1 := hLR
    have := (anchorRIdx G xOrd yOrd).isLt; omega⟩
  let i₂ : Fin n := ⟨(anchorLIdx G xOrd yOrd).1 + t₂.1, by
    have := t₂.isLt; dsimp [biconvexCoreCardX] at this
    have : (anchorLIdx G xOrd yOrd).1 ≤ (anchorRIdx G xOrd yOrd).1 := hLR
    have := (anchorRIdx G xOrd yOrd).isLt; omega⟩
  exact biconvexCore_cross hconn hbic (Fin.le_iff_val_le_val.mpr (Nat.le_add_right _ _))
    (Fin.le_iff_val_le_val.mpr (Nat.add_le_add_left ht _)) (Fin.le_iff_val_le_val.mpr (by
      have := t₂.isLt; dsimp [biconvexCoreCardX] at this
      have : (anchorLIdx G xOrd yOrd).1 ≤ (anchorRIdx G xOrd yOrd).1 := hLR; dsimp [i₂]; omega))
    hac htc hka

/-- **Yu and Chen's lemma**: in a connected biconvex graph with `anchorLIdx ≤ anchorRIdx`, the core
induced subgraph $G_p = G[X_p \cup Y]$ is a bipartite permutation graph. -/
theorem lem_yu {G : SimpleGraph V} {X Y : Set V} {n m : ℕ}
    [NeZero n] [NeZero m] {xOrd : Fin n ≃ ↑X} {yOrd : Fin m ≃ ↑Y}
    (hconn : G.Connected) (hbic : IsBiconvexOrdering G X Y xOrd yOrd)
    (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd) :
    IsBipartitePermutationGraph (biconvexCoreGraph G xOrd yOrd) :=
  (biconvexCore_isStrongBipartiteOrdering hconn hbic hLR).isBipartitePermutationGraph
    (biconvexCoreGraph_connected hconn hbic hLR)

/-- **Abbas and Stewart's lemma**: every connected biconvex graph with nonempty parts `(X, Y)`
admits a biconvex ordering `(xOrd, yOrd)` with `anchorLIdx ≤ anchorRIdx` such that:
- `(a)` $G_p = G[X_p \cup Y]$ is a connected bipartite permutation graph,
- `(b)` the induced ordering `(biconvexCoreXOrd, biconvexCoreYOrd)` is a strong bipartite ordering
  of $G_p$, and
- `(c)` neighborhoods are nested along both tails:
  `G.neighborSet (xOrd i).1 ⊆ G.neighborSet (xOrd j).1` whenever `i < j ≤ anchorLIdx` or
  `anchorRIdx ≤ j < i`. -/
theorem lem_lorna {G : SimpleGraph V} {X Y : Set V}
    (hconn : G.Connected) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hpX : IsPartConvex G X Y) (hpY : IsPartConvex G Y X) :
    ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m) (xOrd : Fin n ≃ ↑X) (yOrd : Fin m ≃ ↑Y)
      (hLR : anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd),
      IsBiconvexOrdering G X Y xOrd yOrd ∧ (biconvexCoreGraph G xOrd yOrd).Connected ∧
      IsBipartitePermutationGraph (biconvexCoreGraph G xOrd yOrd) ∧
      IsStrongBipartiteOrdering (biconvexCoreGraph G xOrd yOrd)
        (biconvexCorePartX G xOrd yOrd) (biconvexCorePartY G xOrd yOrd)
        (biconvexCoreXOrd hLR) (biconvexCoreYOrd G xOrd yOrd) ∧
      (∀ i j : Fin n,
        (i < j ∧ j ≤ anchorLIdx G xOrd yOrd) ∨ (anchorRIdx G xOrd yOrd ≤ j ∧ j < i) →
          G.neighborSet (xOrd i).1 ⊆ G.neighborSet (xOrd j).1) := by
  obtain ⟨n, xOrd₀, hcx⟩ := isPartConvex_iff.mp hpX
  obtain ⟨m, yOrd, hcy⟩ := isPartConvex_iff.mp hpY
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨y₀, hy₀⟩ := hY
  let _ : NeZero n := ⟨(xOrd₀.symm ⟨x₀, hx₀⟩).pos.ne'⟩
  let _ : NeZero m := ⟨(yOrd.symm ⟨y₀, hy₀⟩).pos.ne'⟩
  have hbic₀ : IsBiconvexOrdering G X Y xOrd₀ yOrd := ⟨hcx, hcy⟩
  have hex : ∃ xOrd : Fin n ≃ ↑X,
      IsBiconvexOrdering G X Y xOrd yOrd ∧ anchorLIdx G xOrd yOrd ≤ anchorRIdx G xOrd yOrd :=
    (le_or_gt (anchorLIdx G xOrd₀ yOrd) (anchorRIdx G xOrd₀ yOrd)).elim
      (fun hle ↦ ⟨xOrd₀, hbic₀, hle⟩)
      (fun hgt ↦ ⟨Fin.revPerm.trans xOrd₀, hbic₀.revX,
        anchorLIdx_le_anchorRIdx_of_revX hconn hbic₀ hgt⟩)
  obtain ⟨xOrd, hbic, hLR⟩ := hex
  refine ⟨n, m, inferInstance, inferInstance, xOrd, yOrd, hLR, hbic,
    biconvexCoreGraph_connected hconn hbic hLR, lem_yu hconn hbic hLR,
    biconvexCore_isStrongBipartiteOrdering hconn hbic hLR, fun i j h ↦ h.elim
      (fun ⟨hij, hjL⟩ ↦ biconvexCore_neighborSet_subset_left hconn hbic hLR hij.le hjL)
      (fun ⟨hRj, hji⟩ ↦ biconvexCore_neighborSet_subset_right hconn hbic hLR hRj hji.le)⟩

end BiconvexCore

end Papers.arxiv_2202_02599
