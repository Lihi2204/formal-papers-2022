module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_2205_02477.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leaf-Adding Algorithms, Continuous Sequences, and Derived Colorings

Formalization of the leaf-adding algorithms (`RLA-algorithm-A` through `RLA-algorithm-H`),
continuous leaf-adding sequence theorems (Theorems 5, 7, 9, 11), leaf-permutation families
(Problems 4(iii), 5(ii), 6(ii), 7(iii)), and derived odd-edge $W$-magic total colorings
(Definition 16 and Remarks 2(2)–(3)) of `arXiv:2205.02477`.

## Main declarations

* **Leaf-adding graph carrier (`attachPendants`)**: `connected_attachPendants`,
  `bipartiteLeft`, `bipartiteRight`, `isBipartitePartition_attachPendants`,
  `isBipartite_attachPendants`, `ncard_edgeSet_attachPendants`,
  `ncard_edgeSet_attachPendants_single`, `attachPendantsEmbedding`,
  `one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec`.
* **Arbitrary-profile RLA extensions**: `rlaEdgeMagicColoring`,
  `isOddEdgeWMagicTotalSpec_rlaEdgeMagic`, `rlaEdgeDifferenceColoring`,
  `isOddEdgeWMagicTotalSpec_rlaEdgeDifference`, `rlaGracefulDifferenceColoring`,
  `isOddEdgeWMagicTotalSpec_rlaGracefulDifference`, `rlaFelicitousDifferenceColoring`,
  `isOddEdgeWMagicTotalSpec_rlaFelicitousDifference`, shifted RLA-A/RLA-D extensions,
  and `IsSetOrdered` preservation lemmas.
* **Arbitrary-`m` 1-step repaired algorithms**: `nextMagicConst`, `leafEdgeColor`,
  `SingleVertexLeafReady`, `singleLeafExtension`, `exists_singleVertexLeafReady`,
  `isOddEdgeWMagicTotalSpec_singleLeafExtension`, `StepLeafExtension`, `step_wMagic`,
  `step_edgeMagic`, `step_edgeDifference`, `step_gracefulDifference`, `step_felicitousDifference`.
* **Continuous leaf-adding sequence theorems**: `ContinuousLeafColoringSeq`,
  `adding_leaves_continuously_spec`, `adding_leaves_continuously`,
  `thm_adding_leaves_continuously`, `thm_edge_magic_adding_leaves_continuously`,
  `thm_edge_difference_adding_leaves_continuously`,
  `thm_felicitous_difference_adding_leaves_continuously`.
* **Leaf-permutation families & derived colorings**: `permLeaves_wMagic_family`,
  `prob_gracefulDifference_permLeaves`, `prob_edgeMagic_permLeaves`,
  `prob_edgeDifference_permLeaves`, `prob_felicitousDifference_permLeaves`,
  `permVeTotalColoring`, `isVeSeparablyDerivedColoring_permVeTotalColoring`,
  `permCombinedTotalColoring`, `isDerivedColoring_permCombinedTotalColoring`,
  `topcodeMatrixOfTotalColoring_ne_of_edge_ne`, `topcodeMatrixOfTotalColoring_injective`,
  `permLeaves_topcodeMatrix_injective`.

## Source correspondence

Corresponds to Section 3 (`RLA-algorithm-A` through `RLA-algorithm-H`), Theorems 5, 7, 9, 11,
Problems 4(iii), 5(ii), 6(ii), 7(iii), Definition 16, and Remarks 2(2)–(3) of `arXiv:2205.02477`
(`arXiv-odd-edge-4-magic-new.tex`).

## Formalization Notes

* `RLA-algorithm-A`..`RLA-algorithm-H` omit codomain bounds ensuring leaf vertex colors stay in
  `[0, 2(q + m) - 1]`; `RLA-E` reuses `[1, 2m - 1]^o` on leaf edges without shifting old edges
  (colliding with `[1, 2q - 1]^o`); and `L1467, L1583, L1693, L1796` omit a factor of `2` on
  `|E(G)| + ∑ n_k`. This file provides both the restricted arbitrary-profile extensions (under
  the missing codomain bounds) and repaired 1-step algorithms for all four $W$-magic families.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. Leaf-Adding Graph Carrier Properties -/

section AttachPendantsAPI

variable {V : Type*}

/-- Attaching pendant leaves preserves connectedness. -/
theorem connected_attachPendants {G : SimpleGraph V} (hConn : G.Connected) (nLeaves : V → ℕ) :
    (G.attachPendants nLeaves).Connected :=
  (connected_attachPendants_iff G nLeaves).mpr hConn

/-- Left bipartition part of `G.attachPendants nLeaves`, extending `(X, Y)` by placing leaves of
vertices in `Y` on the left. -/
def bipartiteLeft (X Y : Set V) (nLeaves : V → ℕ) :
    Set (V ⊕ Σ v : V, Fin (nLeaves v)) :=
  { z | match z with
    | Sum.inl v => v ∈ X
    | Sum.inr ⟨v, _⟩ => v ∈ Y }

/-- Right bipartition part of `G.attachPendants nLeaves`, extending `(X, Y)` by placing leaves of
vertices in `X` on the right. -/
def bipartiteRight (X Y : Set V) (nLeaves : V → ℕ) :
    Set (V ⊕ Σ v : V, Fin (nLeaves v)) :=
  { z | match z with
    | Sum.inl v => v ∈ Y
    | Sum.inr ⟨v, _⟩ => v ∈ X }

lemma bipartiteLeft_def (X Y : Set V) (nLeaves : V → ℕ) :
    bipartiteLeft X Y nLeaves =
      { z | match z with | Sum.inl v => v ∈ X | Sum.inr ⟨v, _⟩ => v ∈ Y } := rfl

lemma bipartiteRight_def (X Y : Set V) (nLeaves : V → ℕ) :
    bipartiteRight X Y nLeaves =
      { z | match z with | Sum.inl v => v ∈ Y | Sum.inr ⟨v, _⟩ => v ∈ X } := rfl

@[simp, grind =]
lemma mem_bipartiteLeft_inl {X Y : Set V} {nLeaves : V → ℕ} {v : V} :
    Sum.inl v ∈ bipartiteLeft X Y nLeaves ↔ v ∈ X := Iff.rfl

@[simp, grind =]
lemma mem_bipartiteLeft_inr {X Y : Set V} {nLeaves : V → ℕ}
    {p : Σ v : V, Fin (nLeaves v)} :
    Sum.inr p ∈ bipartiteLeft X Y nLeaves ↔ p.1 ∈ Y := Iff.rfl

@[simp, grind =]
lemma mem_bipartiteRight_inl {X Y : Set V} {nLeaves : V → ℕ} {v : V} :
    Sum.inl v ∈ bipartiteRight X Y nLeaves ↔ v ∈ Y := Iff.rfl

@[simp, grind =]
lemma mem_bipartiteRight_inr {X Y : Set V} {nLeaves : V → ℕ}
    {p : Σ v : V, Fin (nLeaves v)} :
    Sum.inr p ∈ bipartiteRight X Y nLeaves ↔ p.1 ∈ X := Iff.rfl

/-- Extending a full bipartition `(X, Y)` of `G` to `G.attachPendants nLeaves` preserves
`IsBipartitePartition`. -/
theorem isBipartitePartition_attachPendants {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) (nLeaves : V → ℕ) :
    IsBipartitePartition (G.attachPendants nLeaves)
      (bipartiteLeft X Y nLeaves) (bipartiteRight X Y nLeaves) where
  bipartite :=
    { disjoint := Set.disjoint_left.mpr fun z hzL hzR ↦ by
        rcases z with v | ⟨v, i⟩
        · exact hPart.notMem_right_of_mem hzL hzR
        · exact hPart.notMem_left_of_mem hzL hzR
      mem_of_adj := by
        rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩) hadj
        · rw [attachPendants_adj_inl_inl] at hadj
          exact hPart.bipartite.mem_of_adj hadj
        · rw [attachPendants_adj_inl_inr] at hadj; subst hadj
          rcases hPart.mem_or_mem u with hu | hu <;> [exact Or.inl ⟨hu, hu⟩; exact Or.inr ⟨hu, hu⟩]
        · rw [attachPendants_adj_inr_inl] at hadj; subst hadj
          rcases hPart.mem_or_mem v with hv | hv <;> [exact Or.inr ⟨hv, hv⟩; exact Or.inl ⟨hv, hv⟩]
        · simp at hadj }
  union_univ := by
    ext (v | ⟨v, i⟩)
    · simpa [Set.mem_union] using hPart.mem_or_mem v
    · simpa [Set.mem_union] using (hPart.mem_or_mem v).symm

/-- Attaching pendant leaves preserves bipartiteness. -/
theorem isBipartite_attachPendants {G : SimpleGraph V} (hBip : G.IsBipartite) (nLeaves : V → ℕ) :
    (G.attachPendants nLeaves).IsBipartite := by
  obtain ⟨X, Y, hPart⟩ := exists_isBipartitePartition_iff.mpr hBip
  exact exists_isBipartitePartition_iff.mp
    ⟨bipartiteLeft X Y nLeaves, bipartiteRight X Y nLeaves,
      isBipartitePartition_attachPendants hPart nLeaves⟩

/-- Exact edge cardinality of `G.attachPendants nLeaves`. -/
theorem ncard_edgeSet_attachPendants [Fintype V] (G : SimpleGraph V) (nLeaves : V → ℕ) :
    (G.attachPendants nLeaves).edgeSet.ncard = G.edgeSet.ncard + ∑ v : V, nLeaves v := by
  classical
  rw [edgeSet_ncard_eq_card_edgeFinset, edgeSet_ncard_eq_card_edgeFinset,
    card_edgeFinset_attachPendants]

/-- Uniform single-vertex pendant profile attaching `m` leaves to `u₀`. -/
def singleVertexCount [DecidableEq V] (u₀ : V) (m : ℕ) : V → ℕ :=
  fun v ↦ if v = u₀ then m else 0

lemma singleVertexCount_def [DecidableEq V] (u₀ : V) (m : ℕ) :
    singleVertexCount u₀ m = fun v ↦ if v = u₀ then m else 0 := rfl

@[simp, grind =]
lemma singleVertexCount_self [DecidableEq V] (u₀ : V) (m : ℕ) :
    singleVertexCount u₀ m u₀ = m := by simp [singleVertexCount]

@[simp, grind =]
lemma singleVertexCount_of_ne [DecidableEq V] {u₀ v : V} (h : v ≠ u₀) (m : ℕ) :
    singleVertexCount u₀ m v = 0 := by simp [singleVertexCount, h]

lemma sum_singleVertexCount [Fintype V] [DecidableEq V] (u₀ : V) (m : ℕ) :
    ∑ v : V, singleVertexCount u₀ m v = m := by simp [singleVertexCount]

/-- Exact edge cardinality when attaching `m` leaves to a single vertex `u₀`. -/
theorem ncard_edgeSet_attachPendants_single [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (u₀ : V) (m : ℕ) :
    (G.attachPendants (singleVertexCount u₀ m)).edgeSet.ncard = G.edgeSet.ncard + m := by
  have hFin : Fintype V := Fintype.ofFinite V
  rw [ncard_edgeSet_attachPendants, sum_singleVertexCount]

/-- Canonical graph embedding `G ↪g G.attachPendants nLeaves` given by `Sum.inl`. -/
def attachPendantsEmbedding (G : SimpleGraph V) (nLeaves : V → ℕ) :
    G ↪g G.attachPendants nLeaves where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
lemma attachPendantsEmbedding_apply (G : SimpleGraph V) (nLeaves : V → ℕ) (v : V) :
    attachPendantsEmbedding G nLeaves v = Sum.inl v := rfl

/-- Canonical bijection between leaves attached at `u₀` and `Fin m`. -/
def singleVertexEquiv [DecidableEq V] (u₀ : V) (m : ℕ) :
    (Σ v : V, Fin (singleVertexCount u₀ m v)) ≃ Fin m where
  toFun p :=
    if h : p.1 = u₀ then Fin.cast (by simp [singleVertexCount, h]) p.2
    else Fin.elim0 (Fin.cast (by simp [singleVertexCount, h]) p.2)
  invFun j := ⟨u₀, Fin.cast (singleVertexCount_self u₀ m).symm j⟩
  left_inv := by
    rintro ⟨v, i⟩
    by_cases hv : v = u₀
    · subst hv; simp
    · exact Fin.elim0 (Fin.cast (by simp [singleVertexCount, hv]) i)
  right_inv _ := by simp

@[simp, grind =]
lemma singleVertexEquiv_apply [DecidableEq V] (u₀ : V) (m : ℕ) (j : Fin m) :
    singleVertexEquiv u₀ m ⟨u₀, Fin.cast (singleVertexCount_self u₀ m).symm j⟩ = j := by
  simp [singleVertexEquiv]

/-- Every connected graph admitting an odd-edge $W$-magic total specification has at least
one edge (`1 ≤ G.edgeSet.ncard`). -/
theorem one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec {G : SimpleGraph V}
    (hConn : G.Connected) {kind : WMagicKind} {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec kind G f c) :
    1 ≤ G.edgeSet.ncard := by
  obtain ⟨v₀⟩ := hConn.nonempty; have hv := hSpec.1 v₀; omega

/-- In a connected graph with at least one edge, every vertex has an adjacent neighbor. -/
lemma exists_adj_of_one_le_ncard_edgeSet {G : SimpleGraph V}
    (hConn : G.Connected) (hq : 1 ≤ G.edgeSet.ncard) (u : V) :
    ∃ v : V, G.Adj u v := by
  have hne : G.edgeSet.Nonempty := by
    by_contra hEmpty; rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, Set.ncard_empty] at hq; omega
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.inductionOn with | _ x y =>
  have hxy : G.Adj x y := he
  by_cases hux : u = x
  · exact ⟨y, hux ▸ hxy⟩
  · obtain ⟨p⟩ := hConn u x
    cases p with
    | nil => exact absurd rfl hux
    | @cons _ w _ huw _ => exact ⟨w, huw⟩

private lemma exists_edgeVal_eq_of_mem_oddInterval {G : SimpleGraph V} {f : TotalColoring G}
    {q n : ℕ} (hRange : Set.range f.edge = oddInterval q) (hn : n ∈ oddInterval q) :
    ∃ x y : V, ∃ h : G.Adj x y, f.edgeVal x y h = n := by
  have hmem : n ∈ Set.range f.edge := hRange ▸ hn
  obtain ⟨⟨e, he⟩, hfe⟩ := hmem
  induction e using Sym2.inductionOn with | _ x y =>
  exact ⟨x, y, he, hfe⟩

private lemma exists_edgeVal_eq_one {G : SimpleGraph V} {f : TotalColoring G}
    (hq : 1 ≤ G.edgeSet.ncard) (hRange : Set.range f.edge = oddInterval G.edgeSet.ncard) :
    ∃ x y : V, ∃ h : G.Adj x y, f.edgeVal x y h = 1 :=
  exists_edgeVal_eq_of_mem_oddInterval hRange ⟨⟨0, by ring⟩, by omega⟩

private lemma exists_edgeVal_eq_maxOdd {G : SimpleGraph V} {f : TotalColoring G}
    (hq : 1 ≤ G.edgeSet.ncard) (hRange : Set.range f.edge = oddInterval G.edgeSet.ncard) :
    ∃ x y : V, ∃ h : G.Adj x y, f.edgeVal x y h = 2 * G.edgeSet.ncard - 1 :=
  exists_edgeVal_eq_of_mem_oddInterval hRange ⟨⟨G.edgeSet.ncard - 1, by omega⟩, by omega⟩

private lemma exists_max_vertex_color [Finite V] {G : SimpleGraph V}
    (hNon : Nonempty V) (f : TotalColoring G) :
    ∃ u : V, ∀ v : V, f.vertex v ≤ f.vertex u := by
  have hFin : Fintype V := Fintype.ofFinite V
  obtain ⟨u, _, hu⟩ := Finset.univ.exists_max_image f.vertex Finset.univ_nonempty
  exact ⟨u, fun v ↦ hu v (Finset.mem_univ v)⟩

private lemma exists_min_vertex_color [Finite V] {G : SimpleGraph V}
    (hNon : Nonempty V) (f : TotalColoring G) :
    ∃ u : V, ∀ v : V, f.vertex u ≤ f.vertex v := by
  have hFin : Fintype V := Fintype.ofFinite V
  obtain ⟨u, _, hu⟩ := Finset.univ.exists_min_image f.vertex Finset.univ_nonempty
  exact ⟨u, fun v ↦ hu v (Finset.mem_univ v)⟩

end AttachPendantsAPI

/-! ### 2. Generic Total-Coloring Extension and Edge-Range Lemmas -/

section GenericExtension

variable {V : Type*}

/-- Generic total coloring on `G.attachPendants nLeaves` built from old vertex colors `fv`,
leaf vertex colors `fl`, symmetric old edge colors `feOld`, and leaf edge colors `feLeaf`. -/
def attachPendantsTotalColoring (G : SimpleGraph V) (nLeaves : V → ℕ)
    (fv : V → ℕ) (fl : (Σ v : V, Fin (nLeaves v)) → ℕ)
    (feOld : ∀ u v : V, G.Adj u v → ℕ)
    (feOld_symm : ∀ (u v : V) (h : G.Adj u v), feOld v u h.symm = feOld u v h)
    (feLeaf : (Σ v : V, Fin (nLeaves v)) → ℕ) :
    TotalColoring (G.attachPendants nLeaves) :=
  TotalColoring.mk'
    (fun z ↦ match z with
      | Sum.inl v => fv v
      | Sum.inr p => fl p)
    (fun x y h ↦ match x, y, h with
      | Sum.inl u, Sum.inl v, hadj => feOld u v hadj
      | Sum.inl _, Sum.inr p, _ => feLeaf p
      | Sum.inr p, Sum.inl _, _ => feLeaf p
      | Sum.inr _, Sum.inr _, hadj => False.elim hadj)
    (fun x y h ↦ by
      rcases x with u | p <;> rcases y with v | q
      · exact feOld_symm u v h
      · rfl
      · rfl
      · exact False.elim h)

section AttachPendantsSimp

variable (G : SimpleGraph V) (nLeaves : V → ℕ)
  (fv : V → ℕ) (fl : (Σ v : V, Fin (nLeaves v)) → ℕ)
  (feOld : ∀ u v : V, G.Adj u v → ℕ)
  (feOld_symm : ∀ (u v : V) (h : G.Adj u v), feOld v u h.symm = feOld u v h)
  (feLeaf : (Σ v : V, Fin (nLeaves v)) → ℕ)

@[simp, grind =]
lemma attachPendantsTotalColoring_vertex_inl (v : V) :
    (attachPendantsTotalColoring G nLeaves fv fl feOld feOld_symm feLeaf).vertex (Sum.inl v) =
      fv v := rfl

@[simp, grind =]
lemma attachPendantsTotalColoring_vertex_inr (p : Σ v : V, Fin (nLeaves v)) :
    (attachPendantsTotalColoring G nLeaves fv fl feOld feOld_symm feLeaf).vertex (Sum.inr p) =
      fl p := rfl

@[simp, grind =]
lemma attachPendantsTotalColoring_edgeVal_inl_inl (u v : V)
    (h : (G.attachPendants nLeaves).Adj (Sum.inl u) (Sum.inl v)) :
    (attachPendantsTotalColoring G nLeaves fv fl feOld feOld_symm feLeaf).edgeVal
      (Sum.inl u) (Sum.inl v) h = feOld u v h := rfl

@[simp, grind =]
lemma attachPendantsTotalColoring_edgeVal_inl_inr (u : V) (p : Σ v : V, Fin (nLeaves v))
    (h : (G.attachPendants nLeaves).Adj (Sum.inl u) (Sum.inr p)) :
    (attachPendantsTotalColoring G nLeaves fv fl feOld feOld_symm feLeaf).edgeVal
      (Sum.inl u) (Sum.inr p) h = feLeaf p := rfl

@[simp, grind =]
lemma attachPendantsTotalColoring_edgeVal_inr_inl (p : Σ v : V, Fin (nLeaves v)) (u : V)
    (h : (G.attachPendants nLeaves).Adj (Sum.inr p) (Sum.inl u)) :
    (attachPendantsTotalColoring G nLeaves fv fl feOld feOld_symm feLeaf).edgeVal
      (Sum.inr p) (Sum.inl u) h = feLeaf p := rfl

end AttachPendantsSimp

private lemma range_edge_attachPendants [Fintype V] {G : SimpleGraph V} {f : TotalColoring G}
    {nLeaves : V → ℕ} (hRange : Set.range f.edge = oddInterval G.edgeSet.ncard)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (fv : V → ℕ) (fl : (Σ v : V, Fin (nLeaves v)) → ℕ)
    (oldShift leafShift : ℕ)
    (hShift : oddInterval (G.edgeSet.ncard + ∑ v : V, nLeaves v) =
      (· + leafShift) '' oddInterval (∑ v : V, nLeaves v) ∪
      (· + oldShift) '' oddInterval G.edgeSet.ncard) :
    Set.range
      (attachPendantsTotalColoring G nLeaves fv fl
        (fun u v h ↦ f.edgeVal u v h + oldShift)
        (fun u v h ↦ by rw [f.edgeVal_comm u v h])
        (fun p ↦ 2 * (π p).val + 1 + leafShift)).edge =
      oddInterval (G.attachPendants nLeaves).edgeSet.ncard := by
  rw [ncard_edgeSet_attachPendants G nLeaves, hShift]
  ext k
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with | _ x y =>
    have hadj : (G.attachPendants nLeaves).Adj x y := he
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
    · right
      have hadjG : G.Adj u v := hadj
      exact ⟨f.edgeVal u v hadjG, hRange ▸ ⟨⟨s(u, v), hadjG⟩, rfl⟩, rfl⟩
    · left
      refine ⟨2 * (π ⟨v, j⟩).val + 1, ⟨⟨(π ⟨v, j⟩).val, by ring⟩, by omega⟩, ?_⟩
      change 2 * (π ⟨v, j⟩).val + 1 + leafShift = (attachPendantsTotalColoring G nLeaves fv fl
        (fun u v h ↦ f.edgeVal u v h + oldShift) _
        (fun p ↦ 2 * (π p).val + 1 + leafShift)).edgeVal (Sum.inl u) (Sum.inr ⟨v, j⟩) hadj
      rw [attachPendantsTotalColoring_edgeVal_inl_inr]
    · left
      refine ⟨2 * (π ⟨u, i⟩).val + 1, ⟨⟨(π ⟨u, i⟩).val, by ring⟩, by omega⟩, ?_⟩
      change 2 * (π ⟨u, i⟩).val + 1 + leafShift = (attachPendantsTotalColoring G nLeaves fv fl
        (fun u v h ↦ f.edgeVal u v h + oldShift) _
        (fun p ↦ 2 * (π p).val + 1 + leafShift)).edgeVal (Sum.inr ⟨u, i⟩) (Sum.inl v) hadj
      rw [attachPendantsTotalColoring_edgeVal_inr_inl]
    · exact absurd hadj not_false
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · obtain ⟨⟨j, rfl⟩, hjlt⟩ := hr
      have hjm : j < ∑ v : V, nLeaves v := by omega
      let p := π.symm ⟨j, hjm⟩
      have hadj : (G.attachPendants nLeaves).Adj (Sum.inl p.1) (Sum.inr p) := rfl
      refine ⟨⟨s(Sum.inl p.1, Sum.inr p), hadj⟩, ?_⟩
      change (attachPendantsTotalColoring G nLeaves fv fl
        (fun u v h ↦ f.edgeVal u v h + oldShift) _
        (fun p ↦ 2 * (π p).val + 1 + leafShift)).edgeVal (Sum.inl p.1) (Sum.inr p) hadj =
          2 * j + 1 + leafShift
      rw [attachPendantsTotalColoring_edgeVal_inl_inr]
      dsimp [p]; simp
    · obtain ⟨⟨e, he⟩, rfl⟩ := show r ∈ Set.range f.edge from hRange ▸ hr
      induction e using Sym2.inductionOn with | _ u v =>
      have hadj : (G.attachPendants nLeaves).Adj (Sum.inl u) (Sum.inl v) := he
      exact ⟨⟨s(Sum.inl u, Sum.inl v), hadj⟩, rfl⟩

private lemma range_edge_shifted [Fintype V] {G : SimpleGraph V} {f : TotalColoring G}
    {nLeaves : V → ℕ} (hRange : Set.range f.edge = oddInterval G.edgeSet.ncard)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (fv : V → ℕ) (fl : (Σ v : V, Fin (nLeaves v)) → ℕ) :
    Set.range
      (attachPendantsTotalColoring G nLeaves fv fl
        (fun u v h ↦ f.edgeVal u v h + 2 * ∑ w : V, nLeaves w)
        (fun u v h ↦ by rw [f.edgeVal_comm u v h])
        (fun p ↦ 2 * (π p).val + 1)).edge =
      oddInterval (G.attachPendants nLeaves).edgeSet.ncard := by
  simpa using range_edge_attachPendants hRange π fv fl (2 * ∑ w : V, nLeaves w) 0 (by
    rw [add_comm, oddInterval_shift]; simp)

private lemma range_edge_unshifted [Fintype V] {G : SimpleGraph V} {f : TotalColoring G}
    {nLeaves : V → ℕ} (hRange : Set.range f.edge = oddInterval G.edgeSet.ncard)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (fv : V → ℕ) (fl : (Σ v : V, Fin (nLeaves v)) → ℕ) :
    Set.range
      (attachPendantsTotalColoring G nLeaves fv fl
        (fun u v h ↦ f.edgeVal u v h)
        (fun u v h ↦ f.edgeVal_comm u v h)
        (fun p ↦ 2 * G.edgeSet.ncard + 2 * (π p).val + 1)).edge =
      oddInterval (G.attachPendants nLeaves).edgeSet.ncard := by
  have h := range_edge_attachPendants hRange π fv fl 0 (2 * G.edgeSet.ncard) (by
    rw [oddInterval_shift, Set.union_comm]; simp)
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h

private lemma isOddEdgeWMagicTotalSpec_attachPendants [Fintype V] {G : SimpleGraph V}
    (nLeaves : V → ℕ) (kind : WMagicKind) (c' : ℕ)
    (fv : V → ℕ) (fl : (Σ v : V, Fin (nLeaves v)) → ℕ)
    (feOld : ∀ u v : V, G.Adj u v → ℕ)
    (feOld_symm : ∀ (u v : V) (h : G.Adj u v), feOld v u h.symm = feOld u v h)
    (feLeaf : (Σ v : V, Fin (nLeaves v)) → ℕ)
    (hVertOld : ∀ v : V, fv v < 2 * (G.edgeSet.ncard + ∑ w : V, nLeaves w))
    (hVertLeaf : ∀ p : Σ v : V, Fin (nLeaves v),
      fl p < 2 * (G.edgeSet.ncard + ∑ w : V, nLeaves w))
    (hRange : Set.range (attachPendantsTotalColoring G nLeaves fv fl feOld feOld_symm feLeaf).edge =
      oddInterval (G.attachPendants nLeaves).edgeSet.ncard)
    (hEdgeOld : ∀ u v (h : G.Adj u v), WMagicEq kind c' (fv u) (fv v) (feOld u v h))
    (hEdgeLeaf : ∀ (u : V) (j : Fin (nLeaves u)),
      WMagicEq kind c' (fv u) (fl ⟨u, j⟩) (feLeaf ⟨u, j⟩)) :
    IsOddEdgeWMagicTotalSpec kind (G.attachPendants nLeaves)
      (attachPendantsTotalColoring G nLeaves fv fl feOld feOld_symm feLeaf) c' := by
  have hncard := ncard_edgeSet_attachPendants G nLeaves
  refine ⟨?_, hRange, ?_⟩
  · rintro (v | p)
    · rw [hncard, attachPendantsTotalColoring_vertex_inl]; exact hVertOld v
    · rw [hncard, attachPendantsTotalColoring_vertex_inr]; exact hVertLeaf p
  · rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩) hadj
    · exact hEdgeOld u v hadj
    · rw [attachPendants_adj_inl_inr] at hadj; subst hadj; exact hEdgeLeaf u j
    · rw [attachPendants_adj_inr_inl] at hadj; subst hadj; exact (hEdgeLeaf v i).symm
    · exact absurd hadj not_false

end GenericExtension

/-! ### 3. Arbitrary-Profile RLA Extensions (`nLeaves : V → ℕ`) -/

section ArbitraryRLA

variable {V : Type*} [Fintype V]

/-- Arbitrary-profile total coloring extension for `.edgeMagic`. -/
def rlaEdgeMagicColoring (G : SimpleGraph V) (nLeaves : V → ℕ)
    (f : TotalColoring G) (c : ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v)) :
    TotalColoring (G.attachPendants nLeaves) :=
  let m := ∑ v : V, nLeaves v
  attachPendantsTotalColoring G nLeaves f.vertex
    (fun p ↦ c + 2 * m - f.vertex p.1 - (2 * (π p).val + 1))
    (fun u v h ↦ f.edgeVal u v h + 2 * m)
    (fun u v h ↦ by rw [f.edgeVal_comm u v h])
    (fun p ↦ 2 * (π p).val + 1)

/-- Edge-magic extension specification for `rlaEdgeMagicColoring` under sharp codomain bounds on
vertices receiving leaves (`f.vertex v ≤ c + 1` and `c ≤ f.vertex v + 2q`). -/
theorem isOddEdgeWMagicTotalSpec_rlaEdgeMagic {G : SimpleGraph V} {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec .edgeMagic G f c) (nLeaves : V → ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (hBounds : ∀ v : V, 0 < nLeaves v →
      f.vertex v ≤ c + 1 ∧ c ≤ f.vertex v + 2 * G.edgeSet.ncard) :
    IsOddEdgeWMagicTotalSpec .edgeMagic (G.attachPendants nLeaves)
      (rlaEdgeMagicColoring G nLeaves f c π) (c + 2 * ∑ v : V, nLeaves v) := by
  dsimp only [rlaEdgeMagicColoring]
  let m := ∑ v : V, nLeaves v
  refine isOddEdgeWMagicTotalSpec_attachPendants nLeaves .edgeMagic (c + 2 * m) _ _ _ _ _
    (fun v ↦ by have := hSpec.1 v; omega)
    (fun ⟨v, i⟩ ↦ by
      dsimp only
      have := (hBounds v i.pos).2; have := (π ⟨v, i⟩).isLt; omega)
    (range_edge_shifted hSpec.2.1 π f.vertex _)
    (fun u v h ↦ by obtain ⟨_, _⟩ := hSpec.2.2 u v h; rw [wMagicEq_edgeMagic]; omega)
    (fun u j ↦ by
      dsimp only
      have := (hBounds u j.pos).1; have := (π ⟨u, j⟩).isLt; rw [wMagicEq_edgeMagic]; omega)

/-- Arbitrary-profile total coloring extension for `.edgeDifference`. -/
def rlaEdgeDifferenceColoring (G : SimpleGraph V) (nLeaves : V → ℕ)
    (f : TotalColoring G) (c : ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v)) :
    TotalColoring (G.attachPendants nLeaves) :=
  let m := ∑ v : V, nLeaves v
  attachPendantsTotalColoring G nLeaves f.vertex
    (fun p ↦ f.vertex p.1 + c + 2 * m - (2 * (π p).val + 1))
    (fun u v h ↦ f.edgeVal u v h + 2 * m)
    (fun u v h ↦ by rw [f.edgeVal_comm u v h])
    (fun p ↦ 2 * (π p).val + 1)

/-- Edge-difference extension specification for `rlaEdgeDifferenceColoring` under
`f.vertex v + c ≤ 2q` at vertices receiving leaves. -/
theorem isOddEdgeWMagicTotalSpec_rlaEdgeDifference {G : SimpleGraph V} {f : TotalColoring G}
    {c : ℕ} (hq : 1 ≤ G.edgeSet.ncard)
    (hSpec : IsOddEdgeWMagicTotalSpec .edgeDifference G f c) (nLeaves : V → ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (hBounds : ∀ v : V, 0 < nLeaves v → f.vertex v + c ≤ 2 * G.edgeSet.ncard) :
    IsOddEdgeWMagicTotalSpec .edgeDifference (G.attachPendants nLeaves)
      (rlaEdgeDifferenceColoring G nLeaves f c π) (c + 2 * ∑ v : V, nLeaves v) := by
  dsimp only [rlaEdgeDifferenceColoring]
  let m := ∑ v : V, nLeaves v
  obtain ⟨x₀, y₀, hx₀y₀, _⟩ := exists_edgeVal_eq_one hq hSpec.2.1
  have hcpos : 0 < c := (hSpec.2.2 x₀ y₀ hx₀y₀).1
  refine isOddEdgeWMagicTotalSpec_attachPendants nLeaves .edgeDifference (c + 2 * m) _ _ _ _ _
    (fun v ↦ by have := hSpec.1 v; omega)
    (fun ⟨v, i⟩ ↦ by
      dsimp only
      have := hBounds v i.pos; have := (π ⟨v, i⟩).isLt; omega)
    (range_edge_shifted hSpec.2.1 π f.vertex _)
    (fun u v h ↦ by obtain ⟨_, _⟩ := hSpec.2.2 u v h; rw [wMagicEq_edgeDifference]; omega)
    (fun u j ↦ by
      dsimp only
      have hlt := (π ⟨u, j⟩).isLt
      rw [wMagicEq_edgeDifference]
      refine ⟨by omega, ?_⟩
      have h1 : Int.natAbs ((f.vertex u : ℤ) -
          ((f.vertex u + c + 2 * m - (2 * (π ⟨u, j⟩).val + 1) : ℕ) : ℤ)) =
          c + 2 * m - (2 * (π ⟨u, j⟩).val + 1) := by
        rw [← Int.natAbs_neg, neg_sub]
        have h2 : ((f.vertex u + c + 2 * m - (2 * (π ⟨u, j⟩).val + 1) : ℕ) : ℤ) - f.vertex u =
            ((c + 2 * m - (2 * (π ⟨u, j⟩).val + 1) : ℕ) : ℤ) := by omega
        rw [h2, Int.natAbs_natCast]
      rw [h1]; omega)

/-- Arbitrary-profile unshifted total coloring extension for `.gracefulDifference`
(old edges unchanged, leaf edges in `[2q + 1, 2(q + m) - 1]^o`, constant `c` preserved). -/
noncomputable def rlaGracefulDifferenceColoring (G : SimpleGraph V) (nLeaves : V → ℕ)
    (f : TotalColoring G) (c : ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v)) :
    TotalColoring (G.attachPendants nLeaves) :=
  let q := G.edgeSet.ncard
  attachPendantsTotalColoring G nLeaves f.vertex
    (fun p ↦ 2 * q + 2 * (π p).val + 1 + f.vertex p.1 - c)
    (fun u v h ↦ f.edgeVal u v h)
    (fun u v h ↦ f.edgeVal_comm u v h)
    (fun p ↦ 2 * q + 2 * (π p).val + 1)

omit [Fintype V] in
/-- In any odd-edge graceful-difference specification with `1 ≤ q`, the magic constant satisfies
`c ≤ 2q - 1`. -/
lemma constant_le_two_mul_sub_one_of_gracefulDifference {G : SimpleGraph V}
    {f : TotalColoring G} {c : ℕ} (hq : 1 ≤ G.edgeSet.ncard)
    (hSpec : IsOddEdgeWMagicTotalSpec .gracefulDifference G f c) :
    c ≤ 2 * G.edgeSet.ncard - 1 := by
  obtain ⟨x, y, hxy, heq⟩ := exists_edgeVal_eq_maxOdd hq hSpec.2.1
  have hspec := hSpec.2.2 x y hxy
  rw [wMagicEq_gracefulDifference, heq] at hspec
  have hx := hSpec.1 x; have hy := hSpec.1 y; omega

/-- Graceful-difference extension specification for `rlaGracefulDifferenceColoring` under
`f.vertex v ≤ c` at vertices receiving leaves. -/
theorem isOddEdgeWMagicTotalSpec_rlaGracefulDifference {G : SimpleGraph V} {f : TotalColoring G}
    {c : ℕ} (hq : 1 ≤ G.edgeSet.ncard)
    (hSpec : IsOddEdgeWMagicTotalSpec .gracefulDifference G f c) (nLeaves : V → ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (hBounds : ∀ v : V, 0 < nLeaves v → f.vertex v ≤ c) :
    IsOddEdgeWMagicTotalSpec .gracefulDifference (G.attachPendants nLeaves)
      (rlaGracefulDifferenceColoring G nLeaves f c π) c := by
  dsimp only [rlaGracefulDifferenceColoring]
  let m := ∑ v : V, nLeaves v
  let q := G.edgeSet.ncard
  have hcbound : c ≤ 2 * q - 1 := constant_le_two_mul_sub_one_of_gracefulDifference hq hSpec
  refine isOddEdgeWMagicTotalSpec_attachPendants nLeaves .gracefulDifference c _ _ _ _ _
    (fun v ↦ by have := hSpec.1 v; omega)
    (fun ⟨v, i⟩ ↦ by dsimp only; have := hBounds v i.pos; have := (π ⟨v, i⟩).isLt; omega)
    (range_edge_unshifted hSpec.2.1 π f.vertex _)
    (fun u v h ↦ hSpec.2.2 u v h)
    (fun u j ↦ by
      dsimp only
      rw [wMagicEq_gracefulDifference]
      have hle : c ≤ 2 * q + 2 * (π ⟨u, j⟩).val + 1 + f.vertex u := by omega
      have hsub : c ≤ 2 * q + 2 * (π ⟨u, j⟩).val + 1 := by omega
      have h1 : Int.natAbs ((f.vertex u : ℤ) -
          ((2 * q + 2 * (π ⟨u, j⟩).val + 1 + f.vertex u - c : ℕ) : ℤ)) =
          2 * q + 2 * (π ⟨u, j⟩).val + 1 - c := by
        rw [← Int.natAbs_neg, neg_sub]
        zify [hle, hsub]; rw [abs_of_nonneg (by omega)]; omega
      rw [h1]; zify [hsub]; rw [abs_of_nonpos (by omega)]; omega)

/-- Arbitrary-profile unshifted total coloring extension for `.felicitousDifference`
(old edges unchanged, leaf edges in `[2q + 1, 2(q + m) - 1]^o`, constant `c` preserved). -/
noncomputable def rlaFelicitousDifferenceColoring (G : SimpleGraph V) (nLeaves : V → ℕ)
    (f : TotalColoring G) (c : ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v)) :
    TotalColoring (G.attachPendants nLeaves) :=
  let q := G.edgeSet.ncard
  attachPendantsTotalColoring G nLeaves f.vertex
    (fun p ↦
      if c ≤ f.vertex p.1 then 2 * q + 2 * (π p).val + 1 + c - f.vertex p.1
      else 2 * q + 2 * (π p).val + 1 - (f.vertex p.1 + c))
    (fun u v h ↦ f.edgeVal u v h)
    (fun u v h ↦ f.edgeVal_comm u v h)
    (fun p ↦ 2 * q + 2 * (π p).val + 1)

/-- Felicitous-difference extension specification for `rlaFelicitousDifferenceColoring` under
`c ≤ f.vertex v ∨ f.vertex v + c < 2q` at vertices receiving leaves. -/
theorem isOddEdgeWMagicTotalSpec_rlaFelicitousDifference {G : SimpleGraph V}
    {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec .felicitousDifference G f c) (nLeaves : V → ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (hBounds : ∀ v : V, 0 < nLeaves v → c ≤ f.vertex v ∨ f.vertex v + c < 2 * G.edgeSet.ncard) :
    IsOddEdgeWMagicTotalSpec .felicitousDifference (G.attachPendants nLeaves)
      (rlaFelicitousDifferenceColoring G nLeaves f c π) c := by
  dsimp only [rlaFelicitousDifferenceColoring]
  let m := ∑ v : V, nLeaves v
  refine isOddEdgeWMagicTotalSpec_attachPendants nLeaves .felicitousDifference c _ _ _ _ _
    (fun v ↦ by have := hSpec.1 v; omega)
    (fun ⟨v, i⟩ ↦ by
      dsimp only
      have := hBounds v i.pos; have := hSpec.1 v; have := (π ⟨v, i⟩).isLt
      split_ifs <;> omega)
    (range_edge_unshifted hSpec.2.1 π f.vertex _)
    (fun u v h ↦ hSpec.2.2 u v h)
    (fun u j ↦ by
      dsimp only
      have := hBounds u j.pos; have := hSpec.1 u
      rw [wMagicEq_felicitousDifference]; split_ifs <;> omega)

/-- Shifted graceful-difference total coloring extension (`|f(u) - f(v)| - f(uv) = c`, leaf edges
`2j + 1`, old edges shifted by `+ 2m`, constant `|c - 2m|`). -/
def rlaGracefulDifferenceShiftedColoring (G : SimpleGraph V) (nLeaves : V → ℕ)
    (f : TotalColoring G) (c : ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v)) :
    TotalColoring (G.attachPendants nLeaves) :=
  let m := ∑ v : V, nLeaves v
  let c' := Int.natAbs ((c : ℤ) - 2 * m)
  attachPendantsTotalColoring G nLeaves f.vertex
    (fun p ↦ c' + f.vertex p.1 + (2 * (π p).val + 1))
    (fun u v h ↦ f.edgeVal u v h + 2 * m)
    (fun u v h ↦ by rw [f.edgeVal_comm u v h])
    (fun p ↦ 2 * (π p).val + 1)

/-- Validity of `rlaGracefulDifferenceShiftedColoring` under the edge-difference sign condition on
old edges and codomain bound `|c - 2m| + f.vertex v ≤ 2q`. -/
theorem isOddEdgeWMagicTotalSpec_rlaGracefulDifferenceShifted {G : SimpleGraph V}
    {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec .gracefulDifference G f c) (nLeaves : V → ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (hSign : ∀ u v (h : G.Adj u v),
      f.edgeVal u v h + c = Int.natAbs ((f.vertex u : ℤ) - f.vertex v))
    (hBounds : ∀ v : V, 0 < nLeaves v →
      Int.natAbs ((c : ℤ) - 2 * ∑ w : V, nLeaves w) + f.vertex v ≤ 2 * G.edgeSet.ncard) :
    IsOddEdgeWMagicTotalSpec .gracefulDifference (G.attachPendants nLeaves)
      (rlaGracefulDifferenceShiftedColoring G nLeaves f c π)
      (Int.natAbs ((c : ℤ) - 2 * ∑ w : V, nLeaves w)) := by
  dsimp only [rlaGracefulDifferenceShiftedColoring]
  let m := ∑ v : V, nLeaves v
  let c' := Int.natAbs ((c : ℤ) - 2 * m)
  refine isOddEdgeWMagicTotalSpec_attachPendants nLeaves .gracefulDifference c' _ _ _ _ _
    (fun v ↦ by have := hSpec.1 v; omega)
    (fun ⟨v, i⟩ ↦ by dsimp only; have := hBounds v i.pos; have := (π ⟨v, i⟩).isLt; omega)
    (range_edge_shifted hSpec.2.1 π f.vertex _)
    (fun u v h ↦ by have := hSign u v h; rw [wMagicEq_gracefulDifference]; omega)
    (fun u j ↦ by
      dsimp only; rw [wMagicEq_gracefulDifference]
      have h1 : Int.natAbs ((f.vertex u : ℤ) -
          ((c' + f.vertex u + (2 * (π ⟨u, j⟩).val + 1) : ℕ) : ℤ)) =
          c' + (2 * (π ⟨u, j⟩).val + 1) := by
        rw [← Int.natAbs_neg, neg_sub]; zify; rw [abs_of_nonneg (by omega)]; omega
      rw [h1]; omega)

/-- Shifted felicitous-difference total coloring extension (`f(u) + f(v) - f(uv) = c`, vertices
and old edges shifted by `+ 2m`, leaf edges `2j + 1`, constant `c + 2m`). -/
def rlaFelicitousDifferenceShiftedColoring (G : SimpleGraph V) (nLeaves : V → ℕ)
    (f : TotalColoring G) (c : ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v)) :
    TotalColoring (G.attachPendants nLeaves) :=
  let m := ∑ v : V, nLeaves v
  attachPendantsTotalColoring G nLeaves (fun v ↦ f.vertex v + 2 * m)
    (fun p ↦ c + (2 * (π p).val + 1) - f.vertex p.1)
    (fun u v h ↦ f.edgeVal u v h + 2 * m)
    (fun u v h ↦ by rw [f.edgeVal_comm u v h])
    (fun p ↦ 2 * (π p).val + 1)

/-- Validity of `rlaFelicitousDifferenceShiftedColoring` under the sum-edge sign condition on old
edges and codomain bounds `f.vertex v ≤ c + 1` and `c ≤ f.vertex v + 2q` at leaf parents. -/
theorem isOddEdgeWMagicTotalSpec_rlaFelicitousDifferenceShifted {G : SimpleGraph V}
    {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec .felicitousDifference G f c) (nLeaves : V → ℕ)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (hSign : ∀ u v (h : G.Adj u v), f.edgeVal u v h + c = f.vertex u + f.vertex v)
    (hBounds : ∀ v : V, 0 < nLeaves v →
      f.vertex v ≤ c + 1 ∧ c ≤ f.vertex v + 2 * G.edgeSet.ncard) :
    IsOddEdgeWMagicTotalSpec .felicitousDifference (G.attachPendants nLeaves)
      (rlaFelicitousDifferenceShiftedColoring G nLeaves f c π) (c + 2 * ∑ v : V, nLeaves v) := by
  dsimp only [rlaFelicitousDifferenceShiftedColoring]
  let m := ∑ v : V, nLeaves v
  refine isOddEdgeWMagicTotalSpec_attachPendants nLeaves .felicitousDifference (c + 2 * m) _ _ _ _ _
    (fun v ↦ by have := hSpec.1 v; omega)
    (fun ⟨v, i⟩ ↦ by dsimp only; have := (hBounds v i.pos).2; have := (π ⟨v, i⟩).isLt; omega)
    (range_edge_shifted hSpec.2.1 π (fun v ↦ f.vertex v + 2 * m) _)
    (fun u v h ↦ by have := hSign u v h; rw [wMagicEq_felicitousDifference]; omega)
    (fun u j ↦ by
      dsimp only; have := (hBounds u j.pos).1; rw [wMagicEq_felicitousDifference]; omega)

/-- `IsSetOrdered` preservation when attaching leaves exclusively to `X` under
`rlaEdgeMagicColoring`. -/
theorem isSetOrdered_rlaEdgeMagic_of_attachLeft {G : SimpleGraph V} {X Y : Set V}
    {f : TotalColoring G} {c : ℕ} (hOrd : IsSetOrdered X Y f.vertex) {nLeaves : V → ℕ}
    (hOnlyX : ∀ y ∈ Y, nLeaves y = 0)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (hGap : ∀ x ∈ X, ∀ v : V, 0 < nLeaves v → f.vertex x + f.vertex v ≤ c) :
    IsSetOrdered (bipartiteLeft X Y nLeaves) (bipartiteRight X Y nLeaves)
      (rlaEdgeMagicColoring G nLeaves f c π).vertex := by
  let m := ∑ v : V, nLeaves v
  rintro (x | ⟨y, i⟩) hx (w | ⟨v, j⟩) hw
  · exact hOrd x hx w hw
  · have hpos : 0 < nLeaves v := Nat.zero_lt_of_ne_zero (fun h0 ↦ by rw [h0] at j; exact j.elim0)
    have hg := hGap x hx v hpos
    have hlt : (π ⟨v, j⟩).val < m := (π ⟨v, j⟩).isLt
    simp only [rlaEdgeMagicColoring, attachPendantsTotalColoring_vertex_inl,
      attachPendantsTotalColoring_vertex_inr]; omega
  · exact absurd (Fin.elim0 (Fin.cast (by simp [hOnlyX y hx]) i)) False.elim
  · exact absurd (Fin.elim0 (Fin.cast (by simp [hOnlyX y hx]) i)) False.elim

/-- `IsSetOrdered` preservation when attaching leaves exclusively to `X` under
`rlaEdgeDifferenceColoring`. -/
theorem isSetOrdered_rlaEdgeDifference_of_attachLeft {G : SimpleGraph V} {X Y : Set V}
    {f : TotalColoring G} {c : ℕ} (hOrd : IsSetOrdered X Y f.vertex) {nLeaves : V → ℕ}
    (hOnlyX : ∀ y ∈ Y, nLeaves y = 0)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (hGap : ∀ x ∈ X, ∀ v : V, 0 < nLeaves v → f.vertex x ≤ f.vertex v + c) :
    IsSetOrdered (bipartiteLeft X Y nLeaves) (bipartiteRight X Y nLeaves)
      (rlaEdgeDifferenceColoring G nLeaves f c π).vertex := by
  let m := ∑ v : V, nLeaves v
  rintro (x | ⟨y, i⟩) hx (w | ⟨v, j⟩) hw
  · exact hOrd x hx w hw
  · have hpos : 0 < nLeaves v := Nat.zero_lt_of_ne_zero (fun h0 ↦ by rw [h0] at j; exact j.elim0)
    have hg := hGap x hx v hpos
    have hlt : (π ⟨v, j⟩).val < m := (π ⟨v, j⟩).isLt
    simp only [rlaEdgeDifferenceColoring, attachPendantsTotalColoring_vertex_inl,
      attachPendantsTotalColoring_vertex_inr]; omega
  · exact absurd (Fin.elim0 (Fin.cast (by simp [hOnlyX y hx]) i)) False.elim
  · exact absurd (Fin.elim0 (Fin.cast (by simp [hOnlyX y hx]) i)) False.elim

/-- `IsSetOrdered` preservation when attaching leaves exclusively to `X` under
`rlaGracefulDifferenceColoring`. -/
theorem isSetOrdered_rlaGracefulDifference_of_attachLeft {G : SimpleGraph V} {X Y : Set V}
    {f : TotalColoring G} {c : ℕ} (hOrd : IsSetOrdered X Y f.vertex) {nLeaves : V → ℕ}
    (hOnlyX : ∀ y ∈ Y, nLeaves y = 0)
    (π : (Σ v : V, Fin (nLeaves v)) ≃ Fin (∑ v : V, nLeaves v))
    (hGap : ∀ x ∈ X, ∀ v : V, 0 < nLeaves v →
      f.vertex x + c < 2 * G.edgeSet.ncard + 1 + f.vertex v) :
    IsSetOrdered (bipartiteLeft X Y nLeaves) (bipartiteRight X Y nLeaves)
      (rlaGracefulDifferenceColoring G nLeaves f c π).vertex := by
  rintro (x | ⟨y, i⟩) hx (w | ⟨v, j⟩) hw
  · exact hOrd x hx w hw
  · have hpos : 0 < nLeaves v := Nat.zero_lt_of_ne_zero (fun h0 ↦ by rw [h0] at j; exact j.elim0)
    have hg := hGap x hx v hpos
    simp only [rlaGracefulDifferenceColoring, attachPendantsTotalColoring_vertex_inl,
      attachPendantsTotalColoring_vertex_inr]; omega
  · exact absurd (Fin.elim0 (Fin.cast (by simp [hOnlyX y hx]) i)) False.elim
  · exact absurd (Fin.elim0 (Fin.cast (by simp [hOnlyX y hx]) i)) False.elim

end ArbitraryRLA

/-! ### 4. Arbitrary-`m` 1-Step Repaired Leaf-Adding Algorithms -/

section RepairedOneStep

/-- Magic constant update rule for one leaf-adding step of `m` leaves. -/
def nextMagicConst (kind : WMagicKind) (c m : ℕ) : ℕ :=
  match kind with
  | .edgeMagic => c + 2 * m
  | .edgeDifference => c + 2 * m
  | .gracefulDifference => c
  | .felicitousDifference => c

@[simp, grind =]
lemma nextMagicConst_edgeMagic (c m : ℕ) : nextMagicConst .edgeMagic c m = c + 2 * m := rfl

@[simp, grind =]
lemma nextMagicConst_edgeDifference (c m : ℕ) :
    nextMagicConst .edgeDifference c m = c + 2 * m := rfl

@[simp, grind =]
lemma nextMagicConst_gracefulDifference (c m : ℕ) :
    nextMagicConst .gracefulDifference c m = c := rfl

@[simp, grind =]
lemma nextMagicConst_felicitousDifference (c m : ℕ) :
    nextMagicConst .felicitousDifference c m = c := rfl

/-- Leaf-edge color assigned to the `k`-th attached leaf (`k < m`). -/
def leafEdgeColor (kind : WMagicKind) (q k : ℕ) : ℕ :=
  match kind with
  | .edgeMagic => 2 * k + 1
  | .edgeDifference => 2 * k + 1
  | .felicitousDifference => 2 * q + 2 * k + 1
  | .gracefulDifference => 2 * q + 2 * k + 1

@[simp, grind =]
lemma leafEdgeColor_edgeMagic (q k : ℕ) : leafEdgeColor .edgeMagic q k = 2 * k + 1 := rfl

@[simp, grind =]
lemma leafEdgeColor_edgeDifference (q k : ℕ) :
    leafEdgeColor .edgeDifference q k = 2 * k + 1 := rfl

@[simp, grind =]
lemma leafEdgeColor_felicitousDifference (q k : ℕ) :
    leafEdgeColor .felicitousDifference q k = 2 * q + 2 * k + 1 := rfl

@[simp, grind =]
lemma leafEdgeColor_gracefulDifference (q k : ℕ) :
    leafEdgeColor .gracefulDifference q k = 2 * q + 2 * k + 1 := rfl

lemma leafEdgeColor_injective (kind : WMagicKind) (q : ℕ) :
    Function.Injective (leafEdgeColor kind q) := by
  intro a b hab
  cases kind <;> simp [leafEdgeColor] at hab <;> omega

variable {V : Type*}

/-- Vertex-level readiness condition at `u₀` allowing `m` leaves to be attached to `u₀` for
`kind` while keeping all leaf vertex colors in `[0, 2(q + m) - 1]`. -/
def SingleVertexLeafReady (kind : WMagicKind) (G : SimpleGraph V) (f : TotalColoring G)
    (c : ℕ) (u₀ : V) : Prop :=
  match kind with
  | .edgeMagic => f.vertex u₀ ≤ c + 1 ∧ c ≤ f.vertex u₀ + 2 * G.edgeSet.ncard
  | .edgeDifference => f.vertex u₀ + c ≤ 2 * G.edgeSet.ncard
  | .felicitousDifference => c ≤ f.vertex u₀ ∨ f.vertex u₀ + c < 2 * G.edgeSet.ncard
  | .gracefulDifference => f.vertex u₀ ≤ c

/-- Concrete `TotalColoring` extending `f` by attaching `m` leaves at `u₀` permuted by `σ`. -/
noncomputable def singleLeafExtension [Fintype V] [DecidableEq V] (kind : WMagicKind)
    (G : SimpleGraph V) (f : TotalColoring G) (c : ℕ) (u₀ : V) (m : ℕ)
    (σ : Equiv.Perm (Fin m)) :
    TotalColoring (G.attachPendants (singleVertexCount u₀ m)) :=
  let π := ((singleVertexEquiv u₀ m).trans σ).trans (finCongr (sum_singleVertexCount u₀ m).symm)
  match kind with
  | .edgeMagic => rlaEdgeMagicColoring G (singleVertexCount u₀ m) f c π
  | .edgeDifference => rlaEdgeDifferenceColoring G (singleVertexCount u₀ m) f c π
  | .felicitousDifference => rlaFelicitousDifferenceColoring G (singleVertexCount u₀ m) f c π
  | .gracefulDifference => rlaGracefulDifferenceColoring G (singleVertexCount u₀ m) f c π

private lemma eq_of_zero_lt_singleVertexCount [DecidableEq V] {u₀ v : V} {m : ℕ}
    (hv : 0 < singleVertexCount u₀ m v) : v = u₀ := by
  by_contra hne
  rw [singleVertexCount_of_ne hne] at hv
  omega

private lemma natAbs_sub_of_le {a b : ℕ} (h : a ≤ b) :
    Int.natAbs ((a : ℤ) - b) = b - a := by
  rw [← Int.natAbs_neg, neg_sub]
  have h2 : (b : ℤ) - a = ((b - a : ℕ) : ℤ) := by omega
  rw [h2, Int.natAbs_natCast]

private lemma natAbs_sub_of_ge {a b : ℕ} (h : b ≤ a) :
    Int.natAbs ((a : ℤ) - b) = a - b := by
  rw [← Int.natAbs_neg, neg_sub]
  exact (natAbs_sub_of_le h).trans rfl

/-- Every finite connected graph with an odd-edge $W$-magic total specification admits a vertex
satisfying `SingleVertexLeafReady`. -/
theorem exists_singleVertexLeafReady [Finite V] {G : SimpleGraph V} (hConn : G.Connected)
    {kind : WMagicKind} {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec kind G f c) :
    ∃ u₀ : V, SingleVertexLeafReady kind G f c u₀ := by
  have hq : 1 ≤ G.edgeSet.ncard := one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec hConn hSpec
  cases kind
  · obtain ⟨u₀, hu₀⟩ := exists_max_vertex_color hConn.nonempty f
    obtain ⟨w₀, hw₀⟩ := exists_adj_of_one_le_ncard_edgeSet hConn hq u₀
    have hmem : f.edgeVal u₀ w₀ hw₀ ∈ oddInterval G.edgeSet.ncard := by
      rw [← hSpec.2.1]; exact ⟨⟨s(u₀, w₀), hw₀⟩, rfl⟩
    rw [mem_oddInterval_iff] at hmem
    obtain ⟨⟨r, hr⟩, _⟩ := hmem
    have hmin : f.vertex u₀ + 1 ≤ c := by have := (hSpec.2.2 u₀ w₀ hw₀).2; omega
    obtain ⟨x, y, hxy, _⟩ := exists_edgeVal_eq_one hq hSpec.2.1
    have hmax : c ≤ f.vertex u₀ + 2 * G.edgeSet.ncard := by
      have := (hSpec.2.2 x y hxy).2; have := hu₀ x; have := hSpec.1 y; omega
    exact ⟨u₀, by omega, hmax⟩
  · obtain ⟨u₀, hu₀⟩ := exists_min_vertex_color hConn.nonempty f
    obtain ⟨x, y, hxy, heq1⟩ := exists_edgeVal_eq_one hq hSpec.2.1
    have hEdge := (hSpec.2.2 x y hxy).2
    rw [heq1] at hEdge
    have hux := hu₀ x; have huy := hu₀ y; have hfx := hSpec.1 x; have hfy := hSpec.1 y
    dsimp only [SingleVertexLeafReady]
    by_cases hle : f.vertex x ≤ f.vertex y
    · rw [natAbs_sub_of_le hle] at hEdge; exact ⟨u₀, by omega⟩
    · rw [natAbs_sub_of_ge (Nat.le_of_not_le hle)] at hEdge; exact ⟨u₀, by omega⟩
  · obtain ⟨x, y, hxy, heqM⟩ := exists_edgeVal_eq_maxOdd hq hSpec.2.1
    have hEdge := hSpec.2.2 x y hxy
    rw [wMagicEq_felicitousDifference, heqM] at hEdge
    have hfx := hSpec.1 x; have hfy := hSpec.1 y
    by_cases hsum : 2 * G.edgeSet.ncard - 1 ≤ f.vertex x + f.vertex y
    · obtain ⟨u₀, hu₀⟩ := exists_max_vertex_color hConn.nonempty f
      exact ⟨u₀, Or.inl (by have := hu₀ x; omega)⟩
    · exact ⟨x, Or.inr (by omega)⟩
  · obtain ⟨u₀, hu₀⟩ := exists_min_vertex_color hConn.nonempty f
    obtain ⟨x, y, hxy, heqM⟩ := exists_edgeVal_eq_maxOdd hq hSpec.2.1
    have hEdge := hSpec.2.2 x y hxy
    rw [wMagicEq_gracefulDifference, heqM] at hEdge
    have hux := hu₀ x; have huy := hu₀ y; have hfx := hSpec.1 x; have hfy := hSpec.1 y
    dsimp only [SingleVertexLeafReady]
    have hdiff : Int.natAbs ((f.vertex x : ℤ) - f.vertex y) ≤
        2 * G.edgeSet.ncard - 1 - f.vertex u₀ := by
      by_cases hle : f.vertex x ≤ f.vertex y
      · rw [natAbs_sub_of_le hle]; omega
      · rw [natAbs_sub_of_ge (Nat.le_of_not_le hle)]; omega
    rw [natAbs_sub_of_le (by omega)] at hEdge
    exact ⟨u₀, by omega⟩

/-- Correctness of `singleLeafExtension` for any ready vertex `u₀`, leaf count `m`, and leaf
permutation `σ : Equiv.Perm (Fin m)`. -/
theorem isOddEdgeWMagicTotalSpec_singleLeafExtension [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hConn : G.Connected) {kind : WMagicKind} {f : TotalColoring G}
    {c : ℕ} (hSpec : IsOddEdgeWMagicTotalSpec kind G f c) {u₀ : V}
    (hReady : SingleVertexLeafReady kind G f c u₀) (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    IsOddEdgeWMagicTotalSpec kind (G.attachPendants (singleVertexCount u₀ m))
      (singleLeafExtension kind G f c u₀ m σ) (nextMagicConst kind c m) ∧
    (∀ v : V, (singleLeafExtension kind G f c u₀ m σ).vertex (Sum.inl v) = f.vertex v) ∧
    (∀ j : Fin m,
      (singleLeafExtension kind G f c u₀ m σ).edgeVal (Sum.inl u₀)
        (Sum.inr ⟨u₀, Fin.cast (singleVertexCount_self u₀ m).symm j⟩)
        ((attachPendants_adj_inl_inr G (singleVertexCount u₀ m) u₀ _).mpr rfl) =
        leafEdgeColor kind G.edgeSet.ncard (σ j).val) := by
  have hq : 1 ≤ G.edgeSet.ncard := one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec hConn hSpec
  let π := ((singleVertexEquiv u₀ m).trans σ).trans (finCongr (sum_singleVertexCount u₀ m).symm)
  cases kind
  · have h := isOddEdgeWMagicTotalSpec_rlaEdgeMagic hSpec (singleVertexCount u₀ m) π
      (fun v hv ↦ by rw [eq_of_zero_lt_singleVertexCount hv]; exact hReady)
    rw [sum_singleVertexCount] at h
    refine ⟨h, fun _ ↦ rfl, fun j ↦ ?_⟩
    dsimp only [singleLeafExtension, rlaEdgeMagicColoring]
    rw [attachPendantsTotalColoring_edgeVal_inl_inr]; simp
  · have h := isOddEdgeWMagicTotalSpec_rlaEdgeDifference hq hSpec (singleVertexCount u₀ m) π
      (fun v hv ↦ by rw [eq_of_zero_lt_singleVertexCount hv]; exact hReady)
    rw [sum_singleVertexCount] at h
    refine ⟨h, fun _ ↦ rfl, fun j ↦ ?_⟩
    dsimp only [singleLeafExtension, rlaEdgeDifferenceColoring]
    rw [attachPendantsTotalColoring_edgeVal_inl_inr]; simp
  · have h := isOddEdgeWMagicTotalSpec_rlaFelicitousDifference hSpec (singleVertexCount u₀ m) π
      (fun v hv ↦ by rw [eq_of_zero_lt_singleVertexCount hv]; exact hReady)
    refine ⟨h, fun _ ↦ rfl, fun j ↦ ?_⟩
    dsimp only [singleLeafExtension, rlaFelicitousDifferenceColoring]
    rw [attachPendantsTotalColoring_edgeVal_inl_inr]; simp
  · have h := isOddEdgeWMagicTotalSpec_rlaGracefulDifference hq hSpec (singleVertexCount u₀ m) π
      (fun v hv ↦ by rw [eq_of_zero_lt_singleVertexCount hv]; exact hReady)
    refine ⟨h, fun _ ↦ rfl, fun j ↦ ?_⟩
    dsimp only [singleLeafExtension, rlaGracefulDifferenceColoring]
    rw [attachPendantsTotalColoring_edgeVal_inl_inr]; simp

/-- Existence of a 1-step odd-edge $W$-magic leaf extension at a single vertex for any `m : ℕ`
and leaf permutation `σ : Equiv.Perm (Fin m)`. -/
def StepLeafExtension [DecidableEq V] (kind : WMagicKind) (G : SimpleGraph V)
    (f : TotalColoring G) (c m : ℕ) (σ : Equiv.Perm (Fin m)) : Prop :=
  ∃ (u₀ : V) (f₁ : TotalColoring (G.attachPendants (singleVertexCount u₀ m))),
    IsOddEdgeWMagicTotalSpec kind (G.attachPendants (singleVertexCount u₀ m))
      f₁ (nextMagicConst kind c m) ∧
    (∀ v : V, f₁.vertex (Sum.inl v) = f.vertex v) ∧
    (¬ Function.Injective f.vertex → ¬ Function.Injective f₁.vertex) ∧
    (∀ j : Fin m,
      f₁.edgeVal (Sum.inl u₀)
        (Sum.inr ⟨u₀, Fin.cast (singleVertexCount_self u₀ m).symm j⟩)
        ((attachPendants_adj_inl_inr G (singleVertexCount u₀ m) u₀ _).mpr rfl) =
        leafEdgeColor kind G.edgeSet.ncard (σ j).val)

/-- Unified 1-step repaired leaf-adding theorem for all four `WMagicKind`s and arbitrary `m`. -/
theorem step_wMagic [Finite V] [DecidableEq V] {G : SimpleGraph V} (hConn : G.Connected)
    {kind : WMagicKind} {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec kind G f c) (m : ℕ) (σ : Equiv.Perm (Fin m)) :
    StepLeafExtension kind G f c m σ := by
  have hFin : Fintype V := Fintype.ofFinite V
  obtain ⟨u₀, hReady⟩ := exists_singleVertexLeafReady hConn hSpec
  obtain ⟨hs, hv, he⟩ := isOddEdgeWMagicTotalSpec_singleLeafExtension hConn hSpec hReady m σ
  refine ⟨u₀, singleLeafExtension kind G f c u₀ m σ, hs, hv, fun hni hinj ↦ hni fun u v huv ↦ ?_,
    he⟩
  exact Sum.inl.inj (hinj (by rw [hv, hv, huv]))

/-- 1-step repaired leaf-adding theorem for `.edgeMagic` (arbitrary `m` and `σ`). -/
theorem step_edgeMagic [Finite V] [DecidableEq V] {G : SimpleGraph V} (hConn : G.Connected)
    {f : TotalColoring G} {c : ℕ} (hSpec : IsOddEdgeWMagicTotalSpec .edgeMagic G f c)
    (m : ℕ) (σ : Equiv.Perm (Fin m)) : StepLeafExtension .edgeMagic G f c m σ :=
  step_wMagic hConn hSpec m σ

/-- 1-step repaired leaf-adding theorem for `.edgeDifference` (arbitrary `m` and `σ`). -/
theorem step_edgeDifference [Finite V] [DecidableEq V] {G : SimpleGraph V} (hConn : G.Connected)
    {f : TotalColoring G} {c : ℕ} (hSpec : IsOddEdgeWMagicTotalSpec .edgeDifference G f c)
    (m : ℕ) (σ : Equiv.Perm (Fin m)) : StepLeafExtension .edgeDifference G f c m σ :=
  step_wMagic hConn hSpec m σ

/-- 1-step repaired leaf-adding theorem for `.gracefulDifference` (arbitrary `m` and `σ`). -/
theorem step_gracefulDifference [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hConn : G.Connected) {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec .gracefulDifference G f c)
    (m : ℕ) (σ : Equiv.Perm (Fin m)) : StepLeafExtension .gracefulDifference G f c m σ :=
  step_wMagic hConn hSpec m σ

/-- 1-step repaired leaf-adding theorem for `.felicitousDifference` (arbitrary `m` and `σ`). -/
theorem step_felicitousDifference [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hConn : G.Connected) {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec .felicitousDifference G f c)
    (m : ℕ) (σ : Equiv.Perm (Fin m)) : StepLeafExtension .felicitousDifference G f c m σ :=
  step_wMagic hConn hSpec m σ

end RepairedOneStep

/-! ### 5. Continuous Leaf-Adding Sequence Theorems (Theorems 5, 7, 9, 11) -/

section ContinuousSequence

universe u

private structure LeafChainState (kind : WMagicKind) {V₀ : Type u}
    (G₀ : SimpleGraph V₀) (f₀ : TotalColoring G₀) where
  V : Type u
  finV : Finite V
  decEqV : DecidableEq V
  G : SimpleGraph V
  conn : G.Connected
  bip : G.IsBipartite
  f : TotalColoring G
  c : ℕ
  spec : IsOddEdgeWMagicTotalSpec kind G f c
  emb : G₀ ↪g G
  emb_vertex : ∀ v : V₀, f.vertex (emb v) = f₀.vertex v

private noncomputable def nextLeafChainState {kind : WMagicKind} {V₀ : Type u}
    {G₀ : SimpleGraph V₀} {f₀ : TotalColoring G₀}
    (s : LeafChainState kind G₀ f₀) (m : ℕ) : LeafChainState kind G₀ f₀ :=
  have _ : Finite s.V := s.finV
  have _ : DecidableEq s.V := s.decEqV
  let h := @step_wMagic s.V s.finV s.decEqV s.G s.conn kind s.f s.c s.spec m (Equiv.refl _)
  let u₀ : s.V := Classical.choose h
  let hSpec := Classical.choose_spec h
  let f₁ := Classical.choose hSpec
  let hProp := Classical.choose_spec hSpec
  { V := s.V ⊕ Σ v : s.V, Fin (@singleVertexCount s.V s.decEqV u₀ m v)
    finV := inferInstance
    decEqV := inferInstance
    G := s.G.attachPendants (@singleVertexCount s.V s.decEqV u₀ m)
    conn := connected_attachPendants s.conn _
    bip := isBipartite_attachPendants s.bip _
    f := f₁
    c := nextMagicConst kind s.c m
    spec := hProp.1
    emb := (attachPendantsEmbedding s.G _).comp s.emb
    emb_vertex := fun v ↦ by
      change f₁.vertex (Sum.inl (s.emb v)) = f₀.vertex v
      rw [hProp.2.1, s.emb_vertex] }

private noncomputable def leafChain {kind : WMagicKind} {V₀ : Type u} [Finite V₀]
    [DecidableEq V₀] {G₀ : SimpleGraph V₀} (hConn₀ : G₀.Connected) (hBip₀ : G₀.IsBipartite)
    {f₀ : TotalColoring G₀} {c₀ : ℕ} (hSpec₀ : IsOddEdgeWMagicTotalSpec kind G₀ f₀ c₀)
    (a : ℕ → ℕ) : ℕ → LeafChainState kind G₀ f₀
  | 0 => ⟨V₀, inferInstance, inferInstance, G₀, hConn₀, hBip₀, f₀, c₀, hSpec₀,
      SimpleGraph.Embedding.refl, fun _ ↦ rfl⟩
  | k + 1 => nextLeafChainState (leafChain hConn₀ hBip₀ hSpec₀ a k) (a k)

/-- Continuous leaf-adding sequence property for odd-edge $W$-magic total colorings. -/
def ContinuousLeafColoringSeq {V₀ : Type u} (G₀ : SimpleGraph V₀)
    (f₀ : TotalColoring G₀) (kind : WMagicKind) (n : ℕ) (a : Fin n → ℕ) : Prop :=
  ∃ (Vseq : Fin (n + 1) → Type u)
    (Gseq : ∀ k, SimpleGraph (Vseq k)) (nLeaves : ∀ k : Fin n, Vseq k.castSucc → ℕ)
    (fseq : ∀ k, TotalColoring (Gseq k)) (cseq : Fin (n + 1) → ℕ)
    (emb : ∀ k, Vseq 0 ↪ Vseq k),
    (∀ k, Finite (Vseq k)) ∧
    (∃ e₀ : Gseq 0 ≃g G₀, ∀ v, (fseq 0).vertex v = f₀.vertex (e₀ v)) ∧
    (∀ k : Fin n, (∃ u₀, nLeaves k u₀ = a k ∧ ∀ v, v ≠ u₀ → nLeaves k v = 0) ∧
      Nonempty (Gseq k.succ ≃g (Gseq k.castSucc).attachPendants (nLeaves k)) ∧
      (Gseq k.castSucc).edgeSet.ncard < (Gseq k.succ).edgeSet.ncard) ∧
    (∀ k, (Gseq k).Connected ∧ (Gseq k).IsBipartite) ∧
    (∀ k, IsOddEdgeWMagicTotalColoring kind (Gseq k) (fseq k) (cseq k)) ∧
    (∀ k v, (fseq k).vertex (emb k v) = (fseq 0).vertex v) ∧
    (∀ i j, ∃ v w, (fseq i).vertex v = (fseq j).vertex w)

/-- Unified continuous leaf-adding sequence theorem (`IsOddEdgeWMagicTotalSpec` version) for
all four `WMagicKind`s and any leaf-count sequence `a : Fin n → ℕ`. -/
theorem adding_leaves_continuously_spec
    {V₀ : Type u} [Finite V₀] {G₀ : SimpleGraph V₀}
    (hConn₀ : G₀.Connected) (hBip₀ : G₀.IsBipartite)
    {f₀ : TotalColoring G₀} {c₀ : ℕ} (kind : WMagicKind)
    (hSpec₀ : IsOddEdgeWMagicTotalSpec kind G₀ f₀ c₀)
    (n : ℕ) (a : Fin n → ℕ) (ha : ∀ k, 1 ≤ a k) :
    ∃ (Vseq : Fin (n + 1) → Type u)
      (Gseq : ∀ k, SimpleGraph (Vseq k)) (nLeaves : ∀ k : Fin n, Vseq k.castSucc → ℕ)
      (fseq : ∀ k, TotalColoring (Gseq k)) (cseq : Fin (n + 1) → ℕ)
      (emb : ∀ k, Vseq 0 ↪ Vseq k),
      (∀ k, Finite (Vseq k)) ∧
      (∃ e₀ : Gseq 0 ≃g G₀, ∀ v, (fseq 0).vertex v = f₀.vertex (e₀ v)) ∧
      (∀ k : Fin n, (∃ u₀, nLeaves k u₀ = a k ∧ ∀ v, v ≠ u₀ → nLeaves k v = 0) ∧
        Nonempty (Gseq k.succ ≃g (Gseq k.castSucc).attachPendants (nLeaves k)) ∧
        (Gseq k.castSucc).edgeSet.ncard < (Gseq k.succ).edgeSet.ncard) ∧
      (∀ k, (Gseq k).Connected ∧ (Gseq k).IsBipartite) ∧
      (∀ k, IsOddEdgeWMagicTotalSpec kind (Gseq k) (fseq k) (cseq k)) ∧
      (∀ k v, (fseq k).vertex (emb k v) = (fseq 0).vertex v) ∧
      (∀ i j, ∃ v w, (fseq i).vertex v = (fseq j).vertex w) := by
  let _ : DecidableEq V₀ := Classical.decEq V₀
  let aNat : ℕ → ℕ := fun k ↦ if h : k < n then a ⟨k, h⟩ else 1
  let chain := leafChain hConn₀ hBip₀ hSpec₀ aNat
  let Vseq : Fin (n + 1) → Type u := fun k ↦ (chain k.val).V
  let Gseq : ∀ k, SimpleGraph (Vseq k) := fun k ↦ (chain k.val).G
  let nLeaves : ∀ k : Fin n, Vseq k.castSucc → ℕ := fun k ↦
    let s := chain k.val
    @singleVertexCount s.V s.decEqV
      (@Classical.choose s.V _ (@step_wMagic s.V s.finV s.decEqV s.G s.conn kind s.f s.c
        s.spec (aNat k.val) (Equiv.refl _))) (aNat k.val)
  let fseq : ∀ k, TotalColoring (Gseq k) := fun k ↦ (chain k.val).f
  let cseq : Fin (n + 1) → ℕ := fun k ↦ (chain k.val).c
  let emb : ∀ k, Vseq 0 ↪ Vseq k := fun k ↦ (chain k.val).emb.toEmbedding
  refine ⟨Vseq, Gseq, nLeaves, fseq, cseq, emb, fun k ↦ (chain k.val).finV,
    ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩, ?_,
    fun k ↦ ⟨(chain k.val).conn, (chain k.val).bip⟩, fun k ↦ (chain k.val).spec,
    fun k v ↦ (chain k.val).emb_vertex v, ?_⟩
  · intro k
    let s := chain k.val
    let u₀ : s.V := @Classical.choose s.V _
      (@step_wMagic s.V s.finV s.decEqV s.G s.conn kind s.f s.c s.spec (aNat k.val)
        (Equiv.refl _))
    have haEq : aNat k.val = a k := by simp only [aNat, k.isLt, ↓reduceDIte]
    have h1 : 1 ≤ a k := ha k
    have hncard : (Gseq k.succ).edgeSet.ncard = (Gseq k.castSucc).edgeSet.ncard + a k :=
      (@ncard_edgeSet_attachPendants_single s.V s.finV s.decEqV s.G u₀ (aNat k.val)).trans
        (congrArg (s.G.edgeSet.ncard + ·) haEq)
    refine ⟨⟨u₀, ?_, ?_⟩, ⟨SimpleGraph.Iso.refl⟩, by omega⟩
    · change @singleVertexCount s.V s.decEqV u₀ (aNat k.val) u₀ = a k
      rw [@singleVertexCount_self s.V s.decEqV u₀ (aNat k.val), haEq]
    · intro v hv
      change @singleVertexCount s.V s.decEqV u₀ (aNat k.val) v = 0
      exact @singleVertexCount_of_ne s.V s.decEqV u₀ v hv (aNat k.val)
  · intro i j
    obtain ⟨v₀⟩ := hConn₀.nonempty
    refine ⟨emb i v₀, emb j v₀, ?_⟩
    change (chain i.val).f.vertex ((chain i.val).emb v₀) =
      (chain j.val).f.vertex ((chain j.val).emb v₀)
    rw [(chain i.val).emb_vertex v₀, (chain j.val).emb_vertex v₀]

/-- Unified continuous leaf-adding sequence theorem (`IsOddEdgeWMagicTotalColoring` version)
for all four `WMagicKind`s. -/
theorem adding_leaves_continuously
    {V₀ : Type u} [Finite V₀] {G₀ : SimpleGraph V₀}
    (hConn₀ : G₀.Connected) (hBip₀ : G₀.IsBipartite)
    {f₀ : TotalColoring G₀} {c₀ : ℕ} (kind : WMagicKind)
    (hCol₀ : IsOddEdgeWMagicTotalColoring kind G₀ f₀ c₀)
    (n : ℕ) (a : Fin n → ℕ) (ha : ∀ k, 1 ≤ a k) :
    ContinuousLeafColoringSeq G₀ f₀ kind n a := by
  obtain ⟨Vseq, Gseq, nLeaves, fseq, cseq, emb, hfin, he₀, hstep, hcb, hspec, hemb, hinter⟩ :=
    adding_leaves_continuously_spec hConn₀ hBip₀ kind hCol₀.1 n a ha
  refine ⟨Vseq, Gseq, nLeaves, fseq, cseq, emb, hfin, he₀, hstep, hcb, fun k ↦ ?_, hemb, hinter⟩
  refine ⟨hspec k, fun hinj ↦ hCol₀.2 fun u v huv ↦ ?_⟩
  obtain ⟨e₀, he₀v⟩ := he₀
  have h0 : (fseq 0).vertex (e₀.symm u) = (fseq 0).vertex (e₀.symm v) := by
    rw [he₀v, he₀v]; simp [huv]
  have hk : (fseq k).vertex (emb k (e₀.symm u)) = (fseq k).vertex (emb k (e₀.symm v)) := by
    rw [hemb, hemb, h0]
  exact e₀.symm.injective ((emb k).injective (hinj hk))

/-- Continuous leaf-adding sequence theorem for odd-edge graceful-difference total colorings. -/
theorem thm_adding_leaves_continuously {V₀ : Type u} [Finite V₀] {G₀ : SimpleGraph V₀}
    (hConn₀ : G₀.Connected) (hBip₀ : G₀.IsBipartite) {f₀ : TotalColoring G₀} {c₀ : ℕ}
    (hCol₀ : IsOddEdgeWMagicTotalColoring .gracefulDifference G₀ f₀ c₀)
    (n : ℕ) (a : Fin n → ℕ) (ha : ∀ k, 1 ≤ a k) :
    ContinuousLeafColoringSeq G₀ f₀ .gracefulDifference n a :=
  adding_leaves_continuously hConn₀ hBip₀ .gracefulDifference hCol₀ n a ha

/-- Continuous leaf-adding sequence theorem for odd-edge edge-magic total colorings. -/
theorem thm_edge_magic_adding_leaves_continuously {V₀ : Type u} [Finite V₀] {G₀ : SimpleGraph V₀}
    (hConn₀ : G₀.Connected) (hBip₀ : G₀.IsBipartite) {f₀ : TotalColoring G₀} {c₀ : ℕ}
    (hCol₀ : IsOddEdgeWMagicTotalColoring .edgeMagic G₀ f₀ c₀)
    (n : ℕ) (a : Fin n → ℕ) (ha : ∀ k, 1 ≤ a k) :
    ContinuousLeafColoringSeq G₀ f₀ .edgeMagic n a :=
  adding_leaves_continuously hConn₀ hBip₀ .edgeMagic hCol₀ n a ha

/-- Continuous leaf-adding sequence theorem for odd-edge edge-difference total colorings. -/
theorem thm_edge_difference_adding_leaves_continuously {V₀ : Type u} [Finite V₀]
    {G₀ : SimpleGraph V₀} (hConn₀ : G₀.Connected) (hBip₀ : G₀.IsBipartite)
    {f₀ : TotalColoring G₀} {c₀ : ℕ}
    (hCol₀ : IsOddEdgeWMagicTotalColoring .edgeDifference G₀ f₀ c₀)
    (n : ℕ) (a : Fin n → ℕ) (ha : ∀ k, 1 ≤ a k) :
    ContinuousLeafColoringSeq G₀ f₀ .edgeDifference n a :=
  adding_leaves_continuously hConn₀ hBip₀ .edgeDifference hCol₀ n a ha

/-- Continuous leaf-adding sequence theorem for odd-edge felicitous-difference total colorings. -/
theorem thm_felicitous_difference_adding_leaves_continuously {V₀ : Type u} [Finite V₀]
    {G₀ : SimpleGraph V₀} (hConn₀ : G₀.Connected) (hBip₀ : G₀.IsBipartite)
    {f₀ : TotalColoring G₀} {c₀ : ℕ}
    (hCol₀ : IsOddEdgeWMagicTotalColoring .felicitousDifference G₀ f₀ c₀)
    (n : ℕ) (a : Fin n → ℕ) (ha : ∀ k, 1 ≤ a k) :
    ContinuousLeafColoringSeq G₀ f₀ .felicitousDifference n a :=
  adding_leaves_continuously hConn₀ hBip₀ .felicitousDifference hCol₀ n a ha

end ContinuousSequence

/-! ### 6. Leaf-Permutation Families (Problems 4(iii), 5(ii), 6(ii), 7(iii)) -/

section LeafPermutations

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Attaching `m` leaves at a ready vertex `u₀` produces `m!` distinct odd-edge $W$-magic
total colorings on `G.attachPendants (singleVertexCount u₀ m)`, indexed by `Equiv.Perm (Fin m)`.
-/
theorem permLeaves_wMagic_family {G : SimpleGraph V} (hConn : G.Connected) {kind : WMagicKind}
    {f : TotalColoring G} {c : ℕ} (hCol : IsOddEdgeWMagicTotalColoring kind G f c) (m : ℕ) :
    ∃ (u₀ : V) (F : Equiv.Perm (Fin m) →
        TotalColoring (G.attachPendants (singleVertexCount u₀ m))),
      (∀ σ, IsOddEdgeWMagicTotalColoring kind (G.attachPendants (singleVertexCount u₀ m))
        (F σ) (nextMagicConst kind c m)) ∧
      Function.Injective F ∧ (Set.range F).ncard = m.factorial := by
  have hFin : Fintype V := Fintype.ofFinite V
  obtain ⟨u₀, hReady⟩ := exists_singleVertexLeafReady hConn hCol.1
  let F := singleLeafExtension kind G f c u₀ m
  have hInj : Function.Injective F := by
    intro σ₁ σ₂ hEq
    ext j
    have h1 := (isOddEdgeWMagicTotalSpec_singleLeafExtension hConn hCol.1 hReady m σ₁).2.2 j
    have h2 := (isOddEdgeWMagicTotalSpec_singleLeafExtension hConn hCol.1 hReady m σ₂).2.2 j
    have hEdge :
        (F σ₁).edgeVal (Sum.inl u₀)
          (Sum.inr ⟨u₀, Fin.cast (singleVertexCount_self u₀ m).symm j⟩)
          ((attachPendants_adj_inl_inr G (singleVertexCount u₀ m) u₀ _).mpr rfl) =
        (F σ₂).edgeVal (Sum.inl u₀)
          (Sum.inr ⟨u₀, Fin.cast (singleVertexCount_self u₀ m).symm j⟩)
          ((attachPendants_adj_inl_inr G (singleVertexCount u₀ m) u₀ _).mpr rfl) := by
      rw [hEq]
    rw [h1, h2] at hEdge
    exact congrArg Fin.val (Fin.val_injective (leafEdgeColor_injective kind G.edgeSet.ncard hEdge))
  refine ⟨u₀, F, fun σ ↦ ?_, hInj, ?_⟩
  · obtain ⟨hs, hv, _⟩ := isOddEdgeWMagicTotalSpec_singleLeafExtension hConn hCol.1 hReady m σ
    refine ⟨hs, fun hinj ↦ hCol.2 fun u v huv ↦ ?_⟩
    exact Sum.inl.inj (hinj (by rw [hv, hv, huv]))
  · rw [Set.ncard_range_of_injective hInj, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]

/-- Leaf-permutation family for odd-edge graceful-difference total colorings. -/
theorem prob_gracefulDifference_permLeaves {G : SimpleGraph V} (hConn : G.Connected)
    {f : TotalColoring G} {c : ℕ}
    (hCol : IsOddEdgeWMagicTotalColoring .gracefulDifference G f c) (m : ℕ) :
    ∃ (u₀ : V) (F : Equiv.Perm (Fin m) →
        TotalColoring (G.attachPendants (singleVertexCount u₀ m))),
      (∀ σ, IsOddEdgeWMagicTotalColoring .gracefulDifference
        (G.attachPendants (singleVertexCount u₀ m)) (F σ) c) ∧
      Function.Injective F ∧ (Set.range F).ncard = m.factorial :=
  permLeaves_wMagic_family hConn hCol m

/-- Leaf-permutation family for odd-edge edge-magic total colorings. -/
theorem prob_edgeMagic_permLeaves {G : SimpleGraph V} (hConn : G.Connected)
    {f : TotalColoring G} {c : ℕ} (hCol : IsOddEdgeWMagicTotalColoring .edgeMagic G f c)
    (m : ℕ) :
    ∃ (u₀ : V) (F : Equiv.Perm (Fin m) →
        TotalColoring (G.attachPendants (singleVertexCount u₀ m))),
      (∀ σ, IsOddEdgeWMagicTotalColoring .edgeMagic
        (G.attachPendants (singleVertexCount u₀ m)) (F σ) (c + 2 * m)) ∧
      Function.Injective F ∧ (Set.range F).ncard = m.factorial :=
  permLeaves_wMagic_family hConn hCol m

/-- Leaf-permutation family for odd-edge edge-difference total colorings. -/
theorem prob_edgeDifference_permLeaves {G : SimpleGraph V} (hConn : G.Connected)
    {f : TotalColoring G} {c : ℕ}
    (hCol : IsOddEdgeWMagicTotalColoring .edgeDifference G f c) (m : ℕ) :
    ∃ (u₀ : V) (F : Equiv.Perm (Fin m) →
        TotalColoring (G.attachPendants (singleVertexCount u₀ m))),
      (∀ σ, IsOddEdgeWMagicTotalColoring .edgeDifference
        (G.attachPendants (singleVertexCount u₀ m)) (F σ) (c + 2 * m)) ∧
      Function.Injective F ∧ (Set.range F).ncard = m.factorial :=
  permLeaves_wMagic_family hConn hCol m

/-- Leaf-permutation family for odd-edge felicitous-difference total colorings. -/
theorem prob_felicitousDifference_permLeaves {G : SimpleGraph V} (hConn : G.Connected)
    {f : TotalColoring G} {c : ℕ}
    (hCol : IsOddEdgeWMagicTotalColoring .felicitousDifference G f c) (m : ℕ) :
    ∃ (u₀ : V) (F : Equiv.Perm (Fin m) →
        TotalColoring (G.attachPendants (singleVertexCount u₀ m))),
      (∀ σ, IsOddEdgeWMagicTotalColoring .felicitousDifference
        (G.attachPendants (singleVertexCount u₀ m)) (F σ) c) ∧
      Function.Injective F ∧ (Set.range F).ncard = m.factorial :=
  permLeaves_wMagic_family hConn hCol m

end LeafPermutations

/-! ### 7. Derived Colorings and Topcode-Matrix Distinctness (Definition 16 & Remarks 2(2)–(3)) -/

section DerivedColorings

variable {V : Type*}

/-- Vertex- and edge-separably permuted total coloring `θ` obtained from `f` via `σV` and `σE`.
-/
def permVeTotalColoring {G : SimpleGraph V} (f : TotalColoring G)
    (σV : Equiv.Perm V) (σE : Equiv.Perm G.edgeSet) : TotalColoring G where
  vertex v := f.vertex (σV v)
  edge e := f.edge (σE e)

/-- Combined vertex-plus-edge permuted total coloring `φ` obtained from `f` via
`σ : Equiv.Perm (V ⊕ G.edgeSet)`. -/
def permCombinedTotalColoring {G : SimpleGraph V} (f : TotalColoring G)
    (σ : Equiv.Perm (V ⊕ G.edgeSet)) : TotalColoring G where
  vertex v := Sum.elim f.vertex f.edge (σ (Sum.inl v))
  edge e := Sum.elim f.vertex f.edge (σ (Sum.inr e))

/-- Any separable vertex permutation `σV` and edge permutation `σE` applied to an odd-edge
$W$-magic total coloring of a connected finite graph yields a `ve`-separably derived coloring. -/
theorem isVeSeparablyDerivedColoring_permVeTotalColoring {G : SimpleGraph V}
    (hConn : G.Connected) {kind : WMagicKind} {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec kind G f c)
    (σV : Equiv.Perm V) (σE : Equiv.Perm G.edgeSet) :
    IsVeSeparablyDerivedColoring kind G f (permVeTotalColoring f σV σE) c := by
  have hq : 1 ≤ G.edgeSet.ncard := one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec hConn hSpec
  refine ⟨hSpec, ⟨σV, fun _ ↦ rfl⟩, ⟨σE, fun _ ↦ rfl⟩, ?_, ?_⟩
  · rintro e
    rcases he : σE e with ⟨e', he'⟩
    induction e' using Sym2.inductionOn with | _ u v =>
    have huv : G.Adj u v := he'
    refine ⟨σV.symm u, σV.symm v, fun h ↦ G.ne_of_adj huv (σV.symm.injective h), ?_⟩
    dsimp only [permVeTotalColoring]
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hSpec.2.2 u v huv
  · intro y
    obtain ⟨v, huv⟩ := exists_adj_of_one_le_ncard_edgeSet hConn hq (σV y)
    refine ⟨σV.symm v, σE.symm ⟨s(σV y, v), huv⟩, fun h ↦ G.ne_of_adj huv (by rw [h]; simp), ?_⟩
    dsimp only [permVeTotalColoring]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hSpec.2.2 (σV y) v huv

/-- Any combined permutation `σ : Equiv.Perm (V ⊕ G.edgeSet)` applied to an odd-edge $W$-magic
total coloring of a connected graph yields a derived odd-edge $W$-magic total coloring. -/
theorem isDerivedColoring_permCombinedTotalColoring {G : SimpleGraph V}
    (hConn : G.Connected) {kind : WMagicKind} {f : TotalColoring G} {c : ℕ}
    (hSpec : IsOddEdgeWMagicTotalSpec kind G f c)
    (σ : Equiv.Perm (V ⊕ G.edgeSet)) :
    IsDerivedColoring kind G f (permCombinedTotalColoring f σ) c := by
  have hq : 1 ≤ G.edgeSet.ncard := one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec hConn hSpec
  have hSum : ∀ w : V ⊕ G.edgeSet,
      Sum.elim (permCombinedTotalColoring f σ).vertex (permCombinedTotalColoring f σ).edge w =
        Sum.elim f.vertex f.edge (σ w) := fun w ↦ by cases w <;> rfl
  refine ⟨hSpec, ⟨σ, hSum⟩, ?_⟩
  intro z
  rcases hσ : σ z with u | ⟨e, he⟩
  · obtain ⟨v, huv⟩ := exists_adj_of_one_le_ncard_edgeSet hConn hq u
    refine ⟨σ.symm (Sum.inl v), σ.symm (Sum.inr ⟨s(u, v), huv⟩), ?_, ?_, ?_, Or.inl ?_⟩
    · intro h; simp at h
    · intro h
      have h1 := congrArg σ h
      simp only [hσ, Equiv.apply_symm_apply, Sum.inl.injEq] at h1
      exact G.ne_of_adj huv h1
    · intro h
      have h1 := congrArg σ h
      simp only [hσ, Equiv.apply_symm_apply, reduceCtorEq] at h1
    · rw [hSum z, hSum _, hSum _, hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hSpec.2.2 u v huv
  · induction e using Sym2.inductionOn with | _ u v =>
    have huv : G.Adj u v := he
    refine ⟨σ.symm (Sum.inl u), σ.symm (Sum.inl v), ?_, ?_, ?_, Or.inr ?_⟩
    · intro h
      have h1 := congrArg σ h
      simp only [Equiv.apply_symm_apply, Sum.inl.injEq] at h1
      exact G.ne_of_adj huv h1
    · intro h
      have h1 := congrArg σ h
      simp only [hσ, Equiv.apply_symm_apply, reduceCtorEq] at h1
    · intro h
      have h1 := congrArg σ h
      simp only [hσ, Equiv.apply_symm_apply, reduceCtorEq] at h1
    · rw [hSum z, hSum _, hSum _, hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hSpec.2.2 u v huv

/-- Distinct edge colorings induce distinct Topcode-matrices via `topcodeMatrixOfTotalColoring`. -/
theorem topcodeMatrixOfTotalColoring_ne_of_edge_ne {G : SimpleGraph V}
    {f₁ f₂ : TotalColoring G} {q : ℕ} (eEquiv : Fin q ≃ G.edgeSet)
    (hne : ∃ e : G.edgeSet, f₁.edge e ≠ f₂.edge e) :
    topcodeMatrixOfTotalColoring G f₁ eEquiv ≠ topcodeMatrixOfTotalColoring G f₂ eEquiv := by
  obtain ⟨e, he⟩ := hne
  intro hEq
  have hVec := congrArg (fun M ↦ M.eVec (eEquiv.symm e)) hEq
  change f₁.edge (eEquiv (eEquiv.symm e)) = f₂.edge (eEquiv (eEquiv.symm e)) at hVec
  rw [Equiv.apply_symm_apply] at hVec
  exact he hVec

/-- On any graph with no isolated vertices, `topcodeMatrixOfTotalColoring G · eEquiv` is
injective on `TotalColoring G`. -/
theorem topcodeMatrixOfTotalColoring_injective {G : SimpleGraph V}
    (hNoIso : ∀ v : V, ∃ w : V, G.Adj v w) {q : ℕ} (eEquiv : Fin q ≃ G.edgeSet) :
    Function.Injective (fun f : TotalColoring G ↦ topcodeMatrixOfTotalColoring G f eEquiv) := by
  intro f₁ f₂ hEq
  refine TotalColoring.ext (funext fun v ↦ ?_) (funext fun e ↦ ?_)
  · obtain ⟨w, hvw⟩ := hNoIso v
    let e : G.edgeSet := ⟨s(v, w), hvw⟩
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    have hmem : v ∈ s(e.1.out.1, e.1.out.2) := by rw [hout]; simp [e]
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · have hx := congrArg (fun M ↦ M.xVec (eEquiv.symm e)) hEq
      change f₁.vertex (eEquiv (eEquiv.symm e)).1.out.1 =
        f₂.vertex (eEquiv (eEquiv.symm e)).1.out.1 at hx
      rw [Equiv.apply_symm_apply] at hx
      simpa [h1] using hx
    · have hy := congrArg (fun M ↦ M.yVec (eEquiv.symm e)) hEq
      change f₁.vertex (eEquiv (eEquiv.symm e)).1.out.2 =
        f₂.vertex (eEquiv (eEquiv.symm e)).1.out.2 at hy
      rw [Equiv.apply_symm_apply] at hy
      simpa [h2] using hy
  · have he := congrArg (fun M ↦ M.eVec (eEquiv.symm e)) hEq
    change f₁.edge (eEquiv (eEquiv.symm e)) = f₂.edge (eEquiv (eEquiv.symm e)) at he
    rw [Equiv.apply_symm_apply] at he; exact he

/-- Injectivity of `σ ↦ topcodeMatrixOfTotalColoring _ (F σ) eEquiv` for
`permLeaves_wMagic_family`. -/
theorem permLeaves_topcodeMatrix_injective [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hConn : G.Connected) {kind : WMagicKind} {f : TotalColoring G} {c : ℕ}
    (hCol : IsOddEdgeWMagicTotalColoring kind G f c) (m : ℕ) :
    ∃ (u₀ : V) (F : Equiv.Perm (Fin m) →
        TotalColoring (G.attachPendants (singleVertexCount u₀ m))),
      (∀ σ, IsOddEdgeWMagicTotalColoring kind (G.attachPendants (singleVertexCount u₀ m))
        (F σ) (nextMagicConst kind c m)) ∧
      ∀ {q : ℕ} (eEquiv : Fin q ≃ (G.attachPendants (singleVertexCount u₀ m)).edgeSet),
        Function.Injective (fun σ ↦ topcodeMatrixOfTotalColoring _ (F σ) eEquiv) := by
  have hFin : Fintype V := Fintype.ofFinite V
  obtain ⟨u₀, hReady⟩ := exists_singleVertexLeafReady hConn hCol.1
  let F := singleLeafExtension kind G f c u₀ m
  refine ⟨u₀, F, fun σ ↦ ?_, fun eEquiv σ₁ σ₂ hEq ↦ ?_⟩
  · obtain ⟨hs, hv, _⟩ := isOddEdgeWMagicTotalSpec_singleLeafExtension hConn hCol.1 hReady m σ
    refine ⟨hs, fun hinj ↦ hCol.2 fun u v huv ↦ ?_⟩
    exact Sum.inl.inj (hinj (by rw [hv, hv, huv]))
  · ext j
    let p : Σ v : V, Fin (singleVertexCount u₀ m v) :=
      ⟨u₀, Fin.cast (singleVertexCount_self u₀ m).symm j⟩
    let e : (G.attachPendants (singleVertexCount u₀ m)).edgeSet :=
      ⟨s(Sum.inl u₀, Sum.inr p),
        (attachPendants_adj_inl_inr G (singleVertexCount u₀ m) u₀ p).mpr rfl⟩
    have hVec := congrArg (fun M ↦ M.eVec (eEquiv.symm e)) hEq
    change (F σ₁).edge (eEquiv (eEquiv.symm e)) = (F σ₂).edge (eEquiv (eEquiv.symm e)) at hVec
    rw [Equiv.apply_symm_apply] at hVec
    have h1 := (isOddEdgeWMagicTotalSpec_singleLeafExtension hConn hCol.1 hReady m σ₁).2.2 j
    have h2 := (isOddEdgeWMagicTotalSpec_singleLeafExtension hConn hCol.1 hReady m σ₂).2.2 j
    have hEdge : (F σ₁).edge e = (F σ₂).edge e := hVec
    change (F σ₁).edgeVal _ _ _ = (F σ₂).edgeVal _ _ _ at hEdge
    rw [h1, h2] at hEdge
    exact congrArg Fin.val (Fin.val_injective (leafEdgeColor_injective kind G.edgeSet.ncard hEdge))

end DerivedColorings

/-! ### 8. Intended-Domain Sanity Witnesses (`pathGraph 2`, `m = 3`) -/

section SanityWitnesses

private lemma path2_connected : (pathGraph 2).Connected := by
  refine Connected.mk (fun u v ↦ ?_)
  fin_cases u <;> fin_cases v
  · exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons (by simp [pathGraph_adj]) Walk.nil⟩
  · exact ⟨Walk.cons (by simp [pathGraph_adj]) Walk.nil⟩
  · exact ⟨Walk.nil⟩

/-- Intended-domain witness: attaching `3` leaves to `pathGraph 2` yields `3! = 6` distinct
odd-edge $W$-magic total colorings for every `kind : WMagicKind`. -/
theorem pathGraph_two_permLeaves_three (kind : WMagicKind) :
    ∃ (u₀ : Fin 2) (F : Equiv.Perm (Fin 3) →
        TotalColoring ((pathGraph 2).attachPendants (singleVertexCount u₀ 3))),
      (∀ σ, IsOddEdgeWMagicTotalColoring kind
        ((pathGraph 2).attachPendants (singleVertexCount u₀ 3))
        (F σ) (nextMagicConst kind 1 3)) ∧
      Function.Injective F ∧ (Set.range F).ncard = 6 := by
  obtain ⟨u₀, F, h1, h2, h3⟩ :=
    permLeaves_wMagic_family path2_connected (pathGraph_two_oddEdgeWMagicTotalColoring kind) 3
  exact ⟨u₀, F, h1, h2, by rw [h3]; decide⟩

/-- Intended-domain witness: continuous leaf-adding on `pathGraph 2` for any sequence `a`. -/
theorem pathGraph_two_continuous_leaf_seq (kind : WMagicKind) (n : ℕ) (a : Fin n → ℕ)
    (ha : ∀ k, 1 ≤ a k) :
    ContinuousLeafColoringSeq (pathGraph 2)
      (TotalColoring.mk' (fun _ ↦ 0) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl)) kind n a :=
  adding_leaves_continuously path2_connected
    (isTree_pathGraph.mpr (by decide : (2 : ℕ) ≠ 0)).isBipartite
    kind (pathGraph_two_oddEdgeWMagicTotalColoring kind) n a ha

end SanityWitnesses

end Papers.arxiv_2205_02477
