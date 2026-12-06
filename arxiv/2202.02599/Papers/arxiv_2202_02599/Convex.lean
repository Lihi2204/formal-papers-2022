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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2202_02599.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Path Eccentricity of Convex Bipartite Graphs

This module formalizes Section 2.1 (*Convex graphs*) of Gómez and Gutiérrez, *Path eccentricity of
graphs* (`arXiv:2202.02599v1`), under standard Lean axioms.

## Main declarations

- **Convex orderings and convex bipartite graphs**: `IsConvexOrdering`, `isConvexOrdering_def`,
  `isConvexOrdering_iff`, `IsConvexOrdering.rev`, `IsConvexOrdering.map_iso`, `IsPartConvex`,
  `isPartConvex_def`, `isPartConvex_iff`, `IsConvexBipartite`, `isConvexBipartite_def`,
  `isConvexBipartite_iff`, `IsConvexBipartite.isBipartite`, `iso_isConvexBipartite_iff`,
  `IsConvexBipartite.exists_pos_isConvexOrdering`, `isPartConvex_completeBipartiteGraph`,
  `isConvexBipartite_completeBipartiteGraph`, `not_isConvexBipartite_top_fin3`.
- **Extreme neighbors $\ell(y)$ and $r(y)$**: `exists_adj_xOrd_of_mem_right`, `leftNeighborIdx`,
  `rightNeighborIdx`, `leftNeighbor`, `rightNeighbor`, `adj_leftNeighbor_of_mem`,
  `adj_rightNeighbor_of_mem`, `leftNeighborIdx_le`, `le_rightNeighborIdx`, `adj_xOrd_iff_Icc`.
- **Greedy $2$-dominating path construction and correctness**: `exists_adj_lt_rightNeighborIdx`,
  `greedyNextVertex`, `greedyNextIdx`, `lt_greedyNextIdx`, `convexGreedyWalkFrom`,
  `algTwoDomPathConvex`, `isPath_algTwoDomPathConvex`, `length_algTwoDomPathConvex_le`,
  `length_algTwoDomPathConvex_le_two_mul_ncard`, `thm_convex_alg`.
- **Upper bound on path eccentricity of convex graphs**:
  `exists_isDominatingPath_two_of_isConvexBipartite`, `cor_convexbound`.
- **Tightness for every $k \ge 1$**: `convexTightGraph`, `convexTightAdj`, `convexTightGraph_def`,
  `isConvexOrdering_convexTightGraph`, `isPartConvex_convexTightGraph`,
  `isConvexBipartite_convexTightGraph`, `isVertexConnected_convexTightGraph`,
  `connected_convexTightGraph`, `pathEccent_convexTightGraph`,
  `exists_isVertexConnected_isConvexBipartite_pathEccent_eq_two`, `convexbound_tight`.

## Source correspondence

- `convex.tex` lines 3–20 (convex orderings, $X$-convex graphs, convex graphs, and extreme
  neighbors $\ell(y)$, $r(y)$): `IsConvexOrdering`, `IsPartConvex`, `IsConvexBipartite`,
  `leftNeighborIdx`, `rightNeighborIdx`, `leftNeighbor`, `rightNeighbor`, `adj_xOrd_iff_Icc`.
- `convex.tex` lines 28–45: `greedyNextVertex`, `greedyNextIdx`,
  `convexGreedyWalkFrom`, `algTwoDomPathConvex`.
- `convex.tex` lines 47–91: `exists_adj_lt_rightNeighborIdx`,
  `lt_greedyNextIdx`, `isPath_algTwoDomPathConvex`, `length_algTwoDomPathConvex_le_two_mul_ncard`,
  `thm_convex_alg`.
- `convex.tex` lines 95–97:
  `exists_isDominatingPath_two_of_isConvexBipartite`, `cor_convexbound`.
- `convex.tex` lines 99–134 (Figure 1, $k$-connected convex tightness family with
  $\mathrm{pe}(G) = 2$): `convexTightGraph`, `isVertexConnected_convexTightGraph`,
  `isConvexBipartite_convexTightGraph`, `pathEccent_convexTightGraph`,
  `exists_isVertexConnected_isConvexBipartite_pathEccent_eq_two`, `convexbound_tight`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### 1. Convex Orderings, Convex Bipartite Graphs, and Extreme Neighbors -/

section ConvexDefs

variable {V W : Type*}

/-- Given a simple graph `G` on `V`, subsets `X, Y : Set V`, and an enumeration
`xOrd : Fin n ≃ ↑X`, `IsConvexOrdering G X Y xOrd` states that `(X, Y)` is a covering bipartition
of `G` and that for every `y ∈ Y`, the neighborhood $N_G(y)$ forms an interval of consecutive
vertices along `xOrd`. -/
def IsConvexOrdering (G : SimpleGraph V) (X Y : Set V) {n : ℕ} (xOrd : Fin n ≃ ↑X) : Prop :=
  G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧
    ∀ y ∈ Y, ∀ ⦃i j k : Fin n⦄, i ≤ j → j ≤ k →
      G.Adj y (xOrd i).1 → G.Adj y (xOrd k).1 → G.Adj y (xOrd j).1

/-- Definitional expansion of `IsConvexOrdering`. -/
theorem isConvexOrdering_def (G : SimpleGraph V) (X Y : Set V) {n : ℕ} (xOrd : Fin n ≃ ↑X) :
    IsConvexOrdering G X Y xOrd =
      (G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧
        ∀ y ∈ Y, ∀ ⦃i j k : Fin n⦄, i ≤ j → j ≤ k →
          G.Adj y (xOrd i).1 → G.Adj y (xOrd k).1 → G.Adj y (xOrd j).1) := by rfl

@[simp, grind =]
theorem isConvexOrdering_iff {G : SimpleGraph V} {X Y : Set V} {n : ℕ} {xOrd : Fin n ≃ ↑X} :
    IsConvexOrdering G X Y xOrd ↔
      G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧
        ∀ y ∈ Y, ∀ ⦃i j k : Fin n⦄, i ≤ j → j ≤ k →
          G.Adj y (xOrd i).1 → G.Adj y (xOrd k).1 → G.Adj y (xOrd j).1 := by rfl

/-- Underlying `IsBipartiteWith` witness of a convex ordering. -/
theorem IsConvexOrdering.isBipartiteWith {G : SimpleGraph V} {X Y : Set V} {n : ℕ}
    {xOrd : Fin n ≃ ↑X} (h : IsConvexOrdering G X Y xOrd) :
    G.IsBipartiteWith X Y := h.1

/-- Covering property `X ∪ Y = Set.univ` of a convex ordering. -/
theorem IsConvexOrdering.union_eq_univ {G : SimpleGraph V} {X Y : Set V} {n : ℕ}
    {xOrd : Fin n ≃ ↑X} (h : IsConvexOrdering G X Y xOrd) :
    X ∪ Y = Set.univ := h.2.1

/-- Interval-neighborhood property of a convex ordering. -/
theorem IsConvexOrdering.adj_of_le {G : SimpleGraph V} {X Y : Set V} {n : ℕ}
    {xOrd : Fin n ≃ ↑X} (h : IsConvexOrdering G X Y xOrd) {y : V} (hy : y ∈ Y)
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : G.Adj y (xOrd i).1) (hk : G.Adj y (xOrd k).1) :
    G.Adj y (xOrd j).1 :=
  h.2.2 y hy hij hjk hi hk

/-- Reversing the index order via `Fin.revPerm` preserves convex orderings. -/
theorem IsConvexOrdering.rev {G : SimpleGraph V} {X Y : Set V} {n : ℕ} {xOrd : Fin n ≃ ↑X}
    (h : IsConvexOrdering G X Y xOrd) :
    IsConvexOrdering G X Y (Fin.revPerm.trans xOrd) := by
  refine ⟨h.1, h.2.1, fun y hy i j k hij hjk hi hk ↦ ?_⟩
  exact h.adj_of_le hy (Fin.rev_le_rev.mpr hjk) (Fin.rev_le_rev.mpr hij) hk hi

/-- Transporting a convex ordering along a graph isomorphism `e : G ≃g H`. -/
theorem IsConvexOrdering.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {X Y : Set V} {n : ℕ} {xOrd : Fin n ≃ ↑X} (h : IsConvexOrdering G X Y xOrd) :
    IsConvexOrdering H (e '' X) (e '' Y)
      (xOrd.trans (Equiv.Set.image e.toEquiv X e.injective)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact Set.disjoint_image_of_injective e.injective h.1.disjoint
  · intro u' v' hadj
    obtain ⟨u, rfl⟩ := e.surjective u'
    obtain ⟨v, rfl⟩ := e.surjective v'
    rcases h.1.mem_of_adj (e.map_rel_iff.mp hadj) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · exact Or.inr ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  · ext w
    simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨v, rfl⟩ := e.surjective w
    rcases (Set.mem_union v X Y).mp (h.2.1 ▸ Set.mem_univ v) with hv | hv
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩ i j k hij hjk hi hk
    simp only [Equiv.trans_apply, Equiv.Set.image_apply] at hi hk ⊢
    exact e.map_rel_iff.mpr (h.adj_of_le hy hij hjk (e.map_rel_iff.mp hi) (e.map_rel_iff.mp hk))

/-- A graph `G` is **$X$-convex** with respect to `(X, Y)` if `(X, Y)` is a covering bipartition of
`G` and `X` admits a finite convex ordering `xOrd : Fin n ≃ ↑X`. -/
def IsPartConvex (G : SimpleGraph V) (X Y : Set V) : Prop :=
  ∃ (n : ℕ) (xOrd : Fin n ≃ ↑X), IsConvexOrdering G X Y xOrd

/-- Definitional expansion of `IsPartConvex`. -/
theorem isPartConvex_def (G : SimpleGraph V) (X Y : Set V) :
    IsPartConvex G X Y = ∃ (n : ℕ) (xOrd : Fin n ≃ ↑X), IsConvexOrdering G X Y xOrd := by rfl

@[simp, grind =]
theorem isPartConvex_iff {G : SimpleGraph V} {X Y : Set V} :
    IsPartConvex G X Y ↔ ∃ (n : ℕ) (xOrd : Fin n ≃ ↑X), IsConvexOrdering G X Y xOrd := by rfl

/-- Underlying `IsBipartiteWith` witness of `IsPartConvex`. -/
theorem IsPartConvex.isBipartiteWith {G : SimpleGraph V} {X Y : Set V}
    (h : IsPartConvex G X Y) : G.IsBipartiteWith X Y := by
  obtain ⟨_, _, hord⟩ := h
  exact hord.1

/-- Covering property `X ∪ Y = Set.univ` of `IsPartConvex`. -/
theorem IsPartConvex.union_eq_univ {G : SimpleGraph V} {X Y : Set V}
    (h : IsPartConvex G X Y) : X ∪ Y = Set.univ := by
  obtain ⟨_, _, hord⟩ := h
  exact hord.2.1

/-- A graph `G` is a **convex bipartite graph** if it admits a covering bipartition `(X, Y)` such
that `G` is $X$-convex (`IsPartConvex G X Y`). -/
def IsConvexBipartite (G : SimpleGraph V) : Prop :=
  ∃ X Y : Set V, IsPartConvex G X Y

/-- Definitional expansion of `IsConvexBipartite`. -/
theorem isConvexBipartite_def (G : SimpleGraph V) :
    IsConvexBipartite G = ∃ X Y : Set V, IsPartConvex G X Y := by rfl

@[simp, grind =]
theorem isConvexBipartite_iff {G : SimpleGraph V} :
    IsConvexBipartite G ↔ ∃ X Y : Set V, IsPartConvex G X Y := by rfl

/-- Every $X$-convex graph is convex bipartite. -/
theorem IsPartConvex.isConvexBipartite {G : SimpleGraph V} {X Y : Set V}
    (h : IsPartConvex G X Y) : IsConvexBipartite G :=
  ⟨X, Y, h⟩

/-- Every convex bipartite graph is bipartite (`2`-colorable). -/
theorem IsConvexBipartite.isBipartite {G : SimpleGraph V} (h : IsConvexBipartite G) :
    G.IsBipartite := by
  obtain ⟨X, Y, hXY⟩ := h
  exact isBipartite_iff_exists_isBipartiteWith.mpr ⟨X, Y, hXY.isBipartiteWith⟩

/-- Graph isomorphisms push forward `IsPartConvex`. -/
theorem IsPartConvex.map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {X Y : Set V} (h : IsPartConvex G X Y) :
    IsPartConvex H (e '' X) (e '' Y) := by
  obtain ⟨n, xOrd, hord⟩ := h
  exact ⟨n, _, hord.map_iso e⟩

/-- Graph isomorphisms preserve `IsConvexBipartite`. -/
theorem iso_isConvexBipartite_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsConvexBipartite G ↔ IsConvexBipartite H := by
  refine ⟨fun ⟨X, Y, h⟩ ↦ ⟨e '' X, e '' Y, h.map_iso e⟩,
    fun ⟨X', Y', h'⟩ ↦ ⟨e.symm '' X', e.symm '' Y', h'.map_iso e.symm⟩⟩

/-- Every connected convex bipartite graph admits a convex ordering `xOrd : Fin n ≃ ↑X` with
`0 < n` (`X` nonempty), replacing an empty-$X$ bipartition on a singleton connected graph by
`(Set.univ, ∅)`. -/
theorem IsConvexBipartite.exists_pos_isConvexOrdering {G : SimpleGraph V} (hconn : G.Connected)
    (hconv : IsConvexBipartite G) :
    ∃ (X Y : Set V) (n : ℕ) (_ : 0 < n) (xOrd : Fin n ≃ ↑X), IsConvexOrdering G X Y xOrd := by
  obtain ⟨X, Y, n, xOrd, hord⟩ := hconv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hXempty : ∀ x : V, x ∉ X := fun x hx ↦ Fin.elim0 (xOrd.symm ⟨x, hx⟩)
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := by
      intro u v hadj
      rcases hord.1.mem_of_adj hadj with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact hXempty u hu
      · exact hXempty v hv
    obtain ⟨v₀⟩ := hconn.nonempty
    have hsub : ∀ w : V, w = v₀ := by
      intro w
      obtain ⟨P⟩ := hconn w v₀
      cases P with
      | nil => rfl
      | cons hadj _ => exact False.elim (hno_adj _ _ hadj)
    let xOrd' : Fin 1 ≃ ↑(Set.univ : Set V) :=
      { toFun := fun _ ↦ ⟨v₀, Set.mem_univ v₀⟩
        invFun := fun _ ↦ 0
        left_inv := fun i ↦ Subsingleton.elim _ _
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (hsub w).symm }
    refine ⟨Set.univ, ∅, 1, Nat.one_pos, xOrd', ⟨Set.disjoint_empty _, ?_⟩, Set.union_empty _, ?_⟩
    · intro u v hadj
      exact False.elim (hno_adj u v hadj)
    · intro y hy
      exact False.elim hy
  · exact ⟨X, Y, n, hn, xOrd, hord⟩

/-- Every complete bipartite graph `completeBipartiteGraph α β` with finite left part `α` is
convex with respect to `(Set.range Sum.inl, Set.range Sum.inr)`. -/
theorem isPartConvex_completeBipartiteGraph (α β : Type*) [Finite α] :
    IsPartConvex (completeBipartiteGraph α β)
      (Set.range (Sum.inl : α → α ⊕ β)) (Set.range (Sum.inr : β → α ⊕ β)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  let xOrd : Fin n ≃ ↑(Set.range (Sum.inl : α → α ⊕ β)) :=
    e.symm.trans (Equiv.ofInjective Sum.inl Sum.inl_injective)
  refine ⟨n, xOrd, IsBipartiteWith.completeBipartiteGraph α β, ?_, ?_⟩
  · ext w
    rcases w with a | b <;> simp
  · rintro _ ⟨b, rfl⟩ _ j _ _ _ _ _
    simp [xOrd]

/-- Every complete bipartite graph with at least one finite part is convex bipartite. -/
theorem isConvexBipartite_completeBipartiteGraph (α β : Type*) [Finite α] :
    IsConvexBipartite (completeBipartiteGraph α β) :=
  (isPartConvex_completeBipartiteGraph α β).isConvexBipartite

/-- Non-vacuity benchmark: the triangle `⊤ : SimpleGraph (Fin 3)` is not convex bipartite. -/
theorem not_isConvexBipartite_top_fin3 : ¬ IsConvexBipartite (⊤ : SimpleGraph (Fin 3)) := by
  intro h
  obtain ⟨c⟩ := h.isBipartite
  have h01 : c 0 ≠ c 1 := c.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
  have h02 : c 0 ≠ c 2 := c.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  have h12 : c 1 ≠ c 2 := c.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  have hc0 := (c 0).isLt
  have hc1 := (c 1).isLt
  have hc2 := (c 2).isLt
  simp only [ne_eq, Fin.ext_iff] at h01 h02 h12
  omega

/-- In a connected graph `G` with convex ordering `xOrd : Fin n ≃ ↑X` and `0 < n`, every vertex
`y ∈ Y` has at least one neighbor in `X`. -/
theorem exists_adj_xOrd_of_mem_right {G : SimpleGraph V} {X Y : Set V} {n : ℕ}
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    (hn : 0 < n) {y : V} (hy : y ∈ Y) :
    ∃ i : Fin n, G.Adj y (xOrd i).1 := by
  have hx₀ : (xOrd ⟨0, hn⟩).1 ∈ X := (xOrd ⟨0, hn⟩).2
  obtain ⟨W⟩ := hconn y (xOrd ⟨0, hn⟩).1
  cases W with
  | nil => exact False.elim (Set.disjoint_left.mp hord.1.disjoint hx₀ hy)
  | @cons _ z _ hadj _ =>
    have hzX : z ∈ X := hord.1.mem_of_mem_adj' hy hadj.symm
    refine ⟨xOrd.symm ⟨z, hzX⟩, ?_⟩
    simpa using hadj

private theorem sInf_neighborIdx_lt (G : SimpleGraph V) {X : Set V} {n : ℕ}
    [NeZero n] (xOrd : Fin n ≃ ↑X) (y : V) :
    sInf (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}) < n := by
  rcases ({i : Fin n | G.Adj y (xOrd i).1}).eq_empty_or_nonempty with hemp | ⟨i, hi⟩
  · rw [hemp, Set.image_empty, Nat.sInf_empty]
    exact NeZero.pos n
  · have hmem : i.val ∈ Fin.val '' {j : Fin n | G.Adj y (xOrd j).1} := ⟨i, hi, rfl⟩
    exact (Nat.sInf_le hmem).trans_lt i.isLt

private theorem bddAbove_neighborIdx (G : SimpleGraph V) {X : Set V} {n : ℕ}
    (xOrd : Fin n ≃ ↑X) (y : V) :
    BddAbove (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}) :=
  (Set.toFinite _).bddAbove

private theorem sSup_neighborIdx_lt (G : SimpleGraph V) {X : Set V} {n : ℕ}
    [NeZero n] (xOrd : Fin n ≃ ↑X) (y : V) :
    sSup (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}) < n := by
  rcases ({i : Fin n | G.Adj y (xOrd i).1}).eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · rw [hemp, Set.image_empty, csSup_empty]
    exact NeZero.pos n
  · have hne : (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}).Nonempty := ⟨i₀.val, i₀, hi₀, rfl⟩
    have hle : sSup (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}) ≤ n - 1 := by
      refine csSup_le hne ?_
      rintro _ ⟨i, _, rfl⟩
      exact Nat.le_sub_one_of_lt i.isLt
    exact hle.trans_lt (Nat.sub_lt (NeZero.pos n) Nat.one_pos)

/-- Minimum neighbor index in `Fin n` along `xOrd` of a vertex `y`, giving the position of
$\ell(y) = \min \{ x : x \in N_G(y) \}$ when `y` has a neighbor in `X`. -/
noncomputable def leftNeighborIdx (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) : Fin n :=
  ⟨sInf (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}), sInf_neighborIdx_lt G xOrd y⟩

/-- Definitional expansion of `val` of `leftNeighborIdx`. -/
theorem val_leftNeighborIdx_def (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) :
    (leftNeighborIdx G xOrd y).val = sInf (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}) := by rfl

/-- Maximum neighbor index in `Fin n` along `xOrd` of a vertex `y`, giving the position of
$r(y) = \max \{ x : x \in N_G(y) \}$ when `y` has a neighbor in `X`. -/
noncomputable def rightNeighborIdx (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) : Fin n :=
  ⟨sSup (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}), sSup_neighborIdx_lt G xOrd y⟩

/-- Definitional expansion of `val` of `rightNeighborIdx`. -/
theorem val_rightNeighborIdx_def (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) :
    (rightNeighborIdx G xOrd y).val = sSup (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}) := by rfl

/-- Leftmost neighbor $\ell(y) = \min \{ x \in X : x \in N_G(y) \}$ of `y` along `xOrd`. -/
noncomputable def leftNeighbor (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) : V :=
  (xOrd (leftNeighborIdx G xOrd y)).1

/-- Definitional expansion of `leftNeighbor`. -/
theorem leftNeighbor_def (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) :
    leftNeighbor G xOrd y = (xOrd (leftNeighborIdx G xOrd y)).1 := by rfl

/-- Rightmost neighbor $r(y) = \max \{ x \in X : x \in N_G(y) \}$ of `y` along `xOrd`. -/
noncomputable def rightNeighbor (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) : V :=
  (xOrd (rightNeighborIdx G xOrd y)).1

/-- Definitional expansion of `rightNeighbor`. -/
theorem rightNeighbor_def (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) :
    rightNeighbor G xOrd y = (xOrd (rightNeighborIdx G xOrd y)).1 := by rfl

/-- `leftNeighbor G xOrd y` belongs to `X`. -/
theorem leftNeighbor_mem (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) :
    leftNeighbor G xOrd y ∈ X :=
  (xOrd (leftNeighborIdx G xOrd y)).2

/-- `rightNeighbor G xOrd y` belongs to `X`. -/
theorem rightNeighbor_mem (G : SimpleGraph V) {X : Set V} {n : ℕ} [NeZero n]
    (xOrd : Fin n ≃ ↑X) (y : V) :
    rightNeighbor G xOrd y ∈ X :=
  (xOrd (rightNeighborIdx G xOrd y)).2

/-- Every neighbor `(xOrd i).1` of `y` has index at least `leftNeighborIdx G xOrd y`. -/
theorem leftNeighborIdx_le {G : SimpleGraph V} {X : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} {y : V} {i : Fin n} (hi : G.Adj y (xOrd i).1) :
    leftNeighborIdx G xOrd y ≤ i := by
  have hmem : i.val ∈ Fin.val '' {j : Fin n | G.Adj y (xOrd j).1} := ⟨i, hi, rfl⟩
  exact Fin.le_iff_val_le_val.mpr (Nat.sInf_le hmem)

/-- Every neighbor `(xOrd i).1` of `y` has index at most `rightNeighborIdx G xOrd y`. -/
theorem le_rightNeighborIdx {G : SimpleGraph V} {X : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} {y : V} {i : Fin n} (hi : G.Adj y (xOrd i).1) :
    i ≤ rightNeighborIdx G xOrd y := by
  have hmem : i.val ∈ Fin.val '' {j : Fin n | G.Adj y (xOrd j).1} := ⟨i, hi, rfl⟩
  exact Fin.le_iff_val_le_val.mpr (le_csSup (bddAbove_neighborIdx G xOrd y) hmem)

/-- When `y` has a neighbor in `X`, `y` is adjacent to `leftNeighbor G xOrd y`. -/
theorem adj_leftNeighbor_of_exists {G : SimpleGraph V} {X : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} {y : V} (hne : ∃ i : Fin n, G.Adj y (xOrd i).1) :
    G.Adj y (leftNeighbor G xOrd y) := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hmem := Nat.sInf_mem (⟨i₀.val, i₀, hi₀, rfl⟩ :
    (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}).Nonempty)
  rcases hmem with ⟨i, hi, hval⟩
  have heq : leftNeighborIdx G xOrd y = i := Fin.ext hval.symm
  simpa [leftNeighbor, heq] using hi

/-- When `y` has a neighbor in `X`, `y` is adjacent to `rightNeighbor G xOrd y`. -/
theorem adj_rightNeighbor_of_exists {G : SimpleGraph V} {X : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} {y : V} (hne : ∃ i : Fin n, G.Adj y (xOrd i).1) :
    G.Adj y (rightNeighbor G xOrd y) := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hmem := Nat.sSup_mem
    (⟨i₀.val, i₀, hi₀, rfl⟩ : (Fin.val '' {i : Fin n | G.Adj y (xOrd i).1}).Nonempty)
    (bddAbove_neighborIdx G xOrd y)
  rcases hmem with ⟨i, hi, hval⟩
  have heq : rightNeighborIdx G xOrd y = i := Fin.ext hval.symm
  simpa [rightNeighbor, heq] using hi

/-- In a connected graph with convex ordering `xOrd : Fin n ≃ ↑X` (`[NeZero n]`), every `y ∈ Y` is
adjacent to `leftNeighbor G xOrd y`. -/
theorem adj_leftNeighbor_of_mem {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {y : V} (hy : y ∈ Y) :
    G.Adj y (leftNeighbor G xOrd y) :=
  adj_leftNeighbor_of_exists (exists_adj_xOrd_of_mem_right hconn hord (NeZero.pos n) hy)

/-- In a connected graph with convex ordering `xOrd : Fin n ≃ ↑X` (`[NeZero n]`), every `y ∈ Y` is
adjacent to `rightNeighbor G xOrd y`. -/
theorem adj_rightNeighbor_of_mem {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {y : V} (hy : y ∈ Y) :
    G.Adj y (rightNeighbor G xOrd y) :=
  adj_rightNeighbor_of_exists (exists_adj_xOrd_of_mem_right hconn hord (NeZero.pos n) hy)

/-- Exact interval characterization of $N_G(y)$ in a connected convex bipartite graph: for `y ∈ Y`
and `j : Fin n`, `y` is adjacent to `(xOrd j).1` if and only if
`leftNeighborIdx G xOrd y ≤ j ≤ rightNeighborIdx G xOrd y`. -/
theorem adj_xOrd_iff_Icc {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {y : V} (hy : y ∈ Y) {j : Fin n} :
    G.Adj y (xOrd j).1 ↔ leftNeighborIdx G xOrd y ≤ j ∧ j ≤ rightNeighborIdx G xOrd y := by
  refine ⟨fun hj ↦ ⟨leftNeighborIdx_le hj, le_rightNeighborIdx hj⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact hord.adj_of_le hy h₁ h₂ (adj_leftNeighbor_of_mem hconn hord hy)
    (adj_rightNeighbor_of_mem hconn hord hy)

end ConvexDefs

/-! ### 2. Greedy $2$-Dominating Path Construction and Upper Bound -/

section ConvexAlgorithm

variable {V : Type*}

private lemma exists_adj_boundary_of_walk {G : SimpleGraph V} {U : Set V} {a b : V}
    (W : G.Walk a b) (ha : a ∈ U) (hb : b ∉ U) :
    ∃ u ∈ U, ∃ v ∉ U, G.Adj u v := by
  induction W with
  | nil => exact absurd ha hb
  | @cons x y _ hxy Q ih =>
    by_cases hy : y ∈ U
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, hxy⟩

/-- Strict progress of the greedy step: in a connected graph `G` with convex ordering
`xOrd : Fin n ≃ ↑X`, whenever `i` is strictly before the last index `n - 1`, some neighbor
`y ∈ Y` of `(xOrd i).1` satisfies `i < rightNeighborIdx G xOrd y`. -/
theorem exists_adj_lt_rightNeighborIdx {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    ∃ y ∈ Y, G.Adj (xOrd i).1 y ∧ i < rightNeighborIdx G xOrd y := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  let X₁ : Set V := {x : V | ∃ j : Fin n, j ≤ i ∧ (xOrd j).1 = x}
  let Y₁ : Set V := {y ∈ Y | ∃ x ∈ X₁, G.Adj x y}
  let U : Set V := X₁ ∪ Y₁
  have haU : (xOrd i).1 ∈ U := Or.inl ⟨i, le_rfl, rfl⟩
  have hbU : (xOrd lastIdx).1 ∉ U := by
    rintro (⟨j, hji, hj_eq⟩ | ⟨hyY, _⟩)
    · have hjl : j = lastIdx := xOrd.injective (Subtype.ext hj_eq)
      rw [hjl] at hji
      exact (not_le_of_gt hi) hji
    · exact Set.disjoint_left.mp hord.1.disjoint (xOrd lastIdx).2 hyY
  obtain ⟨W⟩ := hconn (xOrd i).1 (xOrd lastIdx).1
  obtain ⟨u, huU, v, hvU, hadj⟩ := exists_adj_boundary_of_walk W haU hbU
  rcases huU with ⟨j, hji, rfl⟩ | ⟨huY, ⟨_, ⟨j, hji, rfl⟩, hadj_ju⟩⟩
  · have hvY : v ∈ Y := hord.1.mem_of_mem_adj (xOrd j).2 hadj
    exact absurd (Or.inr ⟨hvY, (xOrd j).1, ⟨j, hji, rfl⟩, hadj⟩) hvU
  · have hvX : v ∈ X := hord.1.mem_of_mem_adj' huY hadj.symm
    let k : Fin n := xOrd.symm ⟨v, hvX⟩
    have hkv : (xOrd k).1 = v := by simp [k]
    have hik : i < k := by
      by_contra hnot
      exact hvU (Or.inl ⟨k, le_of_not_gt hnot, hkv⟩)
    have hadj_uk : G.Adj u (xOrd k).1 := hkv.symm ▸ hadj
    have hadj_ui : G.Adj u (xOrd i).1 :=
      hord.adj_of_le huY hji hik.le hadj_ju.symm hadj_uk
    exact ⟨u, huY, hadj_ui.symm, hik.trans_le (le_rightNeighborIdx hadj_uk)⟩

private lemma greedy_sup_mem {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    ∃ y : V, G.Adj (xOrd i).1 y ∧
      (rightNeighborIdx G xOrd y).val =
        sSup ((fun z : V ↦ (rightNeighborIdx G xOrd z).val) '' G.neighborSet (xOrd i).1) := by
  obtain ⟨y₀, _, hadj₀, _⟩ := exists_adj_lt_rightNeighborIdx hconn hord hi
  have hne : ((fun z : V ↦ (rightNeighborIdx G xOrd z).val) '' G.neighborSet (xOrd i).1).Nonempty :=
    ⟨(rightNeighborIdx G xOrd y₀).val, y₀, hadj₀, rfl⟩
  have hbdd :
      BddAbove ((fun z : V ↦ (rightNeighborIdx G xOrd z).val) '' G.neighborSet (xOrd i).1) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact (rightNeighborIdx G xOrd z).isLt.le
  obtain ⟨y, hy, heq⟩ := Nat.sSup_mem hne hbdd
  exact ⟨y, hy, heq⟩

/-- Greedy $Y$-vertex $b_k \in N_G(a_k)$ maximizing $r(y)$ over all neighbors of `(xOrd i).1`. -/
noncomputable def greedyNextVertex {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) : V :=
  (greedy_sup_mem hconn hord hi).choose

/-- Next $X$-index $a_{k+1} = r(b_k)$ selected from `greedyNextVertex hconn hord hi`. -/
noncomputable def greedyNextIdx {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) : Fin n :=
  rightNeighborIdx G xOrd (greedyNextVertex hconn hord hi)

/-- Definitional expansion of `greedyNextIdx`. -/
theorem greedyNextIdx_def {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    greedyNextIdx hconn hord hi =
      rightNeighborIdx G xOrd (greedyNextVertex hconn hord hi) := by rfl

/-- `(xOrd i).1` is adjacent to `greedyNextVertex hconn hord hi`. -/
theorem greedyNextVertex_adj_left {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    G.Adj (xOrd i).1 (greedyNextVertex hconn hord hi) :=
  (greedy_sup_mem hconn hord hi).choose_spec.1

/-- `greedyNextVertex hconn hord hi` belongs to `Y`. -/
theorem greedyNextVertex_mem {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    greedyNextVertex hconn hord hi ∈ Y :=
  hord.1.mem_of_mem_adj (xOrd i).2 (greedyNextVertex_adj_left hconn hord hi)

/-- `greedyNextVertex hconn hord hi` is adjacent to `(xOrd (greedyNextIdx hconn hord hi)).1`. -/
theorem greedyNextVertex_adj_right {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    G.Adj (greedyNextVertex hconn hord hi) (xOrd (greedyNextIdx hconn hord hi)).1 :=
  adj_rightNeighbor_of_exists ⟨i, (greedyNextVertex_adj_left hconn hord hi).symm⟩

/-- `greedyNextIdx hconn hord hi` maximizes `rightNeighborIdx G xOrd y` among all neighbors `y` of
`(xOrd i).1`. -/
theorem rightNeighborIdx_le_greedyNextIdx {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
    {y : V} (hy : G.Adj (xOrd i).1 y) :
    rightNeighborIdx G xOrd y ≤ greedyNextIdx hconn hord hi := by
  have hbdd :
      BddAbove ((fun z : V ↦ (rightNeighborIdx G xOrd z).val) '' G.neighborSet (xOrd i).1) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    exact (rightNeighborIdx G xOrd z).isLt.le
  have hval : (greedyNextIdx hconn hord hi).val =
      sSup ((fun z : V ↦ (rightNeighborIdx G xOrd z).val) '' G.neighborSet (xOrd i).1) :=
    (greedy_sup_mem hconn hord hi).choose_spec.2
  rw [Fin.le_iff_val_le_val, hval]
  exact le_csSup hbdd ⟨y, hy, rfl⟩

/-- Every greedy iteration strictly advances the current $X$-index (`i < greedyNextIdx`). -/
theorem lt_greedyNextIdx {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    i < greedyNextIdx hconn hord hi := by
  obtain ⟨y, _, hadj, hlt⟩ := exists_adj_lt_rightNeighborIdx hconn hord hi
  exact hlt.trans_le (rightNeighborIdx_le_greedyNextIdx hconn hord hi hadj)

private lemma xOrd_eq_last_of_not_lt {X : Set V} {n : ℕ} [NeZero n] (xOrd : Fin n ≃ ↑X)
    {i : Fin n} (hi : ¬ i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    (xOrd i).1 = (xOrd ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩).1 := by
  congr 2
  apply Fin.ext
  have hle : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
  have hnot : ¬ i.val < n - 1 := hi
  dsimp
  omega

/-- Tail of the greedy $2$-dominating walk starting at `(xOrd i).1` and ending at `(xOrd (n - 1)).1`
in a connected graph `G` with convex ordering `xOrd`. -/
noncomputable def convexGreedyWalkFrom {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) (i : Fin n) :
    G.Walk (xOrd i).1 (xOrd ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩).1 :=
  if hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ then
    Walk.cons (greedyNextVertex_adj_left hconn hord hi)
      (Walk.cons (greedyNextVertex_adj_right hconn hord hi)
        (convexGreedyWalkFrom hconn hord (greedyNextIdx hconn hord hi)))
  else
    Walk.nil.copy rfl (xOrd_eq_last_of_not_lt xOrd hi)
termination_by n - 1 - i.val
decreasing_by
  have hlt : i.val < (greedyNextIdx hconn hord hi).val := lt_greedyNextIdx hconn hord hi
  have : (greedyNextIdx hconn hord hi).val < n := (greedyNextIdx hconn hord hi).isLt
  omega

/-- Greedy $2$-dominating path walk from $x_1 = (\mathrm{xOrd}\,0).1$ to
$x_n = (\mathrm{xOrd}\,(n - 1)).1$ in a connected convex bipartite graph. -/
noncomputable def algTwoDomPathConvex {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) :
    G.Walk (xOrd 0).1 (xOrd ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩).1 :=
  convexGreedyWalkFrom hconn hord 0

/-- Definitional expansion of `algTwoDomPathConvex`. -/
theorem algTwoDomPathConvex_def {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) :
    algTwoDomPathConvex hconn hord = convexGreedyWalkFrom hconn hord 0 := by rfl

private lemma convexGreedyWalkFrom_of_lt {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    convexGreedyWalkFrom hconn hord i =
      Walk.cons (greedyNextVertex_adj_left hconn hord hi)
        (Walk.cons (greedyNextVertex_adj_right hconn hord hi)
          (convexGreedyWalkFrom hconn hord (greedyNextIdx hconn hord hi))) := by
  rw [convexGreedyWalkFrom.eq_def]
  simp [hi]

private lemma convexGreedyWalkFrom_of_not_lt {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd)
    {i : Fin n} (hi : ¬ i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) :
    convexGreedyWalkFrom hconn hord i =
      Walk.nil.copy rfl (xOrd_eq_last_of_not_lt xOrd hi) := by
  rw [convexGreedyWalkFrom.eq_def]
  simp [hi]

private lemma convexGreedyWalkFrom_props_aux {G : SimpleGraph V} {X Y : Set V} {n : ℕ}
    [NeZero n] {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) :
    ∀ (d : ℕ) (i : Fin n), n - 1 - i.val = d →
      (∀ v ∈ (convexGreedyWalkFrom hconn hord i).support,
        (∀ hvX : v ∈ X, i ≤ xOrd.symm ⟨v, hvX⟩) ∧
        (v ∈ Y → i < rightNeighborIdx G xOrd v)) ∧
      (convexGreedyWalkFrom hconn hord i).IsPath ∧
      (convexGreedyWalkFrom hconn hord i).length ≤ 2 * d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hd
    by_cases hi : i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    · rw [convexGreedyWalkFrom_of_lt hconn hord hi]
      have hlt : i < greedyNextIdx hconn hord hi := lt_greedyNextIdx hconn hord hi
      have hi'_lt : (greedyNextIdx hconn hord hi).val < n := (greedyNextIdx hconn hord hi).isLt
      have hd' : n - 1 - (greedyNextIdx hconn hord hi).val < d := by
        have : i.val < (greedyNextIdx hconn hord hi).val := hlt
        omega
      obtain ⟨hsupp, hpath, hlen⟩ := ih (n - 1 - (greedyNextIdx hconn hord hi).val) hd'
        (greedyNextIdx hconn hord hi) rfl
      refine ⟨?_, ?_, by simp only [Walk.length_cons]; have : i.val < _ := hlt; omega⟩
      · intro v hv
        simp only [Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | rfl | hv_tail
        · exact ⟨fun _ ↦ by simp,
            fun hvY ↦ False.elim (Set.disjoint_left.mp hord.1.disjoint (xOrd i).2 hvY)⟩
        · exact ⟨fun hvX ↦ False.elim (Set.disjoint_left.mp hord.1.disjoint hvX
            (greedyNextVertex_mem hconn hord hi)), fun _ ↦ hlt⟩
        · obtain ⟨hX, hY⟩ := hsupp v hv_tail
          exact ⟨fun hvX ↦ hlt.le.trans (hX hvX), fun hvY ↦ hlt.trans (hY hvY)⟩
      · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
        refine ⟨⟨hpath, fun hb_mem ↦ lt_irrefl _
          ((hsupp _ hb_mem).2 (greedyNextVertex_mem hconn hord hi))⟩, ?_⟩
        simp only [Walk.support_cons, List.mem_cons, not_or]
        refine ⟨fun heq ↦ Set.disjoint_left.mp hord.1.disjoint (xOrd i).2
          (heq ▸ greedyNextVertex_mem hconn hord hi), fun hi_mem ↦ ?_⟩
        have hle := (hsupp _ hi_mem).1 (xOrd i).2
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply] at hle
        exact (not_le_of_gt hlt) hle
    · rw [convexGreedyWalkFrom_of_not_lt hconn hord hi]
      refine ⟨?_, by simp, by simp⟩
      intro v hv
      simp only [Walk.support_copy, Walk.support_nil, List.mem_singleton] at hv
      subst hv
      exact ⟨fun _ ↦ by simp,
        fun hvY ↦ False.elim (Set.disjoint_left.mp hord.1.disjoint (xOrd i).2 hvY)⟩

/-- Every tail walk `convexGreedyWalkFrom hconn hord i` is a simple path. -/
theorem isPath_convexGreedyWalkFrom {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) (i : Fin n) :
    (convexGreedyWalkFrom hconn hord i).IsPath :=
  (convexGreedyWalkFrom_props_aux hconn hord (n - 1 - i.val) i rfl).2.1

/-- The greedy walk `algTwoDomPathConvex hconn hord` is a simple path in `G`. -/
theorem isPath_algTwoDomPathConvex {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) :
    (algTwoDomPathConvex hconn hord).IsPath :=
  isPath_convexGreedyWalkFrom hconn hord 0

/-- The greedy path `algTwoDomPathConvex hconn hord` has length at most `2 * (n - 1)`. -/
theorem length_algTwoDomPathConvex_le {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) :
    (algTwoDomPathConvex hconn hord).length ≤ 2 * (n - 1) := by
  simpa [algTwoDomPathConvex] using
    (convexGreedyWalkFrom_props_aux hconn hord (n - 1) 0 (by simp)).2.2

/-- The greedy path `algTwoDomPathConvex hconn hord` has length at most `2 * X.ncard`. -/
theorem length_algTwoDomPathConvex_le_two_mul_ncard {G : SimpleGraph V} {X Y : Set V} {n : ℕ}
    [NeZero n] {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) :
    (algTwoDomPathConvex hconn hord).length ≤ 2 * X.ncard := by
  have hncard : X.ncard = n := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr xOrd, Nat.card_fin]
  calc (algTwoDomPathConvex hconn hord).length
      ≤ 2 * (n - 1) := length_algTwoDomPathConvex_le hconn hord
    _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.sub_le n 1)
    _ = 2 * X.ncard := by rw [hncard]

private lemma exists_mem_support_adj_of_le_aux {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) :
    ∀ (d : ℕ) (i : Fin n), n - 1 - i.val = d →
      i < ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ →
        ∀ j : Fin n, i ≤ j →
          ∃ b ∈ (convexGreedyWalkFrom hconn hord i).support, G.Adj b (xOrd j).1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i hd hi j hij
    rw [convexGreedyWalkFrom_of_lt hconn hord hi]
    by_cases hji' : j ≤ greedyNextIdx hconn hord hi
    · refine ⟨greedyNextVertex hconn hord hi, ?_,
        hord.adj_of_le (greedyNextVertex_mem hconn hord hi) hij hji'
          (greedyNextVertex_adj_left hconn hord hi).symm
          (greedyNextVertex_adj_right hconn hord hi)⟩
      simp
    · have hi'j : greedyNextIdx hconn hord hi < j := lt_of_not_ge hji'
      have hj_le : j ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
        Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j.isLt)
      have hi'_last : greedyNextIdx hconn hord hi <
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := hi'j.trans_le hj_le
      have hlt : i.val < (greedyNextIdx hconn hord hi).val := lt_greedyNextIdx hconn hord hi
      have hi'_lt : (greedyNextIdx hconn hord hi).val < n := (greedyNextIdx hconn hord hi).isLt
      have hd' : n - 1 - (greedyNextIdx hconn hord hi).val < d := by omega
      obtain ⟨b', hb'_mem, hadj'⟩ := ih (n - 1 - (greedyNextIdx hconn hord hi).val) hd'
        (greedyNextIdx hconn hord hi) rfl hi'_last j hi'j.le
      exact ⟨b', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb'_mem), hadj'⟩

/-- In a finite connected graph `G` with convex ordering `xOrd : Fin n ≃ ↑X` (`[NeZero n]`), the
greedy walk `algTwoDomPathConvex hconn hord` is a $2$-dominating path of `G`. -/
theorem thm_convex_alg [Finite V] {G : SimpleGraph V} {X Y : Set V} {n : ℕ} [NeZero n]
    {xOrd : Fin n ≃ ↑X} (hconn : G.Connected) (hord : IsConvexOrdering G X Y xOrd) :
    IsDominatingPath G 2 (algTwoDomPathConvex hconn hord) := by
  rw [isDominatingPath_iff]
  refine ⟨isPath_algTwoDomPathConvex hconn hord, ?_⟩
  rw [walkEccent_le_iff_exists_mem]
  intro w
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  by_cases h0 : (0 : Fin n) < lastIdx
  · have hcov_X : ∀ j : Fin n,
        ∃ b ∈ (algTwoDomPathConvex hconn hord).support, G.Adj b (xOrd j).1 :=
      fun j ↦ exists_mem_support_adj_of_le_aux hconn hord (n - 1) 0 (by simp) h0 j (Fin.zero_le j)
    rcases (Set.mem_union w X Y).mp (hord.2.1 ▸ Set.mem_univ w) with hwX | hwY
    · obtain ⟨b, hbP, hadj⟩ := hcov_X (xOrd.symm ⟨w, hwX⟩)
      simp only [Equiv.apply_symm_apply] at hadj
      exact ⟨b, hbP, (G.dist_le hadj.symm.toWalk).trans (by simp)⟩
    · obtain ⟨j, hadj_wj⟩ := exists_adj_xOrd_of_mem_right hconn hord (NeZero.pos n) hwY
      obtain ⟨b, hbP, hadj_bj⟩ := hcov_X j
      let W : G.Walk w b := Walk.cons hadj_wj (Walk.cons hadj_bj.symm Walk.nil)
      exact ⟨b, hbP, (G.dist_le W).trans (by simp [W])⟩
  · have hn1 : n = 1 := by
      have hpos := NeZero.pos n
      have hnot : ¬ (0 : ℕ) < n - 1 := h0
      omega
    have hmem0 : (xOrd 0).1 ∈ (algTwoDomPathConvex hconn hord).support :=
      Walk.start_mem_support _
    rcases (Set.mem_union w X Y).mp (hord.2.1 ▸ Set.mem_univ w) with hwX | hwY
    · have hj0 : xOrd.symm ⟨w, hwX⟩ = 0 := Fin.ext (by omega)
      have hw0 : w = (xOrd 0).1 := by
        have := congrArg (fun j ↦ (xOrd j).1) hj0
        simpa using this
      exact ⟨(xOrd 0).1, hmem0, by simp [hw0]⟩
    · obtain ⟨j, hadj⟩ := exists_adj_xOrd_of_mem_right hconn hord (NeZero.pos n) hwY
      have hj0 : j = 0 := Fin.ext (by omega)
      rw [hj0] at hadj
      exact ⟨(xOrd 0).1, hmem0, (G.dist_le hadj.toWalk).trans (by simp)⟩

/-- Every finite connected convex bipartite graph admits a $2$-dominating path. -/
theorem exists_isDominatingPath_two_of_isConvexBipartite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hconv : IsConvexBipartite G) :
    ∃ (u v : V) (P : G.Walk u v), IsDominatingPath G 2 P := by
  obtain ⟨X, Y, n, hn, xOrd, hord⟩ := hconv.exists_pos_isConvexOrdering hconn
  have : NeZero n := ⟨hn.ne'⟩
  exact ⟨_, _, algTwoDomPathConvex hconn hord, thm_convex_alg hconn hord⟩

/-- Upper bound on path eccentricity of convex bipartite graphs: every finite connected convex
bipartite graph `G` satisfies $\mathrm{pe}(G) \le 2$. -/
theorem cor_convexbound [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hconv : IsConvexBipartite G) :
    pathEccent G ≤ 2 := by
  have := hconn.nonempty
  exact (exists_isDominatingPath_iff_pathEccent_le (G := G) 2).mp
    (exists_isDominatingPath_two_of_isConvexBipartite hconn hconv)

end ConvexAlgorithm

/-! ### 3. Tightness Family for Every Connectivity $k \ge 1$ -/

section Tightness

/-- Adjacency relation of `convexTightGraph k` on `Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)`. -/
def convexTightAdj (k : ℕ) :
    (Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)) →
      (Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)) → Prop
  | Sum.inl _, Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inl _), Sum.inl _ => True
  | Sum.inl j, Sum.inr (Sum.inr i) => i.val * k ≤ j.val ∧ j.val < (i.val + 1) * k
  | Sum.inr (Sum.inr i), Sum.inl j => i.val * k ≤ j.val ∧ j.val < (i.val + 1) * k
  | _, _ => False

private lemma convexTightAdj_symm (k : ℕ) : Std.Symm (convexTightAdj k) :=
  ⟨by rintro (j₁ | a₁ | i₁) (j₂ | a₂ | i₂) <;> simp [convexTightAdj]⟩

private lemma convexTightAdj_loopless (k : ℕ) : Std.Irrefl (convexTightAdj k) :=
  ⟨by rintro (j | a | i) <;> simp [convexTightAdj]⟩

/-- Tightness witness graph `convexTightGraph k` on `Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)`
representing $X = \{x_1, \dots, x_{k(k+2)}\}$, $Y = \{y_1, \dots, y_k\}$, and
$Z = \{z_1, \dots, z_{k+2}\}$ with complete bipartite edges between $X$ and $Y$ together with
block edges between $z_i$ and $x_j$ for $i \cdot k \le j < (i + 1) \cdot k$. -/
def convexTightGraph (k : ℕ) : SimpleGraph (Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)) where
  Adj := convexTightAdj k
  symm := convexTightAdj_symm k
  loopless := convexTightAdj_loopless k

/-- Definitional expansion of `(convexTightGraph k).Adj`. -/
theorem convexTightGraph_def (k : ℕ) :
    (convexTightGraph k).Adj = convexTightAdj k := by rfl

@[simp]
theorem convexTightGraph_adj_inl_inr_inl {k : ℕ} (j : Fin (k * (k + 2))) (a : Fin k) :
    (convexTightGraph k).Adj (Sum.inl j) (Sum.inr (Sum.inl a)) := by
  trivial

@[simp]
theorem convexTightGraph_adj_inr_inl_inl {k : ℕ} (a : Fin k) (j : Fin (k * (k + 2))) :
    (convexTightGraph k).Adj (Sum.inr (Sum.inl a)) (Sum.inl j) := by
  trivial

@[simp, grind =]
theorem convexTightGraph_adj_inl_inr_inr {k : ℕ} (j : Fin (k * (k + 2))) (i : Fin (k + 2)) :
    (convexTightGraph k).Adj (Sum.inl j) (Sum.inr (Sum.inr i)) ↔
      i.val * k ≤ j.val ∧ j.val < (i.val + 1) * k := by
  rfl

@[simp, grind =]
theorem convexTightGraph_adj_inr_inr_inl {k : ℕ} (i : Fin (k + 2)) (j : Fin (k * (k + 2))) :
    (convexTightGraph k).Adj (Sum.inr (Sum.inr i)) (Sum.inl j) ↔
      i.val * k ≤ j.val ∧ j.val < (i.val + 1) * k := by
  rfl

@[simp]
theorem not_convexTightGraph_adj_inl_inl {k : ℕ} (j₁ j₂ : Fin (k * (k + 2))) :
    ¬ (convexTightGraph k).Adj (Sum.inl j₁) (Sum.inl j₂) := by
  exact id

@[simp]
theorem not_convexTightGraph_adj_inr_inr {k : ℕ} (u₁ u₂ : Fin k ⊕ Fin (k + 2)) :
    ¬ (convexTightGraph k).Adj (Sum.inr u₁) (Sum.inr u₂) := by
  rcases u₁ with _ | _ <;> rcases u₂ with _ | _ <;> exact id

/-- The natural ordering `Equiv.ofInjective Sum.inl Sum.inl_injective` of the left part $X$ is a
convex ordering of `convexTightGraph k`. -/
theorem isConvexOrdering_convexTightGraph (k : ℕ) :
    IsConvexOrdering (convexTightGraph k)
      (Set.range (Sum.inl : Fin (k * (k + 2)) → Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)))
      (Set.range (Sum.inr : (Fin k ⊕ Fin (k + 2)) → Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)))
      (Equiv.ofInjective Sum.inl Sum.inl_injective) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨w, hw⟩
    simp at hw
  · rintro (j₁ | w₁) (j₂ | w₂) hadj
    · exact False.elim (not_convexTightGraph_adj_inl_inl j₁ j₂ hadj)
    · exact Or.inl ⟨⟨j₁, rfl⟩, ⟨w₂, rfl⟩⟩
    · exact Or.inr ⟨⟨w₁, rfl⟩, ⟨j₂, rfl⟩⟩
    · exact False.elim (not_convexTightGraph_adj_inr_inr w₁ w₂ hadj)
  · ext u
    rcases u with j | w <;> simp
  · rintro _ ⟨a | i, rfl⟩ j₁ j₂ j₃ hj₁₂ hj₂₃ h₁ h₃
    · simp
    · simp only [Equiv.ofInjective_apply, convexTightGraph_adj_inr_inr_inl] at h₁ h₃ ⊢
      have hle₁ : j₁.val ≤ j₂.val := hj₁₂
      have hle₂ : j₂.val ≤ j₃.val := hj₂₃
      omega

/-- `convexTightGraph k` is $X$-convex with respect to `(range Sum.inl, range Sum.inr)`. -/
theorem isPartConvex_convexTightGraph (k : ℕ) :
    IsPartConvex (convexTightGraph k)
      (Set.range (Sum.inl : Fin (k * (k + 2)) → Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)))
      (Set.range (Sum.inr : (Fin k ⊕ Fin (k + 2)) → Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2))) :=
  ⟨k * (k + 2), Equiv.ofInjective Sum.inl Sum.inl_injective, isConvexOrdering_convexTightGraph k⟩

/-- `convexTightGraph k` is a convex bipartite graph for every `k : ℕ`. -/
theorem isConvexBipartite_convexTightGraph (k : ℕ) :
    IsConvexBipartite (convexTightGraph k) :=
  (isPartConvex_convexTightGraph k).isConvexBipartite

private def blockIdx {k : ℕ} (i : Fin (k + 2)) (r : Fin k) : Fin (k * (k + 2)) :=
  ⟨i.val * k + r.val, by
    have hi : i.val + 1 ≤ k + 2 := i.isLt
    have hr : r.val < k := r.isLt
    calc i.val * k + r.val
        < i.val * k + k := Nat.add_lt_add_left hr _
      _ = (i.val + 1) * k := by ring
      _ ≤ (k + 2) * k := Nat.mul_le_mul_right k hi
      _ = k * (k + 2) := Nat.mul_comm _ _⟩

private lemma convexTightGraph_adj_blockIdx {k : ℕ} (i : Fin (k + 2)) (r : Fin k) :
    (convexTightGraph k).Adj (Sum.inl (blockIdx i r)) (Sum.inr (Sum.inr i)) := by
  rw [convexTightGraph_adj_inl_inr_inr]
  simp only [blockIdx]
  have hr := r.isLt
  constructor
  · omega
  · calc i.val * k + r.val < i.val * k + k := Nat.add_lt_add_left hr _
      _ = (i.val + 1) * k := by ring

private lemma exists_notMem_of_encard_lt {α : Type*} {k : ℕ} {s : Set α}
    (hs : s.encard < k) {f : Fin k → α} (hf : Function.Injective f) :
    ∃ r : Fin k, f r ∉ s := by
  by_contra hall
  push Not at hall
  have hsub : Set.range f ⊆ s := by rintro _ ⟨r, rfl⟩; exact hall r
  have hle : (Set.range f).encard ≤ s.encard := Set.encard_le_encard hsub
  rw [hf.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
  exact not_lt_of_ge hle hs

/-- For every `k ≥ 1`, `convexTightGraph k` is `k`-vertex-connected. -/
theorem isVertexConnected_convexTightGraph {k : ℕ} (hk : 1 ≤ k) :
    (convexTightGraph k).IsVertexConnected k := by
  let V := Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_fin]
    exact_mod_cast (by omega : k + 1 ≤ k * (k + 2) + (k + (k + 2)))
  · obtain ⟨a₀, ha₀⟩ := exists_notMem_of_encard_lt hs
      (f := fun a : Fin k ↦ (Sum.inr (Sum.inl a) : V))
      (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))
    have hsurvive_block : ∀ i : Fin (k + 2), ∃ r : Fin k, (Sum.inl (blockIdx i r) : V) ∉ s :=
      fun i ↦ exists_notMem_of_encard_lt hs (f := fun r : Fin k ↦ (Sum.inl (blockIdx i r) : V))
        fun r₁ r₂ h ↦ by
          have hval := congrArg Fin.val (Sum.inl.inj h)
          simp only [blockIdx] at hval
          exact Fin.ext (by omega)
    let y₀ : ↑(sᶜ : Set V) := ⟨Sum.inr (Sum.inl a₀), ha₀⟩
    have hreach : ∀ u : ↑(sᶜ : Set V), ((convexTightGraph k).induce sᶜ).Reachable y₀ u := by
      rintro ⟨j | a | i, hu⟩
      · exact (induce_adj.mpr (convexTightGraph_adj_inr_inl_inl a₀ j)).reachable
      · obtain ⟨r₀, hr₀⟩ := hsurvive_block 0
        let x₀ : ↑(sᶜ : Set V) := ⟨Sum.inl (blockIdx 0 r₀), hr₀⟩
        exact (induce_adj.mpr (convexTightGraph_adj_inr_inl_inl a₀ _) :
            ((convexTightGraph k).induce sᶜ).Adj y₀ x₀).reachable.trans
          (induce_adj.mpr (convexTightGraph_adj_inl_inr_inl _ a)).reachable
      · obtain ⟨r, hr⟩ := hsurvive_block i
        let x : ↑(sᶜ : Set V) := ⟨Sum.inl (blockIdx i r), hr⟩
        exact (induce_adj.mpr (convexTightGraph_adj_inr_inl_inl a₀ _) :
            ((convexTightGraph k).induce sᶜ).Adj y₀ x).reachable.trans
          (induce_adj.mpr (convexTightGraph_adj_blockIdx i r)).reachable
    exact fun u v ↦ (hreach u).symm.trans (hreach v)

/-- For every `k ≥ 1`, `convexTightGraph k` is connected. -/
theorem connected_convexTightGraph {k : ℕ} (hk : 1 ≤ k) :
    (convexTightGraph k).Connected :=
  (isVertexConnected_convexTightGraph hk).connected (by positivity)

private def tightCutSet (k : ℕ) : Set (Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)) :=
  Set.range (fun a : Fin k ↦ Sum.inr (Sum.inl a))

private def tightCompIdx {k : ℕ} (hk : 1 ≤ k) :
    ↑(tightCutSet k)ᶜ → Fin (k + 2)
  | ⟨Sum.inl j, _⟩ =>
      ⟨j.val / k,
        (Nat.div_lt_iff_lt_mul hk).mpr
          (calc j.val < k * (k + 2) := j.isLt
            _ = (k + 2) * k := Nat.mul_comm _ _)⟩
  | ⟨Sum.inr (Sum.inl a), h⟩ => False.elim (h ⟨a, rfl⟩)
  | ⟨Sum.inr (Sum.inr i), _⟩ => i

private lemma tightCompIdx_eq_of_adj {k : ℕ} (hk : 1 ≤ k) {u v : ↑(tightCutSet k)ᶜ}
    (hadj : ((convexTightGraph k).induce (tightCutSet k)ᶜ).Adj u v) :
    tightCompIdx hk u = tightCompIdx hk v := by
  rcases u with ⟨j₁ | a₁ | i₁, hu⟩ <;> rcases v with ⟨j₂ | a₂ | i₂, hv⟩
  · exact False.elim (not_convexTightGraph_adj_inl_inl j₁ j₂ hadj)
  · exact False.elim (hv ⟨a₂, rfl⟩)
  · rw [induce_adj, convexTightGraph_adj_inl_inr_inr] at hadj
    ext
    simp only [tightCompIdx]
    have h₁ : i₂.val ≤ j₁.val / k := (Nat.le_div_iff_mul_le hk).mpr hadj.1
    have h₂ : j₁.val / k < i₂.val + 1 := (Nat.div_lt_iff_lt_mul hk).mpr hadj.2
    omega
  · exact False.elim (hu ⟨a₁, rfl⟩)
  · exact False.elim (hu ⟨a₁, rfl⟩)
  · exact False.elim (hu ⟨a₁, rfl⟩)
  · rw [induce_adj, convexTightGraph_adj_inr_inr_inl] at hadj
    ext
    simp only [tightCompIdx]
    have h₁ : i₁.val ≤ j₂.val / k := (Nat.le_div_iff_mul_le hk).mpr hadj.1
    have h₂ : j₂.val / k < i₁.val + 1 := (Nat.div_lt_iff_lt_mul hk).mpr hadj.2
    omega
  · exact False.elim (hv ⟨a₂, rfl⟩)
  · exact False.elim (not_convexTightGraph_adj_inr_inr (Sum.inr i₁) (Sum.inr i₂) hadj)

private lemma tightCompIdx_eq_of_walk {k : ℕ} (hk : 1 ≤ k) {u v : ↑(tightCutSet k)ᶜ}
    (p : ((convexTightGraph k).induce (tightCutSet k)ᶜ).Walk u v) :
    tightCompIdx hk u = tightCompIdx hk v := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (tightCompIdx_eq_of_adj hk hadj).trans ih

private lemma inr_inr_notMem_tightCutSet {k : ℕ} (i : Fin (k + 2)) :
    (Sum.inr (Sum.inr i) : Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2)) ∉ tightCutSet k := by
  rintro ⟨a, h⟩
  simp at h

private def tightCompEquiv {k : ℕ} (hk : 1 ≤ k) :
    ((convexTightGraph k).induce (tightCutSet k)ᶜ).ConnectedComponent ≃ Fin (k + 2) where
  toFun := ConnectedComponent.lift (tightCompIdx hk) fun _ _ p _ ↦ tightCompIdx_eq_of_walk hk p
  invFun i :=
    ((convexTightGraph k).induce (tightCutSet k)ᶜ).connectedComponentMk
      ⟨Sum.inr (Sum.inr i), inr_inr_notMem_tightCutSet i⟩
  left_inv := ConnectedComponent.ind fun u ↦ by
    simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq]
    rcases u with ⟨j | a | i, hu⟩
    · simp only [tightCompIdx]
      refine (induce_adj.mpr ?_).reachable
      rw [convexTightGraph_adj_inr_inr_inl]
      exact ⟨Nat.div_mul_le_self j.val k,
        (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (j.val / k))⟩
    · exact False.elim (hu ⟨a, rfl⟩)
    · exact .rfl
  right_inv _ := rfl

/-- For every `k ≥ 1`, the convex `k`-vertex-connected graph `convexTightGraph k` has exact path
eccentricity `2`. -/
theorem pathEccent_convexTightGraph {k : ℕ} (hk : 1 ≤ k) :
    pathEccent (convexTightGraph k) = 2 := by
  have hconn := connected_convexTightGraph hk
  apply le_antisymm
  · exact cor_convexbound hconn (isConvexBipartite_convexTightGraph k)
  · have hncard_S : (tightCutSet k).ncard = k := by
      have hinj : Function.Injective
          (fun a : Fin k ↦ (Sum.inr (Sum.inl a) : Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2))) :=
        fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
      rw [tightCutSet, Set.ncard_range_of_injective hinj, Nat.card_fin]
    have hcard_comp :
        Nat.card ((convexTightGraph k).induce (tightCutSet k)ᶜ).ConnectedComponent = k + 2 := by
      rw [Nat.card_congr (tightCompEquiv hk), Nat.card_fin]
    have hS_bound :
        (tightCutSet k).ncard + 2 ≤
          Nat.card ((convexTightGraph k).induce (tightCutSet k)ᶜ).ConnectedComponent := by
      omega
    refine le_pathEccent_of_forall_compEccent hconn hS_bound fun C ↦ ?_
    rw [le_compEccent_iff]
    let i : Fin (k + 2) := tightCompEquiv hk C
    let z : ↑(tightCutSet k)ᶜ := ⟨Sum.inr (Sum.inr i), inr_inr_notMem_tightCutSet i⟩
    have hzC : z ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact (tightCompEquiv hk).symm_apply_apply C
    refine ⟨z, hzC, ?_⟩
    have hS_ne : (tightCutSet k).Nonempty := ⟨Sum.inr (Sum.inl ⟨0, hk⟩), ⟨0, hk⟩, rfl⟩
    rw [le_distToSet_iff hS_ne]
    rintro _ ⟨a, rfl⟩
    obtain ⟨W, hWlen⟩ := hconn.exists_walk_length_eq_dist z.1 (Sum.inr (Sum.inl a))
    rw [← hWlen]
    cases W with
    | @cons _ w _ hadj₁ W' =>
      cases W' with
      | nil =>
        exact False.elim (not_convexTightGraph_adj_inr_inr (Sum.inr i) (Sum.inl a) hadj₁)
      | cons _ _ =>
        simp

/-- Tightness of the convex path-eccentricity bound at connectivity `k ≥ 1`: there exists a finite
`k`-vertex-connected convex bipartite graph with path eccentricity equal to `2`. -/
theorem exists_isVertexConnected_isConvexBipartite_pathEccent_eq_two {k : ℕ} (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsVertexConnected k ∧ IsConvexBipartite G ∧ pathEccent G = 2 :=
  ⟨Fin (k * (k + 2)) ⊕ Fin k ⊕ Fin (k + 2), inferInstance, convexTightGraph k,
    isVertexConnected_convexTightGraph hk, isConvexBipartite_convexTightGraph k,
    pathEccent_convexTightGraph hk⟩

/-- Quantified tightness theorem: for every `k ≥ 1`, there exists a finite `k`-vertex-connected
convex bipartite graph attaining `pathEccent G = 2`. -/
theorem convexbound_tight :
    ∀ k : ℕ, k ≥ 1 → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsVertexConnected k ∧ IsConvexBipartite G ∧ pathEccent G = 2 :=
  fun _ hk ↦ exists_isVertexConnected_isConvexBipartite_pathEccent_eq_two hk

end Tightness

end Papers.arxiv_2202_02599
