module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisao Tamaki, "Heuristic computation of
   exact treewidth", arXiv:2202.07793, https://arxiv.org/abs/2202.07793. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.ENat.Lattice
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

/-!
# Core Definitions for "Heuristic computation of exact treewidth" (`arXiv:2202.07793`)

This module defines the graph-theoretic notions from Sections 1–4 of Hisao Tamaki,
*Heuristic computation of exact treewidth* (`arXiv:2202.07793`), built directly on the canonical
`SimpleGraph` tree-decomposition, treewidth, chordal-graph, minimal-vertex-separator, and
graph-minor APIs of `Mathlib` and `PaperLib`:

## Main definitions

* **Neighborhoods, induced components, separators, almost-cliques, and torsos** (§2):
  `openNeighborSet`, `closedNeighborSet`, `IsComponentOf`, `IsMinimalSep`, `IsFullComponent`,
  `IsInducedSeparator`, `IsSafeSeparatorForWidth`, `IsSafeSeparator`, `IsAlmostClique`,
  `IsAlmostCliqueSepDecomp`, and `torso`.
* **Triangulations, potential maximal cliques, and bag-restricted treewidth** (§1–§3):
  `IsTriangulation`, `IsMinimalTriangulation`, `IsPotentialMaximalClique`,
  `potentialMaximalCliques`, `potentialMaximalCliquesLe`, `AdmitsTreeDecomposition`,
  `AdmitsTreeDecompositionOfWidthLe`, and `treewidthWRT` ($\mathrm{tw}_{\mathcal{B}}(G)$).
* **Forest contractions, contraction lattice, critical fills, and crossing safe separators**
  (§2, §4):
  `contractProjF`, `contractForest` ($G / F$), `latticeGraph` ($H_A = G / (F \setminus A)$),
  `IsLifted`, `IsUnlifted`, `minimalLifted` ($\mathrm{ML}(G, F)$), `IsCovered`
  ($\mathrm{COV}(G, F)$), `IsExcess`, `IsFill`, `addFill` ($G + \{u, v\}$), `IsCriticalFill`,
  `CrossesFill`, `crossingSafeMinSeps`, and `ncs` ($\mathrm{ncs}_k(A, e)$).

## Main results

* Full-component characterization of minimal separators (`isMinVertexSep_iff_exists_fullComponents`,
  `isMinimalSep_iff_exists_two_fullComponents`), induced-component existence and uniqueness API,
  and basic projection, adjacency, monotonicity, and characterization lemmas for `torso`,
  `treewidthWRT`, `contractForest`, `addFill`, `IsAlmostClique`, and `ncs`.
-/

public section

namespace Papers.arxiv_2202_07793

open SimpleGraph

/-! ### 1. Set Neighborhoods, Induced Components, and Minimal Separators -/

section NeighborhoodsAndComponents

variable {V : Type*} {G : SimpleGraph V}

/-- The open neighborhood `N_G(U) := {v ∉ U | ∃ u ∈ U, G.Adj u v}` of a vertex subset `U ⊆ V`
(Section 2, `main.tex:263-265`). -/
def openNeighborSet (G : SimpleGraph V) (U : Set V) : Set V :=
  {v | v ∉ U ∧ ∃ u ∈ U, G.Adj u v}

/-- Membership characterization for `openNeighborSet`. -/
theorem mem_openNeighborSet_iff {U : Set V} {v : V} :
    v ∈ openNeighborSet G U ↔ v ∉ U ∧ ∃ u ∈ U, G.Adj u v := Iff.rfl

/-- `openNeighborSet G U` is disjoint from `U`. -/
theorem disjoint_openNeighborSet (G : SimpleGraph V) (U : Set V) :
    Disjoint U (openNeighborSet G U) :=
  Set.disjoint_left.mpr fun _ hx hN ↦ hN.1 hx

/-- The closed neighborhood `N_G[U] := U ∪ N_G(U)` of a vertex subset `U ⊆ V`
(Section 2, `main.tex:266-267`). -/
def closedNeighborSet (G : SimpleGraph V) (U : Set V) : Set V :=
  U ∪ openNeighborSet G U

/-- Membership characterization for `closedNeighborSet`. -/
theorem mem_closedNeighborSet_iff {U : Set V} {v : V} :
    v ∈ closedNeighborSet G U ↔ v ∈ U ∨ ∃ u ∈ U, G.Adj u v := by
  classical
  by_cases hv : v ∈ U
  · simp [closedNeighborSet, hv]
  · simp [closedNeighborSet, mem_openNeighborSet_iff, hv]

/-- `U ⊆ closedNeighborSet G U`. -/
theorem subset_closedNeighborSet (G : SimpleGraph V) (U : Set V) :
    U ⊆ closedNeighborSet G U :=
  Set.subset_union_left

/-- `openNeighborSet G U ⊆ closedNeighborSet G U`. -/
theorem openNeighborSet_subset_closedNeighborSet (G : SimpleGraph V) (U : Set V) :
    openNeighborSet G U ⊆ closedNeighborSet G U :=
  Set.subset_union_right

/-- A subset `C ⊆ U` is a *connected component of `G[U]`* if `C ⊆ U`, `G.induce C` is connected,
and no edge of `G` connects `C` to `U \ C` (Section 2, `main.tex:269-272`). -/
def IsComponentOf (G : SimpleGraph V) (U C : Set V) : Prop :=
  C ⊆ U ∧ (G.induce C).Connected ∧ ∀ ⦃x : V⦄, x ∈ C → ∀ ⦃y : V⦄, y ∈ U \ C → ¬ G.Adj x y

/-- Characterization of `IsComponentOf`. -/
theorem isComponentOf_iff {U C : Set V} :
    IsComponentOf G U C ↔
      C ⊆ U ∧ (G.induce C).Connected ∧ ∀ ⦃x : V⦄, x ∈ C → ∀ ⦃y : V⦄, y ∈ U \ C → ¬ G.Adj x y :=
  Iff.rfl

/-- Every connected component of `G[U]` is contained in `U`. -/
theorem IsComponentOf.subset {U C : Set V} (h : IsComponentOf G U C) : C ⊆ U := h.1

/-- Every connected component of `G[U]` induces a connected subgraph of `G`. -/
theorem IsComponentOf.connected {U C : Set V} (h : IsComponentOf G U C) :
    (G.induce C).Connected := h.2.1

/-- Every connected component of `G[U]` is nonempty. -/
theorem IsComponentOf.nonempty {U C : Set V} (h : IsComponentOf G U C) : C.Nonempty := by
  obtain ⟨⟨x, hx⟩⟩ := h.connected.nonempty
  exact ⟨x, hx⟩

/-- No edge of `G` connects a component `C` of `G[U]` to `U \ C`. -/
theorem IsComponentOf.not_adj {U C : Set V} (h : IsComponentOf G U C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ U \ C) : ¬ G.Adj x y :=
  h.2.2 hx hy

/-- Any walk in `G` staying inside `U` that starts in a component `C` of `G[U]` ends in `C`. -/
theorem IsComponentOf.walk_mem {U C : Set V} (h : IsComponentOf G U C)
    {x y : V} (p : G.Walk x y) (hx : x ∈ C) (hp : ∀ w ∈ p.support, w ∈ U) : y ∈ C := by
  induction p with
  | nil => exact hx
  | @cons a b c hab q ih =>
    have hbC : b ∈ C := by
      by_contra hbnotC
      exact h.not_adj hx ⟨hp b (by simp), hbnotC⟩ hab
    exact ih hbC fun w hw ↦ hp w (by simp [hw])

private lemma exists_mem_support_of_mem_support_map_induce {S : Set V} {a b : S}
    (p : (G.induce S).Walk a b) {w : V} (hw : w ∈ (p.map (Embedding.induce S).toHom).support) :
    ∃ z ∈ p.support, z.1 = w := by
  have hw' : w ∈ List.map (Embedding.induce S).toHom p.support :=
    Walk.support_map (Embedding.induce S).toHom p ▸ hw
  exact List.mem_map.mp hw'

/-- Any connected subset `D ⊆ U` meeting a component `C` of `G[U]` is contained in `C`. -/
theorem IsComponentOf.subset_of_connected {U C D : Set V} (hC : IsComponentOf G U C)
    (hD : (G.induce D).Connected) (hDU : D ⊆ U) (hinter : (C ∩ D).Nonempty) : D ⊆ C := by
  obtain ⟨x, hxC, hxD⟩ := hinter
  intro y hyD
  obtain ⟨p⟩ := hD.preconnected ⟨x, hxD⟩ ⟨y, hyD⟩
  refine hC.walk_mem (p.map (Embedding.induce D).toHom) hxC fun w hw ↦ ?_
  obtain ⟨z, _, rfl⟩ := exists_mem_support_of_mem_support_map_induce p hw
  exact hDU z.2

/-- Any two connected components of `G[U]` are either equal or disjoint. -/
theorem IsComponentOf.eq_or_disjoint {U C₁ C₂ : Set V}
    (h₁ : IsComponentOf G U C₁) (h₂ : IsComponentOf G U C₂) :
    C₁ = C₂ ∨ Disjoint C₁ C₂ := by
  classical
  by_cases h : (C₁ ∩ C₂).Nonempty
  · left
    exact Set.Subset.antisymm
      (h₂.subset_of_connected h₁.connected h₁.subset (Set.inter_comm C₁ C₂ ▸ h))
      (h₁.subset_of_connected h₂.connected h₂.subset h)
  · right
    rwa [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at h

/-- Two components of `G[U]` sharing a vertex are equal. -/
theorem IsComponentOf.eq_of_mem {U C₁ C₂ : Set V} {x : V}
    (h₁ : IsComponentOf G U C₁) (h₂ : IsComponentOf G U C₂)
    (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ :=
  (h₁.eq_or_disjoint h₂).resolve_right fun hd ↦ Set.disjoint_left.mp hd hx₁ hx₂

/-- The open neighborhood of any component `C` of `G[U]` lies in `Uᶜ`. -/
theorem IsComponentOf.openNeighborSet_subset_compl {U C : Set V} (hC : IsComponentOf G U C) :
    openNeighborSet G C ⊆ Uᶜ := by
  rintro v ⟨hvC, u, huC, huv⟩ hvU
  exact hC.not_adj huC ⟨hvU, hvC⟩ huv

/-- The open neighborhood of any component `C` of `G \ A` lies in `A`. -/
theorem IsComponentOf.openNeighborSet_subset {A C : Set V} (hC : IsComponentOf G Aᶜ C) :
    openNeighborSet G C ⊆ A := fun _ hv ↦
  not_not.mp (hC.openNeighborSet_subset_compl hv)

/-- The connected component of `G[U]` containing `x ∈ U`. -/
def componentOf (G : SimpleGraph V) (U : Set V) (x : V) (hx : x ∈ U) : Set V :=
  {y | ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

/-- Membership characterization for `componentOf`. -/
theorem mem_componentOf_iff {U : Set V} {x y : V} (hx : x ∈ U) :
    y ∈ componentOf G U x hx ↔ ∃ hy : y ∈ U, (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := Iff.rfl

/-- `x` belongs to `componentOf G U x hx`. -/
theorem self_mem_componentOf (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∈ U) :
    x ∈ componentOf G U x hx :=
  ⟨hx, .refl _⟩

/-- `componentOf G U x hx` is a connected component of `G[U]`. -/
theorem isComponentOf_componentOf (G : SimpleGraph V) (U : Set V) {x : V} (hx : x ∈ U) :
    IsComponentOf G U (componentOf G U x hx) := by
  refine ⟨fun _ h ↦ h.1, ?_, fun a ha b hb hab ↦ hb.2 ⟨hb.1, ha.2.trans (Adj.reachable hab)⟩⟩
  rw [connected_iff]
  refine ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ?_, ⟨⟨x, self_mem_componentOf G U hx⟩⟩⟩
  obtain ⟨p⟩ := hy₁.2.symm.trans hy₂.2
  have hq_mem : ∀ w ∈ (p.map (Embedding.induce U).toHom).support, w ∈ componentOf G U x hx := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := exists_mem_support_of_mem_support_map_induce p hw
    exact ⟨z.2, hy₁.2.trans (Walk.reachable_of_mem_support p.start_mem_support hz)⟩
  exact ⟨(p.map (Embedding.induce U).toHom).induce (componentOf G U x hx) hq_mem⟩

/-- Every vertex `x ∈ U` belongs to a connected component of `G[U]`. -/
theorem exists_isComponentOf_mem (G : SimpleGraph V) {U : Set V} {x : V} (hx : x ∈ U) :
    ∃ C : Set V, IsComponentOf G U C ∧ x ∈ C :=
  ⟨componentOf G U x hx, isComponentOf_componentOf G U hx, self_mem_componentOf G U hx⟩

/-- A subset `S ⊆ V` is a *minimal separator* of `G` if it is a minimal `a`–`b` separator for some
`a, b : V` (Section 2, `main.tex:311-312`, built on `SimpleGraph.IsMinVertexSep`). -/
def IsMinimalSep (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ a b : V, G.IsMinVertexSep a b S

/-- Characterization of `IsMinimalSep`. -/
theorem isMinimalSep_iff {S : Set V} :
    IsMinimalSep G S ↔ ∃ a b : V, G.IsMinVertexSep a b S := Iff.rfl

/-- A subset `C ⊆ V` is an *`S`-full component* of `G` if `C` is a connected component of `G \ S`
whose open neighborhood equals `S`. -/
def IsFullComponent (G : SimpleGraph V) (S C : Set V) : Prop :=
  IsComponentOf G Sᶜ C ∧ openNeighborSet G C = S

/-- Characterization of `IsFullComponent`. -/
theorem isFullComponent_iff {S C : Set V} :
    IsFullComponent G S C ↔ IsComponentOf G Sᶜ C ∧ openNeighborSet G C = S := Iff.rfl

/-- Every `S`-full component is a connected component of `G \ S`. -/
theorem IsFullComponent.isComponentOf {S C : Set V} (h : IsFullComponent G S C) :
    IsComponentOf G Sᶜ C := h.1

/-- The open neighborhood of an `S`-full component equals `S`. -/
theorem IsFullComponent.openNeighborSet_eq {S C : Set V} (h : IsFullComponent G S C) :
    openNeighborSet G C = S := h.2

private lemma exists_adj_of_walk_exit {S C : Set V} (hC : IsComponentOf G Sᶜ C)
    {w x y : V} (p : G.Walk x y) (hx : x ∈ C) (hy : y ∉ C)
    (hp : ∀ z ∈ p.support, z ∈ S → z = w) : ∃ c ∈ C, G.Adj c w := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c hab q ih =>
    classical
    by_cases hbC : b ∈ C
    · exact ih hbC hy fun z hz hzS ↦ hp z (by simp [hz]) hzS
    · by_cases hbS : b ∈ S
      · exact ⟨a, hx, (hp b (by simp) hbS) ▸ hab⟩
      · exact (hC.not_adj hx ⟨hbS, hbC⟩ hab).elim

/-- Full-component characterization of minimal `a`–`b` vertex separators: `S` is a minimal `a`–`b`
separator iff `G \ S` has disjoint `S`-full components containing `a` and `b`. -/
theorem isMinVertexSep_iff_exists_fullComponents {a b : V} {S : Set V} :
    G.IsMinVertexSep a b S ↔
      ∃ Ca Cb : Set V, IsFullComponent G S Ca ∧ IsFullComponent G S Cb ∧
        Disjoint Ca Cb ∧ a ∈ Ca ∧ b ∈ Cb := by
  constructor
  · intro hmin
    obtain ⟨ha, hb, hnotReach⟩ := isVertexSep_iff_not_reachable_induce_compl.mp hmin.1
    let Ca := componentOf G Sᶜ a ha
    let Cb := componentOf G Sᶜ b hb
    have hCa := isComponentOf_componentOf G Sᶜ ha
    have hCb := isComponentOf_componentOf G Sᶜ hb
    have hdisj : Disjoint Ca Cb :=
      Set.disjoint_left.mpr fun _ hxa hxb ↦ hnotReach (hxa.2.trans hxb.2.symm)
    have hfull : ∀ (u v : V) (hu : u ∉ S) (hv : v ∉ S),
        G.IsMinVertexSep u v S → Disjoint (componentOf G Sᶜ u hu) (componentOf G Sᶜ v hv) →
        openNeighborSet G (componentOf G Sᶜ u hu) = S := by
      intro u v hu hv hminuv hdisjuv
      have hCu := isComponentOf_componentOf G Sᶜ hu
      refine Set.Subset.antisymm hCu.openNeighborSet_subset fun w hwS ↦
        ⟨fun hwC ↦ hCu.subset hwC hwS, ?_⟩
      have hnotSep : ¬ G.IsVertexSep u v (S \ {w}) := fun hsep' ↦ by
        have hEq : S \ {w} = S := hminuv.2 Set.sdiff_subset hsep'
        exact ((Set.mem_sdiff w).mp (hEq.symm ▸ hwS)).2 rfl
      rw [isVertexSep_iff] at hnotSep
      push Not at hnotSep
      obtain ⟨p, hp⟩ := hnotSep (fun h ↦ hu h.1) (fun h ↦ hv h.1)
      have hp' : ∀ z ∈ p.support, z ∈ S → z = w := fun z hz hzS ↦ by
        by_contra hzw; exact hp z hz ⟨hzS, hzw⟩
      exact exists_adj_of_walk_exit hCu p (self_mem_componentOf G Sᶜ hu)
        (Set.disjoint_right.mp hdisjuv (self_mem_componentOf G Sᶜ hv)) hp'
    exact ⟨Ca, Cb, ⟨hCa, hfull a b ha hb hmin hdisj⟩,
      ⟨hCb, hfull b a hb ha hmin.symm hdisj.symm⟩, hdisj,
      self_mem_componentOf G Sᶜ ha, self_mem_componentOf G Sᶜ hb⟩
  · rintro ⟨Ca, Cb, hCa, hCb, hdisj, ha, hb⟩
    have hsep : G.IsVertexSep a b S := by
      refine isVertexSep_iff.mpr ⟨hCa.1.subset ha, hCb.1.subset hb, fun p ↦ ?_⟩
      by_contra! hp
      exact Set.disjoint_left.mp hdisj (hCa.1.walk_mem p ha hp) hb
    refine isMinVertexSep_iff.mpr ⟨hsep, fun T hTS hTsep ↦ Set.Subset.antisymm hTS fun w hwS ↦ ?_⟩
    by_contra hwT
    obtain ⟨_, x, hxCa, hxw⟩ := hCa.2.symm.subset hwS
    obtain ⟨_, y, hyCb, hyw⟩ := hCb.2.symm.subset hwS
    obtain ⟨p₁⟩ := hCa.1.connected.preconnected ⟨a, ha⟩ ⟨x, hxCa⟩
    obtain ⟨p₂⟩ := hCb.1.connected.preconnected ⟨y, hyCb⟩ ⟨b, hb⟩
    let q₁ : G.Walk a x := p₁.map (Embedding.induce Ca).toHom
    let q₂ : G.Walk y b := p₂.map (Embedding.induce Cb).toHom
    obtain ⟨z, hz, hzT⟩ := hTsep.2.2 (q₁.append (.cons hxw (.cons hyw.symm q₂)))
    have hzS : z ∈ S := hTS hzT
    rcases (Walk.mem_support_append_iff q₁ _).mp hz with h1 | h2
    · obtain ⟨u, _, rfl⟩ := exists_mem_support_of_mem_support_map_induce p₁ h1
      exact hCa.1.subset u.2 hzS
    · simp only [Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | rfl | h3
      · exact hCa.1.subset hxCa hzS
      · exact hwT hzT
      · obtain ⟨u, _, rfl⟩ := exists_mem_support_of_mem_support_map_induce p₂ h3
        exact hCb.1.subset u.2 hzS

/-- A subset `S ⊆ V` is a minimal separator of `G` iff `G \ S` has two disjoint `S`-full
components. -/
theorem isMinimalSep_iff_exists_two_fullComponents {S : Set V} :
    IsMinimalSep G S ↔
      ∃ C₁ C₂ : Set V, IsFullComponent G S C₁ ∧ IsFullComponent G S C₂ ∧ Disjoint C₁ C₂ := by
  constructor
  · rintro ⟨a, b, hmin⟩
    obtain ⟨Ca, Cb, hCa, hCb, hdisj, -, -⟩ := isMinVertexSep_iff_exists_fullComponents.mp hmin
    exact ⟨Ca, Cb, hCa, hCb, hdisj⟩
  · rintro ⟨C₁, C₂, hC₁, hC₂, hdisj⟩
    obtain ⟨a, ha⟩ := hC₁.1.nonempty
    obtain ⟨b, hb⟩ := hC₂.1.nonempty
    exact ⟨a, b, isMinVertexSep_iff_exists_fullComponents.mpr ⟨C₁, C₂, hC₁, hC₂, hdisj, ha, hb⟩⟩

end NeighborhoodsAndComponents

/-! ### 2. Induced Separators, Safe Separators, Almost-Cliques, and Torsos -/

section SeparatorsAndTorso

variable {V I : Type*}

/-- A tree-decomposition `(T, X)` *induces* vertex subset `S` if `S = X i ∩ X j` for some pair of
adjacent tree nodes `i` and `j` (Section 2, `main.tex:299-301`). -/
def IsInducedSeparator (T : SimpleGraph I) (X : I → Set V) (S : Set V) : Prop :=
  ∃ i j : I, T.Adj i j ∧ S = X i ∩ X j

/-- Characterization of `IsInducedSeparator`. -/
theorem isInducedSeparator_iff {T : SimpleGraph I} {X : I → Set V} {S : Set V} :
    IsInducedSeparator T X S ↔ ∃ i j : I, T.Adj i j ∧ S = X i ∩ X j := Iff.rfl

/-- Reindexing a tree-decomposition along a tree isomorphism preserves induced separators. -/
theorem IsInducedSeparator.comap_treeIso {J : Type*} {T : SimpleGraph I} {T' : SimpleGraph J}
    {X : I → Set V} {S : Set V} (h : IsInducedSeparator T X S) (e : T' ≃g T) :
    IsInducedSeparator T' (X ∘ e) S := by
  rcases h with ⟨i, j, hij, rfl⟩
  refine ⟨e.symm i, e.symm j, e.symm.map_adj_iff.mpr hij, ?_⟩
  simp only [Function.comp_apply, e.apply_symm_apply]

/-- A subset `S ⊆ V` is *safe for width `k`* in `G` if `S` is induced by some finite
tree-decomposition of `G` of width at most `k` (Section 2, `main.tex:392-393`). Note that when
`k = G.treewidth`, every width-`≤ k` tree-decomposition of `G` has width exactly `k`. -/
def IsSafeSeparatorForWidth (G : SimpleGraph V) (S : Set V) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
    G.IsTreeDecompositionOfWidthLe T X k ∧ IsInducedSeparator T X S

/-- Characterization of `IsSafeSeparatorForWidth`. -/
theorem isSafeSeparatorForWidth_iff {G : SimpleGraph V} {S : Set V} {k : ℕ} :
    IsSafeSeparatorForWidth G S k ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
        G.IsTreeDecompositionOfWidthLe T X k ∧ IsInducedSeparator T X S := Iff.rfl

/-- Any width-`≤ k` tree-decomposition on a finite index type `I` inducing `S` witnesses
`IsSafeSeparatorForWidth G S k`. -/
theorem IsSafeSeparatorForWidth.of_finite [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {S : Set V} {k : ℕ}
    (hW : G.IsTreeDecompositionOfWidthLe T X k) (hS : IsInducedSeparator T X S) :
    IsSafeSeparatorForWidth G S k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let iso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine ⟨Fintype.card I, T.comap e, X ∘ e,
    ⟨hW.1.comap_treeIso iso, fun t ↦ hW.2 (e t)⟩, hS.comap_treeIso iso⟩

/-- If `S` is safe for width `k` in `G`, then `G` has treewidth at most `k`. -/
theorem IsSafeSeparatorForWidth.hasTreewidthLe {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (h : IsSafeSeparatorForWidth G S k) : G.HasTreewidthLe k := by
  rcases h with ⟨n, T, X, hW, -⟩
  exact ⟨n, T, X, hW⟩

/-- Width monotonicity of `IsSafeSeparatorForWidth`. -/
theorem IsSafeSeparatorForWidth.mono {G : SimpleGraph V} {S : Set V} {k m : ℕ}
    (h : IsSafeSeparatorForWidth G S k) (hkm : k ≤ m) :
    IsSafeSeparatorForWidth G S m := by
  rcases h with ⟨n, T, X, ⟨hTD, hbags⟩, hS⟩
  exact ⟨n, T, X, ⟨hTD, fun t ↦ ⟨(hbags t).1, (hbags t).2.trans (by omega)⟩⟩, hS⟩

/-- A subset `S ⊆ V` is *safe* in a finite graph `G` if it is safe for width `G.treewidth`
(Section 2, `main.tex:394`). -/
def IsSafeSeparator [Finite V] (G : SimpleGraph V) (S : Set V) : Prop :=
  IsSafeSeparatorForWidth G S G.treewidth

/-- Characterization of `IsSafeSeparator`. -/
theorem isSafeSeparator_iff [Finite V] {G : SimpleGraph V} {S : Set V} :
    IsSafeSeparator G S ↔ IsSafeSeparatorForWidth G S G.treewidth := Iff.rfl

/-- A vertex subset `S ⊆ V` is an *almost-clique* in `G` if `S` is a clique or `S \ {v}` is a
clique for some `v ∈ S` (Section 2, `main.tex:402-404`; the `G.IsClique S` branch coincides with
`∃ v ∈ S, G.IsClique (S \ {v})` on nonempty sets and also admits the empty clique). -/
def IsAlmostClique (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsClique S ∨ ∃ v ∈ S, G.IsClique (S \ {v})

/-- Characterization of `IsAlmostClique`. -/
theorem isAlmostClique_iff {G : SimpleGraph V} {S : Set V} :
    IsAlmostClique G S ↔ G.IsClique S ∨ ∃ v ∈ S, G.IsClique (S \ {v}) := Iff.rfl

/-- Every clique is an almost-clique. -/
theorem IsAlmostClique.of_isClique {G : SimpleGraph V} {S : Set V} (h : G.IsClique S) :
    IsAlmostClique G S := Or.inl h

/-- If `S \ {v}` is a clique for some `v ∈ S`, then `S` is an almost-clique. -/
theorem IsAlmostClique.of_sdiff_singleton {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ S) (hcl : G.IsClique (S \ {v})) : IsAlmostClique G S :=
  Or.inr ⟨v, hv, hcl⟩

/-- Subsets of almost-cliques are almost-cliques. -/
theorem IsAlmostClique.subset {G : SimpleGraph V} {S T : Set V}
    (hT : IsAlmostClique G T) (hST : S ⊆ T) : IsAlmostClique G S := by
  classical
  rcases hT with hcl | ⟨v, -, hcl⟩
  · exact Or.inl (hcl.subset hST)
  · by_cases hvS : v ∈ S
    · exact Or.inr ⟨v, hvS, hcl.subset (Set.sdiff_subset_sdiff_left hST)⟩
    · refine Or.inl (hcl.subset fun x hx ↦ ?_)
      exact ⟨hST hx, fun hxv ↦ hvS (Set.mem_singleton_iff.mp hxv ▸ hx)⟩

/-- An *almost-clique separator decomposition* of `G` is a tree-decomposition `(T, A)` of `G` such
that every induced separator `A i ∩ A j` (`T.Adj i j`) is an almost-clique minimal separator of `G`
(Section 2, `main.tex:407-409`). -/
def IsAlmostCliqueSepDecomp (G : SimpleGraph V) (T : SimpleGraph I) (A : I → Set V) : Prop :=
  G.IsTreeDecomposition T A ∧
    ∀ ⦃i j : I⦄, T.Adj i j → IsMinimalSep G (A i ∩ A j) ∧ IsAlmostClique G (A i ∩ A j)

/-- Characterization of `IsAlmostCliqueSepDecomp`. -/
theorem isAlmostCliqueSepDecomp_iff {G : SimpleGraph V} {T : SimpleGraph I} {A : I → Set V} :
    IsAlmostCliqueSepDecomp G T A ↔
      G.IsTreeDecomposition T A ∧
        ∀ ⦃i j : I⦄, T.Adj i j → IsMinimalSep G (A i ∩ A j) ∧ IsAlmostClique G (A i ∩ A j) :=
  Iff.rfl

/-- Underlying tree-decomposition of an almost-clique separator decomposition. -/
theorem IsAlmostCliqueSepDecomp.isTreeDecomposition {G : SimpleGraph V} {T : SimpleGraph I}
    {A : I → Set V} (h : IsAlmostCliqueSepDecomp G T A) : G.IsTreeDecomposition T A := h.1

/-- Every edge adhesion of an almost-clique separator decomposition is a minimal separator. -/
theorem IsAlmostCliqueSepDecomp.isMinimalSep {G : SimpleGraph V} {T : SimpleGraph I}
    {A : I → Set V} (h : IsAlmostCliqueSepDecomp G T A) {i j : I} (hij : T.Adj i j) :
    IsMinimalSep G (A i ∩ A j) := (h.2 hij).1

/-- Every edge adhesion of an almost-clique separator decomposition is an almost-clique. -/
theorem IsAlmostCliqueSepDecomp.isAlmostClique {G : SimpleGraph V} {T : SimpleGraph I}
    {A : I → Set V} (h : IsAlmostCliqueSepDecomp G T A) {i j : I} (hij : T.Adj i j) :
    IsAlmostClique G (A i ∩ A j) := (h.2 hij).2

/-- The *torso* `torso G U` of a graph `G` on a vertex subset `U ⊆ V`: the graph on `U` obtained
from `G[U]` by adding edges of the complete graph `K(N_G(C))` for every connected component `C` of
`G \ U` (Section 2, `main.tex:410-412`, and Section 3, `main.tex:465-467`). -/
def torso (G : SimpleGraph V) (U : Set V) : SimpleGraph U where
  Adj x y :=
    x ≠ y ∧
      (G.Adj x.1 y.1 ∨
        ∃ C : Set V, IsComponentOf G Uᶜ C ∧
          x.1 ∈ openNeighborSet G C ∧ y.1 ∈ openNeighborSet G C)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h ↦ Or.inl h.symm)
    fun ⟨C, hC, hx, hy⟩ ↦ Or.inr ⟨C, hC, hy, hx⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `torso G U`. -/
theorem torso_adj_iff {G : SimpleGraph V} {U : Set V} {x y : U} :
    (torso G U).Adj x y ↔
      x ≠ y ∧
        (G.Adj x.1 y.1 ∨
          ∃ C : Set V, IsComponentOf G Uᶜ C ∧
            x.1 ∈ openNeighborSet G C ∧ y.1 ∈ openNeighborSet G C) := Iff.rfl

/-- The induced subgraph `G.induce U` is a spanning subgraph of `torso G U`. -/
theorem induce_le_torso (G : SimpleGraph V) (U : Set V) : G.induce U ≤ torso G U :=
  fun _ _ hadj ↦ ⟨hadj.ne, Or.inl hadj⟩

/-- Every open neighborhood `N_G(C)` of a connected component `C` of `G \ U` forms a clique in
`torso G U`. -/
theorem isClique_preimage_openNeighborSet_torso {G : SimpleGraph V} {U C : Set V}
    (hC : IsComponentOf G Uᶜ C) :
    (torso G U).IsClique (Subtype.val ⁻¹' openNeighborSet G C) :=
  fun _ hx _ hy hne ↦ ⟨hne, Or.inr ⟨C, hC, hx, hy⟩⟩

/-- When `U = Set.univ`, `torso G Set.univ` equals `G.induce Set.univ`. -/
theorem torso_univ (G : SimpleGraph V) : torso G Set.univ = G.induce Set.univ := by
  ext x y
  refine ⟨fun ⟨_, h⟩ ↦ h.elim id fun ⟨C, hC, _, _⟩ ↦ ?_, fun h ↦ induce_le_torso G Set.univ h⟩
  obtain ⟨c, hc⟩ := hC.nonempty
  exact absurd (hC.subset hc) (by simp)

end SeparatorsAndTorso

/-! ### 3. Triangulations, Potential Maximal Cliques, and `treewidthWRT` -/

section TriangulationsAndPMCs

variable {V I : Type*}

/-- `H` is a *triangulation* of `G` if `H` is a chordal supergraph of `G` on the same vertex type
(Section 2, `main.tex:315-317`). -/
def IsTriangulation (G H : SimpleGraph V) : Prop :=
  H.IsChordal ∧ G ≤ H

/-- Characterization of `IsTriangulation`. -/
theorem isTriangulation_iff {G H : SimpleGraph V} :
    IsTriangulation G H ↔ H.IsChordal ∧ G ≤ H := Iff.rfl

/-- Every triangulation is chordal. -/
theorem IsTriangulation.isChordal {G H : SimpleGraph V} (h : IsTriangulation G H) :
    H.IsChordal := h.1

/-- Every triangulation is a supergraph of `G`. -/
theorem IsTriangulation.le {G H : SimpleGraph V} (h : IsTriangulation G H) : G ≤ H := h.2

/-- The complete graph `⊤` is a triangulation of every graph `G`. -/
theorem isTriangulation_top (G : SimpleGraph V) : IsTriangulation G ⊤ :=
  ⟨isChordal_top, le_top⟩

/-- `H` is a *minimal triangulation* of `G` if `H` is an inclusion-minimal triangulation of `G`
(Section 2, `main.tex:317-319`). -/
def IsMinimalTriangulation (G H : SimpleGraph V) : Prop :=
  Minimal (IsTriangulation G) H

/-- Characterization of `IsMinimalTriangulation`. -/
theorem isMinimalTriangulation_iff {G H : SimpleGraph V} :
    IsMinimalTriangulation G H ↔
      IsTriangulation G H ∧ ∀ ⦃H' : SimpleGraph V⦄, IsTriangulation G H' → H' ≤ H → H = H' := by
  constructor
  · rintro ⟨hH, hmin⟩
    exact ⟨hH, fun H' hH' hle ↦ le_antisymm (hmin hH' hle) hle⟩
  · rintro ⟨hH, hmin⟩
    exact ⟨hH, fun H' hH' hle ↦ (hmin hH' hle).le⟩

/-- Every minimal triangulation is a triangulation. -/
theorem IsMinimalTriangulation.isTriangulation {G H : SimpleGraph V}
    (h : IsMinimalTriangulation G H) : IsTriangulation G H := h.prop

/-- Every minimal triangulation is chordal. -/
theorem IsMinimalTriangulation.isChordal {G H : SimpleGraph V}
    (h : IsMinimalTriangulation G H) : H.IsChordal := h.prop.1

/-- Every minimal triangulation contains `G`. -/
theorem IsMinimalTriangulation.le {G H : SimpleGraph V}
    (h : IsMinimalTriangulation G H) : G ≤ H := h.prop.2

/-- A vertex subset `X ⊆ V` is a *potential maximal clique* (PMC) of `G` if `X` is an
inclusion-maximal clique in some minimal triangulation of `G` (Section 1 & 2,
`main.tex:160-162, 320-322`). -/
def IsPotentialMaximalClique (G : SimpleGraph V) (X : Set V) : Prop :=
  ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧ Maximal H.IsClique X

/-- Characterization of `IsPotentialMaximalClique`. -/
theorem isPotentialMaximalClique_iff {G : SimpleGraph V} {X : Set V} :
    IsPotentialMaximalClique G X ↔
      ∃ H : SimpleGraph V, IsMinimalTriangulation G H ∧ Maximal H.IsClique X := Iff.rfl

/-- `Π(G)`: the set of all potential maximal cliques of `G` (Section 1 & 2, `main.tex:163, 323`). -/
def potentialMaximalCliques (G : SimpleGraph V) : Set (Set V) :=
  {X | IsPotentialMaximalClique G X}

/-- Membership characterization for `potentialMaximalCliques`. -/
@[simp]
theorem mem_potentialMaximalCliques_iff {G : SimpleGraph V} {X : Set V} :
    X ∈ potentialMaximalCliques G ↔ IsPotentialMaximalClique G X := Iff.rfl

/-- `Π_k(G)`: the set of all potential maximal cliques of `G` of cardinality at most `k`
(Section 2, `main.tex:324-325`). -/
def potentialMaximalCliquesLe (G : SimpleGraph V) (k : ℕ) : Set (Set V) :=
  {X | IsPotentialMaximalClique G X ∧ X.Finite ∧ X.ncard ≤ k}

/-- Membership characterization for `potentialMaximalCliquesLe`. -/
theorem mem_potentialMaximalCliquesLe_iff {G : SimpleGraph V} {k : ℕ} {X : Set V} :
    X ∈ potentialMaximalCliquesLe G k ↔ IsPotentialMaximalClique G X ∧ X.Finite ∧ X.ncard ≤ k :=
  Iff.rfl

/-- A bag family `B ⊆ 2^V` *admits* a tree-decomposition `(T, X)` of `G` if every bag `X t` belongs
to `B` (Section 1, `main.tex:154-156`). -/
def AdmitsTreeDecomposition (G : SimpleGraph V) (B : Set (Set V)) (T : SimpleGraph I)
    (X : I → Set V) : Prop :=
  G.IsTreeDecomposition T X ∧ ∀ t : I, X t ∈ B

/-- Characterization of `AdmitsTreeDecomposition`. -/
theorem admitsTreeDecomposition_iff {G : SimpleGraph V} {B : Set (Set V)} {T : SimpleGraph I}
    {X : I → Set V} :
    AdmitsTreeDecomposition G B T X ↔ G.IsTreeDecomposition T X ∧ ∀ t : I, X t ∈ B := Iff.rfl

/-- `B` admits a finite tree-decomposition of `G` of width at most `k`. -/
def AdmitsTreeDecompositionOfWidthLe (G : SimpleGraph V) (B : Set (Set V)) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
    G.IsTreeDecompositionOfWidthLe T X k ∧ ∀ t : Fin n, X t ∈ B

/-- Characterization of `AdmitsTreeDecompositionOfWidthLe`. -/
theorem admitsTreeDecompositionOfWidthLe_iff {G : SimpleGraph V} {B : Set (Set V)} {k : ℕ} :
    AdmitsTreeDecompositionOfWidthLe G B k ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
        G.IsTreeDecompositionOfWidthLe T X k ∧ ∀ t : Fin n, X t ∈ B := Iff.rfl

/-- Any width-`≤ k` tree-decomposition on `[Finite I]` whose bags belong to `B` witnesses
`AdmitsTreeDecompositionOfWidthLe G B k`. -/
theorem AdmitsTreeDecompositionOfWidthLe.of_finite [Finite I] {G : SimpleGraph V}
    {B : Set (Set V)} {T : SimpleGraph I} {X : I → Set V} {k : ℕ}
    (hW : G.IsTreeDecompositionOfWidthLe T X k) (hB : ∀ t : I, X t ∈ B) :
    AdmitsTreeDecompositionOfWidthLe G B k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let iso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  exact ⟨Fintype.card I, T.comap e, X ∘ e,
    ⟨hW.1.comap_treeIso iso, fun t ↦ hW.2 (e t)⟩, fun t ↦ hB (e t)⟩

/-- Width monotonicity of `AdmitsTreeDecompositionOfWidthLe`. -/
theorem AdmitsTreeDecompositionOfWidthLe.mono {G : SimpleGraph V} {B : Set (Set V)} {k m : ℕ}
    (h : AdmitsTreeDecompositionOfWidthLe G B k) (hkm : k ≤ m) :
    AdmitsTreeDecompositionOfWidthLe G B m := by
  rcases h with ⟨n, T, X, ⟨hTD, hbags⟩, hB⟩
  exact ⟨n, T, X, ⟨hTD, fun t ↦ ⟨(hbags t).1, (hbags t).2.trans (by omega)⟩⟩, hB⟩

/-- Bag-family monotonicity of `AdmitsTreeDecompositionOfWidthLe`. -/
theorem AdmitsTreeDecompositionOfWidthLe.mono_bags {G : SimpleGraph V} {B₁ B₂ : Set (Set V)} {k : ℕ}
    (h : AdmitsTreeDecompositionOfWidthLe G B₁ k) (hsub : B₁ ⊆ B₂) :
    AdmitsTreeDecompositionOfWidthLe G B₂ k := by
  rcases h with ⟨n, T, X, hW, hB⟩
  exact ⟨n, T, X, hW, fun t ↦ hsub (hB t)⟩

/-- If `B` admits a width-`≤ k` tree-decomposition of `G`, then `G.HasTreewidthLe k`. -/
theorem AdmitsTreeDecompositionOfWidthLe.hasTreewidthLe {G : SimpleGraph V} {B : Set (Set V)}
    {k : ℕ} (h : AdmitsTreeDecompositionOfWidthLe G B k) : G.HasTreewidthLe k := by
  rcases h with ⟨n, T, X, hW, -⟩
  exact ⟨n, T, X, hW⟩

/-- `tw_B(G)`: the treewidth of `G` with respect to bag family `B`, valued in `ℕ∞` (`⊤` when `B`
admits no finite tree-decomposition of `G`; Section 1, `main.tex:157-160`). -/
noncomputable def treewidthWRT (G : SimpleGraph V) (B : Set (Set V)) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = m ∧ AdmitsTreeDecompositionOfWidthLe G B m}

/-- `treewidthWRT G B ≤ k` if and only if `B` admits a width-`≤ k` tree-decomposition of `G`. -/
theorem treewidthWRT_le_coe_iff {G : SimpleGraph V} {B : Set (Set V)} {k : ℕ} :
    treewidthWRT G B ≤ k ↔ AdmitsTreeDecompositionOfWidthLe G B k := by
  let S : Set ℕ∞ := {x : ℕ∞ | ∃ m : ℕ, x = m ∧ AdmitsTreeDecompositionOfWidthLe G B m}
  change sInf S ≤ k ↔ AdmitsTreeDecompositionOfWidthLe G B k
  constructor
  · intro hle
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, sInf_empty] at hle
      exact absurd hle (by simp)
    have hmem : sInf S ∈ S := csInf_mem hne
    rcases hmem with ⟨m, hm_eq, hm_adm⟩
    have hmk : m ≤ k := by
      rw [hm_eq] at hle
      exact Nat.cast_le.mp hle
    exact hm_adm.mono hmk
  · intro hk
    exact sInf_le ⟨k, rfl, hk⟩

/-- `treewidthWRT G B = ⊤` if and only if `B` admits no finite tree-decomposition of `G`. -/
theorem treewidthWRT_eq_top_iff {G : SimpleGraph V} {B : Set (Set V)} :
    treewidthWRT G B = ⊤ ↔ ∀ k : ℕ, ¬ AdmitsTreeDecompositionOfWidthLe G B k := by
  constructor
  · intro htop k hk
    have hle : treewidthWRT G B ≤ k := treewidthWRT_le_coe_iff.mpr hk
    rw [htop] at hle
    exact absurd hle (by simp)
  · intro hnone
    have hempty : {x : ℕ∞ | ∃ m : ℕ, x = m ∧ AdmitsTreeDecompositionOfWidthLe G B m} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro m _ hm
      exact hnone m hm
    rw [treewidthWRT, hempty, sInf_empty]

/-- For every finite graph `G` and bag family `B`, `G.treewidth ≤ treewidthWRT G B`. -/
theorem coe_treewidth_le_treewidthWRT [Finite V] (G : SimpleGraph V) (B : Set (Set V)) :
    (G.treewidth : ℕ∞) ≤ treewidthWRT G B := by
  refine le_sInf ?_
  rintro x ⟨m, rfl, hm⟩
  exact Nat.cast_le.mpr (treewidth_le_iff.mpr hm.hasTreewidthLe)

/-- Antitonicity of `treewidthWRT` in the bag family: enlarging `B` can only reduce `tw_B(G)`. -/
@[gcongr]
theorem treewidthWRT_anti {G : SimpleGraph V} {B₁ B₂ : Set (Set V)} (hsub : B₁ ⊆ B₂) :
    treewidthWRT G B₂ ≤ treewidthWRT G B₁ := by
  refine sInf_le_sInf ?_
  rintro x ⟨m, rfl, hm⟩
  exact ⟨m, rfl, hm.mono_bags hsub⟩

end TriangulationsAndPMCs

/-! ### 4. Forest Contractions, Contraction Lattice, Critical Fills, and `ncs` -/

section ContractionsAndFills

variable {V : Type*}

/-- Canonical projection `V → Quotient F.reachableSetoid` sending each vertex of `G` to its
connected component in `F` (Section 2 & 4, `main.tex:363-367, 666-667`). -/
def contractProjF (F : SimpleGraph V) : V → Quotient F.reachableSetoid :=
  Quotient.mk F.reachableSetoid

/-- `contractProjF F v` equals `Quotient.mk F.reachableSetoid v`. -/
theorem contractProjF_eq_mk (F : SimpleGraph V) (v : V) :
    contractProjF F v = Quotient.mk F.reachableSetoid v := by rfl

/-- Two vertices contract to the same vertex of `G / F` iff they are reachable in `F`. -/
theorem contractProjF_eq_iff {F : SimpleGraph V} {x y : V} :
    contractProjF F x = contractProjF F y ↔ F.Reachable x y :=
  Quotient.eq

/-- The contraction `G / F` of `G` by a subgraph/forest `F` on `V`: its vertices are the connected
components of `F` (`Quotient F.reachableSetoid`) and two distinct components are adjacent iff some
edge of `G` connects a vertex in one to a vertex in the other (Section 2, `main.tex:362-367`). -/
def contractForest (G F : SimpleGraph V) : SimpleGraph (Quotient F.reachableSetoid) :=
  G.quotientGraph F.reachableSetoid

/-- `contractForest G F` equals `G.quotientGraph F.reachableSetoid`. -/
theorem contractForest_eq_quotientGraph (G F : SimpleGraph V) :
    contractForest G F = G.quotientGraph F.reachableSetoid := by rfl

/-- Adjacency characterization for `contractForest G F`. -/
theorem contractForest_adj_iff {G F : SimpleGraph V} {c₁ c₂ : Quotient F.reachableSetoid} :
    (contractForest G F).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧ contractProjF F x = c₁ ∧ contractProjF F y = c₂ := Iff.rfl

/-- Spanning-subgraph monotonicity of `contractForest` in `G`. -/
theorem contractForest_mono_left {G₁ G₂ F : SimpleGraph V} (hle : G₁ ≤ G₂) :
    contractForest G₁ F ≤ contractForest G₂ F :=
  fun _ _ ⟨hne, x, y, hxy, hx, hy⟩ ↦ ⟨hne, x, y, hle hxy, hx, hy⟩

/-- The contraction-lattice graph `H_A := G / (F \ A)` for an edge subset `A ⊆ E(F)`
(Section 4.1, `main.tex:585-586`). -/
abbrev latticeGraph (G F : SimpleGraph V) (A : Set (Sym2 V)) :
    SimpleGraph (Quotient (F.deleteEdges A).reachableSetoid) :=
  contractForest G (F.deleteEdges A)

/-- An element `H_A` (`A ⊆ E(F)`) of the contraction lattice `Λ(G, F)` is *lifted* if
`tw(H_A) > tw(G / F)` (Section 4.1, `main.tex:596`). -/
def IsLifted [Finite V] (G F : SimpleGraph V) (A : Set (Sym2 V)) : Prop :=
  (contractForest G F).treewidth < (latticeGraph G F A).treewidth

/-- An element `H_A` of the contraction lattice `Λ(G, F)` is *unlifted* if it is not lifted
(Section 4.1, `main.tex:596-597`). -/
def IsUnlifted [Finite V] (G F : SimpleGraph V) (A : Set (Sym2 V)) : Prop :=
  ¬ IsLifted G F A

/-- Characterization of `IsLifted`. -/
theorem isLifted_iff [Finite V] {G F : SimpleGraph V} {A : Set (Sym2 V)} :
    IsLifted G F A ↔ (contractForest G F).treewidth < (latticeGraph G F A).treewidth := Iff.rfl

/-- Characterization of `IsUnlifted`. -/
theorem isUnlifted_iff [Finite V] {G F : SimpleGraph V} {A : Set (Sym2 V)} :
    IsUnlifted G F A ↔ (latticeGraph G F A).treewidth ≤ (contractForest G F).treewidth :=
  Nat.not_lt

/-- `ML(G, F)`: the set of inclusion-minimal subsets `A ⊆ E(F)` such that `H_A` is lifted
(Section 4.1, `main.tex:597-598`). -/
def minimalLifted [Finite V] (G F : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {A | Minimal (fun B : Set (Sym2 V) ↦ B ⊆ F.edgeSet ∧ IsLifted G F B) A}

/-- Membership characterization for `minimalLifted`. -/
theorem mem_minimalLifted_iff [Finite V] {G F : SimpleGraph V} {A : Set (Sym2 V)} :
    A ∈ minimalLifted G F ↔ Minimal (fun B : Set (Sym2 V) ↦ B ⊆ F.edgeSet ∧ IsLifted G F B) A :=
  Iff.rfl

/-- An unlifted element `A ⊆ E(F)` is *covered* (`H_A ∈ COV(G, F)`) if there is some
`B ∈ ML(G, F)` with `A ⊂ B` (Section 4.1, `main.tex:599-602`). -/
def IsCovered [Finite V] (G F : SimpleGraph V) (A : Set (Sym2 V)) : Prop :=
  A ⊆ F.edgeSet ∧ IsUnlifted G F A ∧ ∃ B ∈ minimalLifted G F, A ⊂ B

/-- Characterization of `IsCovered`. -/
theorem isCovered_iff [Finite V] {G F : SimpleGraph V} {A : Set (Sym2 V)} :
    IsCovered G F A ↔ A ⊆ F.edgeSet ∧ IsUnlifted G F A ∧ ∃ B ∈ minimalLifted G F, A ⊂ B :=
  Iff.rfl

/-- For an unlifted `A ⊆ E(F)`, a subset `S ⊆ A` is an *excess* in `A` if `A \ S` is covered
(Section 4.1, `main.tex:611-613`). -/
def IsExcess [Finite V] (G F : SimpleGraph V) (A S : Set (Sym2 V)) : Prop :=
  A ⊆ F.edgeSet ∧ IsUnlifted G F A ∧ S ⊆ A ∧ IsCovered G F (A \ S)

/-- Characterization of `IsExcess`. -/
theorem isExcess_iff [Finite V] {G F : SimpleGraph V} {A S : Set (Sym2 V)} :
    IsExcess G F A S ↔ A ⊆ F.edgeSet ∧ IsUnlifted G F A ∧ S ⊆ A ∧ IsCovered G F (A \ S) :=
  Iff.rfl

/-- A pair `{u, v}` of distinct non-adjacent vertices of `G` is a *fill* of `G`
(Section 4.2, `main.tex:619-620`). -/
def IsFill (G : SimpleGraph V) (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v

/-- Characterization of `IsFill`. -/
theorem isFill_iff {G : SimpleGraph V} {u v : V} :
    IsFill G u v ↔ u ≠ v ∧ ¬ G.Adj u v := Iff.rfl

/-- Symmetry of `IsFill`. -/
theorem IsFill.symm {G : SimpleGraph V} {u v : V} (h : IsFill G u v) : IsFill G v u :=
  ⟨h.1.symm, fun hadj ↦ h.2 hadj.symm⟩

/-- `G + {u, v}`: the graph obtained from `G` by adding the edge `{u, v}`
(Section 4.2, `main.tex:620-621`). -/
def addFill (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.edge u v

/-- `G` is a spanning subgraph of `addFill G u v`. -/
theorem le_addFill (G : SimpleGraph V) (u v : V) : G ≤ addFill G u v :=
  le_sup_left

/-- Adjacency characterization for `addFill G u v`. -/
theorem addFill_adj_iff {G : SimpleGraph V} {u v x y : V} :
    (addFill G u v).Adj x y ↔ G.Adj x y ∨ ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
  simp only [addFill, sup_adj, edge_adj]

/-- Symmetry of `addFill` in its two vertex arguments. -/
theorem addFill_comm (G : SimpleGraph V) (u v : V) : addFill G u v = addFill G v u := by
  rw [addFill, addFill, edge_comm]

/-- For distinct `u ≠ v`, `u` and `v` are adjacent in `addFill G u v`. -/
theorem adj_addFill_self (G : SimpleGraph V) {u v : V} (hne : u ≠ v) :
    (addFill G u v).Adj u v :=
  addFill_adj_iff.mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)

/-- A fill `{u, v}` of `G` is *critical for `F`* if `tw((G + {u, v}) / F) > tw(G / F)`
(Section 4.2, `main.tex:622-623`). -/
def IsCriticalFill [Finite V] (G F : SimpleGraph V) (u v : V) : Prop :=
  IsFill G u v ∧ (contractForest G F).treewidth < (contractForest (addFill G u v) F).treewidth

/-- Characterization of `IsCriticalFill`. -/
theorem isCriticalFill_iff [Finite V] {G F : SimpleGraph V} {u v : V} :
    IsCriticalFill G F u v ↔
      IsFill G u v ∧
        (contractForest G F).treewidth < (contractForest (addFill G u v) F).treewidth := Iff.rfl

/-- Symmetry of `IsCriticalFill`. -/
theorem IsCriticalFill.symm [Finite V] {G F : SimpleGraph V} {u v : V}
    (h : IsCriticalFill G F u v) : IsCriticalFill G F v u := by
  refine ⟨h.1.symm, ?_⟩
  rw [addFill_comm]
  exact h.2

/-- A subset `S` of `V(H_A)` *crosses* `{u, v}` if the contracted images `u_A` and `v_A` belong
to distinct connected components of `H_A \ S`, equivalently `H_A.IsVertexSep u_A v_A S`
(Section 4.3, `main.tex:666-669`). -/
def CrossesFill (G F : SimpleGraph V) (A : Set (Sym2 V)) (u v : V)
    (S : Set (Quotient (F.deleteEdges A).reachableSetoid)) : Prop :=
  (latticeGraph G F A).IsVertexSep
    (contractProjF (F.deleteEdges A) u) (contractProjF (F.deleteEdges A) v) S

/-- Characterization of `CrossesFill`. -/
theorem crossesFill_iff {G F : SimpleGraph V} {A : Set (Sym2 V)} {u v : V}
    {S : Set (Quotient (F.deleteEdges A).reachableSetoid)} :
    CrossesFill G F A u v S ↔
      (latticeGraph G F A).IsVertexSep
        (contractProjF (F.deleteEdges A) u) (contractProjF (F.deleteEdges A) v) S := Iff.rfl

/-- Characterization of `CrossesFill` via non-reachability in `H_A \ S`. -/
theorem crossesFill_iff_not_reachable {G F : SimpleGraph V} {A : Set (Sym2 V)} {u v : V}
    {S : Set (Quotient (F.deleteEdges A).reachableSetoid)} :
    CrossesFill G F A u v S ↔
      ∃ (hu : contractProjF (F.deleteEdges A) u ∉ S)
        (hv : contractProjF (F.deleteEdges A) v ∉ S),
        ¬ ((latticeGraph G F A).induce Sᶜ).Reachable
            ⟨contractProjF (F.deleteEdges A) u, hu⟩
            ⟨contractProjF (F.deleteEdges A) v, hv⟩ :=
  isVertexSep_iff_not_reachable_induce_compl

/-- The set of minimal separators of `H_A = G / (F \ A)` that are safe for width `k` and cross
`{u, v}` (Section 4.3, `main.tex:670-672`). -/
def crossingSafeMinSeps (G F : SimpleGraph V) (A : Set (Sym2 V)) (u v : V) (k : ℕ) :
    Set (Set (Quotient (F.deleteEdges A).reachableSetoid)) :=
  {S | IsMinimalSep (latticeGraph G F A) S ∧
    IsSafeSeparatorForWidth (latticeGraph G F A) S k ∧
    CrossesFill G F A u v S}

/-- Membership characterization for `crossingSafeMinSeps`. -/
theorem mem_crossingSafeMinSeps_iff {G F : SimpleGraph V} {A : Set (Sym2 V)} {u v : V} {k : ℕ}
    {S : Set (Quotient (F.deleteEdges A).reachableSetoid)} :
    S ∈ crossingSafeMinSeps G F A u v k ↔
      IsMinimalSep (latticeGraph G F A) S ∧
      IsSafeSeparatorForWidth (latticeGraph G F A) S k ∧
      CrossesFill G F A u v S := Iff.rfl

/-- `ncs_k(A, {u, v})`: the cardinality of `crossingSafeMinSeps G F A u v k`
(Section 4.3, `main.tex:670-672`). -/
noncomputable def ncs (G F : SimpleGraph V) (A : Set (Sym2 V)) (u v : V) (k : ℕ) : ℕ :=
  (crossingSafeMinSeps G F A u v k).ncard

/-- For finite `V`, `0 < ncs G F A u v k` iff there exists a minimal separator of `H_A` that is
safe for width `k` and crosses `{u, v}`. -/
theorem ncs_pos_iff [Finite V] {G F : SimpleGraph V} {A : Set (Sym2 V)} {u v : V} {k : ℕ} :
    0 < ncs G F A u v k ↔ (crossingSafeMinSeps G F A u v k).Nonempty :=
  Set.ncard_pos (Set.toFinite _)

/-- For finite `V`, `ncs G F A u v k = 0` iff no minimal separator of `H_A` is safe for width `k`
and crosses `{u, v}`. -/
theorem ncs_eq_zero_iff [Finite V] {G F : SimpleGraph V} {A : Set (Sym2 V)} {u v : V} {k : ℕ} :
    ncs G F A u v k = 0 ↔ crossingSafeMinSeps G F A u v k = ∅ :=
  Set.ncard_eq_zero (Set.toFinite _)

end ContractionsAndFills

end Papers.arxiv_2202_07793
