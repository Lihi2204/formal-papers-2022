module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hortensia Galeana-Sánchez, Felipe
   Hernández-Lorenzana, Rocío Sánchez-López, "Cycles of length 3 and 4 in edge-colored complete
   graphs with restrictions in the color transitions", arXiv:2207.01699,
   https://arxiv.org/abs/2207.01699. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.Digraph.Tournament
public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.ProperWalk
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Basic.Real.Basic

/-!
# Foundations of $H$-Colored Graphs, Kotzig's Auxiliary Graph, and $H$-Dependence

This module formalizes the foundational definitions, structural observations, and tournament-based
$H$-dependence machinery from Sections 1–3 and the final subsection of Section 4 of
Hortensia Galeana-Sánchez, Felipe Hernández-Lorenzana, and Rocío Sánchez-López,
*"Cycles of length 3 and 4 in edge-colored complete graphs with restrictions in the color
transitions"* (`arXiv:2207.01699`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2207.01699».kotzigGraph`, `Papers.«arxiv-2207.01699».kotzigNeighborGraph`,
  `Papers.«arxiv-2207.01699».kotzigGraphIsoNeighbor`: Kotzig's auxiliary graph $G_x$ and neighbor
  presentation on $N_G(x)$.
- `Papers.«arxiv-2207.01699».IsCompleteKPartite`, `Papers.«arxiv-2207.01699».completePartiteParts`,
  `Papers.«arxiv-2207.01699».completePartiteNumber`,
  `Papers.«arxiv-2207.01699».inducedPartiteNumber`: complete $k$-partite graphs, part-counting
  invariants $k_x$ and $l_x^D$, and induced-subgraph restriction formulas.
- `Papers.«arxiv-2207.01699».IsHWalk`, `Papers.«arxiv-2207.01699».IsHPath`,
  `Papers.«arxiv-2207.01699».IsHCycle`, `Papers.«arxiv-2207.01699».IsHPancyclic`,
  `Papers.«arxiv-2207.01699».IsHVertexPancyclic`: $H$-walks, $H$-paths, $H$-cycles, and
  $H$-(vertex-)pancyclicity.
- `Papers.«arxiv-2207.01699».IsWalkObstructionAt`, `Papers.«arxiv-2207.01699».IsTwoStepObstruction`,
  `Papers.«arxiv-2207.01699».IsCycleObstructionAt`,
  `Papers.«arxiv-2207.01699».cycleObstructionCount`: color-transition obstructions, 3- and 4-cycle
  builders, and `obs_equiv_tfae` / `obs_equiv4_tfae`.
- `Papers.«arxiv-2207.01699».tournament_card_sub_one_div_two_le_maxOutDegree`,
  `Papers.«arxiv-2207.01699».HasHDependence`, `Papers.«arxiv-2207.01699».HasHDependence.subset`,
  `Papers.«arxiv-2207.01699».exists_inducedPartiteNumber_le_of_hasHDependence`: tournament
  max-outdegree bound and $H$-dependence bound $l_a^D \le (m + 1)/2$.
- `Papers.«arxiv-2207.01699».isSymmetric_toDigraph_top`,
  `Papers.«arxiv-2207.01699».isLoopless_toDigraph_top`,
  `Papers.«arxiv-2207.01699».kotzigGraph_toDigraph_top_isCompleteMultipartite`,
  `Papers.«arxiv-2207.01699».completePartiteNumber_kotzigGraph_toDigraph_top`,
  `Papers.«arxiv-2207.01699».isHCycle_toDigraph_top_iff`: specialization to $H = K_C$
  (`isSymmetric_toDigraph_top`, `isLoopless_toDigraph_top`) and
  properly colored walks/cycles.

## Source correspondence

- Section 1 (`kotzigGraph`, `IsHWalk`, `IsHPath`, `IsHCycle`, `IsHPancyclic`,
  `IsHVertexPancyclic`, `obs_equiv_tfae`, `obs_equiv4_tfae`,
  `tournament_card_sub_one_div_two_le_maxOutDegree`).
- Section 2 (`IsCompleteKPartite`, `completePartiteParts`, `completePartiteNumber`).
- Section 3 (`kotzigGraph_induce_isCompleteMultipartite`, `completePartiteParts_kotzigGraph_induce`,
  `inducedPartiteNumber`, `HasHDependence`, `HasHDependence.subset`,
  `exists_inducedPartiteNumber_le_one_of_hasHDependence`,
  `exists_inducedPartiteNumber_le_of_hasHDependence`).
- Section 4 (`colorDegree_eq_ncard_image_incidenceSet`,
  `isSymmetric_toDigraph_top`, `isLoopless_toDigraph_top`,
  `kotzigGraph_toDigraph_top_isCompleteMultipartite`,
  `completePartiteNumber_kotzigGraph_toDigraph_top`, `isHCycle_toDigraph_top_iff`,
  `cycleObstructionCount_toDigraph_top_ne_two_of_length_three`,
  `cycleObstructionCount_toDigraph_top_ne_three_of_length_four`).
-/

@[expose] public section

namespace Papers.arxiv_2207_01699

open SimpleGraph Finset

/-! ### 1. Kotzig's Auxiliary Graph -/
section KotzigGraph
variable {V C : Type*}
/-- The bidirected digraph of `(⊤ : SimpleGraph C)` is symmetric and loopless, modeling $K_C$. -/
theorem isSymmetric_toDigraph_top : ((⊤ : SimpleGraph C).toDigraph).IsSymmetric :=
  SimpleGraph.isSymmetric_toDigraph ⊤
/-- The bidirected digraph of `(⊤ : SimpleGraph C)` has no self-loops. -/
theorem isLoopless_toDigraph_top : ((⊤ : SimpleGraph C).toDigraph).IsLoopless :=
  SimpleGraph.isLoopless_toDigraph ⊤
/-- **Kotzig's auxiliary graph** $G_x$ at $x \in V$ for `(G, c)` and transition digraph `H` on
`G.incidenceSet x`: distinct incident edges are adjacent when their colors are `H`-adjacent. -/
def kotzigGraph (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) (x : V) :
    SimpleGraph (G.incidenceSet x) :=
  SimpleGraph.fromRel fun a b ↦
    H.Adj (c ⟨a.1, G.incidenceSet_subset x a.2⟩) (c ⟨b.1, G.incidenceSet_subset x b.2⟩)
lemma kotzigGraph_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) (x : V) :
    kotzigGraph H c x = SimpleGraph.fromRel fun a b ↦
      H.Adj (c ⟨a.1, G.incidenceSet_subset x a.2⟩) (c ⟨b.1, G.incidenceSet_subset x b.2⟩) := rfl
/-- Adjacency in `kotzigGraph H c x` when `H` is symmetric. -/
@[simp, grind =] theorem kotzigGraph_adj {H : Digraph C} (hH : H.IsSymmetric) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) (x : V) (a b : G.incidenceSet x) :
    (kotzigGraph H c x).Adj a b ↔
      a ≠ b ∧ H.Adj (c ⟨a.1, G.incidenceSet_subset x a.2⟩)
        (c ⟨b.1, G.incidenceSet_subset x b.2⟩) := by
  simp only [kotzigGraph, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id (@hH _ _), .inl⟩
/-- **Neighbor-set presentation of Kotzig's auxiliary graph** on `G.neighborSet x`. -/
def kotzigNeighborGraph (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) (x : V) :
    SimpleGraph (G.neighborSet x) :=
  SimpleGraph.fromRel fun u v ↦ H.Adj (c.get x u.1 u.2) (c.get x v.1 v.2)
lemma kotzigNeighborGraph_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) (x : V) :
    kotzigNeighborGraph H c x =
      SimpleGraph.fromRel fun u v ↦ H.Adj (c.get x u.1 u.2) (c.get x v.1 v.2) := rfl
@[simp, grind =] theorem kotzigNeighborGraph_adj {H : Digraph C} (hH : H.IsSymmetric)
    {G : SimpleGraph V} (c : G.EdgeLabeling C) (x : V) (u v : G.neighborSet x) :
    (kotzigNeighborGraph H c x).Adj u v ↔ u ≠ v ∧ H.Adj (c.get x u.1 u.2) (c.get x v.1 v.2) := by
  simp only [kotzigNeighborGraph, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.elim id (@hH _ _), .inl⟩
/-- Canonical graph isomorphism between `kotzigGraph H c x` and `kotzigNeighborGraph H c x`. -/
noncomputable def kotzigGraphIsoNeighbor (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) (x : V) : kotzigGraph H c x ≃g kotzigNeighborGraph H c x := by
  classical
  refine { toEquiv := G.incidenceSetEquivNeighborSet x, map_rel_iff' := @fun a b ↦ ?_ }
  let e := G.incidenceSetEquivNeighborSet x
  change e a ≠ e b ∧ (H.Adj (c ⟨s(x, (e a).1), (e a).2⟩) (c ⟨s(x, (e b).1), (e b).2⟩) ∨
      H.Adj (c ⟨s(x, (e b).1), (e b).2⟩) (c ⟨s(x, (e a).1), (e a).2⟩)) ↔
    a ≠ b ∧ (H.Adj (c ⟨a.1, G.incidenceSet_subset x a.2⟩) (c ⟨b.1, G.incidenceSet_subset x b.2⟩) ∨
      H.Adj (c ⟨b.1, G.incidenceSet_subset x b.2⟩) (c ⟨a.1, G.incidenceSet_subset x a.2⟩))
  have ha' : (⟨s(x, (e a).1), (e a).2⟩ : G.edgeSet) = ⟨a.1, G.incidenceSet_subset x a.2⟩ :=
    Subtype.ext (Sym2.other_spec' a.2.2)
  have hb' : (⟨s(x, (e b).1), (e b).2⟩ : G.edgeSet) = ⟨b.1, G.incidenceSet_subset x b.2⟩ :=
    Subtype.ext (Sym2.other_spec' b.2.2)
  rw [e.injective.ne_iff, ha', hb']
@[simp, grind =] theorem kotzigGraphIsoNeighbor_symm_apply (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) (x : V) (u : G.neighborSet x) :
    (kotzigGraphIsoNeighbor H c x).symm u = ⟨s(x, u.1), G.mem_incidence_iff_neighbor.mpr u.2⟩ := by
  classical
  rfl
/-- Canonical graph embedding from the Kotzig graph of `G.induce S` at `x : S` into $G_x$. -/
def kotzigGraphInduceEmbedding (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    (S : Set V) (x : S) :
    kotzigGraph H (c.pullback (Embedding.induce S).toHom) x ↪g kotzigGraph H c x.1 where
  toFun e :=
    ⟨((Embedding.induce S).toHom.mapEdgeSet ⟨e.1, (G.induce S).incidenceSet_subset x e.2⟩).1, by
      rcases e with ⟨e, he_edge, hx_mem⟩; induction e using Sym2.ind with | _ u v =>
      refine ⟨(Embedding.induce S).map_adj_iff.mpr he_edge, ?_⟩
      rcases Sym2.mem_iff.mp hx_mem with rfl | rfl
      exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]⟩
  inj' := by
    rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp heq))
  map_rel_iff' := by
    rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    simp only [kotzigGraph, SimpleGraph.fromRel_adj, ne_eq, Subtype.mk.injEq,
      EdgeLabeling.pullback_apply]
    refine and_congr_left fun _ ↦ not_iff_not.mpr ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; rfl⟩
    exact Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp heq)
/-- Under a constant coloring with a loopless color `c₀`, `kotzigGraph` is edgeless (`⊥`). -/
theorem kotzigGraph_const_eq_bot_of_not_adj_self {H : Digraph C} {c₀ : C} (hc₀ : ¬ H.Adj c₀ c₀)
    (G : SimpleGraph V) (x : V) : kotzigGraph H (fun _ : G.edgeSet ↦ c₀) x = ⊥ := by
  ext a b; simp [kotzigGraph, hc₀]
end KotzigGraph

/-! ### 2. Complete $k$-Partite Graphs and Partitions -/
section CompleteKPartite
variable {α β : Type*}
/-- A simple graph `Γ` on `α` is **complete `k`-partite** if `Set.univ` admits a partition into `k`
nonempty pairwise-disjoint subsets `P : Fin k → Set α` with adjacency iff parts differ. -/
def IsCompleteKPartite (Γ : SimpleGraph α) (k : ℕ) : Prop :=
  ∃ P : Fin k → Set α, (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = Set.univ ∧
    ∀ ⦃i j : Fin k⦄, ∀ ⦃x : α⦄, x ∈ P i → ∀ ⦃y : α⦄, y ∈ P j → (Γ.Adj x y ↔ i ≠ j)
lemma isCompleteKPartite_def (Γ : SimpleGraph α) (k : ℕ) :
    IsCompleteKPartite Γ k = ∃ P : Fin k → Set α, (∀ i, (P i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧ (⋃ i, P i) = Set.univ ∧
      ∀ ⦃i j : Fin k⦄, ∀ ⦃x : α⦄, x ∈ P i → ∀ ⦃y : α⦄, y ∈ P j → (Γ.Adj x y ↔ i ≠ j) := rfl
/-- Every fiber `P i` of a complete `k`-partite partition witness is an independent set of `Γ`. -/
theorem isIndepSet_of_isCompleteKPartite_witness {Γ : SimpleGraph α} {k : ℕ} {P : Fin k → Set α}
    (hadj : ∀ ⦃i j : Fin k⦄, ∀ ⦃x : α⦄, x ∈ P i → ∀ ⦃y : α⦄, y ∈ P j → (Γ.Adj x y ↔ i ≠ j))
    (i : Fin k) : Γ.IsIndepSet (P i) :=
  fun _ hx _ hy _ hadj' ↦ (hadj hx hy).mp hadj' rfl
/-- Every complete `k`-partite graph is complete multipartite. -/
theorem IsCompleteKPartite.isCompleteMultipartite {Γ : SimpleGraph α} {k : ℕ}
    (h : IsCompleteKPartite Γ k) : Γ.IsCompleteMultipartite := by
  obtain ⟨P, -, -, huniv, hadj⟩ := h; refine ⟨fun x y z hxy hyz ↦ ?_⟩
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ x)
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ y)
  obtain ⟨l, hzl⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ z)
  have hij : i = j := by by_contra hne; exact hxy ((hadj hxi hyj).mpr hne)
  have hjl : j = l := by by_contra hne; exact hyz ((hadj hyj hzl).mpr hne)
  exact fun hxz ↦ (hadj hxi hzl).mp hxz (hij.trans hjl)
/-- Two vertices lie in the same non-adjacency class of `Γ` when `¬ Γ.Adj x y`. -/
def SamePart (Γ : SimpleGraph α) (x y : α) : Prop := ¬ Γ.Adj x y
@[simp, grind =] lemma samePart_iff {Γ : SimpleGraph α} {x y : α} : SamePart Γ x y ↔ ¬ Γ.Adj x y :=
  Iff.rfl
/-- Every vertex of `Γ` lies in the same non-adjacency class as itself. -/
theorem samePart_refl (Γ : SimpleGraph α) (x : α) : SamePart Γ x x := Γ.loopless.irrefl x
/-- Symmetry of `SamePart Γ`. -/
theorem SamePart.symm {Γ : SimpleGraph α} {x y : α} (h : SamePart Γ x y) : SamePart Γ y x :=
  fun hyx ↦ h hyx.symm
/-- Transitivity of `SamePart Γ` when `Γ` is complete multipartite. -/
theorem SamePart.trans {Γ : SimpleGraph α} (hΓ : Γ.IsCompleteMultipartite) {x y z : α}
    (hxy : SamePart Γ x y) (hyz : SamePart Γ y z) : SamePart Γ x z := hΓ.trans x y z hxy hyz
/-- The set of non-adjacency equivalence classes (parts) of `Γ`. -/
def completePartiteParts (Γ : SimpleGraph α) : Set (Set α) :=
  {S : Set α | ∃ x : α, S = {y : α | ¬ Γ.Adj x y}}
lemma completePartiteParts_def (Γ : SimpleGraph α) :
    completePartiteParts Γ = {S : Set α | ∃ x : α, S = {y : α | ¬ Γ.Adj x y}} := rfl
@[simp, grind =] theorem mem_completePartiteParts_iff {Γ : SimpleGraph α} {S : Set α} :
    S ∈ completePartiteParts Γ ↔ ∃ x : α, S = {y : α | ¬ Γ.Adj x y} := Iff.rfl
/-- Canonical bijection between `Quotient h.setoid` and `completePartiteParts Γ`. -/
noncomputable def quotientSetoidEquivCompletePartiteParts {Γ : SimpleGraph α}
    (h : Γ.IsCompleteMultipartite) : Quotient h.setoid ≃ completePartiteParts Γ where
  toFun := Quotient.lift (fun x ↦ ⟨{y : α | ¬ Γ.Adj x y}, x, rfl⟩) fun x₁ x₂ hx ↦
    Subtype.ext <| Set.ext fun y ↦
      ⟨fun h₁ ↦ h.trans x₂ x₁ y (fun h₂₁ ↦ hx h₂₁.symm) h₁, fun h₂ ↦ h.trans x₁ x₂ y hx h₂⟩
  invFun S := Quotient.mk h.setoid S.2.choose
  left_inv q := by
    induction q using Quotient.ind with | _ x =>
    apply Quotient.sound
    let hmem : ({y : α | ¬ Γ.Adj x y} : Set α) ∈ completePartiteParts Γ := ⟨x, rfl⟩
    have hx_mem : x ∈ ({y : α | ¬ Γ.Adj x y} : Set α) := Γ.loopless.irrefl x
    rwa [hmem.choose_spec] at hx_mem
  right_inv := fun ⟨_, hS⟩ ↦ Subtype.ext hS.choose_spec.symm
/-- The number of parts $k_\Gamma$ of a complete multipartite graph `Γ`. -/
noncomputable def completePartiteNumber (Γ : SimpleGraph α) : ℕ := (completePartiteParts Γ).ncard
lemma completePartiteNumber_def (Γ : SimpleGraph α) :
    completePartiteNumber Γ = (completePartiteParts Γ).ncard := rfl
/-- For a complete multipartite graph `Γ`, `completePartiteNumber Γ` equals `Nat.card` of its
non-adjacency quotient `Quotient h.setoid`. -/
theorem completePartiteNumber_eq_natCard_of_isCompleteMultipartite {Γ : SimpleGraph α}
    (h : Γ.IsCompleteMultipartite) : completePartiteNumber Γ = Nat.card (Quotient h.setoid) := by
  rw [completePartiteNumber_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (quotientSetoidEquivCompletePartiteParts h).symm
/-- Equivalence between `IsCompleteKPartite Γ k` and `Γ.IsCompleteMultipartite` with `k` parts. -/
theorem isCompleteKPartite_iff_isCompleteMultipartite [Finite α] {Γ : SimpleGraph α} {k : ℕ} :
    IsCompleteKPartite Γ k ↔
      ∃ h : Γ.IsCompleteMultipartite, Nat.card (Quotient h.setoid) = k := by
  constructor
  · intro hk; have h := hk.isCompleteMultipartite; refine ⟨h, ?_⟩
    obtain ⟨P, hne, -, huniv, hadj⟩ := hk
    let f : Fin k → Quotient h.setoid := fun i ↦ Quotient.mk h.setoid (hne i).some
    have hbij : Function.Bijective f := ⟨fun i j hij ↦ by
        have hrel : ¬ Γ.Adj (hne i).some (hne j).some := Quotient.exact hij
        by_contra hne_ij; exact hrel ((hadj (hne i).some_mem (hne j).some_mem).mpr hne_ij),
      fun q ↦ by
        induction q using Quotient.ind with | _ x =>
        obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (huniv.symm ▸ Set.mem_univ x)
        exact ⟨i, Quotient.sound fun hadj' ↦ (hadj (hne i).some_mem hxi).mp hadj' rfl⟩⟩
    have := Fintype.ofFinite α
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro ⟨h, hcard⟩
    have := Fintype.ofFinite α
    have _ : Finite (Quotient h.setoid) :=
      Finite.of_surjective (Quotient.mk h.setoid) Quotient.mk_surjective
    have _ := Fintype.ofFinite (Quotient h.setoid)
    let e : Fin k ≃ Quotient h.setoid :=
      (Fintype.equivFinOfCardEq (by rwa [← Nat.card_eq_fintype_card])).symm
    let P : Fin k → Set α := fun i ↦ {x : α | Quotient.mk h.setoid x = e i}
    refine ⟨P, fun i ↦ let ⟨x, hx⟩ := Quotient.exists_rep (e i); ⟨x, hx⟩,
      fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ hij (e.injective (hxi.symm.trans hxj)),
      Set.ext fun x ↦ by simp only [Set.mem_iUnion, Set.mem_univ, iff_true, P]; exact
        ⟨e.symm (Quotient.mk h.setoid x), (e.apply_symm_apply _).symm⟩, ?_⟩
    intro i j x hxi y hyj; simp only [P, Set.mem_ofPred_eq] at hxi hyj
    rw [← e.injective.ne_iff, ← hxi, ← hyj, ne_eq, Quotient.eq]
    exact (not_not (a := Γ.Adj x y)).symm
/-- On a finite complete multipartite graph `Γ`, `IsCompleteKPartite Γ k` holds iff
`k = completePartiteNumber Γ`. -/
theorem isCompleteKPartite_iff_eq_completePartiteNumber [Finite α] {Γ : SimpleGraph α}
    (h : Γ.IsCompleteMultipartite) {k : ℕ} :
    IsCompleteKPartite Γ k ↔ k = completePartiteNumber Γ := by
  rw [isCompleteKPartite_iff_isCompleteMultipartite,
    completePartiteNumber_eq_natCard_of_isCompleteMultipartite h]
  exact ⟨fun ⟨_, hk⟩ ↦ hk.symm, fun hk ↦ ⟨h, hk.symm⟩⟩
/-- Every finite complete multipartite graph `Γ` is complete `(completePartiteNumber Γ)`-partite. -/
theorem isCompleteKPartite_of_isCompleteMultipartite [Finite α] {Γ : SimpleGraph α}
    (h : Γ.IsCompleteMultipartite) : IsCompleteKPartite Γ (completePartiteNumber Γ) :=
  (isCompleteKPartite_iff_eq_completePartiteNumber h).mpr rfl
/-- Graph isomorphisms preserve `IsCompleteMultipartite`. -/
theorem isCompleteMultipartite_iff_of_iso {Γ₁ : SimpleGraph α} {Γ₂ : SimpleGraph β}
    (φ : Γ₁ ≃g Γ₂) : Γ₁.IsCompleteMultipartite ↔ Γ₂.IsCompleteMultipartite :=
  ⟨fun h ↦ h.comap φ.symm.toEmbedding, fun h ↦ h.comap φ.toEmbedding⟩
/-- Graph isomorphisms preserve `completePartiteNumber`. -/
theorem completePartiteNumber_eq_of_iso {Γ₁ : SimpleGraph α} {Γ₂ : SimpleGraph β}
    (φ : Γ₁ ≃g Γ₂) : completePartiteNumber Γ₁ = completePartiteNumber Γ₂ := by
  rw [completePartiteNumber_def, completePartiteNumber_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun S ↦ ⟨φ '' S.1, by
        rcases S with ⟨S, x, rfl⟩; refine ⟨φ x, Set.ext fun y ↦ ?_⟩
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨x', hx', hxy⟩ ↦ hxy ▸ φ.map_rel_iff.not.mpr hx',
          fun hy ↦ ⟨φ.symm y, by rwa [← φ.map_rel_iff, φ.apply_symm_apply], φ.apply_symm_apply y⟩⟩⟩
      invFun := fun T ↦ ⟨φ.symm '' T.1, by
        rcases T with ⟨T, y, rfl⟩; refine ⟨φ.symm y, Set.ext fun x ↦ ?_⟩
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨y', hy', hyx⟩ ↦ hyx ▸ φ.symm.map_rel_iff.not.mpr hy',
          fun hx ↦ ⟨φ x, by rwa [← φ.symm.map_rel_iff, φ.symm_apply_apply], φ.symm_apply_apply x⟩⟩⟩
      left_inv := fun S ↦ Subtype.ext (by ext x; simp)
      right_inv := fun T ↦ Subtype.ext (by ext y; simp) }
@[simp, grind =] theorem completePartiteNumber_kotzigGraph_eq_neighbor {V C : Type*} (H : Digraph C)
    {G : SimpleGraph V} (c : G.EdgeLabeling C) (x : V) :
    completePartiteNumber (kotzigGraph H c x) =
      completePartiteNumber (kotzigNeighborGraph H c x) :=
  completePartiteNumber_eq_of_iso (kotzigGraphIsoNeighbor H c x)
/-- `kotzigGraph H c x` is complete multipartite iff `kotzigNeighborGraph H c x` is. -/
theorem kotzigGraph_isCompleteMultipartite_iff_neighbor {V C : Type*} (H : Digraph C)
    {G : SimpleGraph V} (c : G.EdgeLabeling C) (x : V) :
    (kotzigGraph H c x).IsCompleteMultipartite ↔
      (kotzigNeighborGraph H c x).IsCompleteMultipartite :=
  isCompleteMultipartite_iff_of_iso (kotzigGraphIsoNeighbor H c x)
/-- Upper bound `completePartiteNumber Γ ≤ Fintype.card α` on a finite vertex type. -/
theorem completePartiteNumber_le_card [Fintype α] (Γ : SimpleGraph α) :
    completePartiteNumber Γ ≤ Fintype.card α := by
  have hsub : completePartiteParts Γ ⊆ (fun x : α ↦ {y : α | ¬ Γ.Adj x y}) '' Set.univ := by
    rintro S ⟨x, rfl⟩; exact ⟨x, Set.mem_univ x, rfl⟩
  calc completePartiteNumber Γ ≤ ((fun x : α ↦ {y : α | ¬ Γ.Adj x y}) '' Set.univ).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Set.univ : Set α).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Fintype.card α := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
/-- On a finite nonempty vertex type, `completePartiteNumber Γ` is strictly positive. -/
theorem completePartiteNumber_pos [Finite α] [Nonempty α] (Γ : SimpleGraph α) :
    0 < completePartiteNumber Γ := by
  have := Fintype.ofFinite α; obtain ⟨x⟩ := ‹Nonempty α›
  have hfin : (completePartiteParts Γ).Finite :=
    ((Set.finite_univ (α := α)).image fun x : α ↦ {y : α | ¬ Γ.Adj x y}).subset
      fun _ ⟨y, hy⟩ ↦ ⟨y, Set.mem_univ y, hy.symm⟩
  exact (Set.ncard_pos hfin).mpr ⟨{y : α | ¬ Γ.Adj x y}, x, rfl⟩
@[simp] theorem completePartiteNumber_of_isEmpty [IsEmpty α] (Γ : SimpleGraph α) :
    completePartiteNumber Γ = 0 := by
  have hempty : completePartiteParts Γ = ∅ := by
    ext S; simp only [mem_completePartiteParts_iff, Set.mem_empty_iff_false, iff_false, not_exists]
    exact fun x ↦ (IsEmpty.false x).elim
  simp [completePartiteNumber_def, hempty]
/-- Independent-set upper bound `completePartiteNumber Γ ≤ Fintype.card α - I.ncard + 1`. -/
theorem completePartiteNumber_le_card_sub_add_one [Fintype α]
    {Γ : SimpleGraph α} (hΓ : Γ.IsCompleteMultipartite) {I : Set α} (hI : Γ.IsIndepSet I)
    (hne : I.Nonempty) : completePartiteNumber Γ ≤ Fintype.card α - I.ncard + 1 := by
  obtain ⟨x₀, hx₀⟩ := hne; let f : α → Set α := fun x ↦ {y : α | ¬ Γ.Adj x y}
  have hf_eq : ∀ x ∈ I, f x = f x₀ := fun x hx ↦ Set.ext fun y ↦ by
    have hxx₀ : ¬ Γ.Adj x x₀ := by
      by_cases h : x = x₀; · subst h; exact Γ.loopless.irrefl x
      · exact hI hx hx₀ h
    exact ⟨fun hxy ↦ hΓ.trans x₀ x y (fun h ↦ hxx₀ h.symm) hxy,
      fun hx₀y ↦ hΓ.trans x x₀ y hxx₀ hx₀y⟩
  have hsub : completePartiteParts Γ ⊆ f '' (insert x₀ Iᶜ) := by
    rintro S ⟨x, rfl⟩; by_cases hx : x ∈ I
    exacts [⟨x₀, Set.mem_insert x₀ Iᶜ, (hf_eq x hx).symm⟩, ⟨x, Set.mem_insert_of_mem x₀ hx, rfl⟩]
  have hcompl : I.ncard + Iᶜ.ncard = Fintype.card α := by
    have h := Set.ncard_union_eq (disjoint_compl_right (a := I)) (Set.toFinite _) (Set.toFinite _)
    rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card] at h; exact h.symm
  have hpos : 1 ≤ I.ncard := (Set.ncard_pos (Set.toFinite I)).mpr ⟨x₀, hx₀⟩
  calc completePartiteNumber Γ ≤ (f '' insert x₀ Iᶜ).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (insert x₀ Iᶜ).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ Iᶜ.ncard + 1 := Set.ncard_insert_le x₀ Iᶜ
    _ = Fintype.card α - I.ncard + 1 := by omega
/-- If every Kotzig auxiliary graph of `(G, c)` is complete multipartite, then every Kotzig
auxiliary graph of the induced subgraph `D = G.induce S` is also complete multipartite. -/
theorem kotzigGraph_induce_isCompleteMultipartite {V C : Type*} (H : Digraph C)
    {G : SimpleGraph V} (c : G.EdgeLabeling C) (S : Set V)
    (hG : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite) (x : S) :
    (kotzigGraph H (c.pullback (Embedding.induce S).toHom) x).IsCompleteMultipartite :=
  (hG x.1).comap (kotzigGraphInduceEmbedding H c S x)
/-- Parts of the induced Kotzig graph $D_x$ equal the nonempty preimages of parts of $G_x$. -/
theorem completePartiteParts_kotzigGraph_induce {V C : Type*} (H : Digraph C)
    {G : SimpleGraph V} (c : G.EdgeLabeling C) (S : Set V)
    (hG : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite) (x : S) :
    completePartiteParts (kotzigGraph H (c.pullback (Embedding.induce S).toHom) x) =
      {Q | ∃ P ∈ completePartiteParts (kotzigGraph H c x.1),
        Q = (kotzigGraphInduceEmbedding H c S x) ⁻¹' P ∧ Q.Nonempty} := by
  let emb := kotzigGraphInduceEmbedding H c S x
  ext Q; simp only [mem_completePartiteParts_iff, Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨e, rfl⟩; refine ⟨{a | ¬ (kotzigGraph H c x.1).Adj (emb e) a}, ⟨emb e, rfl⟩,
      Set.ext fun _ ↦ not_congr emb.map_rel_iff.symm, ⟨e, (kotzigGraph H _ x).loopless.irrefl e⟩⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl, ⟨e, he⟩⟩; refine ⟨e, Set.ext fun e' ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at he ⊢; rw [← emb.map_rel_iff]
    exact ⟨fun hae' ↦ (hG x.1).trans (emb e) a (emb e') (fun hea ↦ he hea.symm) hae',
      fun hee' ↦ (hG x.1).trans a (emb e) (emb e') he hee'⟩
/-- The complete partite number $l_x^D$ of the Kotzig auxiliary graph $D_x$ of $D = G[S]$. -/
noncomputable def inducedPartiteNumber {V C : Type*} (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) (S : Set V) (x : S) : ℕ :=
  completePartiteNumber (kotzigGraph H (c.pullback (Embedding.induce S).toHom) x)
lemma inducedPartiteNumber_def {V C : Type*} (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) (S : Set V) (x : S) : inducedPartiteNumber H c S x =
      completePartiteNumber (kotzigGraph H (c.pullback (Embedding.induce S).toHom) x) := rfl
/-- On a finite vertex subset `S`, the induced Kotzig graph at `x : S` is complete
`(inducedPartiteNumber H c S x)`-partite whenever every Kotzig graph of `(G, c)` is complete
multipartite. -/
theorem isCompleteKPartite_kotzigGraph_induce {V C : Type*} (H : Digraph C)
    {G : SimpleGraph V} (c : G.EdgeLabeling C) (S : Set V) [Finite S]
    (hG : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite) (x : S) :
    IsCompleteKPartite (kotzigGraph H (c.pullback (Embedding.induce S).toHom) x)
      (inducedPartiteNumber H c S x) := by
  have _ := Fintype.ofFinite S; have _ : Finite ((G.induce S).incidenceSet x) := Set.toFinite _
  exact isCompleteKPartite_of_isCompleteMultipartite
    (kotzigGraph_induce_isCompleteMultipartite H c S hG x)
/-- On `(⊤ : SimpleGraph V)`, `inducedPartiteNumber H c S x` agrees with `completePartiteNumber` of
the `TopEdgeLabeling.pullback` along `Embedding.subtype (· ∈ S)`. -/
theorem inducedPartiteNumber_top_eq_pullback {V C : Type*} (H : Digraph C)
    (c : TopEdgeLabeling V C) (S : Set V) (x : S) :
    inducedPartiteNumber H c S x = completePartiteNumber
      (kotzigGraph H (TopEdgeLabeling.pullback c (Function.Embedding.subtype (· ∈ S))) x) := by
  refine completePartiteNumber_eq_of_iso
    { toFun := fun e ↦ ⟨e.1, ⟨by
        rcases e with ⟨e, he', _⟩; induction e using Sym2.ind; simpa using he', e.2.2⟩⟩
      invFun := fun e ↦ ⟨e.1, ⟨by
        rcases e with ⟨e, he', _⟩; induction e using Sym2.ind; simpa using he', e.2.2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := @fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ by
        simp only [Equiv.coe_fn_mk, kotzigGraph, SimpleGraph.fromRel_adj, ne_eq,
          EdgeLabeling.pullback_apply, TopEdgeLabeling.pullback]
        refine and_congr (not_congr ?_) (or_congr (iff_of_eq ?_) (iff_of_eq ?_))
        · rw [Subtype.ext_iff, Subtype.ext_iff]
        · congr 1
        · congr 1 }
/-- On a complete multipartite graph `Γ`, `SamePart Γ a b` holds iff `a` and `b` belong to a common
part in `completePartiteParts Γ`. -/
theorem samePart_iff_exists_completePartiteParts {Γ : SimpleGraph α}
    (h : Γ.IsCompleteMultipartite) {a b : α} :
    SamePart Γ a b ↔ ∃ P ∈ completePartiteParts Γ, a ∈ P ∧ b ∈ P := by
  refine ⟨fun hab ↦ ⟨{y | ¬ Γ.Adj a y}, ⟨a, rfl⟩, Γ.loopless.irrefl a, hab⟩, ?_⟩
  rintro ⟨_, ⟨x, rfl⟩, ha, hb⟩; exact h.trans a x b (fun hax ↦ ha hax.symm) hb
/-- On a complete multipartite graph `Γ`, `Γ.Adj a b` holds iff no part in `completePartiteParts Γ`
contains both `a` and `b`. -/
theorem adj_iff_forall_completePartiteParts_not_and {Γ : SimpleGraph α}
    (h : Γ.IsCompleteMultipartite) {a b : α} :
    Γ.Adj a b ↔ ∀ P ∈ completePartiteParts Γ, ¬ (a ∈ P ∧ b ∈ P) := by
  refine ⟨fun hab P hP ⟨ha, hb⟩ ↦
    ((samePart_iff_exists_completePartiteParts h).mpr ⟨P, hP, ha, hb⟩) hab, fun hno ↦ ?_⟩
  by_contra hna; obtain ⟨P, hP, ha, hb⟩ := (samePart_iff_exists_completePartiteParts h).mp hna
  exact hno P hP ⟨ha, hb⟩
end CompleteKPartite

/-! ### 3. $H$-Walks, $H$-Paths, $H$-Cycles, $H$-Pancyclicity, and Obstructions -/
section HWalksAndObstructions
variable {V C : Type*}
/-- A walk `p : G.Walk u v` is an **`H`-walk** under `c` when
`(p.edgeList.map (c ·)).IsChain H.Adj`. -/
def IsHWalk (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u v : V}
    (p : G.Walk u v) : Prop := (p.edgeList.map (c ·)).IsChain H.Adj
lemma isHWalk_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u v : V}
    (p : G.Walk u v) : IsHWalk H c p = (p.edgeList.map (c ·)).IsChain H.Adj := rfl
@[grind =] theorem isHWalk_iff {H : Digraph C} {G : SimpleGraph V} {c : G.EdgeLabeling C} {u v : V}
    {p : G.Walk u v} : IsHWalk H c p ↔ (p.edgeList.map (c ·)).IsChain H.Adj := Iff.rfl
/-- Index-wise characterization of `IsHWalk`. -/
theorem isHWalk_iff_forall_getElem {H : Digraph C} {G : SimpleGraph V} {c : G.EdgeLabeling C}
    {u v : V} {p : G.Walk u v} : IsHWalk H c p ↔ ∀ (i : ℕ) (hi : i + 1 < p.edgeList.length),
      H.Adj (c p.edgeList[i]) (c p.edgeList[i + 1]) := by
  rw [isHWalk_iff, List.isChain_iff_getElem]; simp only [List.length_map, List.getElem_map]
@[simp] theorem isHWalk_nil (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) (u : V) :
    IsHWalk H c (Walk.nil : G.Walk u u) := by simp [IsHWalk]
@[simp] theorem isHWalk_cons (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) : IsHWalk H c (Walk.cons h p) ↔
      (∀ b ∈ p.firstEdgeColor? c, H.Adj (c ⟨s(u, v), h⟩) b) ∧ IsHWalk H c p := by
  rw [isHWalk_iff, isHWalk_iff, Walk.edgeList_cons, List.map_cons, List.isChain_cons]
  have hhead : (p.edgeList.map (c ·)).head? = p.firstEdgeColor? c := by
    rw [Walk.firstEdgeColor?_def, List.head?_map]
  rw [hhead]
@[simp] theorem isHWalk_copy (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    IsHWalk H c (p.copy hu hv) ↔ IsHWalk H c p := by subst_vars; rfl
/-- Reversing an `H`-walk preserves `IsHWalk` when `H` is symmetric. -/
theorem IsHWalk.reverse {H : Digraph C} (hH : H.IsSymmetric) {G : SimpleGraph V}
    {c : G.EdgeLabeling C} {u v : V} {p : G.Walk u v} (hp : IsHWalk H c p) :
    IsHWalk H c p.reverse := by
  rw [isHWalk_iff, Walk.edgeList_reverse, List.map_reverse, List.isChain_reverse]
  exact hp.imp fun _ _ hadj ↦ hH hadj
@[simp] theorem isHWalk_reverse_iff {H : Digraph C} (hH : H.IsSymmetric) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u v : V} (p : G.Walk u v) : IsHWalk H c p.reverse ↔ IsHWalk H c p :=
  ⟨fun h ↦ by simpa using h.reverse hH, fun h ↦ h.reverse hH⟩
/-- A walk `p : G.Walk u v` is an **`H`-path** under `c` if `p` is a simple path and an `H`-walk. -/
def IsHPath (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u v : V}
    (p : G.Walk u v) : Prop := p.IsPath ∧ IsHWalk H c p
lemma isHPath_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u v : V}
    (p : G.Walk u v) : IsHPath H c p = (p.IsPath ∧ IsHWalk H c p) := rfl
@[simp, grind =] theorem isHPath_iff {H : Digraph C} {G : SimpleGraph V} {c : G.EdgeLabeling C}
    {u v : V} {p : G.Walk u v} : IsHPath H c p ↔ p.IsPath ∧ IsHWalk H c p := Iff.rfl
/-- A closed walk `p : G.Walk u u` is an **`H`-cycle** under `c` if `p` is a simple cycle, an
`H`-walk, and its last edge color is `H`-adjacent to its first edge color. -/
def IsHCycle (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u : V}
    (p : G.Walk u u) : Prop :=
  p.IsCycle ∧ IsHWalk H c p ∧ ∀ a ∈ p.lastEdgeColor? c, ∀ b ∈ p.firstEdgeColor? c, H.Adj a b
lemma isHCycle_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u : V}
    (p : G.Walk u u) : IsHCycle H c p = (p.IsCycle ∧ IsHWalk H c p ∧
      ∀ a ∈ p.lastEdgeColor? c, ∀ b ∈ p.firstEdgeColor? c, H.Adj a b) := rfl
@[grind =] theorem isHCycle_iff {H : Digraph C} {G : SimpleGraph V} {c : G.EdgeLabeling C} {u : V}
    {p : G.Walk u u} : IsHCycle H c p ↔ p.IsCycle ∧ IsHWalk H c p ∧
      ∀ a ∈ p.lastEdgeColor? c, ∀ b ∈ p.firstEdgeColor? c, H.Adj a b := Iff.rfl
/-- Every `H`-cycle is a simple cycle. -/
theorem IsHCycle.isCycle {H : Digraph C} {G : SimpleGraph V} {c : G.EdgeLabeling C} {u : V}
    {p : G.Walk u u} (hp : IsHCycle H c p) : p.IsCycle := hp.1
/-- Every `H`-cycle is an `H`-walk. -/
theorem IsHCycle.isHWalk {H : Digraph C} {G : SimpleGraph V} {c : G.EdgeLabeling C} {u : V}
    {p : G.Walk u u} (hp : IsHCycle H c p) : IsHWalk H c p := hp.2.1
@[simp] theorem isHCycle_copy (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u u' : V}
    (p : G.Walk u u) (hu : u = u') : IsHCycle H c (p.copy hu hu) ↔ IsHCycle H c p := by
  subst hu; rfl
/-- Reversing an `H`-cycle preserves `IsHCycle` when `H` is symmetric. -/
theorem IsHCycle.reverse {H : Digraph C} (hH : H.IsSymmetric) {G : SimpleGraph V}
    {c : G.EdgeLabeling C} {u : V} {p : G.Walk u u} (hp : IsHCycle H c p) :
    IsHCycle H c p.reverse := by
  refine ⟨hp.1.reverse, hp.2.1.reverse hH, fun a ha b hb ↦ ?_⟩
  rw [Walk.lastEdgeColor?_reverse] at ha; rw [Walk.firstEdgeColor?_reverse] at hb
  exact hH (hp.2.2 b hb a ha)
@[simp] theorem isHCycle_reverse_iff {H : Digraph C} (hH : H.IsSymmetric) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u : V} (p : G.Walk u u) : IsHCycle H c p.reverse ↔ IsHCycle H c p :=
  ⟨fun h ↦ by simpa using h.reverse hH, fun h ↦ h.reverse hH⟩
/-- Cyclic color-list characterization `(c(u₁u₂), ..., c(uₙu₁), c(u₁u₂)).IsChain H.Adj`. -/
theorem cyclicColorList_isChain_iff (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u : V} (p : G.Walk u u) :
    ((p.edgeList.map (c ·)) ++ (p.firstEdgeColor? c).toList).IsChain H.Adj ↔
      IsHWalk H c p ∧ ∀ a ∈ p.lastEdgeColor? c, ∀ b ∈ p.firstEdgeColor? c, H.Adj a b := by
  rw [List.isChain_append, ← isHWalk_iff]
  have hlast : (p.edgeList.map (c ·)).getLast? = p.lastEdgeColor? c := by
    rw [Walk.lastEdgeColor?_def, List.getLast?_map]
  have hchain2 : (p.firstEdgeColor? c).toList.IsChain H.Adj := by cases p.firstEdgeColor? c <;> simp
  have hhead : ((p.firstEdgeColor? c).toList).head? = p.firstEdgeColor? c := by
    cases p.firstEdgeColor? c <;> rfl
  rw [hlast, hhead]; exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hchain2, h3⟩⟩
/-- **Open-walk obstruction** at internal vertex index `i` (`1 ≤ i < p.length`). -/
def IsWalkObstructionAt (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < p.length) : Prop :=
  ¬ H.Adj (c (p.edgeList[i - 1]'(by rw [Walk.length_edgeList]; omega)))
    (c (p.edgeList[i]'(by rw [Walk.length_edgeList]; exact hi2)))
lemma isWalkObstructionAt_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < p.length) :
    IsWalkObstructionAt H c p i hi1 hi2 =
      ¬ H.Adj (c (p.edgeList[i - 1]'(by rw [Walk.length_edgeList]; omega)))
        (c (p.edgeList[i]'(by rw [Walk.length_edgeList]; exact hi2))) := rfl
/-- **Two-step walk obstruction**: on `(u, x, v)`, `x` is an obstruction when `¬ H.Adj c(ux) c(xv)`.
-/
def IsTwoStepObstruction (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u x v : V}
    (hux : G.Adj u x) (hxv : G.Adj x v) : Prop := ¬ H.Adj (c.get u x hux) (c.get x v hxv)
lemma isTwoStepObstruction_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u x v : V} (hux : G.Adj u x) (hxv : G.Adj x v) :
    IsTwoStepObstruction H c hux hxv = ¬ H.Adj (c.get u x hux) (c.get x v hxv) := rfl
@[simp, grind =] theorem isWalkObstructionAt_two_step (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u x v : V} (hux : G.Adj u x) (hxv : G.Adj x v) :
    IsWalkObstructionAt H c (Walk.cons hux (Walk.cons hxv Walk.nil)) 1 (le_refl 1) (by simp) ↔
      IsTwoStepObstruction H c hux hxv := Iff.rfl
theorem isTwoStepObstruction_symm_iff {H : Digraph C} (hH : H.IsSymmetric) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u x v : V} (hux : G.Adj u x) (hxv : G.Adj x v) :
    IsTwoStepObstruction H c hxv.symm hux.symm ↔ IsTwoStepObstruction H c hux hxv := by
  simp only [IsTwoStepObstruction, EdgeLabeling.get_comm u x hux.symm,
    EdgeLabeling.get_comm x v hxv.symm]; exact not_congr ⟨@hH _ _, @hH _ _⟩
/-- **Closed-walk / cycle obstruction** at modular vertex index `i : Fin p.length`. -/
def IsCycleObstructionAt (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u : V}
    (p : G.Walk u u) (i : Fin p.length) : Prop :=
  ¬ H.Adj (c (p.edgeList[(i.val + p.length - 1) % p.length]'(by
      rw [Walk.length_edgeList]; exact Nat.mod_lt _ i.pos)))
    (c (p.edgeList[i.val]'(by rw [Walk.length_edgeList]; exact i.isLt)))
lemma isCycleObstructionAt_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u : V}
    (p : G.Walk u u) (i : Fin p.length) : IsCycleObstructionAt H c p i =
      ¬ H.Adj (c (p.edgeList[(i.val + p.length - 1) % p.length]'(by
        rw [Walk.length_edgeList]; exact Nat.mod_lt _ i.pos)))
        (c (p.edgeList[i.val]'(by rw [Walk.length_edgeList]; exact i.isLt))) := rfl
/-- At positive modular indices `1 ≤ i.val`, `IsCycleObstructionAt` coincides with the internal walk
obstruction predicate `IsWalkObstructionAt`. -/
theorem isCycleObstructionAt_of_one_le (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u : V} (p : G.Walk u u) (i : Fin p.length) (hi : 1 ≤ i.val) :
    IsCycleObstructionAt H c p i ↔ IsWalkObstructionAt H c p i.val hi i.isLt := by
  have hmod : (i.val + p.length - 1) % p.length = i.val - 1 := by
    rw [show i.val + p.length - 1 = (i.val - 1) + p.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  simp only [IsCycleObstructionAt, IsWalkObstructionAt]
  have he : p.edgeList[(i.val + p.length - 1) % p.length]'(by
      rw [Walk.length_edgeList]; exact Nat.mod_lt _ i.pos) =
    p.edgeList[i.val - 1]'(by rw [Walk.length_edgeList]; omega) := by congr 1
  rw [he]
theorem isCycleObstructionAt_zero_iff (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u : V} (p : G.Walk u u) (hpos : 0 < p.length) :
    IsCycleObstructionAt H c p ⟨0, hpos⟩ ↔
      ¬ H.Adj (c (p.edgeList[p.length - 1]'(by rw [Walk.length_edgeList]; omega)))
        (c (p.edgeList[0]'(by rw [Walk.length_edgeList]; exact hpos))) := by
  have hmod : (0 + p.length - 1) % p.length = p.length - 1 := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  simp only [IsCycleObstructionAt]
  have he : p.edgeList[(0 + p.length - 1) % p.length]'(by
      rw [Walk.length_edgeList]; exact Nat.mod_lt _ hpos) =
    p.edgeList[p.length - 1]'(by rw [Walk.length_edgeList]; omega) := by congr 1
  rw [he]
theorem forall_not_isCycleObstructionAt_iff {H : Digraph C} {G : SimpleGraph V}
    {c : G.EdgeLabeling C} {u : V} {p : G.Walk u u} (hp : ¬ p.Nil) :
    (∀ i : Fin p.length, ¬ IsCycleObstructionAt H c p i) ↔
      IsHWalk H c p ∧ ∀ a ∈ p.lastEdgeColor? c, ∀ b ∈ p.firstEdgeColor? c, H.Adj a b := by
  have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hp
  have hlen : p.edgeList.length = p.length := Walk.length_edgeList p
  rw [isHWalk_iff_forall_getElem, Walk.lastEdgeColor?_eq_some_getElem hp,
    Walk.firstEdgeColor?_eq_some_getElem hp]
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, ?_⟩, fun ⟨hwalk, hwrap⟩ ⟨i, hi⟩ ↦ ?_⟩
  · have hj' : j + 1 < p.length := hlen ▸ hj; have h1 := h ⟨j + 1, hj'⟩
    rwa [isCycleObstructionAt_of_one_le H c p ⟨j + 1, hj'⟩ (Nat.le_add_left 1 j),
      IsWalkObstructionAt, Classical.not_not] at h1
  · have h0 := h ⟨0, hpos⟩; rwa [isCycleObstructionAt_zero_iff, Classical.not_not] at h0
  · by_cases hi0 : i = 0
    · subst hi0; rwa [isCycleObstructionAt_zero_iff, Classical.not_not]
    · rw [isCycleObstructionAt_of_one_le H c p ⟨i, hi⟩ (Nat.pos_of_ne_zero hi0),
        IsWalkObstructionAt, Classical.not_not]
      have hstep := hwalk (i - 1) (by rw [hlen]; omega)
      have he : p.edgeList[i - 1 + 1]'(by rw [hlen]; omega) =
          p.edgeList[i]'(by rw [hlen]; exact hi) := by congr 1; omega
      rwa [he] at hstep
/-- **Cycle obstruction count**: number of modular indices `i : Fin p.length` obstructed on `p`. -/
noncomputable def cycleObstructionCount (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u : V} (p : G.Walk u u) : ℕ := by
  classical exact #(Finset.univ.filter fun i : Fin p.length ↦ IsCycleObstructionAt H c p i)
lemma cycleObstructionCount_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) {u : V}
    (p : G.Walk u u) [DecidablePred (IsCycleObstructionAt H c p)] : cycleObstructionCount H c p =
      #(Finset.univ.filter fun i : Fin p.length ↦ IsCycleObstructionAt H c p i) := by
  classical rw [cycleObstructionCount]; congr
/-- `cycleObstructionCount H c p` is at most the walk length `p.length`. -/
theorem cycleObstructionCount_le_length (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u : V} (p : G.Walk u u) : cycleObstructionCount H c p ≤ p.length := by
  classical rw [cycleObstructionCount_def]; exact (Finset.card_filter_le _ _).trans (by simp)
@[simp] theorem cycleObstructionCount_nil (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    (u : V) : cycleObstructionCount H c (Walk.nil : G.Walk u u) = 0 := by
  classical rw [cycleObstructionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i _ ↦ Fin.elim0 i
@[simp] theorem cycleObstructionCount_copy (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u u' : V} (p : G.Walk u u) (hu : u = u') :
    cycleObstructionCount H c (p.copy hu hu) = cycleObstructionCount H c p := by subst hu; rfl
/-- A non-nil closed walk has `cycleObstructionCount H c p = 0` iff it is an `H`-walk whose last and
first edge colors are `H`-adjacent. -/
theorem cycleObstructionCount_eq_zero_iff_of_not_nil {H : Digraph C} {G : SimpleGraph V}
    {c : G.EdgeLabeling C} {u : V} {p : G.Walk u u} (hp : ¬ p.Nil) :
    cycleObstructionCount H c p = 0 ↔
      IsHWalk H c p ∧ ∀ a ∈ p.lastEdgeColor? c, ∀ b ∈ p.firstEdgeColor? c, H.Adj a b := by
  classical rw [cycleObstructionCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, forall_true_left]; exact forall_not_isCycleObstructionAt_iff hp
/-- A simple cycle `p` has `cycleObstructionCount H c p = 0` iff `IsHCycle H c p`. -/
theorem cycleObstructionCount_eq_zero_iff_isHCycle {H : Digraph C} {G : SimpleGraph V}
    {c : G.EdgeLabeling C} {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    cycleObstructionCount H c p = 0 ↔ IsHCycle H c p := by
  rw [cycleObstructionCount_eq_zero_iff_of_not_nil hp.not_nil, isHCycle_iff]
  exact ⟨fun h ↦ ⟨hp, h⟩, fun h ↦ h.2⟩
private noncomputable def listCycleObstructionCount (H : Digraph C) (l : List C) : ℕ := by
  classical exact #((Finset.range l.length).filter fun m ↦
    ∀ a ∈ l[(m + l.length - 1) % l.length]?, ∀ b ∈ l[m]?, ¬ H.Adj a b)
private lemma cycleObstructionCount_eq_list (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u : V} (p : G.Walk u u) :
    cycleObstructionCount H c p = listCycleObstructionCount H (p.edgeList.map (c ·)) := by
  classical
  rw [cycleObstructionCount_def, listCycleObstructionCount]
  have hlen : (p.edgeList.map (c ·)).length = p.length := by simp [Walk.length_edgeList]
  have hget : ∀ (k : ℕ) (hk : k < p.length), (p.edgeList.map (c ·))[k]? =
      some (c (p.edgeList[k]'(by rw [Walk.length_edgeList]; exact hk))) := fun k hk ↦ by
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [Walk.length_edgeList]; exact hk),
      Option.map_some]
  refine Finset.card_bij (fun i _ ↦ i.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro i hi; have hi' : IsCycleObstructionAt H c p i := (Finset.mem_filter.mp hi).2
    rw [IsCycleObstructionAt] at hi'
    simp only [Finset.mem_filter, Finset.mem_range, hlen, i.isLt, true_and,
      hget _ (Nat.mod_lt _ i.pos), hget i.val i.isLt]; simpa using hi'
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_range, hlen] at hm
    rcases hm with ⟨hm_lt, hm_obs⟩
    refine ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [IsCycleObstructionAt]; rw [hget _ (Nat.mod_lt _ (by omega)), hget m hm_lt] at hm_obs
    simpa using hm_obs
private lemma append_swap_getElem? {α : Type*} (l₁ l₂ : List α) {m : ℕ}
    (hm : m < l₁.length + l₂.length) :
    (l₂ ++ l₁)[m]? = (l₁ ++ l₂)[(m + l₁.length) % (l₁.length + l₂.length)]? := by
  by_cases hlt : m < l₂.length
  · have hmod : (m + l₁.length) % (l₁.length + l₂.length) = l₁.length + m := by
      rw [show m + l₁.length = l₁.length + m by omega]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod, List.getElem?_append_left hlt, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left]
  · have hmod : (m + l₁.length) % (l₁.length + l₂.length) = m - l₂.length := by
      rw [show m + l₁.length = (m - l₂.length) + (l₁.length + l₂.length) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
private lemma listCycleObstructionCount_append_comm (H : Digraph C) (l₁ l₂ : List C) :
    listCycleObstructionCount H (l₂ ++ l₁) = listCycleObstructionCount H (l₁ ++ l₂) := by
  classical
  let n := l₁.length + l₂.length; let k := l₁.length
  by_cases hn0 : n = 0
  · have hn0' : l₁.length + l₂.length = 0 := hn0
    have h1 : (l₂ ++ l₁).length = 0 := by rw [List.length_append]; omega
    have h2 : (l₁ ++ l₂).length = 0 := by rw [List.length_append]; omega
    simp [listCycleObstructionCount, h1, h2]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hl21 : (l₂ ++ l₁).length = n := by simp [n, add_comm]
    have hl12 : (l₁ ++ l₂).length = n := by simp [n]
    rw [listCycleObstructionCount, listCycleObstructionCount, hl21, hl12]
    have hshift : ∀ m < n, ((m + n - 1) % n + k) % n = ((m + k) % n + n - 1) % n := fun m _ ↦ by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m + n - 1 + k = m + k + n - 1 by omega]
      have hlt_k : (m + k) % n < n := Nat.mod_lt _ hn
      have hdiv := (Nat.div_add_mod (m + k) n).symm
      rw [show m + k + n - 1 = ((m + k) % n + n - 1) + n * ((m + k) / n) by omega,
        Nat.add_mul_mod_self_left]
    have hinv : ∀ m < n, ((m + k) % n + (n - k)) % n = m := fun m hm ↦ by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m + k + (n - k) = m + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    have hinv' : ∀ m < n, ((m + (n - k)) % n + k) % n = m := fun m hm ↦ by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m + (n - k) + k = m + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    refine Finset.card_bij (fun m _ ↦ (m + k) % n) ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      have h1 := append_swap_getElem? l₁ l₂ (Nat.mod_lt (m + n - 1) hn)
      have h2 := append_swap_getElem? l₁ l₂ hm.1
      change (l₂ ++ l₁)[(m + n - 1) % n]? = (l₁ ++ l₂)[((m + n - 1) % n + k) % n]? at h1
      change (l₂ ++ l₁)[m]? = (l₁ ++ l₂)[(m + k) % n]? at h2
      rw [hshift m hm.1] at h1; rw [← h1, ← h2]; exact ⟨Nat.mod_lt _ hn, hm.2⟩
    · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      rw [← hinv m₁ hm₁.1, ← hinv m₂ hm₂.1, heq]
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      let m := (i + (n - k)) % n; have hm_lt : m < n := Nat.mod_lt _ hn
      have hmk : (m + k) % n = i := hinv' i hi.1
      refine ⟨m, ?_, hmk⟩; simp only [Finset.mem_filter, Finset.mem_range]
      have h1 := append_swap_getElem? l₁ l₂ (Nat.mod_lt (m + n - 1) hn)
      have h2 := append_swap_getElem? l₁ l₂ hm_lt
      change (l₂ ++ l₁)[(m + n - 1) % n]? = (l₁ ++ l₂)[((m + n - 1) % n + k) % n]? at h1
      change (l₂ ++ l₁)[m]? = (l₁ ++ l₂)[(m + k) % n]? at h2
      rw [hshift m hm_lt, hmk] at h1; rw [hmk] at h2; rw [h1, h2]; exact ⟨hm_lt, hi.2⟩
@[simp] theorem cycleObstructionCount_rotate [DecidableEq V] (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u v : V} (p : G.Walk u u) (hv : v ∈ p.support) :
    cycleObstructionCount H c (p.rotate v hv) = cycleObstructionCount H c p := by
  rw [cycleObstructionCount_eq_list, cycleObstructionCount_eq_list]
  have hp_eq : (p.takeUntil v hv).append (p.dropUntil v hv) = p := Walk.take_spec p hv
  have h1 : (p.rotate v hv).edgeList.map (c ·) =
      (p.dropUntil v hv).edgeList.map (c ·) ++ (p.takeUntil v hv).edgeList.map (c ·) := by
    rw [Walk.rotate, Walk.edgeList_append, List.map_append]
  have h2 : p.edgeList.map (c ·) =
      (p.takeUntil v hv).edgeList.map (c ·) ++ (p.dropUntil v hv).edgeList.map (c ·) := by
    rw [← List.map_append, ← Walk.edgeList_append, hp_eq]
  rw [h1, h2, listCycleObstructionCount_append_comm]
@[simp] theorem isHCycle_rotate [DecidableEq V] (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u v : V} (p : G.Walk u u) (hv : v ∈ p.support) :
    IsHCycle H c (p.rotate v hv) ↔ IsHCycle H c p := by
  by_cases hcyc : p.IsCycle
  · rw [← cycleObstructionCount_eq_zero_iff_isHCycle ((Walk.isCycle_rotate hv).mpr hcyc),
      ← cycleObstructionCount_eq_zero_iff_isHCycle hcyc, cycleObstructionCount_rotate]
  · have hcyc' : ¬ (p.rotate v hv).IsCycle := by rwa [Walk.isCycle_rotate hv]
    simp [isHCycle_iff, hcyc, hcyc']
/-- Rotating an `H`-cycle to any vertex `v ∈ p.support` preserves `IsHCycle`. -/
theorem IsHCycle.rotate [DecidableEq V] {H : Digraph C} {G : SimpleGraph V} {c : G.EdgeLabeling C}
    {u v : V} {p : G.Walk u u} (hp : IsHCycle H c p) (hv : v ∈ p.support) :
    IsHCycle H c (p.rotate v hv) := (isHCycle_rotate H c p hv).mpr hp
private lemma listCycleObstructionCount_reverse {H : Digraph C} (hH : H.IsSymmetric) (l : List C) :
    listCycleObstructionCount H l.reverse = listCycleObstructionCount H l := by
  classical
  let n := l.length; by_cases hn0 : n = 0
  · have hr : l.reverse.length = 0 := by dsimp [n] at hn0; simp [hn0]
    simp [listCycleObstructionCount, show l.length = 0 from hn0, hr]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0; have hr : l.reverse.length = n := List.length_reverse
    rw [listCycleObstructionCount, listCycleObstructionCount, hr, show l.length = n from rfl]
    have hinv : ∀ m < n, (n - (n - m) % n) % n = m := fun m hm ↦ by
      by_cases hm0 : m = 0
      · rw [hm0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · have hmod : (n - m) % n = n - m := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show n - (n - m) = m by omega, Nat.mod_eq_of_lt hm]
    have hpair : ∀ m < n, l.reverse[(m + n - 1) % n]? = l[(n - m) % n]? ∧
        l.reverse[m]? = l[((n - m) % n + n - 1) % n]? := fun m hm ↦ by
      rw [List.getElem?_reverse (Nat.mod_lt _ hn), List.getElem?_reverse hm]
      by_cases hm0 : m = 0
      · have h1 : (m + n - 1) % n = n - 1 := by rw [hm0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        have h2 : (n - m) % n = 0 := by rw [hm0, Nat.sub_zero, Nat.mod_self]
        have h3 : ((n - m) % n + n - 1) % n = n - 1 := by
          rw [h2, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h3, h2, hm0, show l.length - 1 - (n - 1) = 0 by dsimp [n]; omega]; exact ⟨rfl, rfl⟩
      · have h1 : (m + n - 1) % n = m - 1 := by
          rw [show m + n - 1 = (m - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (n - m) % n = n - m := Nat.mod_eq_of_lt (by omega)
        have h3 : ((n - m) % n + n - 1) % n = n - 1 - m := by
          rw [h2, show n - m + n - 1 = (n - 1 - m) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, h3, h2, show l.length - 1 - (m - 1) = n - m by dsimp [n]; omega]; exact ⟨rfl, rfl⟩
    refine Finset.card_bij (fun m _ ↦ (n - m) % n) ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      rcases hpair m hm.1 with ⟨hp1, hp2⟩
      exact ⟨Nat.mod_lt _ hn, fun a ha b hb hadj ↦
        hm.2 b (hp1.symm ▸ hb) a (hp2.symm ▸ ha) (hH hadj)⟩
    · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
      rw [← hinv m₁ hm₁.1, ← hinv m₂ hm₂.1, heq]
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi
      let m := (n - i) % n; have hm_lt : m < n := Nat.mod_lt _ hn
      have hmi : (n - m) % n = i := hinv i hi.1
      refine ⟨m, ?_, hmi⟩; simp only [Finset.mem_filter, Finset.mem_range]
      rcases hpair m hm_lt with ⟨hp1, hp2⟩; rw [hmi] at hp1 hp2
      exact ⟨hm_lt, fun a ha b hb hadj ↦ hi.2 b (hp2 ▸ hb) a (hp1 ▸ ha) (hH hadj)⟩
@[simp] theorem cycleObstructionCount_reverse {H : Digraph C} (hH : H.IsSymmetric)
    {G : SimpleGraph V} (c : G.EdgeLabeling C) {u : V} (p : G.Walk u u) :
    cycleObstructionCount H c p.reverse = cycleObstructionCount H c p := by
  rw [cycleObstructionCount_eq_list, cycleObstructionCount_eq_list, Walk.edgeList_reverse,
    List.map_reverse, listCycleObstructionCount_reverse hH]

/-! #### Explicit 3-Cycle and 4-Cycle Builders -/
/-- The closed walk `(x, y, z, x)` of length `3` in `G` formed by three adjacencies. -/
def walk3 {G : SimpleGraph V} {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    G.Walk x x := Walk.cons hxy (Walk.cons hyz (Walk.cons hzx Walk.nil))
@[simp, grind =] theorem walk3_length {G : SimpleGraph V} {x y z : V} (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hzx : G.Adj z x) : (walk3 hxy hyz hzx).length = 3 := rfl
@[simp, grind =] theorem walk3_support {G : SimpleGraph V} {x y z : V} (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hzx : G.Adj z x) : (walk3 hxy hyz hzx).support = [x, y, z, x] := rfl
/-- Every triangle `walk3 hxy hyz hzx` in a simple graph is a simple cycle. -/
theorem walk3_isCycle {G : SimpleGraph V} {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hzx : G.Adj z x) : (walk3 hxy hyz hzx).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [walk3], by change [y, z, x].Nodup; simp [hyz.ne, hxy.ne', hzx.ne]⟩
  change [s(x, y), s(y, z), s(z, x)].Nodup
  have h1 := hxy.ne; have h2 := hyz.ne; have h3 := hzx.ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    Sym2.eq_iff]; grind
@[simp] theorem isCycleObstructionAt_walk3_zero (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    IsCycleObstructionAt H c (walk3 hxy hyz hzx) (0 : Fin 3) ↔ IsTwoStepObstruction H c hzx hxy :=
  by simp [IsCycleObstructionAt, walk3, IsTwoStepObstruction, EdgeLabeling.get_eq]
@[simp] theorem isCycleObstructionAt_walk3_one (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    IsCycleObstructionAt H c (walk3 hxy hyz hzx) (1 : Fin 3) ↔ IsTwoStepObstruction H c hxy hyz :=
  by simp [IsCycleObstructionAt, walk3, IsTwoStepObstruction, EdgeLabeling.get_eq]
@[simp] theorem isCycleObstructionAt_walk3_two (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    IsCycleObstructionAt H c (walk3 hxy hyz hzx) (2 : Fin 3) ↔ IsTwoStepObstruction H c hyz hzx :=
  by simp [IsCycleObstructionAt, walk3, IsTwoStepObstruction, EdgeLabeling.get_eq]
/-- Explicit obstruction-count formula for a 3-cycle `walk3 hxy hyz hzx`. -/
theorem cycleObstructionCount_walk3 (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    [Decidable (IsTwoStepObstruction H c hzx hxy)] [Decidable (IsTwoStepObstruction H c hxy hyz)]
    [Decidable (IsTwoStepObstruction H c hyz hzx)] :
    cycleObstructionCount H c (walk3 hxy hyz hzx) =
      (if IsTwoStepObstruction H c hzx hxy then 1 else 0) +
      (if IsTwoStepObstruction H c hxy hyz then 1 else 0) +
      (if IsTwoStepObstruction H c hyz hzx then 1 else 0) := by
  classical
  rw [cycleObstructionCount_def, Finset.card_filter]
  change (∑ i : Fin 3, if IsCycleObstructionAt H c (walk3 hxy hyz hzx) i then 1 else 0) = _
  rw [Fin.sum_univ_three]; simp only [add_assoc]
  congr 1; · simp only [isCycleObstructionAt_walk3_zero]
  congr 1; · simp only [isCycleObstructionAt_walk3_one]
  simp only [isCycleObstructionAt_walk3_two]
theorem isHCycle_walk3_iff (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    IsHCycle H c (walk3 hxy hyz hzx) ↔
      H.Adj (c.get x y hxy) (c.get y z hyz) ∧ H.Adj (c.get y z hyz) (c.get z x hzx) ∧
      H.Adj (c.get z x hzx) (c.get x y hxy) := by
  rw [← cycleObstructionCount_eq_zero_iff_isHCycle (walk3_isCycle hxy hyz hzx)]
  classical
  rw [cycleObstructionCount_walk3]; simp only [IsTwoStepObstruction]
  by_cases h1 : H.Adj (c.get z x hzx) (c.get x y hxy) <;>
    by_cases h2 : H.Adj (c.get x y hxy) (c.get y z hyz) <;>
    by_cases h3 : H.Adj (c.get y z hyz) (c.get z x hzx) <;> simp [h1, h2, h3]
/-- The closed walk `(x, y, z, w, x)` of length `4` in `G` formed by four adjacencies. -/
def walk4 {G : SimpleGraph V} {x y z w : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hzw : G.Adj z w) (hwx : G.Adj w x) : G.Walk x x :=
  Walk.cons hxy (Walk.cons hyz (Walk.cons hzw (Walk.cons hwx Walk.nil)))
@[simp, grind =] theorem walk4_length {G : SimpleGraph V} {x y z w : V} (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hzw : G.Adj z w) (hwx : G.Adj w x) : (walk4 hxy hyz hzw hwx).length = 4 :=
  rfl
@[simp, grind =] theorem walk4_support {G : SimpleGraph V} {x y z w : V} (hxy : G.Adj x y)
    (hyz : G.Adj y z) (hzw : G.Adj z w) (hwx : G.Adj w x) :
    (walk4 hxy hyz hzw hwx).support = [x, y, z, w, x] := rfl
/-- When diagonal vertices `x ≠ z` and `y ≠ w` are distinct, `walk4 hxy hyz hzw hwx` is a simple
cycle. -/
theorem walk4_isCycle {G : SimpleGraph V} {x y z w : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hzw : G.Adj z w) (hwx : G.Adj w x) (hxz : x ≠ z) (hyw : y ≠ w) :
    (walk4 hxy hyz hzw hwx).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by simp [walk4],
    by change [y, z, w, x].Nodup; simp [hyz.ne, hyw, hxy.ne', hzw.ne, hxz.symm, hwx.ne]⟩
  change [s(x, y), s(y, z), s(z, w), s(w, x)].Nodup
  have h1 := hxy.ne; have h2 := hyz.ne; have h3 := hzw.ne; have h4 := hwx.ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    Sym2.eq_iff]; grind
@[simp] theorem isCycleObstructionAt_walk4_zero (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {x y z w : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hwx : G.Adj w x) :
    IsCycleObstructionAt H c (walk4 hxy hyz hzw hwx) (0 : Fin 4) ↔ IsTwoStepObstruction H c hwx hxy
    := by simp [IsCycleObstructionAt, walk4, IsTwoStepObstruction, EdgeLabeling.get_eq]
@[simp] theorem isCycleObstructionAt_walk4_one (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {x y z w : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hwx : G.Adj w x) :
    IsCycleObstructionAt H c (walk4 hxy hyz hzw hwx) (1 : Fin 4) ↔ IsTwoStepObstruction H c hxy hyz
    := by simp [IsCycleObstructionAt, walk4, IsTwoStepObstruction, EdgeLabeling.get_eq]
@[simp] theorem isCycleObstructionAt_walk4_two (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {x y z w : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hwx : G.Adj w x) :
    IsCycleObstructionAt H c (walk4 hxy hyz hzw hwx) (2 : Fin 4) ↔ IsTwoStepObstruction H c hyz hzw
    := by simp [IsCycleObstructionAt, walk4, IsTwoStepObstruction, EdgeLabeling.get_eq]
@[simp] theorem isCycleObstructionAt_walk4_three (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {x y z w : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w)
    (hwx : G.Adj w x) :
    IsCycleObstructionAt H c (walk4 hxy hyz hzw hwx) (3 : Fin 4) ↔ IsTwoStepObstruction H c hzw hwx
    := by simp [IsCycleObstructionAt, walk4, IsTwoStepObstruction, EdgeLabeling.get_eq]
/-- Explicit obstruction-count formula for a 4-cycle `walk4 hxy hyz hzw hwx`. -/
theorem cycleObstructionCount_walk4 (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {x y z w : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w) (hwx : G.Adj w x)
    [Decidable (IsTwoStepObstruction H c hwx hxy)] [Decidable (IsTwoStepObstruction H c hxy hyz)]
    [Decidable (IsTwoStepObstruction H c hyz hzw)] [Decidable (IsTwoStepObstruction H c hzw hwx)] :
    cycleObstructionCount H c (walk4 hxy hyz hzw hwx) =
      (if IsTwoStepObstruction H c hwx hxy then 1 else 0) +
      (if IsTwoStepObstruction H c hxy hyz then 1 else 0) +
      (if IsTwoStepObstruction H c hyz hzw then 1 else 0) +
      (if IsTwoStepObstruction H c hzw hwx then 1 else 0) := by
  classical
  rw [cycleObstructionCount_def, Finset.card_filter]
  change (∑ i : Fin 4, if IsCycleObstructionAt H c (walk4 hxy hyz hzw hwx) i then 1 else 0) = _
  rw [Fin.sum_univ_four]; simp only [add_assoc]
  congr 1; · simp only [isCycleObstructionAt_walk4_zero]
  congr 1; · simp only [isCycleObstructionAt_walk4_one]
  congr 1
  · simp only [isCycleObstructionAt_walk4_two]
  · simp only [isCycleObstructionAt_walk4_three]
theorem isHCycle_walk4_iff (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {x y z w : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzw : G.Adj z w) (hwx : G.Adj w x)
    (hxz : x ≠ z) (hyw : y ≠ w) :
    IsHCycle H c (walk4 hxy hyz hzw hwx) ↔
      H.Adj (c.get x y hxy) (c.get y z hyz) ∧ H.Adj (c.get y z hyz) (c.get z w hzw) ∧
      H.Adj (c.get z w hzw) (c.get w x hwx) ∧ H.Adj (c.get w x hwx) (c.get x y hxy) := by
  rw [← cycleObstructionCount_eq_zero_iff_isHCycle (walk4_isCycle hxy hyz hzw hwx hxz hyw)]
  classical
  rw [cycleObstructionCount_walk4]; simp only [IsTwoStepObstruction]
  by_cases h1 : H.Adj (c.get w x hwx) (c.get x y hxy) <;>
    by_cases h2 : H.Adj (c.get x y hxy) (c.get y z hyz) <;>
    by_cases h3 : H.Adj (c.get y z hyz) (c.get z w hzw) <;>
    by_cases h4 : H.Adj (c.get z w hzw) (c.get w x hwx) <;> simp [h1, h2, h3, h4]

/-! #### $H$-Pancyclicity and $H$-Vertex-Pancyclicity -/
/-- An `H`-colored finite graph `(G, c)` is **`H`-pancyclic** if it contains an `H`-cycle of every
length `3 ≤ l ≤ |V(G)|`. -/
def IsHPancyclic (H : Digraph C) {G : SimpleGraph V} [Fintype V] (c : G.EdgeLabeling C) : Prop :=
  ∀ l : ℕ, 3 ≤ l → l ≤ Fintype.card V → ∃ (u : V) (p : G.Walk u u), IsHCycle H c p ∧ p.length = l
lemma isHPancyclic_def (H : Digraph C) {G : SimpleGraph V} [Fintype V] (c : G.EdgeLabeling C) :
    IsHPancyclic H c = ∀ l : ℕ, 3 ≤ l → l ≤ Fintype.card V →
      ∃ (u : V) (p : G.Walk u u), IsHCycle H c p ∧ p.length = l := rfl
/-- An `H`-colored finite graph `(G, c)` is **`H`-vertex-pancyclic** if every vertex lies on an
`H`-cycle of every length `3 ≤ l ≤ |V(G)|`. -/
def IsHVertexPancyclic (H : Digraph C) {G : SimpleGraph V} [Fintype V]
    (c : G.EdgeLabeling C) : Prop :=
  ∀ (x : V) (l : ℕ), 3 ≤ l → l ≤ Fintype.card V → ∃ p : G.Walk x x, IsHCycle H c p ∧ p.length = l
lemma isHVertexPancyclic_def (H : Digraph C) {G : SimpleGraph V} [Fintype V]
    (c : G.EdgeLabeling C) : IsHVertexPancyclic H c = ∀ (x : V) (l : ℕ),
      3 ≤ l → l ≤ Fintype.card V → ∃ p : G.Walk x x, IsHCycle H c p ∧ p.length = l := rfl
/-- Every `H`-vertex-pancyclic finite graph is `H`-pancyclic. -/
theorem IsHVertexPancyclic.isHPancyclic {H : Digraph C} {G : SimpleGraph V} [Fintype V]
    {c : G.EdgeLabeling C} (h : IsHVertexPancyclic H c) : IsHPancyclic H c := fun l hl3 hle ↦
  let ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V); ⟨x, h x l hl3 hle⟩
end HWalksAndObstructions

/-! ### 4. Equivalence Characterizations for Two-Step Paths and Cycles -/
section EquivalenceObservations
variable {V C : Type*}
/-- Five-way equivalence for two distinct edges `ux` and `vx` incident to `x` when `G_x` is
complete multipartite and `H` is symmetric. -/
theorem obs_equiv_tfae {H : Digraph C} (hH : H.IsSymmetric) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u v x : V} (hK : (kotzigGraph H c x).IsCompleteMultipartite)
    (hux : G.Adj u x) (hvx : G.Adj v x) (huv : u ≠ v) :
    [∀ P ∈ completePartiteParts (kotzigGraph H c x),
       ¬ ((⟨s(u, x), G.mk'_mem_incidenceSet_right_iff.mpr hux⟩ : G.incidenceSet x) ∈ P ∧
          (⟨s(v, x), G.mk'_mem_incidenceSet_right_iff.mpr hvx⟩ : G.incidenceSet x) ∈ P),
     (kotzigGraph H c x).Adj ⟨s(u, x), G.mk'_mem_incidenceSet_right_iff.mpr hux⟩
       ⟨s(v, x), G.mk'_mem_incidenceSet_right_iff.mpr hvx⟩,
     H.Adj (c.get u x hux) (c.get v x hvx),
     ¬ IsWalkObstructionAt H c (Walk.cons hux (Walk.cons hvx.symm Walk.nil)) 1 (le_refl 1)
       (by simp),
     IsHPath H c (Walk.cons hux (Walk.cons hvx.symm Walk.nil))].TFAE := by
  have hene : (⟨s(u, x), G.mk'_mem_incidenceSet_right_iff.mpr hux⟩ : G.incidenceSet x) ≠
      ⟨s(v, x), G.mk'_mem_incidenceSet_right_iff.mpr hvx⟩ := fun heq ↦ by
    rcases Sym2.eq_iff.mp (Subtype.ext_iff.mp heq) with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    exacts [huv rfl, hux.ne rfl]
  have hc_xv : c.get x v hvx.symm = c.get v x hvx := EdgeLabeling.get_comm v x hvx.symm
  have hpath : (Walk.cons hux (Walk.cons hvx.symm Walk.nil)).IsPath := by
    rw [Walk.isPath_def]; change [u, x, v].Nodup; simp [hux.ne, huv, hvx.ne']
  tfae_have 1 ↔ 2 := (adj_iff_forall_completePartiteParts_not_and hK).symm
  tfae_have 2 ↔ 3 := by
    rw [kotzigGraph_adj hH]; exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨hene, hadj⟩⟩
  tfae_have 3 ↔ 4 := by
    rw [isWalkObstructionAt_two_step, IsTwoStepObstruction, Classical.not_not, hc_xv]
  tfae_have 3 ↔ 5 := by simp [isHPath_iff, isHWalk_cons, hpath, ← EdgeLabeling.get_eq, hc_xv]
  tfae_finish
/-- Companion equivalence in `kotzigNeighborGraph H c x`. -/
theorem samePart_kotzigNeighborGraph_iff_obstruction {H : Digraph C} (hH : H.IsSymmetric)
    {G : SimpleGraph V} (c : G.EdgeLabeling C) {u v x : V}
    (hux : G.Adj u x) (hvx : G.Adj v x) (huv : u ≠ v) :
    SamePart (kotzigNeighborGraph H c x) ⟨u, hux.symm⟩ ⟨v, hvx.symm⟩ ↔
      IsTwoStepObstruction H c hux hvx.symm := by
  have hne : (⟨u, hux.symm⟩ : G.neighborSet x) ≠ ⟨v, hvx.symm⟩ := fun h ↦ huv (Subtype.ext_iff.mp h)
  rw [samePart_iff, kotzigNeighborGraph_adj hH, not_and, IsTwoStepObstruction,
    EdgeLabeling.get_comm u x hux.symm]; exact ⟨fun h ↦ h hne, fun h _ ↦ h⟩
/-- The incident edge of `p` entering `p.getVert i.val` at modular index `i : Fin p.length`. -/
def cycleIncomingEdge {G : SimpleGraph V} {u : V} (p : G.Walk u u) (i : Fin p.length) :
    G.incidenceSet (p.getVert i.val) :=
  ⟨(p.edgeList[(i.val + p.length - 1) % p.length]'(by
      rw [Walk.length_edgeList]; exact Nat.mod_lt _ i.pos)).1, by
    let j := (i.val + p.length - 1) % p.length
    have hj : j < p.edgeList.length := by rw [Walk.length_edgeList]; exact Nat.mod_lt _ i.pos
    rw [Walk.edgeList_getElem p hj]
    have hsucc : p.getVert (j + 1) = p.getVert i.val := by
      by_cases hi0 : i.val = 0
      · have hj_eq : j = p.length - 1 := by
          dsimp [j]; rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hj_eq, show p.length - 1 + 1 = p.length by omega, hi0, Walk.getVert_length,
          Walk.getVert_zero]
      · have hj_eq : j = i.val - 1 := by
          dsimp [j]; rw [show i.val + p.length - 1 = (i.val - 1) + p.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hj_eq, show i.val - 1 + 1 = i.val by omega]
    refine ⟨p.adj_getVert_succ (Walk.length_edgeList p ▸ hj), ?_⟩
    rw [← hsucc]; exact Sym2.mem_mk_right _ _⟩
/-- The incident edge of `p` leaving `p.getVert i.val` at modular index `i : Fin p.length`. -/
def cycleOutgoingEdge {G : SimpleGraph V} {u : V} (p : G.Walk u u) (i : Fin p.length) :
    G.incidenceSet (p.getVert i.val) :=
  ⟨(p.edgeList[i.val]'(by rw [Walk.length_edgeList]; exact i.isLt)).1, by
    have hi : i.val < p.edgeList.length := by rw [Walk.length_edgeList]; exact i.isLt
    rw [Walk.edgeList_getElem p hi]; exact ⟨p.adj_getVert_succ i.isLt, Sym2.mem_mk_left _ _⟩⟩
/-- Four-way equivalence for a cycle `p : G.Walk u u` (`hp : p.IsCycle`) when `H` is symmetric and
every Kotzig auxiliary graph `kotzigGraph H c x` is complete multipartite. -/
theorem obs_equiv4_tfae {H : Digraph C} (hH : H.IsSymmetric) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    [IsHCycle H c p,
     ((p.edgeList.map (c ·)) ++ (p.firstEdgeColor? c).toList).IsChain H.Adj,
     ∀ i : Fin p.length, ¬ IsCycleObstructionAt H c p i,
     ∀ i : Fin p.length, ∀ P ∈ completePartiteParts (kotzigGraph H c (p.getVert i.val)),
       ¬ (cycleIncomingEdge p i ∈ P ∧ cycleOutgoingEdge p i ∈ P)].TFAE := by
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  have hlen_el : p.edgeList.length = p.length := Walk.length_edgeList p
  have hnd : p.edgeList.Nodup := by
    rw [← List.nodup_map_iff Subtype.val_injective, Walk.edgeList_map_val]; exact hp.edges_nodup
  tfae_have 1 ↔ 2 := by
    rw [isHCycle_iff, cyclicColorList_isChain_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hp, h⟩⟩
  tfae_have 2 ↔ 3 := by
    rw [cyclicColorList_isChain_iff, forall_not_isCycleObstructionAt_iff hp.not_nil]
  tfae_have 3 ↔ 4 := by
    refine forall_congr' fun i ↦ ?_
    rw [← adj_iff_forall_completePartiteParts_not_and (hK (p.getVert i.val)),
      kotzigGraph_adj hH, IsCycleObstructionAt, Classical.not_not]
    have hne_idx : (i.val + p.length - 1) % p.length ≠ i.val := by
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show i.val + p.length - 1 = (i.val - 1) + p.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hne_edge : cycleIncomingEdge p i ≠ cycleOutgoingEdge p i := fun heq ↦ by
      have hval1 : (cycleIncomingEdge p i).1 = (cycleOutgoingEdge p i).1 := congrArg Subtype.val heq
      have hval : p.edgeList[(i.val + p.length - 1) % p.length]'(by
          rw [hlen_el]; exact Nat.mod_lt _ i.pos) =
          p.edgeList[i.val]'(by rw [hlen_el]; exact i.isLt) := Subtype.ext hval1
      exact hne_idx <| congrArg Fin.val <| List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨(i.val + p.length - 1) % p.length, by rw [hlen_el]; exact Nat.mod_lt _ i.pos⟩)
        (a₂ := ⟨i.val, by rw [hlen_el]; exact i.isLt⟩) hval
    exact ⟨fun hadj ↦ ⟨hne_edge, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
  tfae_finish
end EquivalenceObservations

/-! ### 5. Tournament Outdegree Bound and the $H$-Dependence Property -/
section HDependence
variable {V C : Type*}
/-- Every finite tournament `T` on `V` satisfies `Fintype.card V - 1 ≤ 2 * T.maxOutDegree`. -/
theorem tournament_card_sub_one_le_two_mul_maxOutDegree [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) : Fintype.card V - 1 ≤ 2 * T.maxOutDegree := by
  by_cases hn0 : Fintype.card V = 0
  · omega
  · have hsum : ∑ v : V, T.outDegree v = (Fintype.card V).choose 2 :=
      T.sum_outDegree_eq_arcCount.trans hT.arcCount_eq_choose_two
    have hle : (Fintype.card V).choose 2 ≤ Fintype.card V * T.maxOutDegree := by
      rw [← hsum]; exact (Finset.sum_le_sum fun v _ ↦ T.outDegree_le_maxOutDegree v).trans (by simp)
    have h2 : Fintype.card V * (Fintype.card V - 1) = 2 * (Fintype.card V).choose 2 := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _))]
    have hmul : Fintype.card V * (Fintype.card V - 1) ≤ Fintype.card V * (2 * T.maxOutDegree) :=
      calc Fintype.card V * (Fintype.card V - 1) = 2 * (Fintype.card V).choose 2 := h2
        _ ≤ 2 * (Fintype.card V * T.maxOutDegree) := Nat.mul_le_mul_left 2 hle
        _ = Fintype.card V * (2 * T.maxOutDegree) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero hn0)
/-- Real-valued tournament maximum-outdegree lower bound `(n - 1) / 2 ≤ Δ⁺(T)` (`n ≥ 1`). -/
theorem tournament_card_sub_one_div_two_le_maxOutDegree [Fintype V] {T : Digraph V}
    (hT : T.IsTournament) (hn : 1 ≤ Fintype.card V) :
    ((Fintype.card V : ℝ) - 1) / 2 ≤ (T.maxOutDegree : ℝ) := by
  have hnat : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ ((2 * T.maxOutDegree : ℕ) : ℝ) :=
    Nat.cast_le.mpr (tournament_card_sub_one_le_two_mul_maxOutDegree hT)
  rw [Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hnat
  exact (div_le_iff₀ two_pos).mpr (by simpa [mul_comm] using hnat)
/-- `A : Set V` has **`H`-dependence** with respect to `v ∉ A` if every triangle `(v, a, a', v)`
with `a, a' ∈ A` has `a` or `a'` as an obstruction. -/
def HasHDependence (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) (A : Set V)
    (v : V) : Prop :=
  v ∉ A ∧ ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃a' : V⦄, a' ∈ A →
    ∀ (hva : G.Adj v a) (haa' : G.Adj a a') (ha'v : G.Adj a' v),
      IsTwoStepObstruction H c hva haa' ∨ IsTwoStepObstruction H c haa' ha'v
lemma hasHDependence_def (H : Digraph C) {G : SimpleGraph V} (c : G.EdgeLabeling C) (A : Set V)
    (v : V) : HasHDependence H c A v = (v ∉ A ∧ ∀ ⦃a : V⦄, a ∈ A → ∀ ⦃a' : V⦄, a' ∈ A →
      ∀ (hva : G.Adj v a) (haa' : G.Adj a a') (ha'v : G.Adj a' v),
        IsTwoStepObstruction H c hva haa' ∨ IsTwoStepObstruction H c haa' ha'v) := rfl
/-- Every subset `A' ⊆ A` inherits `HasHDependence` with respect to `v`. -/
theorem HasHDependence.subset {H : Digraph C} {G : SimpleGraph V} {c : G.EdgeLabeling C}
    {A A' : Set V} {v : V} (hA : HasHDependence H c A v) (hsub : A' ⊆ A) :
    HasHDependence H c A' v :=
  ⟨fun hv' ↦ hA.1 (hsub hv'), fun _ ha _ ha' ↦ hA.2 (hsub ha) (hsub ha')⟩
private lemma notMem_ne_of_mem {α : Type*} {x y : α} {s : Set α} (hx : x ∉ s) (hy : y ∈ s) :
    x ≠ y := fun h ↦ hx (h ▸ hy)
/-- Criterion for `HasHDependence` on `(⊤ : SimpleGraph V)` from distinct pairs `a ≠ a'` in `A`. -/
theorem hasHDependence_top_of_forall {H : Digraph C} {c : TopEdgeLabeling V C} {A : Set V} {v : V}
    (hv : v ∉ A) (hobs : ∀ ⦃a : V⦄ (ha : a ∈ A) ⦃a' : V⦄ (ha' : a' ∈ A) (hne : a ≠ a'),
      IsTwoStepObstruction H c (show (⊤ : SimpleGraph V).Adj v a from fun h ↦ hv (h ▸ ha)) hne ∨
        IsTwoStepObstruction H c hne
          (show (⊤ : SimpleGraph V).Adj a' v from fun h ↦ hv (h.symm ▸ ha'))) :
    HasHDependence H c A v := ⟨hv, fun _ ha _ ha' _ hne _ ↦ hobs ha ha' hne⟩
private lemma card_induce_top_neighborSet {A : Set V} [Fintype A] (u : A)
    [Fintype (((⊤ : SimpleGraph V).induce A).neighborSet u)] :
    Fintype.card (((⊤ : SimpleGraph V).induce A).neighborSet u) = Fintype.card A - 1 := by
  classical
  let eqv : (((⊤ : SimpleGraph V).induce A).neighborSet u) ≃ ↑(Finset.univ.erase u) :=
    { toFun := fun y ↦ ⟨y.1, Finset.mem_erase.mpr
        ⟨fun h ↦ y.2 (congrArg Subtype.val h.symm), Finset.mem_univ _⟩⟩
      invFun := fun y ↦ ⟨y.1, Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp y.2).1.symm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ]
private lemma inducedPartiteNumber_congr (H : Digraph C) {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {S₁ S₂ : Set V} (h : S₁ = S₂) (x : S₁) :
    inducedPartiteNumber H c S₁ x = inducedPartiteNumber H c S₂ ⟨x.1, h ▸ x.2⟩ := by subst h; rfl
/-- Part (1) of the `$H$-dependence` bound: some `a : A` satisfies
`2 * inducedPartiteNumber H c A a ≤ A.ncard + 1`. -/
theorem exists_inducedPartiteNumber_le_one_of_hasHDependence {H : Digraph C} (hH : H.IsSymmetric)
    {c : TopEdgeLabeling V C} (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    {A : Set V} (hAfin : A.Finite) (hAne : A.Nonempty) {v : V} (hdep : HasHDependence H c A v) :
    ∃ a : A, 2 * inducedPartiteNumber H c A a ≤ A.ncard + 1 := by
  classical
  let _ : Fintype A := hAfin.fintype
  have hcardA : A.ncard = Fintype.card A := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have _ : Nonempty A := hAne.to_subtype
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let Obs : A → A → Prop := fun x y ↦
    ∃ (hvx : (⊤ : SimpleGraph V).Adj v x.1) (hxy : (⊤ : SimpleGraph V).Adj x.1 y.1),
      IsTwoStepObstruction H c hvx hxy
  have hObs_total : ∀ ⦃x y : A⦄, x ≠ y → Obs x y ∨ Obs y x := fun {x y} hne ↦ by
    have hvx : (⊤ : SimpleGraph V).Adj v x.1 := notMem_ne_of_mem hdep.1 x.2
    have hyv : (⊤ : SimpleGraph V).Adj y.1 v := (notMem_ne_of_mem hdep.1 y.2).symm
    have hxy : (⊤ : SimpleGraph V).Adj x.1 y.1 := Subtype.coe_ne_coe.mpr hne
    exact (hdep.2 x.2 y.2 hvx hxy hyv).elim (fun h1 ↦ .inl ⟨hvx, hxy, h1⟩)
      fun h2 ↦ .inr ⟨hyv.symm, hxy.symm, (isTwoStepObstruction_symm_iff hH c hxy hyv).mpr h2⟩
  let T : Digraph A := { Adj := fun x y ↦ x ≠ y ∧ Obs x y ∧ (¬ Obs y x ∨ eA x < eA y) }
  have hT : T.IsTournament := by
    rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun x hx ↦ hx.1 rfl, fun x y hne ↦ ?_⟩
    have hnot_both : ¬ (T.Adj x y ∧ T.Adj y x) := fun ⟨⟨_, hx1, hx2⟩, ⟨_, hy1, hy2⟩⟩ ↦ by
      rcases hx2 with hny | hlt1; · exact hny hy1
      rcases hy2 with hnx | hlt2; exacts [hnx hx1, by omega]
    have hor : T.Adj x y ∨ T.Adj y x := by
      have hne_fin : eA x ≠ eA y := eA.injective.ne hne
      rcases hObs_total hne with hxy | hyx
      · by_cases hyx' : Obs y x
        · exact if hlt : eA x < eA y then .inl ⟨hne, hxy, .inr hlt⟩
            else .inr ⟨hne.symm, hyx', .inr (by omega)⟩
        · exact .inl ⟨hne, hxy, .inl hyx'⟩
      · by_cases hxy' : Obs x y
        · exact if hlt : eA x < eA y then .inl ⟨hne, hxy', .inr hlt⟩
            else .inr ⟨hne.symm, hyx, .inr (by omega)⟩
        · exact .inr ⟨hne.symm, hyx, .inl hxy'⟩
    exact ⟨fun h1 h2 ↦ hnot_both ⟨h1, h2⟩, fun hnot2 ↦ hor.resolve_right hnot2⟩
  obtain ⟨u, -, hu_max⟩ := Finset.exists_max_image Finset.univ T.outDegree Finset.univ_nonempty
  have hmax_le : T.maxOutDegree ≤ T.outDegree u := by
    rw [Digraph.maxOutDegree_def]; exact Finset.sup_le fun x hx ↦ hu_max x hx
  have htourn : Fintype.card A - 1 ≤ 2 * T.outDegree u :=
    (tournament_card_sub_one_le_two_mul_maxOutDegree hT).trans (Nat.mul_le_mul_left 2 hmax_le)
  let cA := EdgeLabeling.pullback c (Embedding.induce A).toHom
  let Γu := kotzigNeighborGraph H cA u
  have hΓu_mp : Γu.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H cA u).mp
      (kotzigGraph_induce_isCompleteMultipartite H c A hK u)
  have hl_eq : inducedPartiteNumber H c A u = completePartiteNumber Γu :=
    completePartiteNumber_kotzigGraph_eq_neighbor H cA u
  have hcardNu := card_induce_top_neighborSet u
  by_cases hs0 : T.outDegree u = 0
  · refine ⟨u, ?_⟩
    have _ : IsEmpty (((⊤ : SimpleGraph V).induce A).neighborSet u) :=
      Fintype.card_eq_zero_iff.mp (by omega)
    rw [hl_eq, completePartiteNumber_of_isEmpty]; omega
  · let embN : ↑(T.outNeighborSet u) → ((⊤ : SimpleGraph V).induce A).neighborSet u := fun y ↦
      ⟨y.1, Subtype.coe_ne_coe.mpr y.2.1⟩
    have hemb_inj : Function.Injective embN := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : ((⊤ : SimpleGraph V).induce A).neighborSet u → A) h)
    let I : Set (((⊤ : SimpleGraph V).induce A).neighborSet u) := Set.range embN
    have hI_card : I.ncard = T.outDegree u := by
      rw [Set.ncard_range_of_injective hemb_inj, T.outDegree_def, ← Nat.card_coe_set_eq]
    have hI_ne : I.Nonempty := (Set.ncard_pos (Set.toFinite I)).mp (by omega)
    have hKu_mp := (kotzigGraph_isCompleteMultipartite_iff_neighbor H c u.1).mp (hK u.1)
    have hI_indep : Γu.IsIndepSet I := by
      rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hne hadj; rw [kotzigNeighborGraph_adj hH] at hadj
      rcases y₁.2.2.1 with ⟨hvu₁, huy₁, hobs₁⟩; rcases y₂.2.2.1 with ⟨_, huy₂, hobs₂⟩
      have hsp₁ := (samePart_kotzigNeighborGraph_iff_obstruction hH c hvu₁ huy₁.symm
        (notMem_ne_of_mem hdep.1 y₁.1.2)).mpr hobs₁
      have hsp₂ := (samePart_kotzigNeighborGraph_iff_obstruction hH c hvu₁ huy₂.symm
        (notMem_ne_of_mem hdep.1 y₂.1.2)).mpr hobs₂
      have hsp12 := hsp₁.symm.trans hKu_mp hsp₂
      have hy12 : (⟨y₁.1.1, huy₁⟩ : (⊤ : SimpleGraph V).neighborSet u.1) ≠ ⟨y₂.1.1, huy₂⟩ :=
        fun h ↦ hne (Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : (⊤ : SimpleGraph V).neighborSet u.1 → V) h)))
      rw [samePart_iff, kotzigNeighborGraph_adj hH, not_and] at hsp12; exact hsp12 hy12 hadj.2
    have hle_parts := completePartiteNumber_le_card_sub_add_one hΓu_mp hI_indep hI_ne
    have hs_le : I.ncard ≤ Fintype.card (((⊤ : SimpleGraph V).induce A).neighborSet u) :=
      (Set.ncard_le_ncard (Set.subset_univ I) (Set.toFinite _)).trans
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
    refine ⟨u, ?_⟩; rw [hl_eq, hcardA]; rw [hcardNu, hI_card] at hle_parts hs_le; omega
private lemma inducedPartiteNumber_insert_le_of_same_obstructions {H : Digraph C}
    (hH : H.IsSymmetric) {c : TopEdgeLabeling V C}
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    {A' : Set V} (hA'fin : A'.Finite) {v a a' b : V} (hv : v ∉ insert a A')
    (ha_not : a ∉ A') (ha' : a' ∈ A') (hb : b ∈ A') (ha'b : a' ≠ b)
    (hobs_b : IsTwoStepObstruction H c
      (show (⊤ : SimpleGraph V).Adj v a' from notMem_ne_of_mem hv (Set.mem_insert_of_mem a ha'))
      ha'b)
    (hobs_a : IsTwoStepObstruction H c
      (show (⊤ : SimpleGraph V).Adj v a' from notMem_ne_of_mem hv (Set.mem_insert_of_mem a ha'))
      (show (⊤ : SimpleGraph V).Adj a' a from fun h ↦ ha_not (h ▸ ha'))) :
    inducedPartiteNumber H c (insert a A') ⟨a', Set.mem_insert_of_mem a ha'⟩ ≤
      inducedPartiteNumber H c A' ⟨a', ha'⟩ := by
  let A := insert a A'
  have _ : Fintype A' := hA'fin.fintype; have _ : Fintype A := (hA'fin.insert a).fintype
  let xA : A := ⟨a', Set.mem_insert_of_mem a ha'⟩; let xA' : A' := ⟨a', ha'⟩
  let ΓA := kotzigNeighborGraph H (EdgeLabeling.pullback c (Embedding.induce A).toHom) xA
  let ΓA' := kotzigNeighborGraph H (EdgeLabeling.pullback c (Embedding.induce A').toHom) xA'
  rw [inducedPartiteNumber_def, inducedPartiteNumber_def,
    completePartiteNumber_kotzigGraph_eq_neighbor, completePartiteNumber_kotzigGraph_eq_neighbor]
  have hΓA_mp : ΓA.IsCompleteMultipartite :=
    (kotzigGraph_isCompleteMultipartite_iff_neighbor H _ xA).mp
      (kotzigGraph_induce_isCompleteMultipartite H c A hK xA)
  have hKa'_mp := (kotzigGraph_isCompleteMultipartite_iff_neighbor H c a').mp (hK a')
  have hva' : (⊤ : SimpleGraph V).Adj v a' := notMem_ne_of_mem hv (Set.mem_insert_of_mem a ha')
  have ha'a : (⊤ : SimpleGraph V).Adj a' a := fun h ↦ ha_not (h ▸ ha')
  have hsp_vb := (samePart_kotzigNeighborGraph_iff_obstruction hH c hva' ha'b.symm
    (notMem_ne_of_mem hv (Set.mem_insert_of_mem a hb))).mpr hobs_b
  have hsp_va := (samePart_kotzigNeighborGraph_iff_obstruction hH c hva' ha'a.symm
    (notMem_ne_of_mem hv (Set.mem_insert a A'))).mpr hobs_a
  have hsp_ab := hsp_va.symm.trans hKa'_mp hsp_vb
  have hab_ne : a ≠ b := fun h ↦ ha_not (h ▸ hb)
  have hnot_adj_ab : ¬ H.Adj (c.get a' a ha'a) (c.get a' b ha'b) := by
    rw [samePart_iff, kotzigNeighborGraph_adj hH, not_and] at hsp_ab
    exact hsp_ab (fun h ↦ hab_ne (Subtype.ext_iff.mp h))
  let incl : ((⊤ : SimpleGraph V).induce A').neighborSet xA' →
      ((⊤ : SimpleGraph V).induce A).neighborSet xA :=
    fun y ↦ ⟨⟨y.1.1, Set.mem_insert_of_mem a y.1.2⟩, y.2⟩
  let bN' : ((⊤ : SimpleGraph V).induce A').neighborSet xA' := ⟨⟨b, hb⟩, ha'b⟩
  let aN : ((⊤ : SimpleGraph V).induce A).neighborSet xA := ⟨⟨a, Set.mem_insert a A'⟩, ha'a⟩
  have hnot_ΓA_ab : ¬ ΓA.Adj aN (incl bN') := by
    rw [kotzigNeighborGraph_adj hH, not_and]; intro _; exact hnot_adj_ab
  let Ψ : completePartiteParts ΓA' → Set (((⊤ : SimpleGraph V).induce A).neighborSet xA) :=
    fun S ↦ {u | ¬ ΓA.Adj (incl S.2.choose) u}
  have hsub : completePartiteParts ΓA ⊆ Ψ '' Set.univ := by
    rintro Q ⟨w, rfl⟩
    have hw_rep : ∃ y' : ((⊤ : SimpleGraph V).induce A').neighborSet xA',
        ({u | ¬ ΓA.Adj w u} : Set _) = {u | ¬ ΓA.Adj (incl y') u} := by
      rcases w.1.2 with hw_eq | hw_mem
      · refine ⟨bN', Set.ext fun u ↦ ?_⟩; rw [show w = aN from Subtype.ext (Subtype.ext hw_eq)]
        exact ⟨fun h1 ↦ hΓA_mp.trans (incl bN') aN u (fun h ↦ hnot_ΓA_ab h.symm) h1,
          fun h2 ↦ hΓA_mp.trans aN (incl bN') u hnot_ΓA_ab h2⟩
      · exact ⟨⟨⟨w.1.1, hw_mem⟩, w.2⟩, rfl⟩
    obtain ⟨y', hy'_eq⟩ := hw_rep
    let hmem : ({u' | ¬ ΓA'.Adj y' u'} : Set _) ∈ completePartiteParts ΓA' := ⟨y', rfl⟩
    refine ⟨⟨{u' | ¬ ΓA'.Adj y' u'}, hmem⟩, Set.mem_univ _, ?_⟩; rw [hy'_eq]
    have hy'_in : y' ∈ ({u' | ¬ ΓA'.Adj hmem.choose u'} : Set _) :=
      hmem.choose_spec ▸ ΓA'.loopless.irrefl y'
    have hnot_choose : ¬ ΓA.Adj (incl hmem.choose) (incl y') := by
      rw [kotzigNeighborGraph_adj hH, not_and]; intro hne
      have h1 : ¬ ΓA'.Adj hmem.choose y' := hy'_in
      rw [kotzigNeighborGraph_adj hH, not_and] at h1; exact h1 fun h ↦ hne (congrArg incl h)
    ext u
    exact ⟨fun h1 ↦ hΓA_mp.trans (incl y') (incl hmem.choose) u (fun h ↦ hnot_choose h.symm) h1,
      fun h2 ↦ hΓA_mp.trans (incl hmem.choose) (incl y') u hnot_choose h2⟩
  calc completePartiteNumber ΓA ≤ (Ψ '' Set.univ).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Set.univ : Set (completePartiteParts ΓA')).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = completePartiteNumber ΓA' := by
      rw [Set.ncard_univ, completePartiteNumber_def, Nat.card_coe_set_eq]
/-- Full `$H$-dependence` proposition (parts (1) and (2)): there exists `a : A` with
`2 * inducedPartiteNumber H c A a ≤ A.ncard + 1`, and if `2 ≤ A.ncard`, some `b : A` (`a ≠ b`)
makes `a` an obstruction of `(v, a, b)`. -/
theorem exists_inducedPartiteNumber_le_of_hasHDependence {H : Digraph C} (hH : H.IsSymmetric)
    {c : TopEdgeLabeling V C} (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite)
    {A : Set V} (hAfin : A.Finite) (hAne : A.Nonempty) {v : V} (hdep : HasHDependence H c A v) :
    ∃ a : A, 2 * inducedPartiteNumber H c A a ≤ A.ncard + 1 ∧
      (2 ≤ A.ncard → ∃ (b : A) (hva : (⊤ : SimpleGraph V).Adj v a.1)
        (hab : (⊤ : SimpleGraph V).Adj a.1 b.1), IsTwoStepObstruction H c hva hab) := by
  suffices hmain : ∀ (m : ℕ) {S : Set V} (hSfin : S.Finite) (hSne : S.Nonempty) (hm : S.ncard = m)
      {w : V} (hd : HasHDependence H c S w),
      ∃ a : S, 2 * inducedPartiteNumber H c S a ≤ m + 1 ∧
        (2 ≤ m → ∃ (b : S) (hwa : (⊤ : SimpleGraph V).Adj w a.1)
          (hab : (⊤ : SimpleGraph V).Adj a.1 b.1), IsTwoStepObstruction H c hwa hab) from
    hmain A.ncard hAfin hAne rfl hdep
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hSfin hSne hm w hd
    by_cases hm2 : 2 ≤ m
    · obtain ⟨a, ha_le⟩ := exists_inducedPartiteNumber_le_one_of_hasHDependence hH hK hSfin hSne hd
      rw [hm] at ha_le
      by_cases hex : ∃ (b : S) (hwa : (⊤ : SimpleGraph V).Adj w a.1)
          (hab : (⊤ : SimpleGraph V).Adj a.1 b.1), IsTwoStepObstruction H c hwa hab
      · exact ⟨a, ha_le, fun _ ↦ hex⟩
      · push Not at hex
        let A' : Set V := S \ {a.1}
        have hA'fin : A'.Finite := hSfin.sdiff
        have hA'_card : A'.ncard = m - 1 := by
          change (S \ {a.1}).ncard = m - 1; rw [Set.ncard_sdiff_singleton_of_mem a.2, hm]
        have hA'_ne : A'.Nonempty := (Set.ncard_pos hA'fin).mp (by omega)
        have hA'_dep : HasHDependence H c A' w := hd.subset Set.sdiff_subset
        have hins : insert a.1 A' = S :=
          Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem a.2)
        have ha_not : a.1 ∉ A' := fun h ↦ h.2 rfl
        by_cases hm3 : m = 2
        · obtain ⟨b0, hb0⟩ := hA'_ne; have hab0 : a.1 ≠ b0 := fun h ↦ hb0.2 h.symm
          have hva : (⊤ : SimpleGraph V).Adj w a.1 := notMem_ne_of_mem hd.1 a.2
          have hb0v : (⊤ : SimpleGraph V).Adj b0 w := (notMem_ne_of_mem hd.1 hb0.1).symm
          have hobs_b0 : IsTwoStepObstruction H c hb0v.symm hab0.symm :=
            (hd.2 a.2 hb0.1 hva hab0 hb0v).elim (fun h1 ↦ (hex ⟨b0, hb0.1⟩ hva hab0 h1).elim)
              (isTwoStepObstruction_symm_iff hH c hab0 hb0v).mpr
          let bA : S := ⟨b0, hb0.1⟩; classical
          let _ : Fintype S := hSfin.fintype
          have hcardS : Fintype.card S = 2 := by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hm, hm3]
          have hle_b : inducedPartiteNumber H c S bA ≤ 1 := by
            rw [inducedPartiteNumber_def, completePartiteNumber_kotzigGraph_eq_neighbor]
            refine (completePartiteNumber_le_card _).trans ?_
            rw [card_induce_top_neighborSet bA, hcardS]
          exact ⟨bA, by omega, fun _ ↦ ⟨a, hb0v.symm, hab0.symm, hobs_b0⟩⟩
        · obtain ⟨a', ha'_le, ha'_obs⟩ := ih (m - 1) (by omega) hA'fin hA'_ne hA'_card hA'_dep
          obtain ⟨b', hwa', hab', hobs_b'⟩ := ha'_obs (by omega)
          have haa' : a.1 ≠ a'.1 := fun h ↦ a'.2.2 h.symm
          have hva : (⊤ : SimpleGraph V).Adj w a.1 := notMem_ne_of_mem hd.1 a.2
          have ha'v : (⊤ : SimpleGraph V).Adj a'.1 w := (notMem_ne_of_mem hd.1 a'.2.1).symm
          have hobs_a'a : IsTwoStepObstruction H c ha'v.symm haa'.symm :=
            (hd.2 a.2 a'.2.1 hva haa' ha'v).elim (fun h1 ↦ (hex ⟨a'.1, a'.2.1⟩ hva haa' h1).elim)
              (isTwoStepObstruction_symm_iff hH c haa' ha'v).mpr
          have hle_ins' :
              inducedPartiteNumber H c (insert a.1 A') ⟨a'.1, Set.mem_insert_of_mem a.1 a'.2⟩ ≤
                inducedPartiteNumber H c A' a' :=
            inducedPartiteNumber_insert_le_of_same_obstructions hH hK hA'fin
              (hins.symm ▸ hd.1) ha_not a'.2 b'.2 hab' hobs_b' hobs_a'a
          let aA : S := ⟨a'.1, a'.2.1⟩
          have heq_ins : inducedPartiteNumber H c S aA =
              inducedPartiteNumber H c (insert a.1 A') ⟨a'.1, Set.mem_insert_of_mem a.1 a'.2⟩ :=
            (inducedPartiteNumber_congr H c hins ⟨a'.1, Set.mem_insert_of_mem a.1 a'.2⟩).symm
          exact ⟨aA, by omega, fun _ ↦ ⟨⟨b'.1, b'.2.1⟩, hwa', hab', hobs_b'⟩⟩
    · obtain ⟨a, ha_le⟩ := exists_inducedPartiteNumber_le_one_of_hasHDependence hH hK hSfin hSne hd
      rw [hm] at ha_le; exact ⟨a, ha_le, fun h2 ↦ (hm2 h2).elim⟩
/-- Real-valued division-by-2 corollary `(inducedPartiteNumber H c A a : ℝ) ≤ (A.ncard + 1) / 2`. -/
theorem exists_inducedPartiteNumber_le_div_two_of_hasHDependence {H : Digraph C}
    (hH : H.IsSymmetric) {c : TopEdgeLabeling V C}
    (hK : ∀ x : V, (kotzigGraph H c x).IsCompleteMultipartite) {A : Set V} (hAfin : A.Finite)
    (hAne : A.Nonempty) {v : V} (hdep : HasHDependence H c A v) :
    ∃ a : A, (inducedPartiteNumber H c A a : ℝ) ≤ ((A.ncard : ℝ) + 1) / 2 ∧
      (2 ≤ A.ncard → ∃ (b : A) (hva : (⊤ : SimpleGraph V).Adj v a.1)
        (hab : (⊤ : SimpleGraph V).Adj a.1 b.1), IsTwoStepObstruction H c hva hab) := by
  obtain ⟨a, ha_le, ha_obs⟩ :=
    exists_inducedPartiteNumber_le_of_hasHDependence hH hK hAfin hAne hdep
  refine ⟨a, (le_div_iff₀ two_pos).mpr ?_, ha_obs⟩
  have hcast : ((2 * inducedPartiteNumber H c A a : ℕ) : ℝ) ≤ ((A.ncard + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr ha_le
  simpa [Nat.cast_mul, mul_comm] using hcast
end HDependence

/-! ### 6. Color Degree and Specialization to Loopless Complete $H = K_C$ -/
section ProperSpecialization
variable {V C : Type*}
/-- `c.colorDegree x` equals the `Set.ncard` of edge colors on `G.incidenceSet x`. -/
theorem colorDegree_eq_ncard_image_incidenceSet {G : SimpleGraph V} (c : G.EdgeLabeling C)
    (x : V) : c.colorDegree x =
      ((fun e : G.incidenceSet x ↦ c ⟨e.1, G.incidenceSet_subset x e.2⟩) '' Set.univ).ncard := by
  rw [EdgeLabeling.colorDegree_def]; congr 1; ext k
  simp only [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_image, Set.mem_univ, true_and]
  refine ⟨fun ⟨u, hxu, hk⟩ ↦ ⟨⟨s(x, u), G.mk'_mem_incidenceSet_left_iff.mpr hxu⟩,
    (c.get_eq x u hxu).symm.trans hk⟩, ?_⟩
  rintro ⟨⟨e, he_edge, hx_mem⟩, rfl⟩; classical
  let u := Sym2.Mem.other hx_mem
  have hxu : G.Adj x u := by rw [← G.mem_edgeSet, Sym2.other_spec hx_mem]; exact he_edge
  refine ⟨u, hxu, ?_⟩; rw [EdgeLabeling.get_eq]; congr 1; exact Subtype.ext (Sym2.other_spec hx_mem)
/-- For `(⊤ : SimpleGraph C).toDigraph`, every Kotzig graph is complete multipartite. -/
theorem kotzigGraph_toDigraph_top_isCompleteMultipartite {G : SimpleGraph V} (c : G.EdgeLabeling C)
    (u : V) : (kotzigGraph (⊤ : SimpleGraph C).toDigraph c u).IsCompleteMultipartite := by
  refine ⟨fun a b d hab hbd had ↦ ?_⟩
  rw [kotzigGraph_adj isSymmetric_toDigraph_top] at hab hbd had
  simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, ne_eq, not_and, not_not] at hab hbd
  have hca : c ⟨a.1, G.incidenceSet_subset u a.2⟩ = c ⟨b.1, G.incidenceSet_subset u b.2⟩ :=
    by_cases (fun h : a = b ↦ by subst h; rfl) hab
  have hcb : c ⟨b.1, G.incidenceSet_subset u b.2⟩ = c ⟨d.1, G.incidenceSet_subset u d.2⟩ :=
    by_cases (fun h : b = d ↦ by subst h; rfl) hbd
  exact had.2 (hca.trans hcb)
/-- For `(⊤ : SimpleGraph C).toDigraph`, `completePartiteNumber` at `u` equals `c.colorDegree u`. -/
theorem completePartiteNumber_kotzigGraph_toDigraph_top {G : SimpleGraph V} (c : G.EdgeLabeling C)
    (u : V) :
    completePartiteNumber (kotzigGraph (⊤ : SimpleGraph C).toDigraph c u) = c.colorDegree u := by
  rw [completePartiteNumber_def, EdgeLabeling.colorDegree_def, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  have hsame : ∀ a b : G.incidenceSet u,
      ¬ (kotzigGraph (⊤ : SimpleGraph C).toDigraph c u).Adj a b ↔
        c ⟨b.1, G.incidenceSet_subset u b.2⟩ = c ⟨a.1, G.incidenceSet_subset u a.2⟩ := fun a b ↦ by
    rw [kotzigGraph_adj isSymmetric_toDigraph_top]
    simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, ne_eq, not_and, not_not]
    exact ⟨fun h ↦ by_cases (fun hab : a = b ↦ by subst hab; rfl) (fun hne ↦ (h hne).symm),
      fun heq _ ↦ heq.symm⟩
  refine Nat.card_congr
    { toFun := fun P ↦ ⟨c ⟨P.2.choose.1, G.incidenceSet_subset u P.2.choose.2⟩, by
        classical
        let e := P.2.choose; let v := Sym2.Mem.other e.2.2
        have huv : G.Adj u v := by
          rw [← G.mem_edgeSet, Sym2.other_spec e.2.2]; exact G.incidenceSet_subset u e.2
        refine ⟨v, huv, ?_⟩; rw [EdgeLabeling.get_eq]; congr 1
        exact Subtype.ext (Sym2.other_spec e.2.2)⟩
      invFun := fun k ↦ ⟨{b | c ⟨b.1, G.incidenceSet_subset u b.2⟩ = k.1}, by
        rcases k with ⟨k, v, huv, rfl⟩
        refine ⟨⟨s(u, v), G.mk'_mem_incidenceSet_left_iff.mpr huv⟩, Set.ext fun b ↦ ?_⟩
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsame]; rfl⟩
      left_inv := fun P ↦ Subtype.ext <| Set.ext fun b ↦ by
        change c ⟨b.1, G.incidenceSet_subset u b.2⟩ = _ ↔ b ∈ P.1
        rw [P.2.choose_spec, Set.mem_ofPred_eq, hsame]
      right_inv := fun k ↦ Subtype.ext <| by
        rcases k with ⟨k, v, huv, rfl⟩
        let e₀ : G.incidenceSet u := ⟨s(u, v), G.mk'_mem_incidenceSet_left_iff.mpr huv⟩
        let hmem : ({b : G.incidenceSet u | c ⟨b.1, G.incidenceSet_subset u b.2⟩ =
            c.get u v huv} : Set _) ∈
            completePartiteParts (kotzigGraph (⊤ : SimpleGraph C).toDigraph c u) :=
          ⟨e₀, Set.ext fun b ↦ by rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hsame]; rfl⟩
        have he₀ : e₀ ∈ ({b | ¬ (kotzigGraph (⊤ : SimpleGraph C).toDigraph c u).Adj
            hmem.choose b} : Set _) := by rw [← hmem.choose_spec]; exact (c.get_eq u v huv).symm
        rw [Set.mem_ofPred_eq, hsame] at he₀
        exact he₀.symm.trans (c.get_eq u v huv).symm }
@[simp, grind =] theorem isHWalk_toDigraph_top_iff {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u v : V} (p : G.Walk u v) :
    IsHWalk (⊤ : SimpleGraph C).toDigraph c p ↔ p.IsProperlyColored c := Iff.rfl
/-- For `H = (⊤ : SimpleGraph C).toDigraph`, an `H`-path is a simple properly colored path. -/
@[grind =] theorem isHPath_toDigraph_top_iff {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u v : V} (p : G.Walk u v) :
    IsHPath (⊤ : SimpleGraph C).toDigraph c p ↔ p.IsPath ∧ p.IsProperlyColored c := Iff.rfl
@[simp, grind =] theorem isHCycle_toDigraph_top_iff {G : SimpleGraph V} (c : G.EdgeLabeling C)
    {u : V} (p : G.Walk u u) :
    IsHCycle (⊤ : SimpleGraph C).toDigraph c p ↔ p.IsProperlyColoredCycle c := by
  rw [isHCycle_iff, Walk.isProperlyColoredCycle_iff, isHWalk_toDigraph_top_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h a ha b hb ↦ Ne.symm (h b hb a ha), fun h a ha b hb ↦ Ne.symm (h b hb a ha)⟩
/-- For `H = (⊤ : SimpleGraph C).toDigraph`, no closed walk of length `3` has `2` obstructions. -/
theorem cycleObstructionCount_toDigraph_top_ne_two_of_length_three {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u : V} (p : G.Walk u u) (hlen : p.length = 3) :
    cycleObstructionCount (⊤ : SimpleGraph C).toDigraph c p ≠ 2 := by
  classical
  rw [cycleObstructionCount_def, Finset.card_filter]
  have hel : p.edgeList.length = 3 := (Walk.length_edgeList p).trans hlen
  let c₀ := c (p.edgeList[0]'(by omega)); let c₁ := c (p.edgeList[1]'(by omega))
  let c₂ := c (p.edgeList[2]'(by omega)); let e : Fin 3 ≃ Fin p.length := finCongr hlen.symm
  have h0 : IsCycleObstructionAt (⊤ : SimpleGraph C).toDigraph c p (e 0) ↔ c₂ = c₀ := by
    simp [e, IsCycleObstructionAt, hlen, c₂, c₀]
  have h1 : IsCycleObstructionAt (⊤ : SimpleGraph C).toDigraph c p (e 1) ↔ c₀ = c₁ := by
    simp [e, IsCycleObstructionAt, hlen, c₀, c₁]
  have h2 : IsCycleObstructionAt (⊤ : SimpleGraph C).toDigraph c p (e 2) ↔ c₁ = c₂ := by
    simp [e, IsCycleObstructionAt, hlen, c₁, c₂]
  rw [← Equiv.sum_comp e, Fin.sum_univ_three]
  simp only [h0, h1, h2]
  by_cases hc01 : c₀ = c₁ <;> by_cases hc12 : c₁ = c₂ <;> by_cases hc20 : c₂ = c₀ <;> grind
/-- For `H = (⊤ : SimpleGraph C).toDigraph`, no closed walk of length `4` has `3` obstructions. -/
theorem cycleObstructionCount_toDigraph_top_ne_three_of_length_four {G : SimpleGraph V}
    (c : G.EdgeLabeling C) {u : V} (p : G.Walk u u) (hlen : p.length = 4) :
    cycleObstructionCount (⊤ : SimpleGraph C).toDigraph c p ≠ 3 := by
  classical
  rw [cycleObstructionCount_def, Finset.card_filter]
  have hel : p.edgeList.length = 4 := (Walk.length_edgeList p).trans hlen
  let c₀ := c (p.edgeList[0]'(by omega)); let c₁ := c (p.edgeList[1]'(by omega))
  let c₂ := c (p.edgeList[2]'(by omega)); let c₃ := c (p.edgeList[3]'(by omega))
  let e : Fin 4 ≃ Fin p.length := finCongr hlen.symm
  have h0 : IsCycleObstructionAt (⊤ : SimpleGraph C).toDigraph c p (e 0) ↔ c₃ = c₀ := by
    simp [e, IsCycleObstructionAt, hlen, c₃, c₀]
  have h1 : IsCycleObstructionAt (⊤ : SimpleGraph C).toDigraph c p (e 1) ↔ c₀ = c₁ := by
    simp [e, IsCycleObstructionAt, hlen, c₀, c₁]
  have h2 : IsCycleObstructionAt (⊤ : SimpleGraph C).toDigraph c p (e 2) ↔ c₁ = c₂ := by
    simp [e, IsCycleObstructionAt, hlen, c₁, c₂]
  have h3 : IsCycleObstructionAt (⊤ : SimpleGraph C).toDigraph c p (e 3) ↔ c₂ = c₃ := by
    simp [e, IsCycleObstructionAt, hlen, c₂, c₃]
  rw [← Equiv.sum_comp e, Fin.sum_univ_four]
  simp only [h0, h1, h2, h3]
  by_cases hc01 : c₀ = c₁ <;> by_cases hc12 : c₁ = c₂ <;> by_cases hc23 : c₂ = c₃ <;>
    by_cases hc30 : c₃ = c₀ <;> grind
end ProperSpecialization
end Papers.arxiv_2207_01699
