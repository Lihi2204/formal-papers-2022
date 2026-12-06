module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2206_07525.Homotopy

import Mathlib.Tactic.Abel

/-!
# $C_4$-Closures, Intersection Invariants, and Simply Connected Graphs

Under standard Lean axioms, this module formalizes edge-induced subgraphs, $C_4$-closures,
`φ`-stable edge sets, $\mathbb{Z}/2\mathbb{Z}$-valued intersection invariants, and discrete simple
connectedness from Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles*
(`arXiv:2206.07525v1`), building on `Papers.arxiv_2206_07525.Homotopy`.

Given a graph homomorphism `φ : G →g H` between arbitrary simple graphs, we construct the
$C_4$-closure `c4Closure H e` of an edge in `H`, the pullback connected-component closure
`phiClosure φ e` in `G`, `φ`-stable edge sets `IsPhiStable φ A`, and the mod-2 intersection
invariants `intersectionInv` and `intersectionInvAt`. We prove additivity and vanishing on closed
walks of length `2` and `4`, deduce homotopy invariance
(`IsIntersectionInvariant.walkInv_eq_of_homotopic`), and prove that on a simply connected graph
(`IsSimplyConnected`), every `A`-intersection invariant is constant on all odd closed walks
(`IsSimplyConnected.walkInv_eq_of_odd`) and deleting `A` yields a bipartite graph whenever
`walkInv I C = 1` on some odd cycle (`IsSimplyConnected.isBipartite_deleteEdges`).

## Main declarations

* Edge-induced subgraphs, $C_4$-closures, and `φ`-stable sets: `EdgeVertices`,
  `edgeInducedSubgraph`, `edgeInducedSubgraphHom`, `edgeInducedSubgraphEmbedding`,
  `colorable_edgeInducedSubgraph_iff`, `chromaticNumber_edgeInducedSubgraph_eq`, `InSameC4`,
  `isCycle_length_four_iff`, `inSameC4_iff_exists_four_vertices`, `C4Equiv`,
  `c4Equiv_iff_reflTransGen`, `c4Closure`, `c4Closure_mono`, `mem_c4Closure_induct`,
  `phiPreimageClosure`, `phiClosure`, `connected_edgeInducedSubgraph_phiClosure`, `IsPhiStable`,
  `phiIncidentSet`.
* Intersection invariants and homotopy invariance: `intersectionInv`, `intersectionInvAt`,
  `IsIntersectionInvariant`, `walkInv`, `IsIntersectionInvariant.map_add`,
  `IsIntersectionInvariant.walkInv_eq_zero_of_length_eq_two`,
  `IsIntersectionInvariant.walkInv_eq_zero_of_length_eq_four`,
  `IsIntersectionInvariant.walkInv_eq_of_homotopic`.
* Simply connected graphs and odd-cycle bipartiteness: `IsSimplyConnected`,
  `IsSimplyConnected.walkInv_eq_of_odd`, `IsSimplyConnected.isBipartite_deleteEdges_of_odd`,
  `IsSimplyConnected.isBipartite_deleteEdges`.

## Source correspondence

* `main.tex`, Section 2 ("Homotopy and Invariants", lines 302–411):
  * $C_4$-closures and `φ`-stable sets (lines 302–315): `EdgeVertices`, `edgeInducedSubgraph`,
    `InSameC4`, `C4Equiv`, `c4Closure`, `phiClosure`, `connected_edgeInducedSubgraph_phiClosure`,
    `IsPhiStable`, `phiIncidentSet`.
  * Definition 2.4 (lines 320–328): `intersectionInv`, `intersectionInvAt`,
    `IsIntersectionInvariant`, `walkInv`.
  * Proposition 2.5 (lines 330–358):
    `IsIntersectionInvariant.map_add`,
    `IsIntersectionInvariant.walkInv_eq_zero_of_length_eq_two`,
    `IsIntersectionInvariant.walkInv_eq_zero_of_length_eq_four`.
  * Corollary 2.6 (lines 360–379): `IsIntersectionInvariant.walkInv_eq_of_homotopic`.
  * Definition 2.7 (lines 385–387): `IsSimplyConnected`.
  * Proposition 2.8 (lines 390–410):
    `IsSimplyConnected.walkInv_eq_of_odd`, `IsSimplyConnected.isBipartite_deleteEdges_of_odd`,
    `IsSimplyConnected.isBipartite_deleteEdges`.
-/

public section

namespace Papers.arxiv_2206_07525

open SimpleGraph

/-! ### 1. Edge-Induced Subgraphs, $C_4$-Closures, and $\phi$-Stable Sets -/

section Closures

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The vertex set $V(G_A)$ of the subgraph of `G` induced by an edge set `A`: vertices incident
to at least one edge in `A ∩ G.edgeSet`. -/
@[expose] def EdgeVertices (G : SimpleGraph V) (A : Set (Sym2 V)) : Set V :=
  {v : V | ∃ e ∈ A ∩ G.edgeSet, v ∈ e}

/-- Definitional unfolding of `EdgeVertices`. -/
lemma edgeVertices_def (G : SimpleGraph V) (A : Set (Sym2 V)) :
    EdgeVertices G A = {v : V | ∃ e ∈ A ∩ G.edgeSet, v ∈ e} := rfl

@[simp]
lemma mem_edgeVertices_iff {G : SimpleGraph V} {A : Set (Sym2 V)} {v : V} :
    v ∈ EdgeVertices G A ↔ ∃ e ∈ A ∩ G.edgeSet, v ∈ e := Iff.rfl

lemma mem_edgeVertices_left {G : SimpleGraph V} {A : Set (Sym2 V)} {u v : V}
    (hadj : G.Adj u v) (hA : s(u, v) ∈ A) : u ∈ EdgeVertices G A :=
  ⟨s(u, v), ⟨hA, hadj⟩, Sym2.mem_mk_left u v⟩

lemma mem_edgeVertices_right {G : SimpleGraph V} {A : Set (Sym2 V)} {u v : V}
    (hadj : G.Adj u v) (hA : s(u, v) ∈ A) : v ∈ EdgeVertices G A :=
  ⟨s(u, v), ⟨hA, hadj⟩, Sym2.mem_mk_right u v⟩

/-- The subgraph $G_A$ induced on `EdgeVertices G A` by the edge set `A`, keeping only edges of
`G` belonging to `A`. -/
@[expose] def edgeInducedSubgraph (G : SimpleGraph V) (A : Set (Sym2 V)) :
    SimpleGraph (EdgeVertices G A) where
  Adj x y := G.Adj x.1 y.1 ∧ s(x.1, y.1) ∈ A
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.1 h.1⟩

@[simp]
lemma edgeInducedSubgraph_adj {G : SimpleGraph V} {A : Set (Sym2 V)}
    {x y : EdgeVertices G A} :
    (edgeInducedSubgraph G A).Adj x y ↔ G.Adj x.1 y.1 ∧ s(x.1, y.1) ∈ A := Iff.rfl

/-- Canonical homomorphism from `edgeInducedSubgraph G A` into `G`. -/
@[expose] def edgeInducedSubgraphHom (G : SimpleGraph V) (A : Set (Sym2 V)) :
    edgeInducedSubgraph G A →g G where
  toFun x := x.1
  map_rel' {_ _} h := h.1

@[simp]
lemma edgeInducedSubgraphHom_apply (G : SimpleGraph V) (A : Set (Sym2 V))
    (x : EdgeVertices G A) : edgeInducedSubgraphHom G A x = x.1 := rfl

/-- Canonical graph embedding of `edgeInducedSubgraph G A` into
`SimpleGraph.fromEdgeSet (A ∩ G.edgeSet)`. -/
@[expose] def edgeInducedSubgraphEmbedding (G : SimpleGraph V) (A : Set (Sym2 V)) :
    edgeInducedSubgraph G A ↪g SimpleGraph.fromEdgeSet (A ∩ G.edgeSet) where
  toFun x := x.1
  inj' := Subtype.val_injective
  map_rel_iff' {x y} := by
    simp only [Function.Embedding.coeFn_mk, fromEdgeSet_adj, Set.mem_inter_iff, mem_edgeSet,
      edgeInducedSubgraph_adj]
    exact ⟨fun ⟨⟨hA, hadj⟩, _⟩ ↦ ⟨hadj, hA⟩, fun ⟨hadj, hA⟩ ↦ ⟨⟨hA, hadj⟩, hadj.ne⟩⟩

@[simp]
lemma edgeInducedSubgraphEmbedding_apply (G : SimpleGraph V) (A : Set (Sym2 V))
    (x : EdgeVertices G A) : edgeInducedSubgraphEmbedding G A x = x.1 := rfl

lemma colorable_edgeInducedSubgraph_iff {G : SimpleGraph V} {A : Set (Sym2 V)} {n : ℕ}
    (hne : (A ∩ G.edgeSet).Nonempty ∨ 0 < n) :
    (edgeInducedSubgraph G A).Colorable n ↔
      (SimpleGraph.fromEdgeSet (A ∩ G.edgeSet)).Colorable n := by
  refine ⟨fun ⟨C⟩ ↦ ?_, fun h ↦ h.of_hom (edgeInducedSubgraphEmbedding G A).toHom⟩
  have hcol : Nonempty (Fin n) := by
    rcases hne with ⟨e, heA, heG⟩ | hn
    · induction e using Sym2.ind with
      | _ u v => exact ⟨C ⟨u, mem_edgeVertices_left heG heA⟩⟩
    · exact ⟨⟨0, hn⟩⟩
  let c₀ : Fin n := Classical.choice hcol
  classical
  refine ⟨Coloring.mk (fun v ↦ if hv : v ∈ EdgeVertices G A then C ⟨v, hv⟩ else c₀) ?_⟩
  intro u v hadj
  rw [fromEdgeSet_adj] at hadj
  rcases hadj with ⟨⟨hA, huG⟩, _⟩
  have hu : u ∈ EdgeVertices G A := mem_edgeVertices_left huG hA
  have hv : v ∈ EdgeVertices G A := mem_edgeVertices_right huG hA
  simp only [hu, hv, ↓reduceDIte]
  exact C.valid ⟨huG, hA⟩

/-- When `A ∩ G.edgeSet` is nonempty, `edgeInducedSubgraph G A` and
`SimpleGraph.fromEdgeSet (A ∩ G.edgeSet)` have the exact same chromatic number. -/
theorem chromaticNumber_edgeInducedSubgraph_eq {G : SimpleGraph V} {A : Set (Sym2 V)}
    (hne : (A ∩ G.edgeSet).Nonempty) :
    (edgeInducedSubgraph G A).chromaticNumber =
      (SimpleGraph.fromEdgeSet (A ∩ G.edgeSet)).chromaticNumber :=
  le_antisymm (chromaticNumber_mono_of_hom (edgeInducedSubgraphEmbedding G A).toHom)
    (chromaticNumber_le_of_forall_imp fun _ ↦ (colorable_edgeInducedSubgraph_iff (Or.inl hne)).mp)

lemma chromaticNumber_edgeInducedSubgraph_le (G : SimpleGraph V) (A : Set (Sym2 V)) :
    (edgeInducedSubgraph G A).chromaticNumber ≤
      (SimpleGraph.fromEdgeSet (A ∩ G.edgeSet)).chromaticNumber :=
  chromaticNumber_mono_of_hom (edgeInducedSubgraphEmbedding G A).toHom

/-- Two edges `e` and `e'` of `H` lie in the same 4-cycle ($C_4$) of `H`. -/
@[expose] def InSameC4 (H : SimpleGraph W) (e e' : Sym2 W) : Prop :=
  e ∈ H.edgeSet ∧ e' ∈ H.edgeSet ∧
    ∃ (w : W) (D : H.Walk w w), D.IsCycle ∧ D.length = 4 ∧ e ∈ D.edges ∧ e' ∈ D.edges

/-- Definitional unfolding of `InSameC4`. -/
lemma inSameC4_def (H : SimpleGraph W) (e e' : Sym2 W) :
    InSameC4 H e e' ↔ e ∈ H.edgeSet ∧ e' ∈ H.edgeSet ∧
      ∃ (w : W) (D : H.Walk w w), D.IsCycle ∧ D.length = 4 ∧ e ∈ D.edges ∧ e' ∈ D.edges :=
  Iff.rfl

lemma InSameC4.symm {e e' : Sym2 W} (h : InSameC4 H e e') : InSameC4 H e' e := by
  rcases h with ⟨he, he', w, D, hD, hlen, hmem, hmem'⟩
  exact ⟨he', he, w, D, hD, hlen, hmem', hmem⟩

/-- Explicit characterization of a 4-cycle in `H` in terms of four pairwise distinct vertices
`u₀, u₁, u₂, u₃`. -/
theorem isCycle_length_four_iff {u₀ : W} {D : H.Walk u₀ u₀} :
    (D.IsCycle ∧ D.length = 4) ↔
      ∃ (u₁ u₂ u₃ : W) (h₀₁ : H.Adj u₀ u₁) (h₁₂ : H.Adj u₁ u₂)
        (h₂₃ : H.Adj u₂ u₃) (h₃₀ : H.Adj u₃ u₀),
        u₀ ≠ u₂ ∧ u₁ ≠ u₃ ∧
          D = Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃ (Walk.cons h₃₀ Walk.nil))) := by
  refine ⟨fun ⟨hcyc, hlen⟩ ↦ ?_, ?_⟩
  · rcases D with _ | @⟨_, u₁, _, h₀₁, _ | @⟨_, u₂, _, h₁₂, _ | @⟨_, u₃, _, h₂₃,
        _ | @⟨_, u₄, _, h₃₀, _ | _⟩⟩⟩⟩ <;> simp at hlen
    have hnodup := hcyc.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    exact ⟨u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, Ne.symm hnodup.2.1.2, hnodup.1.2.1, rfl⟩
  · rintro ⟨u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, rfl⟩
    refine ⟨(Walk.cons_isCycle_iff _ _).mpr ⟨?_, ?_⟩, rfl⟩
    · rw [Walk.isPath_def]
      simp [h₁₂.ne, h13, h₀₁.ne.symm, h₂₃.ne, h02.symm, h₃₀.ne]
    · simp [h₀₁.ne, h₀₁.ne.symm, h₁₂.ne, h₃₀.ne.symm, h02, h13]

/-- Four-distinct-vertex characterization of `InSameC4`. -/
theorem inSameC4_iff_exists_four_vertices {e e' : Sym2 W} :
    InSameC4 H e e' ↔
      ∃ u₀ u₁ u₂ u₃ : W,
        H.Adj u₀ u₁ ∧ H.Adj u₁ u₂ ∧ H.Adj u₂ u₃ ∧ H.Adj u₃ u₀ ∧
        u₀ ≠ u₂ ∧ u₁ ≠ u₃ ∧
        e ∈ ({s(u₀, u₁), s(u₁, u₂), s(u₂, u₃), s(u₃, u₀)} : Set (Sym2 W)) ∧
        e' ∈ ({s(u₀, u₁), s(u₁, u₂), s(u₂, u₃), s(u₃, u₀)} : Set (Sym2 W)) := by
  refine ⟨fun ⟨_, _, u₀, D, hcyc, hlen, he, he'⟩ ↦ ?_, ?_⟩
  · obtain ⟨u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, rfl⟩ :=
      isCycle_length_four_iff.mp ⟨hcyc, hlen⟩
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he he'
    exact ⟨u₀, u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, he, he'⟩
  · rintro ⟨u₀, u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, he, he'⟩
    let D : H.Walk u₀ u₀ :=
      Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃ (Walk.cons h₃₀ Walk.nil)))
    have hD : D.IsCycle ∧ D.length = 4 :=
      isCycle_length_four_iff.mpr ⟨u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, rfl⟩
    have heD : e ∈ D.edges := by simpa [D] using he
    have he'D : e' ∈ D.edges := by simpa [D] using he'
    exact ⟨Walk.edges_subset_edgeSet D heD, Walk.edges_subset_edgeSet D he'D,
      u₀, D, hD.1, hD.2, heD, he'D⟩

lemma InSameC4.mono {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂) {e e' : Sym2 W}
    (h : InSameC4 H₁ e e') : InSameC4 H₂ e e' := by
  obtain ⟨u₀, u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, he, he'⟩ :=
    inSameC4_iff_exists_four_vertices.mp h
  exact inSameC4_iff_exists_four_vertices.mpr
    ⟨u₀, u₁, u₂, u₃, hle h₀₁, hle h₁₂, hle h₂₃, hle h₃₀, h02, h13, he, he'⟩

/-- The $C_4$-equivalence relation $\overset{\diamond}{\sim}$ on edges of `H`, generated by
`InSameC4 H` on `H.edgeSet`. -/
@[expose] def C4Equiv (H : SimpleGraph W) (e e' : Sym2 W) : Prop :=
  e ∈ H.edgeSet ∧ e' ∈ H.edgeSet ∧ (e = e' ∨ Relation.EqvGen (InSameC4 H) e e')

/-- Definitional unfolding of `C4Equiv`. -/
lemma c4Equiv_def (H : SimpleGraph W) (e e' : Sym2 W) :
    C4Equiv H e e' ↔
      e ∈ H.edgeSet ∧ e' ∈ H.edgeSet ∧ (e = e' ∨ Relation.EqvGen (InSameC4 H) e e') := Iff.rfl

lemma C4Equiv.refl_of_mem {e : Sym2 W} (he : e ∈ H.edgeSet) : C4Equiv H e e :=
  ⟨he, he, Or.inl rfl⟩

lemma C4Equiv.symm {e e' : Sym2 W} (h : C4Equiv H e e') : C4Equiv H e' e := by
  rcases h with ⟨he, he', rfl | hgen⟩
  · exact ⟨he, he, Or.inl rfl⟩
  · exact ⟨he', he, Or.inr hgen.symm⟩

lemma C4Equiv.trans {e₁ e₂ e₃ : Sym2 W} (h₁ : C4Equiv H e₁ e₂) (h₂ : C4Equiv H e₂ e₃) :
    C4Equiv H e₁ e₃ := by
  rcases h₁ with ⟨he₁, _, rfl | hg₁⟩
  · exact h₂
  · rcases h₂ with ⟨_, he₃, rfl | hg₂⟩
    · exact ⟨he₁, he₃, Or.inr hg₁⟩
    · exact ⟨he₁, he₃, Or.inr (hg₁.trans _ _ _ hg₂)⟩

lemma C4Equiv.of_inSameC4 {e e' : Sym2 W} (h : InSameC4 H e e') : C4Equiv H e e' :=
  ⟨h.1, h.2.1, Or.inr (Relation.EqvGen.rel _ _ h)⟩

private lemma reflTransGen_inSameC4_symm {a b : Sym2 W}
    (h : Relation.ReflTransGen (InSameC4 H) a b) : Relation.ReflTransGen (InSameC4 H) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact Relation.ReflTransGen.head hs.symm ih

private lemma eqvGen_inSameC4_to_reflTransGen {a b : Sym2 W}
    (h : Relation.EqvGen (InSameC4 H) a b) : Relation.ReflTransGen (InSameC4 H) a b := by
  induction h with
  | rel _ _ hxy => exact .single hxy
  | refl _ => exact .refl
  | symm _ _ _ ih => exact reflTransGen_inSameC4_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma c4Equiv_of_reflTransGen {e e' : Sym2 W} (he : e ∈ H.edgeSet)
    (hrt : Relation.ReflTransGen (InSameC4 H) e e') : C4Equiv H e e' := by
  induction hrt with
  | refl => exact C4Equiv.refl_of_mem he
  | tail _ hs ih => exact ih.trans (C4Equiv.of_inSameC4 hs)

/-- Because `InSameC4 H` is symmetric, `C4Equiv H e e'` is equivalent to `e ∈ H.edgeSet` together
with a finite chain `Relation.ReflTransGen (InSameC4 H) e e'`. -/
theorem c4Equiv_iff_reflTransGen {e e' : Sym2 W} :
    C4Equiv H e e' ↔ e ∈ H.edgeSet ∧ Relation.ReflTransGen (InSameC4 H) e e' := by
  refine ⟨fun ⟨he, _, hdisj⟩ ↦ ⟨he, ?_⟩, fun ⟨he, hrt⟩ ↦ c4Equiv_of_reflTransGen he hrt⟩
  rcases hdisj with rfl | hgen
  · exact .refl
  · exact eqvGen_inSameC4_to_reflTransGen hgen

/-- The $C_4$-closure $[e]^\diamond_H$ of `e` in `H`: the equivalence class of `e` in `H.edgeSet`
under `C4Equiv H`. -/
@[expose] def c4Closure (H : SimpleGraph W) (e : Sym2 W) : Set (Sym2 W) :=
  {e' ∈ H.edgeSet | C4Equiv H e e'}

/-- Definitional unfolding of `c4Closure`. -/
lemma c4Closure_def (H : SimpleGraph W) (e : Sym2 W) :
    c4Closure H e = {e' ∈ H.edgeSet | C4Equiv H e e'} := rfl

@[simp]
lemma mem_c4Closure_iff {e e' : Sym2 W} :
    e' ∈ c4Closure H e ↔ C4Equiv H e e' :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

lemma c4Closure_subset_edgeSet (H : SimpleGraph W) (e : Sym2 W) :
    c4Closure H e ⊆ H.edgeSet := fun _ h ↦ h.1

lemma self_mem_c4Closure {e : Sym2 W} (he : e ∈ H.edgeSet) : e ∈ c4Closure H e :=
  ⟨he, C4Equiv.refl_of_mem he⟩

lemma c4Closure_eq_empty_of_not_mem {e : Sym2 W} (he : e ∉ H.edgeSet) :
    c4Closure H e = ∅ := by
  ext e'; simp only [mem_c4Closure_iff, Set.mem_empty_iff_false, iff_false]; exact fun h ↦ he h.1

lemma c4Closure_eq_of_mem {e e' : Sym2 W} (h : e' ∈ c4Closure H e) :
    c4Closure H e' = c4Closure H e := by
  ext f; simp only [mem_c4Closure_iff]; exact ⟨fun hf ↦ h.2.trans hf, fun hf ↦ h.2.symm.trans hf⟩

lemma c4Closure_eq_or_disjoint (H : SimpleGraph W) (e₁ e₂ : Sym2 W) :
    c4Closure H e₁ = c4Closure H e₂ ∨ Disjoint (c4Closure H e₁) (c4Closure H e₂) := by
  by_cases h : (c4Closure H e₁ ∩ c4Closure H e₂).Nonempty
  · obtain ⟨f, hf₁, hf₂⟩ := h
    exact Or.inl ((c4Closure_eq_of_mem hf₁).symm.trans (c4Closure_eq_of_mem hf₂))
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

lemma biUnion_c4Closure_eq_edgeSet (H : SimpleGraph W) :
    (⋃ e ∈ H.edgeSet, c4Closure H e) = H.edgeSet :=
  Set.Subset.antisymm (Set.iUnion₂_subset fun e _ ↦ c4Closure_subset_edgeSet H e)
    (fun _ he ↦ Set.mem_biUnion he (self_mem_c4Closure he))

/-- Induction principle along `InSameC4` steps for elements of `c4Closure H e`. -/
theorem mem_c4Closure_induct {e : Sym2 W} {P : Sym2 W → Prop}
    (hbase : e ∈ H.edgeSet → P e)
    (hstep : ∀ ⦃f₁ f₂ : Sym2 W⦄, f₁ ∈ c4Closure H e → InSameC4 H f₁ f₂ → P f₁ → P f₂)
    {e' : Sym2 W} (he' : e' ∈ c4Closure H e) : P e' := by
  obtain ⟨he, hrt⟩ := c4Equiv_iff_reflTransGen.mp (mem_c4Closure_iff.mp he')
  clear he'
  induction hrt with
  | refl => exact hbase he
  | @tail f₁ f₂ hrt₁ hs ih =>
    exact hstep (mem_c4Closure_iff.mpr (c4Equiv_iff_reflTransGen.mpr ⟨he, hrt₁⟩)) hs ih

lemma c4Closure_mono {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂) (e : Sym2 W) :
    c4Closure H₁ e ⊆ c4Closure H₂ e := by
  intro e' he'
  refine mem_c4Closure_induct
    (fun he ↦ self_mem_c4Closure (SimpleGraph.edgeSet_mono hle he))
    (fun ⦃_ _⦄ _ hs ih ↦ ?_) he'
  exact mem_c4Closure_iff.mpr ((mem_c4Closure_iff.mp ih).trans (C4Equiv.of_inSameC4 (hs.mono hle)))

/-- Auxiliary preimage edge set $\phi^{-1}([\phi(e)]^\diamond_H) \subseteq E(G)$. -/
@[expose] def phiPreimageClosure (φ : G →g H) (e : Sym2 V) : Set (Sym2 V) :=
  {e' ∈ G.edgeSet | Sym2.map φ e' ∈ c4Closure H (Sym2.map φ e)}

/-- Definitional unfolding of `phiPreimageClosure`. -/
lemma phiPreimageClosure_def (φ : G →g H) (e : Sym2 V) :
    phiPreimageClosure φ e = {e' ∈ G.edgeSet | Sym2.map φ e' ∈ c4Closure H (Sym2.map φ e)} := rfl

@[simp]
lemma mem_phiPreimageClosure_iff {φ : G →g H} {e e' : Sym2 V} :
    e' ∈ phiPreimageClosure φ e ↔ e' ∈ G.edgeSet ∧ Sym2.map φ e' ∈ c4Closure H (Sym2.map φ e) :=
  Iff.rfl

lemma phiPreimageClosure_subset_edgeSet (φ : G →g H) (e : Sym2 V) :
    phiPreimageClosure φ e ⊆ G.edgeSet := fun _ h ↦ h.1

lemma self_mem_phiPreimageClosure (φ : G →g H) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∈ phiPreimageClosure φ e := ⟨he, self_mem_c4Closure (φ.map_mem_edgeSet he)⟩

lemma phiPreimageClosure_eq_of_c4Equiv (φ : G →g H) {e₁ e₂ : Sym2 V}
    (h : C4Equiv H (Sym2.map φ e₁) (Sym2.map φ e₂)) :
    phiPreimageClosure φ e₁ = phiPreimageClosure φ e₂ := by
  simp [phiPreimageClosure, c4Closure_eq_of_mem ⟨h.2.1, h⟩]

/-- The pullback connected-component closure $[e]^\diamond_\phi \subseteq E(G)$: for $e \in E(G)$,
the edge set of the connected component containing $e$ of the subgraph of $G$ induced by
$\phi^{-1}([\phi(e)]^\diamond_H)$ (and empty if $e \notin E(G)$). -/
@[expose] def phiClosure (φ : G →g H) (e : Sym2 V) : Set (Sym2 V) :=
  {e' ∈ phiPreimageClosure φ e |
    e ∈ G.edgeSet ∧
    ∃ x ∈ e, ∃ y ∈ e', (SimpleGraph.fromEdgeSet (phiPreimageClosure φ e)).Reachable x y}

/-- Definitional unfolding of `phiClosure`. -/
lemma phiClosure_def (φ : G →g H) (e : Sym2 V) :
    phiClosure φ e =
      {e' ∈ phiPreimageClosure φ e |
        e ∈ G.edgeSet ∧
        ∃ x ∈ e, ∃ y ∈ e', (SimpleGraph.fromEdgeSet (phiPreimageClosure φ e)).Reachable x y} :=
  rfl

lemma phiClosure_subset_phiPreimageClosure (φ : G →g H) (e : Sym2 V) :
    phiClosure φ e ⊆ phiPreimageClosure φ e := fun _ h ↦ h.1

lemma phiClosure_subset_edgeSet (φ : G →g H) (e : Sym2 V) :
    phiClosure φ e ⊆ G.edgeSet :=
  (phiClosure_subset_phiPreimageClosure φ e).trans (phiPreimageClosure_subset_edgeSet φ e)

lemma phiClosure_eq_empty_of_not_mem (φ : G →g H) {e : Sym2 V} (he : e ∉ G.edgeSet) :
    phiClosure φ e = ∅ := by ext e'; simp [phiClosure, he]

private lemma reachable_fromEdgeSet_of_mem {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet)
    {e : Sym2 V} (he : e ∈ S) {x₁ x₂ : V} (hx₁ : x₁ ∈ e) (hx₂ : x₂ ∈ e) :
    (SimpleGraph.fromEdgeSet S).Reachable x₁ x₂ := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hS he
    have hadj : (SimpleGraph.fromEdgeSet S).Adj u v := by
      rw [fromEdgeSet_adj]; exact ⟨he, huv.ne⟩
    simp only [Sym2.mem_iff] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
    · exact .rfl
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact .rfl

/-- All endpoints of `e` and `e'` in `phiClosure φ e` are mutually reachable in
`SimpleGraph.fromEdgeSet (phiPreimageClosure φ e)`. -/
theorem mem_phiClosure_iff_forall (φ : G →g H) {e e' : Sym2 V} (he : e ∈ G.edgeSet) :
    e' ∈ phiClosure φ e ↔
      e' ∈ phiPreimageClosure φ e ∧
      ∀ x ∈ e, ∀ y ∈ e', (SimpleGraph.fromEdgeSet (phiPreimageClosure φ e)).Reachable x y := by
  refine ⟨fun ⟨he'S, _, x₀, hx₀, y₀, hy₀, hreach⟩ ↦ ⟨he'S, fun x hx y hy ↦ ?_⟩,
    fun ⟨he'S, hforall⟩ ↦ ?_⟩
  · have hS := phiPreimageClosure_subset_edgeSet φ e
    exact (reachable_fromEdgeSet_of_mem hS (self_mem_phiPreimageClosure φ he) hx hx₀).trans
      (hreach.trans (reachable_fromEdgeSet_of_mem hS he'S hy₀ hy))
  · induction e using Sym2.ind with
    | _ u v =>
      induction e' using Sym2.ind with
      | _ u' v' =>
        exact ⟨he'S, he, u, Sym2.mem_mk_left u v, u', Sym2.mem_mk_left u' v',
          hforall u (Sym2.mem_mk_left u v) u' (Sym2.mem_mk_left u' v')⟩

lemma self_mem_phiClosure (φ : G →g H) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∈ phiClosure φ e := by
  induction e using Sym2.ind with
  | _ u v =>
    exact ⟨self_mem_phiPreimageClosure φ he, he, u, Sym2.mem_mk_left u v,
      u, Sym2.mem_mk_left u v, .rfl⟩

lemma image_phiClosure_subset_c4Closure (φ : G →g H) (e : Sym2 V) :
    Sym2.map φ '' phiClosure φ e ⊆ c4Closure H (Sym2.map φ e) := by
  rintro _ ⟨e', he', rfl⟩; exact he'.1.2

lemma phiClosure_eq_of_mem (φ : G →g H) {e e' : Sym2 V} (h : e' ∈ phiClosure φ e) :
    phiClosure φ e' = phiClosure φ e := by
  rcases h with ⟨he'S, heG, x₀, hx₀, y₀, hy₀, hreach⟩
  have hS : phiPreimageClosure φ e' = phiPreimageClosure φ e :=
    phiPreimageClosure_eq_of_c4Equiv φ he'S.2.2.symm
  ext f
  by_cases hfS : f ∈ phiPreimageClosure φ e
  · rw [mem_phiClosure_iff_forall φ he'S.1, mem_phiClosure_iff_forall φ heG, hS]
    refine ⟨fun ⟨_, hfy⟩ ↦ ⟨hfS, fun x hx z hz ↦ ?_⟩, fun ⟨_, hfx⟩ ↦ ⟨hfS, fun y hy z hz ↦ ?_⟩⟩
    · exact ((reachable_fromEdgeSet_of_mem (phiPreimageClosure_subset_edgeSet φ e)
        (self_mem_phiPreimageClosure φ heG) hx hx₀).trans hreach).trans (hfy y₀ hy₀ z hz)
    · exact ((reachable_fromEdgeSet_of_mem (phiPreimageClosure_subset_edgeSet φ e)
        he'S hy hy₀).trans hreach.symm).trans (hfx x₀ hx₀ z hz)
  · have hfS' : f ∉ phiPreimageClosure φ e' := by rwa [hS]
    exact iff_of_false (fun hf ↦ hfS' hf.1) (fun hf ↦ hfS hf.1)

lemma phiClosure_eq_or_disjoint (φ : G →g H) (e₁ e₂ : Sym2 V) :
    phiClosure φ e₁ = phiClosure φ e₂ ∨ Disjoint (phiClosure φ e₁) (phiClosure φ e₂) := by
  by_cases h : (phiClosure φ e₁ ∩ phiClosure φ e₂).Nonempty
  · obtain ⟨f, hf₁, hf₂⟩ := h
    exact Or.inl ((phiClosure_eq_of_mem φ hf₁).symm.trans (phiClosure_eq_of_mem φ hf₂))
  · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h))

/-- The sets `{phiClosure φ e | e ∈ G.edgeSet}` cover (and together with
`phiClosure_eq_or_disjoint` partition) `G.edgeSet`. -/
theorem biUnion_phiClosure_eq_edgeSet (φ : G →g H) :
    (⋃ e ∈ G.edgeSet, phiClosure φ e) = G.edgeSet :=
  Set.Subset.antisymm (Set.iUnion₂_subset fun e _ ↦ phiClosure_subset_edgeSet φ e)
    (fun _ he ↦ Set.mem_biUnion he (self_mem_phiClosure φ he))

/-- If two adjacent edges `s(u, v)` and `s(v, w)` in `G` have $C_4$-equivalent images under `φ`,
then `s(v, w) ∈ phiClosure φ s(u, v)`. -/
lemma mem_phiClosure_of_adj_of_c4Equiv (φ : G →g H) {u v w : V}
    (h₁ : G.Adj u v) (h₂ : G.Adj v w)
    (hc4 : C4Equiv H (Sym2.map φ s(u, v)) (Sym2.map φ s(v, w))) :
    s(v, w) ∈ phiClosure φ s(u, v) :=
  ⟨⟨h₂, ⟨hc4.2.1, hc4⟩⟩, h₁, v, Sym2.mem_mk_right u v, v, Sym2.mem_mk_left v w, .rfl⟩

private lemma walk_lift_edgeInducedSubgraph_phiClosure (φ : G →g H) {e : Sym2 V}
    {u v : V} (P : (SimpleGraph.fromEdgeSet (phiPreimageClosure φ e)).Walk u v)
    (hu : u ∈ EdgeVertices G (phiClosure φ e))
    (hv : v ∈ EdgeVertices G (phiClosure φ e)) :
    (edgeInducedSubgraph G (phiClosure φ e)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction P with
  | nil => exact .rfl
  | @cons a b c hadj Q ih =>
    rw [fromEdgeSet_adj] at hadj
    rcases hadj with ⟨habS, _⟩
    have habG : G.Adj a b := habS.1
    have hu_save : a ∈ EdgeVertices G (phiClosure φ e) := hu
    obtain ⟨ea, ⟨hea_cl, heaG⟩, ha_ea⟩ := hu
    have hab_cl : s(a, b) ∈ phiClosure φ e := by
      rw [← phiClosure_eq_of_mem φ hea_cl]
      exact ⟨by rwa [phiPreimageClosure_eq_of_c4Equiv φ hea_cl.1.2.2.symm], heaG,
        a, ha_ea, a, Sym2.mem_mk_left a b, .rfl⟩
    have hb : b ∈ EdgeVertices G (phiClosure φ e) := mem_edgeVertices_right habG hab_cl
    have hadj_ind : (edgeInducedSubgraph G (phiClosure φ e)).Adj ⟨a, hu_save⟩ ⟨b, hb⟩ :=
      ⟨habG, hab_cl⟩
    exact hadj_ind.reachable.trans (ih hb hv)

/-- For every edge `e ∈ G.edgeSet`, the edge-induced subgraph of `G` on `phiClosure φ e` is
connected. -/
theorem connected_edgeInducedSubgraph_phiClosure (φ : G →g H) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (edgeInducedSubgraph G (phiClosure φ e)).Connected := by
  have hne : Nonempty (EdgeVertices G (phiClosure φ e)) := by
    induction e using Sym2.ind with
    | _ x₀ y₀ => exact ⟨⟨x₀, mem_edgeVertices_left he (self_mem_phiClosure φ he)⟩⟩
  refine { preconnected := fun x y ↦ ?_, nonempty := hne }
  rcases x with ⟨u, hu⟩
  rcases y with ⟨v, hv⟩
  have hu' : u ∈ EdgeVertices G (phiClosure φ e) := hu
  have hv' : v ∈ EdgeVertices G (phiClosure φ e) := hv
  obtain ⟨eu, ⟨heu_cl, _⟩, hu_eu⟩ := hu
  obtain ⟨ev, ⟨hev_cl, _⟩, hv_ev⟩ := hv
  rw [mem_phiClosure_iff_forall φ he] at heu_cl hev_cl
  induction e using Sym2.ind with
  | _ x₀ y₀ =>
    have hxu := heu_cl.2 x₀ (Sym2.mem_mk_left x₀ y₀) u hu_eu
    have hxv := hev_cl.2 x₀ (Sym2.mem_mk_left x₀ y₀) v hv_ev
    obtain ⟨P⟩ := hxu.symm.trans hxv
    exact walk_lift_edgeInducedSubgraph_phiClosure φ P hu' hv'

/-- A subset `A ⊆ G.edgeSet` is `φ`-stable if `phiClosure φ e ⊆ A` for every `e ∈ A`
(equivalently, `A` is a union of sets of the form `phiClosure φ e`). -/
@[expose] def IsPhiStable (φ : G →g H) (A : Set (Sym2 V)) : Prop :=
  A ⊆ G.edgeSet ∧ ∀ e ∈ A, phiClosure φ e ⊆ A

/-- Definitional unfolding of `IsPhiStable`. -/
lemma isPhiStable_def (φ : G →g H) (A : Set (Sym2 V)) :
    IsPhiStable φ A ↔ A ⊆ G.edgeSet ∧ ∀ e ∈ A, phiClosure φ e ⊆ A := Iff.rfl

lemma IsPhiStable.subset_edgeSet {φ : G →g H} {A : Set (Sym2 V)} (hA : IsPhiStable φ A) :
    A ⊆ G.edgeSet := hA.1

/-- Union characterization of `IsPhiStable`: `A` is `φ`-stable iff it equals a union of sets of
the form `phiClosure φ e` with `e ∈ G.edgeSet`. -/
theorem isPhiStable_iff_exists_biUnion (φ : G →g H) (A : Set (Sym2 V)) :
    IsPhiStable φ A ↔ ∃ S ⊆ G.edgeSet, A = ⋃ e ∈ S, phiClosure φ e := by
  refine ⟨fun ⟨hsub, hcl⟩ ↦ ⟨A, hsub, ?_⟩, ?_⟩
  · exact Set.Subset.antisymm
      (fun e he ↦ Set.mem_biUnion he (self_mem_phiClosure φ (hsub he))) (Set.iUnion₂_subset hcl)
  · rintro ⟨S, _, rfl⟩
    refine ⟨Set.iUnion₂_subset fun e _ ↦ phiClosure_subset_edgeSet φ e, fun f hf ↦ ?_⟩
    obtain ⟨e, heS, hfe⟩ := Set.mem_iUnion₂.mp hf
    rw [phiClosure_eq_of_mem φ hfe]
    exact Set.subset_biUnion_of_mem heS

lemma isPhiStable_empty (φ : G →g H) : IsPhiStable φ ∅ :=
  ⟨Set.empty_subset _, fun _ h ↦ False.elim h⟩

lemma isPhiStable_edgeSet (φ : G →g H) : IsPhiStable φ G.edgeSet :=
  ⟨Set.Subset.rfl, fun e _ ↦ phiClosure_subset_edgeSet φ e⟩

lemma isPhiStable_phiClosure (φ : G →g H) (e : Sym2 V) :
    IsPhiStable φ (phiClosure φ e) :=
  ⟨phiClosure_subset_edgeSet φ e, fun _ hf ↦ (phiClosure_eq_of_mem φ hf).le⟩

lemma IsPhiStable.union {φ : G →g H} {A B : Set (Sym2 V)}
    (hA : IsPhiStable φ A) (hB : IsPhiStable φ B) : IsPhiStable φ (A ∪ B) := by
  refine ⟨Set.union_subset hA.1 hB.1, fun e he ↦ ?_⟩
  rcases he with heA | heB
  · exact (hA.2 e heA).trans Set.subset_union_left
  · exact (hB.2 e heB).trans Set.subset_union_right

lemma IsPhiStable.inter {φ : G →g H} {A B : Set (Sym2 V)}
    (hA : IsPhiStable φ A) (hB : IsPhiStable φ B) : IsPhiStable φ (A ∩ B) :=
  ⟨Set.inter_subset_left.trans hA.1,
    fun e ⟨heA, heB⟩ ↦ Set.subset_inter (hA.2 e heA) (hB.2 e heB)⟩

lemma IsPhiStable.sdiff_edgeSet {φ : G →g H} {A : Set (Sym2 V)} (hA : IsPhiStable φ A) :
    IsPhiStable φ (G.edgeSet \ A) := by
  refine ⟨Set.sdiff_subset,
    fun e ⟨heG, heA⟩ f hf ↦ ⟨phiClosure_subset_edgeSet φ e hf, fun hfA ↦ ?_⟩⟩
  exact heA (hA.2 f hfA ((phiClosure_eq_of_mem φ hf) ▸ self_mem_phiClosure φ heG))

lemma IsPhiStable.sdiff {φ : G →g H} {A B : Set (Sym2 V)}
    (hA : IsPhiStable φ A) (hB : IsPhiStable φ B) : IsPhiStable φ (A \ B) := by
  have h : A \ B = A ∩ (G.edgeSet \ B) :=
    Set.ext fun _ ↦ ⟨fun ⟨heA, heB⟩ ↦ ⟨heA, hA.1 heA, heB⟩, fun ⟨heA, _, heB⟩ ↦ ⟨heA, heB⟩⟩
  exact h ▸ hA.inter hB.sdiff_edgeSet

lemma IsPhiStable.iUnion {ι : Sort*} {φ : G →g H} {f : ι → Set (Sym2 V)}
    (hf : ∀ i, IsPhiStable φ (f i)) : IsPhiStable φ (⋃ i, f i) := by
  refine ⟨Set.iUnion_subset fun i ↦ (hf i).1, fun e he ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
  exact ((hf i).2 e hi).trans (Set.subset_iUnion f i)

/-- The set $A_u := \{e \in A : \text{$e$ has an endpoint in $\phi^{-1}(u)$}\}$. -/
@[expose] def phiIncidentSet (φ : G →g H) (A : Set (Sym2 V)) (u : W) : Set (Sym2 V) :=
  {e ∈ A | ∃ v ∈ e, φ v = u}

/-- Definitional unfolding of `phiIncidentSet`. -/
lemma phiIncidentSet_def (φ : G →g H) (A : Set (Sym2 V)) (u : W) :
    phiIncidentSet φ A u = {e ∈ A | ∃ v ∈ e, φ v = u} := rfl

@[simp]
lemma mem_phiIncidentSet_iff {φ : G →g H} {A : Set (Sym2 V)} {u : W} {e : Sym2 V} :
    e ∈ phiIncidentSet φ A u ↔ e ∈ A ∧ u ∈ Sym2.map φ e := by simp [phiIncidentSet]

lemma mem_phiIncidentSet_mk {φ : G →g H} {A : Set (Sym2 V)} {u : W} {x y : V} :
    s(x, y) ∈ phiIncidentSet φ A u ↔ s(x, y) ∈ A ∧ (φ x = u ∨ φ y = u) := by
  simp [phiIncidentSet, eq_comm]

lemma phiIncidentSet_subset (φ : G →g H) (A : Set (Sym2 V)) (u : W) :
    phiIncidentSet φ A u ⊆ A := fun _ h ↦ h.1

@[simp]
lemma phiIncidentSet_empty (φ : G →g H) (u : W) : phiIncidentSet φ ∅ u = ∅ := by
  ext e; simp [phiIncidentSet]

lemma phiIncidentSet_union (φ : G →g H) (A B : Set (Sym2 V)) (u : W) :
    phiIncidentSet φ (A ∪ B) u = phiIncidentSet φ A u ∪ phiIncidentSet φ B u := by
  ext e; simp only [mem_phiIncidentSet_iff, Set.mem_union]; tauto

lemma disjoint_phiIncidentSet (φ : G →g H) {A B : Set (Sym2 V)} (h : Disjoint A B) (u : W) :
    Disjoint (phiIncidentSet φ A u) (phiIncidentSet φ B u) :=
  h.mono (phiIncidentSet_subset φ A u) (phiIncidentSet_subset φ B u)

end Closures

/-! ### 2. Intersection Invariants and Homotopy Invariance -/

section IntersectionInvariants

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The mod-2 intersection invariant
$\mathscr{I}_A(\widetilde{F}) := |\widetilde{F} \cap A| \pmod 2$. -/
@[expose] noncomputable def intersectionInv (A : Set (Sym2 V)) (F : Multiset (Sym2 V)) : ZMod 2 :=
  (Multiset.card (multisetInter F A) : ZMod 2)

/-- Definitional unfolding of `intersectionInv`. -/
lemma intersectionInv_def (A : Set (Sym2 V)) (F : Multiset (Sym2 V)) :
    intersectionInv A F = (Multiset.card (multisetInter F A) : ZMod 2) := rfl

/-- The vertex-localized mod-2 intersection invariant
$\mathscr{I}_{A, u}(\widetilde{F}) := |\widetilde{F} \cap A_u| \pmod 2$. -/
@[expose] noncomputable def intersectionInvAt (φ : G →g H) (A : Set (Sym2 V)) (u : W)
    (F : Multiset (Sym2 V)) : ZMod 2 :=
  intersectionInv (phiIncidentSet φ A u) F

/-- Definitional unfolding of `intersectionInvAt`. -/
lemma intersectionInvAt_def (φ : G →g H) (A : Set (Sym2 V)) (u : W) (F : Multiset (Sym2 V)) :
    intersectionInvAt φ A u F = intersectionInv (phiIncidentSet φ A u) F := rfl

/-- Predicate that `I : Multiset (Sym2 V) → ZMod 2` is an `A`-intersection invariant associated to
`φ : G →g H`: `A` is `φ`-stable and `I` is either `intersectionInv A` or `intersectionInvAt φ A u`
for some vertex `u : W`. -/
@[expose] def IsIntersectionInvariant (φ : G →g H) (A : Set (Sym2 V))
    (I : Multiset (Sym2 V) → ZMod 2) : Prop :=
  IsPhiStable φ A ∧ (I = intersectionInv A ∨ ∃ u : W, I = intersectionInvAt φ A u)

/-- Definitional unfolding of `IsIntersectionInvariant`. -/
lemma isIntersectionInvariant_def (φ : G →g H) (A : Set (Sym2 V))
    (I : Multiset (Sym2 V) → ZMod 2) :
    IsIntersectionInvariant φ A I ↔
      IsPhiStable φ A ∧ (I = intersectionInv A ∨ ∃ u : W, I = intersectionInvAt φ A u) := Iff.rfl

lemma IsPhiStable.isIntersectionInvariant (φ : G →g H) {A : Set (Sym2 V)} (hA : IsPhiStable φ A) :
    IsIntersectionInvariant φ A (intersectionInv A) := ⟨hA, Or.inl rfl⟩

lemma IsPhiStable.isIntersectionInvariantAt (φ : G →g H) {A : Set (Sym2 V)} (hA : IsPhiStable φ A)
    (u : W) : IsIntersectionInvariant φ A (intersectionInvAt φ A u) := ⟨hA, Or.inr ⟨u, rfl⟩⟩

lemma IsIntersectionInvariant.exists_set {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I) :
    ∃ A' ⊆ A, I = intersectionInv A' := by
  rcases hI.2 with rfl | ⟨u, rfl⟩
  · exact ⟨A, Set.Subset.rfl, rfl⟩
  · exact ⟨phiIncidentSet φ A u, phiIncidentSet_subset φ A u, rfl⟩

/-- Evaluation $\mathscr{I}(P) := \mathscr{I}(\widetilde{E}(P))$ of an edge-multiset functional on a
walk `P`. -/
@[expose] def walkInv (I : Multiset (Sym2 V) → ZMod 2) {u v : V} (P : G.Walk u v) : ZMod 2 :=
  I (edgeMultiset P)

/-- Definitional unfolding of `walkInv`. -/
lemma walkInv_def (I : Multiset (Sym2 V) → ZMod 2) {u v : V} (P : G.Walk u v) :
    walkInv I P = I (edgeMultiset P) := rfl

@[simp]
lemma intersectionInv_zero (A : Set (Sym2 V)) : intersectionInv A 0 = 0 := by
  simp [intersectionInv]

@[simp]
lemma intersectionInv_empty (F : Multiset (Sym2 V)) : intersectionInv (∅ : Set (Sym2 V)) F = 0 := by
  simp [intersectionInv]

@[simp]
lemma intersectionInv_add (A : Set (Sym2 V)) (E₁ E₂ : Multiset (Sym2 V)) :
    intersectionInv A (E₁ + E₂) = intersectionInv A E₁ + intersectionInv A E₂ := by
  simp [intersectionInv, Nat.cast_add]

@[simp]
lemma intersectionInv_singleton (A : Set (Sym2 V)) (e : Sym2 V) :
    intersectionInv A {e} = by classical exact if e ∈ A then 1 else 0 := by
  classical
  rw [intersectionInv_def, multisetInter_singleton]
  split_ifs <;> simp

@[simp]
lemma intersectionInvAt_zero (φ : G →g H) (A : Set (Sym2 V)) (u : W) :
    intersectionInvAt φ A u 0 = 0 := by simp [intersectionInvAt]

@[simp]
lemma intersectionInvAt_empty (φ : G →g H) (u : W) (F : Multiset (Sym2 V)) :
    intersectionInvAt φ ∅ u F = 0 := by simp [intersectionInvAt]

@[simp]
lemma intersectionInvAt_add (φ : G →g H) (A : Set (Sym2 V)) (u : W)
    (E₁ E₂ : Multiset (Sym2 V)) :
    intersectionInvAt φ A u (E₁ + E₂) =
      intersectionInvAt φ A u E₁ + intersectionInvAt φ A u E₂ := by simp [intersectionInvAt]

@[simp]
lemma intersectionInvAt_singleton (φ : G →g H) (A : Set (Sym2 V)) (u : W) (e : Sym2 V) :
    intersectionInvAt φ A u {e} =
      by classical exact if e ∈ phiIncidentSet φ A u then 1 else 0 := by
  classical simp [intersectionInvAt]

lemma intersectionInv_eq_card_of_subset {A : Set (Sym2 V)} {F : Multiset (Sym2 V)}
    (hF : ∀ e ∈ F, e ∈ A) : intersectionInv A F = (Multiset.card F : ZMod 2) := by
  rw [intersectionInv_def, multisetInter_eq_self hF]

lemma intersectionInv_multisetInter (A B : Set (Sym2 V)) (F : Multiset (Sym2 V)) :
    intersectionInv A (multisetInter F B) = intersectionInv (B ∩ A) F := by simp [intersectionInv]

lemma intersectionInv_multisetInter_self (A : Set (Sym2 V)) (F : Multiset (Sym2 V)) :
    intersectionInv A (multisetInter F A) = intersectionInv A F := by simp [intersectionInv]

lemma intersectionInvAt_multisetInter_self (φ : G →g H) (A : Set (Sym2 V)) (u : W)
    (F : Multiset (Sym2 V)) :
    intersectionInvAt φ A u (multisetInter F A) = intersectionInvAt φ A u F := by
  simp [intersectionInvAt, intersectionInv, Set.inter_eq_right.mpr (phiIncidentSet_subset φ A u)]

lemma intersectionInv_union_of_disjoint {A B : Set (Sym2 V)} (h : Disjoint A B)
    (F : Multiset (Sym2 V)) :
    intersectionInv (A ∪ B) F = intersectionInv A F + intersectionInv B F := by
  simp [intersectionInv, multisetInter_union_of_disjoint F h, Nat.cast_add]

lemma intersectionInvAt_union_of_disjoint (φ : G →g H) {A B : Set (Sym2 V)} (h : Disjoint A B)
    (u : W) (F : Multiset (Sym2 V)) :
    intersectionInvAt φ (A ∪ B) u F =
      intersectionInvAt φ A u F + intersectionInvAt φ B u F := by
  rw [intersectionInvAt, phiIncidentSet_union]
  exact intersectionInv_union_of_disjoint (disjoint_phiIncidentSet φ h u) F

lemma IsIntersectionInvariant.map_zero {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I) : I 0 = 0 := by
  obtain ⟨A', _, rfl⟩ := hI.exists_set; exact intersectionInv_zero A'

/-- Additivity of intersection invariants on sums of edge multisets:
$\mathscr{I}(\widetilde{E}_1 + \widetilde{E}_2)
= \mathscr{I}(\widetilde{E}_1) + \mathscr{I}(\widetilde{E}_2)$. -/
theorem IsIntersectionInvariant.map_add {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    (E₁ E₂ : Multiset (Sym2 V)) :
    I (E₁ + E₂) = I E₁ + I E₂ := by
  obtain ⟨A', _, rfl⟩ := hI.exists_set; exact intersectionInv_add A' E₁ E₂

lemma IsIntersectionInvariant.map_multisetInter_self {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    (F : Multiset (Sym2 V)) : I (multisetInter F A) = I F := by
  rcases hI.2 with rfl | ⟨u, rfl⟩
  · exact intersectionInv_multisetInter_self A F
  · exact intersectionInvAt_multisetInter_self φ A u F

lemma IsIntersectionInvariant.map_eq_zero_of_disjoint {φ : G →g H} {A B : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    (hdisj : Disjoint B A) (F : Multiset (Sym2 V)) :
    I (multisetInter F B) = 0 := by
  obtain ⟨A', hA', rfl⟩ := hI.exists_set
  simp [intersectionInv, multisetInter_eq_zero_of_disjoint F (hdisj.mono_right hA')]

lemma IsIntersectionInvariant.walkInv_nil {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I) (u : V) :
    walkInv I (Walk.nil : G.Walk u u) = 0 := by
  rw [walkInv_def, edgeMultiset_nil, hI.map_zero]

lemma IsIntersectionInvariant.walkInv_append {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    {u v w : V} (P₁ : G.Walk u v) (P₂ : G.Walk v w) :
    walkInv I (P₁.append P₂) = walkInv I P₁ + walkInv I P₂ := by
  simp only [walkInv_def, edgeMultiset_append, hI.map_add]

@[simp]
lemma walkInv_reverse (I : Multiset (Sym2 V) → ZMod 2) {u v : V} (P : G.Walk u v) :
    walkInv I P.reverse = walkInv I P := by rw [walkInv, edgeMultiset_reverse, walkInv]

@[simp]
lemma walkInv_copy (I : Multiset (Sym2 V) → ZMod 2) {u v u' v' : V} (P : G.Walk u v)
    (hu : u = u') (hv : v = v') : walkInv I (P.copy hu hv) = walkInv I P := by subst hu hv; rfl

private lemma intersectionInv_singleton_eq_iff (A' : Set (Sym2 V)) {e₁ e₂ : Sym2 V}
    (h : e₁ ∈ A' ↔ e₂ ∈ A') : intersectionInv A' {e₁} = intersectionInv A' {e₂} := by
  classical simp [intersectionInv_singleton, h]

private lemma intersectionInv_singleton_of_mem (A' : Set (Sym2 V)) {e : Sym2 V} (he : e ∈ A') :
    intersectionInv A' {e} = 1 := by
  classical simp [intersectionInv_singleton, he]

private lemma intersectionInv_singleton_of_not_mem (A' : Set (Sym2 V)) {e : Sym2 V}
    (he : e ∉ A') : intersectionInv A' {e} = 0 := by
  classical simp [intersectionInv_singleton, he]

lemma IsIntersectionInvariant.walkInv_spur {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    {v₀ v₁ : V} (h : G.Adj v₀ v₁) :
    walkInv I (Walk.cons h (Walk.cons h.symm Walk.nil)) = 0 := by
  have hm :
      edgeMultiset (Walk.cons h (Walk.cons h.symm Walk.nil)) = {s(v₀, v₁)} + {s(v₀, v₁)} := by
    simp only [edgeMultiset_cons, edgeMultiset_nil, Sym2.eq_swap]; rfl
  rw [walkInv, hm, hI.map_add, CharTwo.add_self_eq_zero]

/-- Every closed walk `P` of length `2` in `G` has `walkInv I P = 0` for any intersection
invariant `I`. -/
theorem IsIntersectionInvariant.walkInv_eq_zero_of_length_eq_two {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    {v₀ : V} (P : G.Walk v₀ v₀) (hlen : P.length = 2) :
    walkInv I P = 0 := by
  rcases P with _ | @⟨_, v₁, _, h₁, _ | @⟨_, _, _, h₂, _ | _⟩⟩ <;> simp at hlen
  exact hI.walkInv_spur h₁

private lemma mem_A_iff_of_adj_same_phi_endpoint {φ : G →g H} {A : Set (Sym2 V)}
    (hA : IsPhiStable φ A) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : φ a = φ c) :
    s(a, b) ∈ A ↔ s(b, c) ∈ A := by
  have heq : Sym2.map φ s(a, b) = Sym2.map φ s(b, c) := by
    change s(φ a, φ b) = s(φ b, φ c); rw [hac, Sym2.eq_swap]
  have hc4_ab : C4Equiv H (Sym2.map φ s(a, b)) (Sym2.map φ s(b, c)) :=
    heq ▸ C4Equiv.refl_of_mem (φ.map_mem_edgeSet hab)
  have h1 : s(b, c) ∈ phiClosure φ s(a, b) := mem_phiClosure_of_adj_of_c4Equiv φ hab hbc hc4_ab
  have h2 : s(a, b) ∈ phiClosure φ s(b, c) := by
    have h' := mem_phiClosure_of_adj_of_c4Equiv φ hbc.symm hab.symm
      (by simpa only [Sym2.eq_swap] using hc4_ab.symm)
    simpa only [Sym2.eq_swap] using h'
  exact ⟨fun h ↦ hA.2 _ h h1, fun h ↦ hA.2 _ h h2⟩

private lemma walkInv_four_of_pair_eq (A' : Set (Sym2 V)) {e₀ e₁ e₂ e₃ : Sym2 V}
    (h₁ : e₀ ∈ A' ↔ e₁ ∈ A') (h₂ : e₂ ∈ A' ↔ e₃ ∈ A') :
    (intersectionInv A' {e₀} + intersectionInv A' {e₁}) +
      (intersectionInv A' {e₂} + intersectionInv A' {e₃}) = 0 := by
  rw [intersectionInv_singleton_eq_iff A' h₁, intersectionInv_singleton_eq_iff A' h₂,
    CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

private lemma walkInv_four_of_alt_pair_eq (A' : Set (Sym2 V)) {e₀ e₁ e₂ e₃ : Sym2 V}
    (h₁ : e₁ ∈ A' ↔ e₂ ∈ A') (h₂ : e₃ ∈ A' ↔ e₀ ∈ A') :
    (intersectionInv A' {e₀} + intersectionInv A' {e₁}) +
      (intersectionInv A' {e₂} + intersectionInv A' {e₃}) = 0 := by
  rw [intersectionInv_singleton_eq_iff A' h₁, intersectionInv_singleton_eq_iff A' h₂]
  calc (intersectionInv A' {e₀} + intersectionInv A' {e₂}) +
        (intersectionInv A' {e₂} + intersectionInv A' {e₀})
    _ = (intersectionInv A' {e₀} + intersectionInv A' {e₀}) +
        (intersectionInv A' {e₂} + intersectionInv A' {e₂}) := by abel
    _ = 0 := by simp [CharTwo.add_self_eq_zero]

private lemma intersectionInvAt_four_distinct (φ : G →g H) (A : Set (Sym2 V)) (u : W)
    {v₀ v₁ v₂ v₃ : V} (he₀ : s(v₀, v₁) ∈ A) (he₁ : s(v₁, v₂) ∈ A)
    (he₂ : s(v₂, v₃) ∈ A) (he₃ : s(v₃, v₀) ∈ A)
    (hu01 : φ v₀ ≠ φ v₁) (hu12 : φ v₁ ≠ φ v₂) (hu23 : φ v₂ ≠ φ v₃) (hu30 : φ v₃ ≠ φ v₀)
    (h02 : φ v₀ ≠ φ v₂) (h13 : φ v₁ ≠ φ v₃) :
    (intersectionInvAt φ A u {s(v₀, v₁)} + intersectionInvAt φ A u {s(v₁, v₂)}) +
      (intersectionInvAt φ A u {s(v₂, v₃)} + intersectionInvAt φ A u {s(v₃, v₀)}) = 0 := by
  simp only [intersectionInvAt_def]
  let U := phiIncidentSet φ A u
  have hm : ∀ {x y : V}, s(x, y) ∈ A → (φ x = u ∨ φ y = u) → intersectionInv U {s(x, y)} = 1 :=
    fun ha hor ↦ intersectionInv_singleton_of_mem U (mem_phiIncidentSet_mk.mpr ⟨ha, hor⟩)
  have hnm : ∀ {x y : V}, φ x ≠ u → φ y ≠ u → intersectionInv U {s(x, y)} = 0 :=
    fun hx hy ↦ intersectionInv_singleton_of_not_mem U
      (fun h ↦ (mem_phiIncidentSet_mk.mp h).2.elim hx hy)
  by_cases hu0 : φ v₀ = u
  · subst hu0; rw [hm he₀ (Or.inl rfl), hnm hu01.symm h02.symm, hnm h02.symm hu30,
      hm he₃ (Or.inr rfl), add_zero, zero_add, CharTwo.add_self_eq_zero]
  · by_cases hu1 : φ v₁ = u
    · subst hu1; rw [hm he₀ (Or.inr rfl), hm he₁ (Or.inl rfl), hnm hu12.symm h13.symm,
        hnm h13.symm hu0, CharTwo.add_self_eq_zero, add_zero, add_zero]
    · by_cases hu2 : φ v₂ = u
      · subst hu2; rw [hnm hu0 hu1, hm he₁ (Or.inr rfl), hm he₂ (Or.inl rfl), hnm hu23.symm hu0,
          zero_add, add_zero, CharTwo.add_self_eq_zero]
      · by_cases hu3 : φ v₃ = u
        · subst hu3; rw [hnm hu0 hu1, hnm hu1 hu2, hm he₂ (Or.inr rfl), hm he₃ (Or.inl rfl),
            add_zero, zero_add, CharTwo.add_self_eq_zero]
        · rw [hnm hu0 hu1, hnm hu1 hu2, hnm hu2 hu3, hnm hu3 hu0]; simp

/-- Every closed walk `P` of length `4` in `G` has `walkInv I P = 0` for any intersection
invariant `I`. -/
theorem IsIntersectionInvariant.walkInv_eq_zero_of_length_eq_four {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    {v₀ : V} (P : G.Walk v₀ v₀) (hlen : P.length = 4) :
    walkInv I P = 0 := by
  rcases P with _ | @⟨_, v₁, _, h₀₁, _ | @⟨_, v₂, _, h₁₂, _ | @⟨_, v₃, _, h₂₃,
    _ | @⟨_, _, _, h₃₀, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have hA := hI.1
  let e₀ : Sym2 V := s(v₀, v₁); let e₁ : Sym2 V := s(v₁, v₂)
  let e₂ : Sym2 V := s(v₂, v₃); let e₃ : Sym2 V := s(v₃, v₀)
  have hm :
      edgeMultiset (Walk.cons h₀₁ (Walk.cons h₁₂ (Walk.cons h₂₃ (Walk.cons h₃₀ Walk.nil)))) =
        ({e₀} + {e₁}) + ({e₂} + {e₃}) := by
    simp only [edgeMultiset_cons, edgeMultiset_nil, e₀, e₁, e₂, e₃]; rfl
  rw [walkInv, hm, hI.map_add, hI.map_add, hI.map_add]
  by_cases h02 : φ v₀ = φ v₂
  · have h01A : e₀ ∈ A ↔ e₁ ∈ A := mem_A_iff_of_adj_same_phi_endpoint hA h₀₁ h₁₂ h02
    have h23A : e₂ ∈ A ↔ e₃ ∈ A := mem_A_iff_of_adj_same_phi_endpoint hA h₂₃ h₃₀ h02.symm
    rcases hI.2 with rfl | ⟨u, rfl⟩
    · exact walkInv_four_of_pair_eq A h01A h23A
    · have hmap01 : Sym2.map φ e₀ = Sym2.map φ e₁ := by
        change s(φ v₀, φ v₁) = s(φ v₁, φ v₂); rw [h02, Sym2.eq_swap]
      have hmap23 : Sym2.map φ e₂ = Sym2.map φ e₃ := by
        change s(φ v₂, φ v₃) = s(φ v₃, φ v₀); rw [h02, Sym2.eq_swap]
      exact walkInv_four_of_pair_eq (phiIncidentSet φ A u)
        (by simp [mem_phiIncidentSet_iff, h01A, hmap01])
        (by simp [mem_phiIncidentSet_iff, h23A, hmap23])
  · by_cases h13 : φ v₁ = φ v₃
    · have h12A : e₁ ∈ A ↔ e₂ ∈ A := mem_A_iff_of_adj_same_phi_endpoint hA h₁₂ h₂₃ h13
      have h30A : e₃ ∈ A ↔ e₀ ∈ A := mem_A_iff_of_adj_same_phi_endpoint hA h₃₀ h₀₁ h13.symm
      rcases hI.2 with rfl | ⟨u, rfl⟩
      · exact walkInv_four_of_alt_pair_eq A h12A h30A
      · have hmap12 : Sym2.map φ e₁ = Sym2.map φ e₂ := by
          change s(φ v₁, φ v₂) = s(φ v₂, φ v₃); rw [h13, Sym2.eq_swap]
        have hmap30 : Sym2.map φ e₃ = Sym2.map φ e₀ := by
          change s(φ v₃, φ v₀) = s(φ v₀, φ v₁); rw [h13, Sym2.eq_swap]
        exact walkInv_four_of_alt_pair_eq (phiIncidentSet φ A u)
          (by simp [mem_phiIncidentSet_iff, h12A, hmap12])
          (by simp [mem_phiIncidentSet_iff, h30A, hmap30])
    · have hc4_01 : InSameC4 H (Sym2.map φ e₀) (Sym2.map φ e₁) :=
        inSameC4_iff_exists_four_vertices.mpr ⟨φ v₀, φ v₁, φ v₂, φ v₃, φ.map_adj h₀₁,
          φ.map_adj h₁₂, φ.map_adj h₂₃, φ.map_adj h₃₀, h02, h13, by simp [e₀], by simp [e₁]⟩
      have hc4_12 : InSameC4 H (Sym2.map φ e₁) (Sym2.map φ e₂) :=
        inSameC4_iff_exists_four_vertices.mpr ⟨φ v₀, φ v₁, φ v₂, φ v₃, φ.map_adj h₀₁,
          φ.map_adj h₁₂, φ.map_adj h₂₃, φ.map_adj h₃₀, h02, h13, by simp [e₁], by simp [e₂]⟩
      have hc4_23 : InSameC4 H (Sym2.map φ e₂) (Sym2.map φ e₃) :=
        inSameC4_iff_exists_four_vertices.mpr ⟨φ v₀, φ v₁, φ v₂, φ v₃, φ.map_adj h₀₁,
          φ.map_adj h₁₂, φ.map_adj h₂₃, φ.map_adj h₃₀, h02, h13, by simp [e₂], by simp [e₃]⟩
      have hcl01 := mem_phiClosure_of_adj_of_c4Equiv φ h₀₁ h₁₂ (C4Equiv.of_inSameC4 hc4_01)
      have hcl12 := mem_phiClosure_of_adj_of_c4Equiv φ h₁₂ h₂₃ (C4Equiv.of_inSameC4 hc4_12)
      have hcl23 := mem_phiClosure_of_adj_of_c4Equiv φ h₂₃ h₃₀ (C4Equiv.of_inSameC4 hc4_23)
      have hcl_eq1 := phiClosure_eq_of_mem φ hcl01
      have hcl_eq2 := (phiClosure_eq_of_mem φ hcl12).trans hcl_eq1
      have hcl_eq3 := (phiClosure_eq_of_mem φ hcl23).trans hcl_eq2
      have hmem1 : e₀ ∈ A ↔ e₁ ∈ A :=
        ⟨fun h ↦ hA.2 e₀ h hcl01, fun h ↦ hA.2 e₁ h (hcl_eq1 ▸ self_mem_phiClosure φ h₀₁)⟩
      have hmem2 : e₂ ∈ A ↔ e₃ ∈ A :=
        ⟨fun h ↦ hA.2 e₂ h hcl23, fun h ↦ hA.2 e₃ h (hcl_eq3 ▸ hcl_eq1 ▸ hcl12)⟩
      have hmem02 : e₀ ∈ A ↔ e₂ ∈ A :=
        ⟨fun h ↦ hA.2 e₀ h (hcl_eq1 ▸ hcl12),
          fun h ↦ hA.2 e₂ h (hcl_eq2 ▸ self_mem_phiClosure φ h₀₁)⟩
      rcases hI.2 with rfl | ⟨u, rfl⟩
      · exact walkInv_four_of_pair_eq A hmem1 hmem2
      · by_cases he₀ : e₀ ∈ A
        · exact intersectionInvAt_four_distinct φ A u he₀ (hmem1.mp he₀) (hmem02.mp he₀)
            (hmem2.mp (hmem02.mp he₀)) (φ.map_adj h₀₁).ne (φ.map_adj h₁₂).ne
            (φ.map_adj h₂₃).ne (φ.map_adj h₃₀).ne h02 h13
        · have hn : ∀ {f : Sym2 V}, f ∉ A → intersectionInvAt φ A u {f} = 0 :=
            fun hf ↦ intersectionInv_singleton_of_not_mem _ (fun h ↦ hf h.1)
          rw [hn he₀, hn (mt hmem1.mpr he₀), hn (mt hmem02.mpr he₀),
            hn (mt hmem2.mpr (mt hmem02.mpr he₀))]
          simp

lemma IsIntersectionInvariant.walkInv_eq_of_step {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    {u v : V} {P P' : G.Walk u v} (hstep : HomotopicStep P P') :
    walkInv I P = walkInv I P' := by
  cases hstep with
  | sub P₁ P₂ h₁ h₂ h₁' h₂' =>
    let C₁ := Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₂'.symm (Walk.cons h₁'.symm Walk.nil)))
    let C₂ := Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₂.symm (Walk.cons h₁.symm Walk.nil)))
    have hC₁ : walkInv I C₁ = 0 := hI.walkInv_eq_zero_of_length_eq_four C₁ rfl
    have hC₂ : walkInv I C₂ = 0 := hI.walkInv_eq_zero_of_length_eq_four C₂ rfl
    have hm :
        edgeMultiset (P₁.append ((Walk.cons h₁ (Walk.cons h₂ Walk.nil)).append P₂)) +
          edgeMultiset C₁ =
        edgeMultiset (P₁.append ((Walk.cons h₁' (Walk.cons h₂' Walk.nil)).append P₂)) +
          edgeMultiset C₂ := by
      have hc : ∀ (e : Sym2 V) (m : Multiset (Sym2 V)), e ::ₘ m = {e} + m := fun _ _ ↦ rfl
      simp only [C₁, C₂, edgeMultiset_append, edgeMultiset_cons, edgeMultiset_nil, hc, Sym2.eq_swap]
      abel
    have hsum := congrArg I hm
    simp only [hI.map_add, ← walkInv_def, hC₁, hC₂, add_zero] at hsum
    exact hsum
  | ins P₁ P₂ hw =>
    rw [hI.walkInv_append, hI.walkInv_append, hI.walkInv_append, hI.walkInv_spur hw, zero_add]
  | del P₁ P₂ hw =>
    rw [hI.walkInv_append, hI.walkInv_append, hI.walkInv_spur hw, zero_add, ← hI.walkInv_append]

/-- Every intersection invariant associated to `φ : G →g H` is invariant under discrete walk
homotopy: if `Homotopic P P'`, then `walkInv I P = walkInv I P'`. -/
theorem IsIntersectionInvariant.walkInv_eq_of_homotopic {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    {u v : V} {P P' : G.Walk u v} (h : Homotopic P P') :
    walkInv I P = walkInv I P' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (hI.walkInv_eq_of_step hstep)

end IntersectionInvariants

/-! ### 3. Simply Connected Graphs and Odd-Cycle Consequences -/

section SimplyConnected

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph `G` is simply connected in the discrete sense if `G` is connected and any two walks
with the same endpoints and the same length parity are homotopic. -/
@[expose] def IsSimplyConnected (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ ⦃u v : V⦄ (P P' : G.Walk u v), P.length % 2 = P'.length % 2 → Homotopic P P'

/-- Definitional unfolding of `IsSimplyConnected`. -/
lemma isSimplyConnected_def (G : SimpleGraph V) :
    IsSimplyConnected G ↔
      G.Connected ∧
      ∀ ⦃u v : V⦄ (P P' : G.Walk u v), P.length % 2 = P'.length % 2 → Homotopic P P' :=
  Iff.rfl

lemma IsSimplyConnected.connected (hG : IsSimplyConnected G) : G.Connected := hG.1

lemma IsSimplyConnected.homotopic_of_length_mod_two_eq (hG : IsSimplyConnected G) {u v : V}
    {P P' : G.Walk u v} (h : P.length % 2 = P'.length % 2) : Homotopic P P' := hG.2 P P' h

lemma IsSimplyConnected.homotopic_iff (hG : IsSimplyConnected G) {u v : V}
    (P P' : G.Walk u v) : Homotopic P P' ↔ P.length % 2 = P'.length % 2 :=
  ⟨Homotopic.length_mod_two_eq, hG.homotopic_of_length_mod_two_eq⟩

/-- In a simply connected graph `G`, every intersection invariant `I` associated to `φ : G →g H`
takes the same value on all odd closed walks in `G`, regardless of basepoint. -/
theorem IsSimplyConnected.walkInv_eq_of_odd (hG : IsSimplyConnected G) {φ : G →g H}
    {A : Set (Sym2 V)} {I : Multiset (Sym2 V) → ZMod 2}
    (hI : IsIntersectionInvariant φ A I)
    {v₀ w₀ : V} {C : G.Walk v₀ v₀} {C' : G.Walk w₀ w₀}
    (hC : Odd C.length) (hC' : Odd C'.length) :
    walkInv I C = walkInv I C' := by
  obtain ⟨P⟩ := hG.connected.preconnected v₀ w₀
  let C'' : G.Walk v₀ v₀ := P.append (C'.append P.reverse)
  have hodd'' : Odd C''.length := by
    obtain ⟨k, hk⟩ := hC'
    exact ⟨P.length + k, by simp only [C'', Walk.length_append, Walk.length_reverse, hk]; omega⟩
  have hmod : C.length % 2 = C''.length % 2 := by rw [Nat.odd_iff.mp hC, Nat.odd_iff.mp hodd'']
  calc
    walkInv I C = walkInv I C'' :=
        hI.walkInv_eq_of_homotopic (hG.homotopic_of_length_mod_two_eq hmod)
    _ = walkInv I P + (walkInv I C' + walkInv I P.reverse) := by simp [C'', hI.walkInv_append]
    _ = (walkInv I P + walkInv I P) + walkInv I C' := by rw [walkInv_reverse]; abel
    _ = walkInv I C' := by rw [CharTwo.add_self_eq_zero, zero_add]

/-- If `G` is simply connected and `walkInv I C = 1` on some odd closed walk `C` of `G` for an
`A`-intersection invariant `I`, then deleting the edges in `A` leaves a bipartite graph
`G.deleteEdges A`. -/
theorem IsSimplyConnected.isBipartite_deleteEdges_of_odd (hG : IsSimplyConnected G) {φ : G →g H}
    {A : Set (Sym2 V)} {I : Multiset (Sym2 V) → ZMod 2}
    (hI : IsIntersectionInvariant φ A I)
    {v₀ : V} {C : G.Walk v₀ v₀} (hCodd : Odd C.length) (hIC : walkInv I C = 1) :
    (G.deleteEdges A).IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle]
  rintro ⟨w₀, C₀, _, hC₀odd⟩
  let C' : G.Walk w₀ w₀ := C₀.map (Hom.ofLE (G.deleteEdges_le A))
  have hval : walkInv I C' = 1 :=
    (hG.walkInv_eq_of_odd hI hCodd (by simpa [C'] using hC₀odd)).symm.trans hIC
  obtain ⟨A', hA'sub, rfl⟩ := hI.exists_set
  have hdisj : ∀ e ∈ edgeMultiset C', e ∉ A' := by
    intro e he heA'
    have hmap : e ∈ (C₀.map (Hom.ofLE (G.deleteEdges_le A))).edges := mem_edgeMultiset.mp he
    rw [Walk.edges_map, List.mem_map] at hmap
    obtain ⟨e₀, he₀, heq⟩ := hmap
    have he_del : e₀ ∈ G.edgeSet \ A :=
      G.edgeSet_deleteEdges A ▸ Walk.edges_subset_edgeSet C₀ he₀
    exact he_del.2 (hA'sub ((by simpa using heq : e₀ = e) ▸ heA'))
  have hzero : walkInv (intersectionInv A') C' = 0 := by
    simp [walkInv, intersectionInv, multisetInter_eq_zero hdisj]
  exact zero_ne_one (hzero.symm.trans hval)

/-- If `G` is simply connected and `walkInv I C = 1` on some odd cycle `C` of `G` for an
`A`-intersection invariant `I`, then deleting the edges in `A` leaves a bipartite graph
`G.deleteEdges A`. -/
theorem IsSimplyConnected.isBipartite_deleteEdges (hG : IsSimplyConnected G) {φ : G →g H}
    {A : Set (Sym2 V)} {I : Multiset (Sym2 V) → ZMod 2}
    (hI : IsIntersectionInvariant φ A I)
    {v₀ : V} {C : G.Walk v₀ v₀} (hC : C.IsCycle ∧ Odd C.length) (hIC : walkInv I C = 1) :
    (G.deleteEdges A).IsBipartite :=
  hG.isBipartite_deleteEdges_of_odd hI hC.2 hIC

end SimplyConnected

end Papers.arxiv_2206_07525
