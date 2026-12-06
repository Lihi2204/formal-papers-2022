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
public import Papers.arxiv_2202_02599.CerioliLongestBPG
public import Papers.arxiv_2202_02599.Convex

/-!
# Longest Paths in Convex Bipartite Graphs and Bipartite Permutation Graphs

This module formalizes the bipartite bounded-path-eccentricity results of Section 4.2 of Gómez and
Gutiérrez, *Path eccentricity of graphs* (`arXiv:2202.02599v1`), under standard Lean axioms:

1. An explicit $21$-vertex connected convex bipartite graph `convexNonCentralGraph` whose removal
   of a cut-vertex $s$ leaves three connected components of sizes $4$, $8$, and $8$, so that every
   longest path has length $16$, spans $s$ together with the two $8$-vertex components, and has
   walk eccentricity $4$, whereas $\mathrm{pe}(G) = 2 \le 2$; hence convex bipartite graphs need
   not have central longest paths.
2. Every finite connected bipartite permutation graph is a convex bipartite graph; when it has no
   Hamiltonian path, the Cerioli et al. (2018) longest-path edge-hitting lemma implies that every
   longest path has walk eccentricity $1$, and consequently every longest path in a finite
   connected bipartite permutation graph is a central path.

## Main declarations

- **Twenty-one-vertex convex bipartite counterexample**: `convexNonCentralLeftIdx`,
  `convexNonCentralRightIdx`, `convexNonCentralAdj`, `convexNonCentralGraph`,
  `isConvexOrdering_convexNonCentralGraph`, `isPartConvex_convexNonCentralGraph`,
  `isConvexBipartite_convexNonCentralGraph`, `connected_convexNonCentralGraph`,
  `convexCutVert`, `convexCutSet`, `convexCompEquiv`, `natCard_components_convexNonCentralGraph`,
  `ncard_convexComp_zero`, `ncard_convexComp_one`, `ncard_convexComp_two`,
  `convexLongestWitness`, `isLongestPath_convexLongestWitness`,
  `IsLongestPath.length_eq_sixteen_of_convexNonCentralGraph`,
  `IsLongestPath.walkVertSet_eq_of_convexNonCentralGraph`,
  `IsLongestPath.walkEccent_eq_four_of_convexNonCentralGraph`,
  `pathEccent_convexNonCentralGraph_le_two`, `pathEccent_convexNonCentralGraph`,
  `not_hasCentralLongestPaths_convexNonCentralGraph`,
  `exists_isConvexBipartite_not_hasCentralLongestPaths`.
- **Central longest paths in bipartite permutation graphs**:
  `IsBipartitePermutationGraph.isConvexBipartite`,
  `walkEccent_eq_one_of_isLongestPath_of_not_exists_isHamiltonian`,
  `cor_longest_bpg`, `cor_longest_bpg_isCentralPath`,
  `isBipartitePermutationGraph_completeBipartiteGraph`,
  `hasCentralLongestPaths_completeBipartiteGraph`,
  `not_exists_isHamiltonian_claw_bipartite`,
  `walkEccent_eq_one_of_isLongestPath_claw_bipartite`.

## Source correspondence

- `longest.tex` lines 178–194 (Figure 5, convex bipartite counterexample with cut-vertex
  $s$, component sizes $8, 8, 4$, longest-path eccentricity $4$, and $\mathrm{pe}(G) \le 2$ via
  Corollary 1): `convexNonCentralGraph`, `isConvexBipartite_convexNonCentralGraph`,
  `natCard_components_convexNonCentralGraph`, `ncard_convexComp_zero`, `ncard_convexComp_one`,
  `ncard_convexComp_two`, `IsLongestPath.walkVertSet_eq_of_convexNonCentralGraph`,
  `IsLongestPath.walkEccent_eq_four_of_convexNonCentralGraph`,
  `pathEccent_convexNonCentralGraph_le_two`, `pathEccent_convexNonCentralGraph`,
  `not_hasCentralLongestPaths_convexNonCentralGraph`.
- `longest.tex` lines 196–207 (bipartite permutation graphs as a subclass of convex graphs and
  application of Cerioli et al., 2018 to non-Hamiltonian bipartite permutation graphs):
  `IsBipartitePermutationGraph.isConvexBipartite`,
  `walkEccent_eq_one_of_isLongestPath_of_not_exists_isHamiltonian`.
- `longest.tex` lines 209–212: `cor_longest_bpg`,
  `cor_longest_bpg_isCentralPath`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### 1. Walk, Distance, and Cut-Component Helpers -/

section Helpers

private lemma exists_walk_to_start_le_length {V : Type*} {G : SimpleGraph V} {a b : V}
    (W : G.Walk a b) {w : V} (hw : w ∈ W.support) :
    ∃ Q : G.Walk w a, Q.length ≤ W.length := by
  induction W with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw; exact ⟨Walk.nil, le_rfl⟩
  | cons hadj _ ih =>
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨Walk.nil, Nat.zero_le _⟩
    · obtain ⟨Q', hlen⟩ := ih hw'
      exact ⟨Q'.concat hadj.symm, by simp [Walk.length_concat]; omega⟩

private lemma dist_start_le_length_of_mem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (W : G.Walk a b) {w : V} (hw : w ∈ W.support) :
    G.dist w a ≤ W.length := by
  obtain ⟨Q, hlen⟩ := exists_walk_to_start_le_length W hw
  exact (G.dist_le Q).trans hlen

private lemma induce_reachable_start_of_mem_support {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (W : G.Walk a b) (hW : ∀ x ∈ W.support, x ∈ S) {w : V} (hw : w ∈ W.support) :
    (G.induce S).Reachable ⟨w, hW w hw⟩ ⟨a, hW a W.start_mem_support⟩ := by
  induction W with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw; exact Reachable.rfl
  | @cons x y _ hadj W' ih =>
    have hW' : ∀ u ∈ W'.support, u ∈ S := fun u hu ↦ hW u (List.mem_cons_of_mem x hu)
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact Reachable.rfl
    · have hstep : (G.induce S).Adj ⟨y, hW y (List.mem_cons_of_mem x W'.start_mem_support)⟩
          ⟨x, hW x List.mem_cons_self⟩ := hadj.symm
      exact (ih hW' hw').trans hstep.reachable

private lemma dist_lower_bound_of_lipschitz {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (f : V → ℕ)
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → f x ≤ f y + 1) (u v : V) :
    f u - f v ≤ G.dist u v := by
  obtain ⟨W, hW⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hW]
  suffices ∀ {a b : V} (P : G.Walk a b), f a ≤ f b + P.length by
    have hle := this W; omega
  intro a b P
  induction P with
  | nil => omega
  | cons h _ ih => simp only [Walk.length_cons]; have hstep := hf h; omega

private lemma ncard_compl_finset {V : Type*} [Fintype V] (s : Finset V) :
    ((s : Set V)ᶜ).ncard = Fintype.card V - s.card := by
  classical rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]

private lemma idx_eq_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} {m : ℕ}
    (idx : ↑Sᶜ → Fin m) (hadj : ∀ x y : ↑Sᶜ, (G.induce Sᶜ).Adj x y → idx x = idx y)
    {x y : ↑Sᶜ} (p : (G.induce Sᶜ).Walk x y) : idx x = idx y := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

private def componentEquivOfIdx {V : Type*} {G : SimpleGraph V} {S : Set V} {m : ℕ}
    (idx : ↑Sᶜ → Fin m) (rep : Fin m → ↑Sᶜ) (hrep : ∀ i, idx (rep i) = i)
    (hadj : ∀ x y : ↑Sᶜ, (G.induce Sᶜ).Adj x y → idx x = idx y)
    (hreach : ∀ x : ↑Sᶜ, (G.induce Sᶜ).Reachable x (rep (idx x))) :
    (G.induce Sᶜ).ConnectedComponent ≃ Fin m where
  toFun := ConnectedComponent.lift idx fun _ _ p _ ↦ idx_eq_of_walk idx hadj p
  invFun i := (G.induce Sᶜ).connectedComponentMk (rep i)
  left_inv := ConnectedComponent.ind fun x ↦ ConnectedComponent.sound (hreach x).symm
  right_inv i := hrep i

private lemma mem_supp_componentEquivOfIdx_symm {V : Type*} {G : SimpleGraph V} {S : Set V}
    {m : ℕ} (idx : ↑Sᶜ → Fin m) (rep : Fin m → ↑Sᶜ) (hrep : ∀ i, idx (rep i) = i)
    (hadj : ∀ x y : ↑Sᶜ, (G.induce Sᶜ).Adj x y → idx x = idx y)
    (hreach : ∀ x : ↑Sᶜ, (G.induce Sᶜ).Reachable x (rep (idx x))) (i : Fin m) (x : ↑Sᶜ) :
    x ∈ ((componentEquivOfIdx idx rep hrep hadj hreach).symm i).supp ↔ idx x = i := by
  let e := componentEquivOfIdx idx rep hrep hadj hreach
  rw [ConnectedComponent.mem_supp_iff, ← e.apply_eq_iff_eq, e.apply_symm_apply]
  rfl

private lemma exists_unhit_component_fin {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    {m : ℕ} (e : (G.induce Sᶜ).ConnectedComponent ≃ Fin m) (hm : S.ncard + 2 ≤ m)
    {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    ∃ i : Fin m, e.symm i ∉ hitComponents S P := by
  by_contra hall
  push Not at hall
  have huniv : hitComponents S P = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun C ↦ e.symm_apply_apply C ▸ hall (e C)
  have hle := ncard_hitComponents_le_ncard_add_one S hP
  rw [huniv, Set.ncard_univ, Nat.card_congr e, Nat.card_fin] at hle
  omega

private lemma subset_compl_of_notMem_hitComponents {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {A : Set V}
    (hA : ∀ z ∈ A, ∃ hz : z ∉ S, (⟨z, hz⟩ : ↑Sᶜ) ∈ C.supp)
    {u v : V} {P : G.Walk u v} (hnot : C ∉ hitComponents S P) :
    walkVertSet P ⊆ Aᶜ := fun z hzP hzA ↦
  let ⟨hzS, hzC⟩ := hA z hzA
  hnot ⟨⟨z, hzS⟩, hzC, mem_walkVertSet.mp hzP⟩

end Helpers

/-! ### 2. Twenty-One-Vertex Convex Bipartite Counterexample -/

section ConvexCounterexample

/-- Left endpoint index $\ell(y) \in \{0, \dots, 9\}$ of the $X$-neighborhood interval of each
right-part vertex `y : Fin 11` in `convexNonCentralGraph`. -/
@[expose]
def convexNonCentralLeftIdx : Fin 11 → Fin 10 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0]

/-- Definitional expansion of `convexNonCentralLeftIdx`. -/
theorem convexNonCentralLeftIdx_def :
    convexNonCentralLeftIdx = ![1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 0] := rfl

/-- Right endpoint index $r(y) \in \{0, \dots, 9\}$ of the $X$-neighborhood interval of each
right-part vertex `y : Fin 11` in `convexNonCentralGraph`. -/
@[expose]
def convexNonCentralRightIdx : Fin 11 → Fin 10 := ![6, 3, 4, 5, 5, 7, 8, 9, 9, 1, 0]

/-- Definitional expansion of `convexNonCentralRightIdx`. -/
theorem convexNonCentralRightIdx_def :
    convexNonCentralRightIdx = ![6, 3, 4, 5, 5, 7, 8, 9, 9, 1, 0] := rfl

/-- Adjacency relation of the $21$-vertex convex bipartite graph `convexNonCentralGraph` on
`Fin 10 ⊕ Fin 11`, where each `Sum.inr y` is adjacent to the interval
`[convexNonCentralLeftIdx y, convexNonCentralRightIdx y]` inside `Fin 10`. -/
@[expose]
def convexNonCentralAdj : (Fin 10 ⊕ Fin 11) → (Fin 10 ⊕ Fin 11) → Prop
  | Sum.inl x, Sum.inr y => convexNonCentralLeftIdx y ≤ x ∧ x ≤ convexNonCentralRightIdx y
  | Sum.inr y, Sum.inl x => convexNonCentralLeftIdx y ≤ x ∧ x ≤ convexNonCentralRightIdx y
  | _, _ => False

/-- Explicit $21$-vertex convex bipartite counterexample `convexNonCentralGraph` on
`Fin 10 ⊕ Fin 11` demonstrating that longest paths in a connected convex bipartite graph need not
be central paths. -/
@[expose]
def convexNonCentralGraph : SimpleGraph (Fin 10 ⊕ Fin 11) where
  Adj := convexNonCentralAdj
  symm := ⟨by rintro (x₁ | y₁) (x₂ | y₂) <;> simp [convexNonCentralAdj]⟩
  loopless := ⟨by rintro (x | y) <;> simp [convexNonCentralAdj]⟩

/-- Definitional expansion of `convexNonCentralGraph.Adj`. -/
theorem convexNonCentralGraph_def : convexNonCentralGraph.Adj = convexNonCentralAdj := rfl

/-- Adjacency between `Sum.inl x` and `Sum.inr y` in `convexNonCentralGraph`. -/
@[simp, grind =]
theorem convexNonCentralGraph_adj_inl_inr (x : Fin 10) (y : Fin 11) :
    convexNonCentralGraph.Adj (Sum.inl x) (Sum.inr y) ↔
      convexNonCentralLeftIdx y ≤ x ∧ x ≤ convexNonCentralRightIdx y := Iff.rfl

/-- Adjacency between `Sum.inr y` and `Sum.inl x` in `convexNonCentralGraph`. -/
@[simp, grind =]
theorem convexNonCentralGraph_adj_inr_inl (y : Fin 11) (x : Fin 10) :
    convexNonCentralGraph.Adj (Sum.inr y) (Sum.inl x) ↔
      convexNonCentralLeftIdx y ≤ x ∧ x ≤ convexNonCentralRightIdx y := Iff.rfl

/-- Left-part vertices are never adjacent in `convexNonCentralGraph`. -/
@[simp]
theorem not_convexNonCentralGraph_adj_inl_inl (x₁ x₂ : Fin 10) :
    ¬ convexNonCentralGraph.Adj (Sum.inl x₁) (Sum.inl x₂) := id

/-- Right-part vertices are never adjacent in `convexNonCentralGraph`. -/
@[simp]
theorem not_convexNonCentralGraph_adj_inr_inr (y₁ y₂ : Fin 11) :
    ¬ convexNonCentralGraph.Adj (Sum.inr y₁) (Sum.inr y₂) := id

/-- Decidable adjacency instance for `convexNonCentralGraph`. -/
instance instDecidableRelConvexNonCentralGraphAdj : DecidableRel convexNonCentralGraph.Adj
  | Sum.inl x, Sum.inr y =>
    inferInstanceAs (Decidable (convexNonCentralLeftIdx y ≤ x ∧ x ≤ convexNonCentralRightIdx y))
  | Sum.inr y, Sum.inl x =>
    inferInstanceAs (Decidable (convexNonCentralLeftIdx y ≤ x ∧ x ≤ convexNonCentralRightIdx y))
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- The natural ordering `Equiv.ofInjective Sum.inl Sum.inl_injective` of the left part
`Set.range Sum.inl` is a convex ordering of `convexNonCentralGraph`. -/
theorem isConvexOrdering_convexNonCentralGraph :
    IsConvexOrdering convexNonCentralGraph
      (Set.range (Sum.inl : Fin 10 → Fin 10 ⊕ Fin 11))
      (Set.range (Sum.inr : Fin 11 → Fin 10 ⊕ Fin 11))
      (Equiv.ofInjective Sum.inl Sum.inl_injective) := by
  rw [isConvexOrdering_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨y, hy⟩; simp at hy
  · rintro (x₁ | y₁) (x₂ | y₂) hadj
    · exact False.elim (not_convexNonCentralGraph_adj_inl_inl x₁ x₂ hadj)
    · exact Or.inl ⟨⟨x₁, rfl⟩, ⟨y₂, rfl⟩⟩
    · exact Or.inr ⟨⟨y₁, rfl⟩, ⟨x₂, rfl⟩⟩
    · exact False.elim (not_convexNonCentralGraph_adj_inr_inr y₁ y₂ hadj)
  · ext (x | y) <;> simp
  · rintro _ ⟨y, rfl⟩ i j k hij hjk hi hk
    simp only [Equiv.ofInjective_apply, convexNonCentralGraph_adj_inr_inl] at hi hk ⊢
    exact ⟨hi.1.trans hij, hjk.trans hk.2⟩

/-- `convexNonCentralGraph` is $X$-convex with respect to `(range Sum.inl, range Sum.inr)`. -/
theorem isPartConvex_convexNonCentralGraph :
    IsPartConvex convexNonCentralGraph
      (Set.range (Sum.inl : Fin 10 → Fin 10 ⊕ Fin 11))
      (Set.range (Sum.inr : Fin 11 → Fin 10 ⊕ Fin 11)) :=
  isPartConvex_iff.mpr
    ⟨10, Equiv.ofInjective Sum.inl Sum.inl_injective, isConvexOrdering_convexNonCentralGraph⟩

/-- `convexNonCentralGraph` is a convex bipartite graph. -/
theorem isConvexBipartite_convexNonCentralGraph : IsConvexBipartite convexNonCentralGraph :=
  isPartConvex_convexNonCentralGraph.isConvexBipartite

/-- Cut-vertex $s = \mathrm{Sum.inr}\, 0$ of `convexNonCentralGraph` whose deletion leaves three
connected components of sizes $4$, $8$, and $8$. -/
@[expose]
def convexCutVert : Fin 10 ⊕ Fin 11 := Sum.inr 0

/-- Definitional expansion of `convexCutVert`. -/
theorem convexCutVert_def : convexCutVert = Sum.inr 0 := rfl

/-- Singleton separator `{convexCutVert}` in `convexNonCentralGraph`. -/
@[expose]
def convexCutSet : Set (Fin 10 ⊕ Fin 11) := {convexCutVert}

/-- Definitional expansion of `convexCutSet`. -/
theorem convexCutSet_def : convexCutSet = {convexCutVert} := rfl

private def convexComp0Walk : convexNonCentralGraph.Walk (Sum.inl 1) (Sum.inr 10) :=
  Walk.cons (v := Sum.inr 9) (by decide)
    (Walk.cons (v := Sum.inl 0) (by decide) (Walk.cons (v := Sum.inr 10) (by decide) Walk.nil))

private def convexComp1Walk : convexNonCentralGraph.Walk (Sum.inl 2) (Sum.inr 4) :=
  Walk.cons (v := Sum.inr 1) (by decide) (Walk.cons (v := Sum.inl 3) (by decide)
    (Walk.cons (v := Sum.inr 2) (by decide) (Walk.cons (v := Sum.inl 4) (by decide)
      (Walk.cons (v := Sum.inr 3) (by decide) (Walk.cons (v := Sum.inl 5) (by decide)
        (Walk.cons (v := Sum.inr 4) (by decide) Walk.nil))))))

private def convexComp2Walk : convexNonCentralGraph.Walk (Sum.inl 6) (Sum.inr 8) :=
  Walk.cons (v := Sum.inr 5) (by decide) (Walk.cons (v := Sum.inl 7) (by decide)
    (Walk.cons (v := Sum.inr 6) (by decide) (Walk.cons (v := Sum.inl 8) (by decide)
      (Walk.cons (v := Sum.inr 7) (by decide) (Walk.cons (v := Sum.inl 9) (by decide)
        (Walk.cons (v := Sum.inr 8) (by decide) Walk.nil))))))

private def convexTailWalk : convexNonCentralGraph.Walk convexCutVert (Sum.inr 10) :=
  Walk.cons (v := Sum.inl 1) (by decide) convexComp0Walk

/-- Explicit $16$-edge longest path in `convexNonCentralGraph` traversing the two $8$-vertex
components through the cut-vertex `convexCutVert`. -/
def convexLongestWitness : convexNonCentralGraph.Walk (Sum.inr 4) (Sum.inr 8) :=
  convexComp1Walk.reverse.append
    (Walk.cons (v := convexCutVert) (by decide)
      (Walk.cons (v := Sum.inl 6) (by decide) convexComp2Walk))

/-- `convexNonCentralGraph` is connected. -/
theorem connected_convexNonCentralGraph : convexNonCentralGraph.Connected := by
  have hcov : ∀ u : Fin 10 ⊕ Fin 11,
      u ∈ convexTailWalk.support ∨ u ∈ convexLongestWitness.support := by decide
  have hcut_mem : convexCutVert ∈ convexLongestWitness.support := by decide
  obtain ⟨Qcut, _⟩ := exists_walk_to_start_le_length convexLongestWitness hcut_mem
  have hreach_cut : ∀ u : Fin 10 ⊕ Fin 11, convexNonCentralGraph.Reachable u convexCutVert := by
    intro u
    rcases hcov u with hu | hu
    · exact (exists_walk_to_start_le_length convexTailWalk hu).choose.reachable
    · exact (exists_walk_to_start_le_length convexLongestWitness hu).choose.reachable.trans
        Qcut.reachable.symm
  exact Connected.mk fun u v ↦ (hreach_cut u).trans (hreach_cut v).symm

private def convexCompIdxRaw : (Fin 10 ⊕ Fin 11) → Fin 3
  | Sum.inl x => if x.val < 2 then 0 else if x.val < 6 then 1 else 2
  | Sum.inr y => if y.val < 5 then 1 else if y.val < 9 then 2 else 0

private def convexCompIdx (z : ↑convexCutSetᶜ) : Fin 3 := convexCompIdxRaw z.1

private def convexCompRep : Fin 3 → ↑convexCutSetᶜ
  | 0 => ⟨Sum.inl 1, by simp [convexCutSet, convexCutVert]⟩
  | 1 => ⟨Sum.inl 2, by simp [convexCutSet, convexCutVert]⟩
  | 2 => ⟨Sum.inl 6, by simp [convexCutSet, convexCutVert]⟩

private lemma convexCompIdx_adj (x y : ↑convexCutSetᶜ)
    (h : (convexNonCentralGraph.induce convexCutSetᶜ).Adj x y) :
    convexCompIdx x = convexCompIdx y := by
  rcases x with ⟨u, hu⟩; rcases y with ⟨v, hv⟩
  change convexNonCentralGraph.Adj u v at h
  have hu0 : u ≠ convexCutVert := hu; have hv0 : v ≠ convexCutVert := hv
  change convexCompIdxRaw u = convexCompIdxRaw v
  clear hu hv; revert u v h hu0 hv0; decide

private lemma convexCompIdx_reach (z : ↑convexCutSetᶜ) :
    (convexNonCentralGraph.induce convexCutSetᶜ).Reachable z
      (convexCompRep (convexCompIdx z)) := by
  rcases z with ⟨u, hu⟩
  have sub_of {a b} (W : convexNonCentralGraph.Walk a b)
      (h : ∀ w ∈ W.support, w ≠ convexCutVert) : ∀ x ∈ W.support, x ∈ convexCutSetᶜ := h
  change (convexNonCentralGraph.induce convexCutSetᶜ).Reachable ⟨u, hu⟩
    (convexCompRep (convexCompIdxRaw u))
  rcases hidx : convexCompIdxRaw u with ⟨_ | _ | _ | n, hn⟩
  · have hm : ∀ w, w ≠ convexCutVert → convexCompIdxRaw w = 0 → w ∈ convexComp0Walk.support := by
      decide
    exact induce_reachable_start_of_mem_support convexComp0Walk (sub_of _ (by decide))
      (hm u hu hidx)
  · have hm : ∀ w, w ≠ convexCutVert → convexCompIdxRaw w = 1 → w ∈ convexComp1Walk.support := by
      decide
    exact induce_reachable_start_of_mem_support convexComp1Walk (sub_of _ (by decide))
      (hm u hu hidx)
  · have hm : ∀ w, w ≠ convexCutVert → convexCompIdxRaw w = 2 → w ∈ convexComp2Walk.support := by
      decide
    exact induce_reachable_start_of_mem_support convexComp2Walk (sub_of _ (by decide))
      (hm u hu hidx)
  · omega

/-- Equivalence identifying the connected components of `convexNonCentralGraph - {convexCutVert}`
with `Fin 3` ($0$ for the $4$-vertex component and $1, 2$ for the two $8$-vertex components). -/
def convexCompEquiv :
    (convexNonCentralGraph.induce convexCutSetᶜ).ConnectedComponent ≃ Fin 3 :=
  componentEquivOfIdx convexCompIdx convexCompRep (fun i ↦ by fin_cases i <;> rfl)
    convexCompIdx_adj convexCompIdx_reach

private lemma mem_convexComp_supp (i : Fin 3) (x : ↑convexCutSetᶜ) :
    x ∈ (convexCompEquiv.symm i).supp ↔ convexCompIdx x = i :=
  mem_supp_componentEquivOfIdx_symm convexCompIdx convexCompRep (fun j ↦ by fin_cases j <;> rfl)
    convexCompIdx_adj convexCompIdx_reach i x

/-- Removing `convexCutVert` from `convexNonCentralGraph` yields three connected components. -/
theorem natCard_components_convexNonCentralGraph :
    Nat.card (convexNonCentralGraph.induce convexCutSetᶜ).ConnectedComponent = 3 := by
  rw [Nat.card_congr convexCompEquiv, Nat.card_fin]

private def convexComp0Finset : Finset (Fin 10 ⊕ Fin 11) :=
  {Sum.inl 0, Sum.inl 1, Sum.inr 9, Sum.inr 10}

private def convexComp1Finset : Finset (Fin 10 ⊕ Fin 11) :=
  {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4}

private def convexComp2Finset : Finset (Fin 10 ⊕ Fin 11) :=
  {Sum.inl 6, Sum.inl 7, Sum.inl 8, Sum.inl 9, Sum.inr 5, Sum.inr 6, Sum.inr 7, Sum.inr 8}

private lemma ncard_convexComp_eq (i : Fin 3) (s : Finset (Fin 10 ⊕ Fin 11))
    (hs : ∀ u : Fin 10 ⊕ Fin 11, u ∈ s ↔ u ≠ convexCutVert ∧ convexCompIdxRaw u = i) :
    ((convexCompEquiv.symm i).supp).ncard = s.card := by
  have himg : Subtype.val '' (convexCompEquiv.symm i).supp = (s : Set (Fin 10 ⊕ Fin 11)) := by
    ext u
    rw [Set.mem_image, Finset.mem_coe, hs]
    exact ⟨fun ⟨⟨a, ha⟩, hmem, heq⟩ ↦ heq ▸ ⟨ha, (mem_convexComp_supp i ⟨a, ha⟩).mp hmem⟩,
      fun ⟨hu, hidx⟩ ↦ ⟨⟨u, hu⟩, (mem_convexComp_supp i ⟨u, hu⟩).mpr hidx, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset]

/-- Component `0` of `convexNonCentralGraph - {convexCutVert}` has cardinality $4$. -/
theorem ncard_convexComp_zero : ((convexCompEquiv.symm 0).supp).ncard = 4 :=
  (ncard_convexComp_eq 0 convexComp0Finset (by decide)).trans (by decide)

/-- Component `1` of `convexNonCentralGraph - {convexCutVert}` has cardinality $8$. -/
theorem ncard_convexComp_one : ((convexCompEquiv.symm 1).supp).ncard = 8 :=
  (ncard_convexComp_eq 1 convexComp1Finset (by decide)).trans (by decide)

/-- Component `2` of `convexNonCentralGraph - {convexCutVert}` has cardinality $8$. -/
theorem ncard_convexComp_two : ((convexCompEquiv.symm 2).supp).ncard = 8 :=
  (ncard_convexComp_eq 2 convexComp2Finset (by decide)).trans (by decide)

private lemma isPath_convexLongestWitness : convexLongestWitness.IsPath := by
  rw [Walk.isPath_def]; decide

private lemma length_convexLongestWitness : convexLongestWitness.length = 16 := by decide

private lemma convex_path_length_le_and_unhit {u v : Fin 10 ⊕ Fin 11}
    {P : convexNonCentralGraph.Walk u v} (hP : P.IsPath) :
    P.length ≤ 16 ∧
      (16 ≤ P.length → convexCompEquiv.symm 0 ∉ hitComponents convexCutSet P ∧
        walkVertSet P ⊆ (convexComp0Finset : Set (Fin 10 ⊕ Fin 11))ᶜ) := by
  have hm : convexCutSet.ncard + 2 ≤ 3 := by rw [convexCutSet_def, Set.ncard_singleton]
  obtain ⟨i, hi⟩ := exists_unhit_component_fin convexCompEquiv hm hP
  have hcardP := ncard_walkVertSet_of_isPath hP
  have bound_of (s : Finset (Fin 10 ⊕ Fin 11)) (j : Fin 3)
      (hs : ∀ z ∈ s, z ≠ convexCutVert ∧ convexCompIdxRaw z = j)
      (hj : convexCompEquiv.symm j ∉ hitComponents convexCutSet P) :
      walkVertSet P ⊆ (s : Set (Fin 10 ⊕ Fin 11))ᶜ ∧ P.length + 1 ≤ 21 - s.card := by
    have hsub := subset_compl_of_notMem_hitComponents
      (fun z hz ↦ ⟨(hs z hz).1, (mem_convexComp_supp j _).mpr (hs z hz).2⟩) hj
    have hle := Set.ncard_le_ncard hsub
    have htot : Fintype.card (Fin 10 ⊕ Fin 11) = 21 := by decide
    rw [ncard_compl_finset, htot] at hle
    exact ⟨hsub, by omega⟩
  fin_cases i
  · obtain ⟨hsub, hle⟩ := bound_of convexComp0Finset 0 (by decide) hi
    have hc : convexComp0Finset.card = 4 := by decide
    exact ⟨by omega, fun _ ↦ ⟨hi, hsub⟩⟩
  · obtain ⟨_, hle⟩ := bound_of convexComp1Finset 1 (by decide) hi
    have hc : convexComp1Finset.card = 8 := (by decide); omega
  · obtain ⟨_, hle⟩ := bound_of convexComp2Finset 2 (by decide) hi
    have hc : convexComp2Finset.card = 8 := (by decide); omega

/-- `convexLongestWitness` is a longest path of `convexNonCentralGraph`. -/
theorem isLongestPath_convexLongestWitness :
    IsLongestPath convexNonCentralGraph convexLongestWitness :=
  isLongestPath_iff.mpr ⟨isPath_convexLongestWitness, fun _ _ _ hQ ↦
    length_convexLongestWitness.symm ▸ (convex_path_length_le_and_unhit hQ).1⟩

/-- Every longest path of `convexNonCentralGraph` has length $16$ ($17$ vertices). -/
theorem IsLongestPath.length_eq_sixteen_of_convexNonCentralGraph {u v : Fin 10 ⊕ Fin 11}
    {P : convexNonCentralGraph.Walk u v} (hP : IsLongestPath convexNonCentralGraph P) :
    P.length = 16 := by
  rw [isLongestPath_iff] at hP
  have hle := (convex_path_length_le_and_unhit hP.1).1
  have hge := hP.2 _ _ convexLongestWitness isPath_convexLongestWitness
  rw [length_convexLongestWitness] at hge; omega

/-- Every longest path of `convexNonCentralGraph` consists precisely of `convexCutVert` together
with the two $8$-vertex components of `convexNonCentralGraph - {convexCutVert}` (the complement of
the $4$-vertex component `{Sum.inl 0, Sum.inl 1, Sum.inr 9, Sum.inr 10}`). -/
theorem IsLongestPath.walkVertSet_eq_of_convexNonCentralGraph {u v : Fin 10 ⊕ Fin 11}
    {P : convexNonCentralGraph.Walk u v} (hP : IsLongestPath convexNonCentralGraph P) :
    walkVertSet P =
      (({Sum.inl 0, Sum.inl 1, Sum.inr 9, Sum.inr 10} :
        Finset (Fin 10 ⊕ Fin 11)) : Set (Fin 10 ⊕ Fin 11))ᶜ := by
  change walkVertSet P = (convexComp0Finset : Set (Fin 10 ⊕ Fin 11))ᶜ
  have hlen := hP.length_eq_sixteen_of_convexNonCentralGraph
  rw [isLongestPath_iff] at hP
  obtain ⟨_, hsub⟩ := (convex_path_length_le_and_unhit hP.1).2 hlen.ge
  have hnc : ((convexComp0Finset : Set (Fin 10 ⊕ Fin 11))ᶜ).ncard = 17 := by
    rw [ncard_compl_finset]; decide
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_walkVertSet_of_isPath hP.1, hlen, hnc])

private def convexDistCut : (Fin 10 ⊕ Fin 11) → ℕ
  | Sum.inl x => ![3, 1, 1, 1, 1, 1, 1, 3, 5, 7] x
  | Sum.inr y => ![0, 2, 2, 2, 2, 2, 4, 6, 8, 2, 4] y

private lemma le_dist_cut_convex (u : Fin 10 ⊕ Fin 11) :
    convexDistCut u ≤ convexNonCentralGraph.dist u convexCutVert := by
  have hlip : ∀ ⦃x y : Fin 10 ⊕ Fin 11⦄, convexNonCentralGraph.Adj x y →
      convexDistCut x ≤ convexDistCut y + 1 := by decide
  simpa [convexDistCut, convexCutVert] using
    dist_lower_bound_of_lipschitz connected_convexNonCentralGraph convexDistCut hlip u
      convexCutVert

/-- Every longest path of `convexNonCentralGraph` has walk eccentricity $4$. -/
theorem IsLongestPath.walkEccent_eq_four_of_convexNonCentralGraph {u v : Fin 10 ⊕ Fin 11}
    {P : convexNonCentralGraph.Walk u v} (hP : IsLongestPath convexNonCentralGraph P) :
    walkEccent convexNonCentralGraph P = 4 := by
  have hlen := hP.length_eq_sixteen_of_convexNonCentralGraph
  have heq_set := hP.walkVertSet_eq_of_convexNonCentralGraph
  rw [isLongestPath_iff] at hP
  obtain ⟨hnot0, _⟩ := (convex_path_length_le_and_unhit hP.1).2 hlen.ge
  apply le_antisymm
  · have hcut_mem : convexCutVert ∈ P.support := by rw [← mem_walkVertSet, heq_set]; decide
    have htail_len : convexTailWalk.length = 4 := by decide
    have hcov : ∀ w : Fin 10 ⊕ Fin 11,
        w ∈ convexTailWalk.support ∨
          w ∉ ({Sum.inl 0, Sum.inl 1, Sum.inr 9, Sum.inr 10} : Finset (Fin 10 ⊕ Fin 11)) := by
      decide
    rw [walkEccent_le_iff_exists_mem]
    intro w
    rcases hcov w with hw_tail | hw_compl
    · exact ⟨convexCutVert, hcut_mem,
        (dist_start_le_length_of_mem_support convexTailWalk hw_tail).trans htail_len.le⟩
    · exact ⟨w, by rw [← mem_walkVertSet, heq_set]; exact hw_compl, by simp⟩
  · have hcomp : 4 ≤ compEccent convexNonCentralGraph convexCutSet (convexCompEquiv.symm 0) := by
      rw [le_compEccent_iff]
      refine ⟨⟨Sum.inr 10, by simp [convexCutSet, convexCutVert]⟩,
        (mem_convexComp_supp 0 _).mpr rfl, ?_⟩
      dsimp only; rw [convexCutSet_def, distToSet_singleton]
      exact (by decide : 4 ≤ convexDistCut (Sum.inr 10)).trans (le_dist_cut_convex (Sum.inr 10))
    exact hcomp.trans
      (compEccent_le_walkEccent_of_disjoint connected_convexNonCentralGraph P hnot0)

/-- By the upper bound for convex bipartite graphs, `pathEccent convexNonCentralGraph ≤ 2`. -/
theorem pathEccent_convexNonCentralGraph_le_two : pathEccent convexNonCentralGraph ≤ 2 :=
  cor_convexbound connected_convexNonCentralGraph isConvexBipartite_convexNonCentralGraph

/-- The path eccentricity of `convexNonCentralGraph` is exactly $2$. -/
theorem pathEccent_convexNonCentralGraph : pathEccent convexNonCentralGraph = 2 := by
  apply le_antisymm pathEccent_convexNonCentralGraph_le_two
  have hS : convexCutSet.ncard + 2 ≤
      Nat.card (convexNonCentralGraph.induce convexCutSetᶜ).ConnectedComponent := by
    rw [natCard_components_convexNonCentralGraph, convexCutSet_def, Set.ncard_singleton]
  refine le_pathEccent_of_forall_compEccent connected_convexNonCentralGraph hS fun C ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, convexCompEquiv.symm i = C :=
    ⟨convexCompEquiv C, convexCompEquiv.symm_apply_apply C⟩
  rw [le_compEccent_iff]
  fin_cases i
  · refine ⟨⟨Sum.inr 10, by simp [convexCutSet, convexCutVert]⟩,
      (mem_convexComp_supp 0 _).mpr rfl, ?_⟩
    dsimp only; rw [convexCutSet_def, distToSet_singleton]
    exact (by decide : 2 ≤ convexDistCut (Sum.inr 10)).trans (le_dist_cut_convex (Sum.inr 10))
  · refine ⟨⟨Sum.inr 1, by simp [convexCutSet, convexCutVert]⟩,
      (mem_convexComp_supp 1 _).mpr rfl, ?_⟩
    dsimp only; rw [convexCutSet_def, distToSet_singleton]
    exact (by decide : 2 ≤ convexDistCut (Sum.inr 1)).trans (le_dist_cut_convex (Sum.inr 1))
  · refine ⟨⟨Sum.inr 5, by simp [convexCutSet, convexCutVert]⟩,
      (mem_convexComp_supp 2 _).mpr rfl, ?_⟩
    dsimp only; rw [convexCutSet_def, distToSet_singleton]
    exact (by decide : 2 ≤ convexDistCut (Sum.inr 5)).trans (le_dist_cut_convex (Sum.inr 5))

/-- Not every longest path in `convexNonCentralGraph` is a central path. -/
theorem not_hasCentralLongestPaths_convexNonCentralGraph :
    ¬ HasCentralLongestPaths convexNonCentralGraph := by
  intro hcentral
  have hcent := hcentral convexLongestWitness isLongestPath_convexLongestWitness
  have hecc := isLongestPath_convexLongestWitness.walkEccent_eq_four_of_convexNonCentralGraph
  rw [isCentralPath_iff, pathEccent_convexNonCentralGraph] at hcent
  omega

/-- There exists a connected convex bipartite graph of path eccentricity $2$ whose longest paths
are not central paths. -/
theorem exists_isConvexBipartite_not_hasCentralLongestPaths :
    ∃ G : SimpleGraph (Fin 10 ⊕ Fin 11),
      G.Connected ∧ IsConvexBipartite G ∧ pathEccent G = 2 ∧ ¬ HasCentralLongestPaths G :=
  ⟨convexNonCentralGraph, connected_convexNonCentralGraph,
    isConvexBipartite_convexNonCentralGraph, pathEccent_convexNonCentralGraph,
    not_hasCentralLongestPaths_convexNonCentralGraph⟩

end ConvexCounterexample

/-! ### 3. Central Longest Paths in Bipartite Permutation Graphs -/

section BipartitePermutationLongest

variable {V : Type*}

/-- Every finite connected bipartite permutation graph is a convex bipartite graph. -/
theorem IsBipartitePermutationGraph.isConvexBipartite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : IsBipartitePermutationGraph G) :
    IsConvexBipartite G := by
  obtain ⟨X, Y, n, m, xOrd, yOrd, hS⟩ :=
    (spinrad_bipartitePermutation_iff_strongOrdering_of_connected hconn).mp hG
  refine isConvexBipartite_iff.mpr ⟨X, Y, isPartConvex_iff.mpr ⟨n, xOrd, ?_⟩⟩
  rw [isConvexOrdering_iff]
  refine ⟨hS.bipartite, hS.cover, fun y hy i j k hij hjk hi hk ↦ ?_⟩
  let a : Fin m := yOrd.symm ⟨y, hy⟩
  have hya : (yOrd a).1 = y := congrArg Subtype.val (yOrd.apply_symm_apply ⟨y, hy⟩)
  rw [← hya] at hi hk ⊢
  exact (hS.xConvex hij hjk hi.symm hk.symm).symm

/-- In a finite connected bipartite permutation graph that does not admit a Hamiltonian path,
every longest path has walk eccentricity equal to $1$. -/
theorem walkEccent_eq_one_of_isLongestPath_of_not_exists_isHamiltonian [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hG : IsBipartitePermutationGraph G)
    (hnoHam : ¬ ∃ (u v : V) (Q : G.Walk u v), Q.IsHamiltonian)
    {a b : V} {P : G.Walk a b} (hP : IsLongestPath G P) :
    walkEccent G P = 1 := by
  have hnt : Nontrivial V := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hnoHam ⟨a, a, Walk.nil, Walk.IsHamiltonian.of_subsingleton⟩
  have hle : walkEccent G P ≤ 1 := by
    rw [walkEccent_le_iff_exists_mem]
    intro w
    obtain ⟨w', hw'⟩ := exists_ne w
    obtain ⟨W⟩ := hconn w w'
    cases W with
    | nil => exact False.elim (hw' rfl)
    | @cons _ z _ hadj _ =>
      rcases cerioli_longestPath_meets_edge hconn hG P hP hadj with hwP | hzP
      · exact ⟨w, hwP, by simp⟩
      · exact ⟨z, hzP, G.dist_le hadj.toWalk⟩
  have hne : walkEccent G P ≠ 0 := fun h0 ↦
    hnoHam ⟨a, b, P, (walkEccent_eq_zero_iff_isHamiltonian hconn hP.1).mp h0⟩
  omega

/-- Every longest path of a finite connected bipartite permutation graph is a central path. -/
theorem cor_longest_bpg [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hG : IsBipartitePermutationGraph G) :
    HasCentralLongestPaths G := by
  classical
  by_cases hHam : ∃ (u v : V) (Q : G.Walk u v), Q.IsHamiltonian
  · exact hasCentralLongestPaths_of_exists_isHamiltonian hconn hHam
  · have hpe_ne : pathEccent G ≠ 0 := fun h0 ↦ hHam ((pathEccent_eq_zero_iff hconn).mp h0)
    have hpe_le : pathEccent G ≤ 1 := pathEccent_le_one_of_isBipartitePermutationGraph hconn hG
    have hpe_eq : pathEccent G = 1 := by omega
    intro a b P hP
    rw [isCentralPath_iff, hpe_eq]
    exact ⟨hP.1, walkEccent_eq_one_of_isLongestPath_of_not_exists_isHamiltonian hconn hG hHam hP⟩

/-- Explicit path-level form of `cor_longest_bpg`: if `G` is a finite connected bipartite
permutation graph and `P` is a longest path of `G`, then `P` is a central path of `G`. -/
theorem cor_longest_bpg_isCentralPath [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hG : IsBipartitePermutationGraph G) {u v : V} {P : G.Walk u v} (hP : IsLongestPath G P) :
    IsCentralPath G P :=
  cor_longest_bpg hconn hG P hP

private lemma connected_completeBipartite (α β : Type*) [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; obtain ⟨b₀⟩ := ‹Nonempty β›
  have : Nonempty (α ⊕ β) := ⟨Sum.inl a₀⟩
  refine Connected.mk fun u v ↦ ?_
  have hreach : ∀ w : α ⊕ β, (completeBipartiteGraph α β).Reachable w (Sum.inl a₀) := by
    rintro (a | b)
    · exact (Adj.reachable (by simp : (completeBipartiteGraph α β).Adj (Sum.inl a)
        (Sum.inr b₀))).trans (Adj.reachable (by simp))
    · exact Adj.reachable (by simp)
  exact (hreach u).trans (hreach v).symm

/-- Every complete bipartite graph on finite parts is a bipartite permutation graph. -/
theorem isBipartitePermutationGraph_completeBipartiteGraph (α β : Type*) [Finite α] [Finite β] :
    IsBipartitePermutationGraph (completeBipartiteGraph α β) := by
  by_cases hne : Nonempty α ∧ Nonempty β
  · obtain ⟨ha, hb⟩ := hne
    obtain ⟨n, ⟨ea⟩⟩ := Finite.exists_equiv_fin α
    obtain ⟨m, ⟨eb⟩⟩ := Finite.exists_equiv_fin β
    let X : Set (α ⊕ β) := Set.range Sum.inl
    let Y : Set (α ⊕ β) := Set.range Sum.inr
    let xOrd : Fin n ≃ ↑X := ea.symm.trans (Equiv.ofInjective Sum.inl Sum.inl_injective)
    let yOrd : Fin m ≃ ↑Y := eb.symm.trans (Equiv.ofInjective Sum.inr Sum.inr_injective)
    have hadj (i : Fin n) (c : Fin m) :
        (completeBipartiteGraph α β).Adj (xOrd i).1 (yOrd c).1 := by
      change (completeBipartiteGraph α β).Adj (Sum.inl (ea.symm i)) (Sum.inr (eb.symm c)); simp
    have hS : IsStrongBipartiteOrdering (completeBipartiteGraph α β) X Y xOrd yOrd :=
      { bipartite := IsBipartiteWith.completeBipartiteGraph α β
        cover := by ext (a | b) <;> simp [X, Y]
        cross := fun i k a c _ _ _ _ ↦ ⟨hadj i a, hadj k c⟩
        xConvex := fun _ j _ a _ _ _ _ ↦ hadj j a
        yConvex := fun i _ b _ _ _ _ _ ↦ hadj i b }
    exact hS.isBipartitePermutationGraph (connected_completeBipartite α β)
  · have hbipart : (completeBipartiteGraph α β).IsBipartite :=
      isBipartite_iff_exists_isBipartiteWith.mpr
        ⟨_, _, IsBipartiteWith.completeBipartiteGraph α β⟩
    have hbot : completeBipartiteGraph α β = ⊥ := by
      ext (a | b) (a' | b') <;> simp only [completeBipartiteGraph_adj, bot_adj, iff_false]
      · simp
      · intro _; exact hne ⟨⟨a⟩, ⟨b'⟩⟩
      · intro _; exact hne ⟨⟨a'⟩, ⟨b⟩⟩
      · simp
    exact ⟨hbipart, hbot ▸ IsPermutationGraph.bot⟩

/-- Every complete bipartite graph on nonempty finite parts satisfies `HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_completeBipartiteGraph (α β : Type*) [Finite α] [Finite β]
    [Nonempty α] [Nonempty β] :
    HasCentralLongestPaths (completeBipartiteGraph α β) :=
  cor_longest_bpg (connected_completeBipartite α β)
    (isBipartitePermutationGraph_completeBipartiteGraph α β)

/-- The claw $K_{1, 3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`) does not admit a Hamiltonian
path. -/
theorem not_exists_isHamiltonian_claw_bipartite :
    ¬ ∃ (u v : Fin 1 ⊕ Fin 3) (Q : (completeBipartiteGraph (Fin 1) (Fin 3)).Walk u v),
      Q.IsHamiltonian := by
  intro hHam
  have h0 : pathEccent (completeBipartiteGraph (Fin 1) (Fin 3)) = 0 :=
    (pathEccent_eq_zero_iff (connected_completeBipartite (Fin 1) (Fin 3))).mpr hHam
  rw [pathEccent_claw] at h0
  exact one_ne_zero h0

/-- Non-vacuous specialization of `walkEccent_eq_one_of_isLongestPath_of_not_exists_isHamiltonian`
to the non-Hamiltonian bipartite permutation graph $K_{1, 3}$: every longest path of
`completeBipartiteGraph (Fin 1) (Fin 3)` has walk eccentricity $1$. -/
theorem walkEccent_eq_one_of_isLongestPath_claw_bipartite {u v : Fin 1 ⊕ Fin 3}
    {P : (completeBipartiteGraph (Fin 1) (Fin 3)).Walk u v}
    (hP : IsLongestPath (completeBipartiteGraph (Fin 1) (Fin 3)) P) :
    walkEccent (completeBipartiteGraph (Fin 1) (Fin 3)) P = 1 :=
  walkEccent_eq_one_of_isLongestPath_of_not_exists_isHamiltonian
    (connected_completeBipartite (Fin 1) (Fin 3))
    (isBipartitePermutationGraph_completeBipartiteGraph (Fin 1) (Fin 3))
    not_exists_isHamiltonian_claw_bipartite hP

end BipartitePermutationLongest

end Papers.arxiv_2202_02599
