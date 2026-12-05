module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Papers.arxiv_2210_13057.GraphClassesThreshold

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Combinatorial Foundations: Bipartite and Bipartite Chain Graphs

This module establishes the Section 3.4 bipartite and bipartite chain graph characterizations on
canonical `SimpleGraph` carriers (`SimpleGraph.IsBipartite`, `SimpleGraph.IsBipartiteWith`,
`SimpleGraph.twoK2Graph`, `SimpleGraph.IsC3C5Free`):

- Spanning-forest bipartition and odd-cycle characterization
  (`isBipartite_iff_spanningForest_coloring`).
- Maximum-degree-vertex deterministic bipartition / `{C_3, C_5, 2K_2}` extractor
  (`maxDeg_bipartition_or_forbidden_chain`, `maxDeg_nonBipartite_forbidden_chain`).
- Bipartite chain graphs (`IsBipartiteChainGraph`, `IsNestedBipartition`), 3-way equivalence with
  `{2K_2, C_3, C_5}`-freeness and nested bipartitions (`isBipartiteChainGraph_iff_forbidden`,
  `isBipartiteChainGraph_iff_exists_nestedBipartition`).
- Mahadev–Peled reduction to threshold graphs
  (`isBipartiteChainGraph_iff_addCliqueOn_isThresholdGraph`) and `2K_2` extraction from non-chain
  bipartite graphs (`nonChain_bipartite_twoK2`).
- Public compiling counterexamples (`cor_cycle2_proof_counterexample_c7`,
  `cor_cycle2_proof_counterexample_c5`) to the fundamental-odd-cycle proof of Corollary 1.
-/

public section

open SimpleGraph Finset

namespace Papers.arxiv_2210_13057

section BipartiteChainTheory

variable {V : Type*} {G : SimpleGraph V}

/-- A subgraph `T ≤ G` is a spanning forest of `G` if `T` is acyclic and preserves reachability. -/
@[expose]
def IsSpanningForestOf (T G : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsAcyclic ∧ ∀ u v : V, G.Reachable u v → T.Reachable u v

/-- A nested bipartition `(U, W)` of `G` is a bipartition covering `Set.univ` whose open
neighborhoods on both sides are pairwise comparable (`main.tex` L456–457). -/
@[expose]
def IsNestedBipartition (G : SimpleGraph V) (U W : Set V) : Prop :=
  G.IsBipartiteWith U W ∧ U ∪ W = Set.univ ∧
    (∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U →
      G.neighborSet u₁ ⊆ G.neighborSet u₂ ∨ G.neighborSet u₂ ⊆ G.neighborSet u₁) ∧
    (∀ ⦃w₁⦄, w₁ ∈ W → ∀ ⦃w₂⦄, w₂ ∈ W →
      G.neighborSet w₁ ⊆ G.neighborSet w₂ ∨ G.neighborSet w₂ ⊆ G.neighborSet w₁)

/-- A graph `G` is a **bipartite chain graph** if it is bipartite and `2K_2`-free (equivalently
`{2K_2, C_3, C_5}`-free, or admits a nested bipartition). -/
@[expose]
def IsBipartiteChainGraph (G : SimpleGraph V) : Prop :=
  G.IsBipartite ∧ IsEmpty (twoK2Graph ↪g G)

/-- On any bipartition `(U, W)` covering `Set.univ`, comparability on `U` implies comparability
on `W` (Yannakakis 1981; `main.tex` L457). -/
theorem isNestedBipartition_of_left {U W : Set V}
    (hbip : G.IsBipartiteWith U W) (huniv : U ∪ W = Set.univ)
    (hU : ∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U →
      G.neighborSet u₁ ⊆ G.neighborSet u₂ ∨ G.neighborSet u₂ ⊆ G.neighborSet u₁) :
    IsNestedBipartition G U W := by
  refine ⟨hbip, huniv, hU, fun w₁ hw₁ w₂ hw₂ => ?_⟩
  by_contra! hncmp
  obtain ⟨u₁, hu₁w₁, hu₁nw₂⟩ := Set.not_subset.mp hncmp.1
  obtain ⟨u₂, hu₂w₂, hu₂nw₁⟩ := Set.not_subset.mp hncmp.2
  have hu₁U : u₁ ∈ U := (hbip.mem_of_adj hu₁w₁.symm).elim (fun h => h.1)
    (fun h => absurd hw₁ (Set.disjoint_left.mp hbip.disjoint h.2))
  have hu₂U : u₂ ∈ U := (hbip.mem_of_adj hu₂w₂.symm).elim (fun h => h.1)
    (fun h => absurd hw₂ (Set.disjoint_left.mp hbip.disjoint h.2))
  rcases hU hu₁U hu₂U with h | h
  · exact hu₂nw₁ (h hu₁w₁.symm).symm
  · exact hu₁nw₂ (h hu₂w₂.symm).symm

/-- Given any 2-coloring `c : V → Bool` of a spanning forest `T` of `G`, `G` is bipartite iff
every edge `{u, v}` of `G` has `c u ≠ c v`; and any edge with `c u = c v` closes a simple odd
cycle with the unique `u–v` path in `T` (`lem:cycle`). -/
theorem isBipartite_iff_spanningForest_coloring {T : SimpleGraph V}
    (hT : IsSpanningForestOf T G) {c : V → Bool}
    (hc : ∀ u v : V, T.Adj u v → c u ≠ c v) :
    (G.IsBipartite ↔ ∀ u v : V, G.Adj u v → c u ≠ c v) ∧
      (∀ u v : V, G.Adj u v → c u = c v →
        ∃ (p : G.Walk u u), p.IsCycle ∧ Odd p.length) := by
  have hparity : ∀ {a b : V} (w : T.Walk a b), (c a = c b ↔ Even w.length) := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy _ ih =>
        have hneq : c x ≠ c y := hc x y hxy
        simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
        cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all
  refine ⟨⟨fun hbip u v huv => ?_, fun hall => ?_⟩, fun u v huv heqc => ?_⟩
  · obtain ⟨c'⟩ := hbip
    obtain ⟨w⟩ := hT.2.2 u v huv.reachable
    have hG_parity : ∀ {a b : V} (p : G.Walk a b), (c' a = c' b ↔ Even p.length) := by
      intro a b p
      induction p with
      | nil => simp
      | @cons x y z hxy _ ih =>
          have hneq : c' x ≠ c' y := c'.valid hxy
          simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
          have hfin2 : ∀ r s : Fin 2, r ≠ s → ∀ t : Fin 2, (r = t ↔ ¬ s = t) := by decide
          rw [hfin2 (c' x) (c' y) hneq (c' z), ih]
    have h1 : c u = c v ↔ Even w.length := hparity w
    have h2 : c' u = c' v ↔ Even w.length := by
      simpa using hG_parity (w.map (SimpleGraph.Hom.ofLE hT.1))
    intro heq
    exact c'.valid huv (h2.mpr (h1.mp heq))
  · refine (SimpleGraph.isBipartite_iff_exists_isBipartiteWith).mpr
      ⟨{v | c v = false}, {v | c v = true}, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro v h1 h2; simp_all
    · intro u v huv
      have hne := hall u v huv
      cases hu : c u <;> cases hv : c v <;> simp_all
  · obtain ⟨pT, hpT_path⟩ := (hT.2.2 u v huv.reachable).exists_isPath
    have heven : Even pT.length := (hparity pT).mp heqc
    let pG : G.Walk u v := pT.map (SimpleGraph.Hom.ofLE hT.1)
    have hpG_path : pG.IsPath := hpT_path.map (fun _ _ h => h)
    have hpG_len : pG.length = pT.length := SimpleGraph.Walk.length_map _ _
    have hnot_edge : s(u, v) ∉ pG.edges := by
      intro hmem
      rw [SimpleGraph.Walk.edges_map] at hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
      have he_eq : e = s(u, v) := by simpa using heq
      subst he_eq
      exact hc u v (pT.adj_of_mem_edges he) heqc
    refine ⟨SimpleGraph.Walk.cons huv pG.reverse, ?_, ?_⟩
    · have hrev_path : pG.reverse.IsPath := hpG_path.reverse
      have hnot_rev : s(u, v) ∉ pG.reverse.edges := by
        simpa [SimpleGraph.Walk.edges_reverse] using hnot_edge
      exact ⟨⟨by simpa using ⟨hpG_path.isTrail, hnot_edge⟩,
        by simp⟩, by simpa [SimpleGraph.Walk.support_cons] using hrev_path.support_nodup⟩
    · rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse, hpG_len]
      obtain ⟨r, hr⟩ := heven
      exact ⟨r, by omega⟩

/-- **Maximum-Degree Vertex Certification Theorem for `{C_3, C_5, 2K_2}`**:
for ANY finite graph `G` and ANY maximum-degree vertex `v`, either `(N(v), N(v)ᶜ)` is a valid
bipartition of `G`, OR `G` explicitly contains an induced `C_3`, `C_5`, or `2K_2`! -/
theorem maxDeg_bipartition_or_forbidden_chain [Fintype V] [DecidableRel G.Adj] {v : V}
    (hvmax : ∀ u : V, G.degree u ≤ G.degree v) :
    (G.IsBipartiteWith (G.neighborSet v) (G.neighborSet v)ᶜ) ∨
      Nonempty (cycleGraph 3 ↪g G) ∨ Nonempty (cycleGraph 5 ↪g G) ∨
      Nonempty (twoK2Graph ↪g G) := by
  classical
  by_cases hNedge : ∃ x ∈ G.neighborSet v, ∃ y ∈ G.neighborSet v, G.Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hNedge
    exact Or.inr (Or.inl ⟨cycleThreeEmbedding hx hxy hy.symm⟩)
  · push Not at hNedge
    by_cases hRedge : ∃ x ∉ G.neighborSet v, ∃ y ∉ G.neighborSet v, G.Adj x y
    · obtain ⟨x, hnx, y, hny, hxy⟩ := hRedge
      by_cases hboth : ∃ w ∈ G.neighborSet v, G.Adj w x ∧ G.Adj w y
      · obtain ⟨w, _, hwx, hwy⟩ := hboth
        exact Or.inr (Or.inl ⟨cycleThreeEmbedding hwx hxy hwy.symm⟩)
      · by_cases hneither : ∃ w ∈ G.neighborSet v, ¬ G.Adj w x ∧ ¬ G.Adj w y
        · obtain ⟨w, hwv, hnwx, hnwy⟩ := hneither
          exact Or.inr (Or.inr (Or.inr ⟨twoK2GraphEmbedding hwv hxy hnx hny hnwx hnwy⟩))
        · push Not at hboth hneither
          have hex_x : ∃ w₁ ∈ G.neighborSet v, G.Adj w₁ x ∧ ¬ G.Adj w₁ y := by
            by_contra! hall
            have hsub : insert x (G.neighborFinset v) ⊆ G.neighborFinset y := by
              intro u hu
              rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hu
              rcases hu with rfl | huv
              · exact hxy.symm
              · by_cases hux : G.Adj u x
                · exact (hall u huv hux).symm
                · exact (hneither u huv hux).symm
            have hx_not : x ∉ G.neighborFinset v := by
              simpa [SimpleGraph.mem_neighborFinset] using hnx
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hx_not, SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree] at hcard
            have := hvmax y
            omega
          have hex_y : ∃ w₂ ∈ G.neighborSet v, G.Adj w₂ y ∧ ¬ G.Adj w₂ x := by
            by_contra! hall
            have hsub : insert y (G.neighborFinset v) ⊆ G.neighborFinset x := by
              intro u hu
              rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hu
              rcases hu with rfl | huv
              · exact hxy
              · by_cases huy : G.Adj u y
                · exact (hall u huv huy).symm
                · by_contra hnux
                  exact huy (hneither u huv (fun h => hnux h.symm))
            have hy_not : y ∉ G.neighborFinset v := by
              simpa [SimpleGraph.mem_neighborFinset] using hny
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hy_not, SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree] at hcard
            have := hvmax x
            omega
          obtain ⟨w₁, hw₁v, hw₁x, hnw₁y⟩ := hex_x
          obtain ⟨w₂, hw₂v, hw₂y, hnw₂x⟩ := hex_y
          have hnw₁w₂ : ¬ G.Adj w₁ w₂ := hNedge w₁ hw₁v w₂ hw₂v
          exact Or.inr (Or.inr (Or.inl ⟨cycleFiveEmbedding hw₁v hw₁x hxy hw₂y.symm hw₂v.symm
            hnx hny hnw₁y hnw₁w₂ (fun h => hnw₂x h.symm)⟩))
    · push Not at hRedge
      left
      refine ⟨disjoint_compl_right, fun {a b} hab => ?_⟩
      by_cases ha : a ∈ G.neighborSet v
      · by_cases hb : b ∈ G.neighborSet v
        · exact absurd hab (hNedge a ha b hb)
        · exact Or.inl ⟨ha, hb⟩
      · by_cases hb : b ∈ G.neighborSet v
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd hab (hRedge a ha b hb)

/-- Every finite non-bipartite graph contains an induced `C_3`, `C_5`, or `2K_2`. -/
theorem maxDeg_nonBipartite_forbidden_chain [Finite V] [Nonempty V] (hnbip : ¬ G.IsBipartite) :
    Nonempty (cycleGraph 3 ↪g G) ∨ Nonempty (cycleGraph 5 ↪g G) ∨ Nonempty (twoK2Graph ↪g G) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨v, -, hvmax⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun u => G.degree u)
    Finset.univ_nonempty
  rcases maxDeg_bipartition_or_forbidden_chain (fun u => hvmax u (Finset.mem_univ u)) with
    hbip | hforb
  · exact absurd hbip.isBipartite hnbip
  · exact hforb

/-- Forbidden induced subgraph characterization of bipartite chain graphs (`main.tex` L458):
`IsBipartiteChainGraph G ↔ IsEmpty (twoK2Graph ↪g G) ∧ G.IsC3C5Free`. -/
theorem isBipartiteChainGraph_iff_forbidden [Finite V] :
    IsBipartiteChainGraph G ↔ IsEmpty (twoK2Graph ↪g G) ∧ G.IsC3C5Free := by
  constructor
  · rintro ⟨hbip, h2K2⟩
    exact ⟨h2K2, hbip.isC3C5Free⟩
  · rintro ⟨h2K2, hC3C5⟩
    refine ⟨?_, h2K2⟩
    by_contra hnbip
    have : Nonempty V := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hnbip (SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
        ⟨∅, ∅, Set.disjoint_empty _, fun {a} _ => (IsEmpty.false a).elim⟩)
    rcases maxDeg_nonBipartite_forbidden_chain hnbip with h | h | h
    · exact hC3C5.1 h
    · exact hC3C5.2 h
    · obtain ⟨f⟩ := h; exact h2K2.false f

/-- Equivalence with existence of a nested bipartition (`main.tex` L456–457). -/
theorem isBipartiteChainGraph_iff_exists_nestedBipartition :
    IsBipartiteChainGraph G ↔ ∃ U W : Set V, IsNestedBipartition G U W := by
  constructor
  · rintro ⟨hbip, h2K2⟩
    obtain ⟨U, W, hUW⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
    have hUW' : G.IsBipartiteWith U Uᶜ := by
      refine ⟨disjoint_compl_right, fun {a b} hab => ?_⟩
      rcases hUW.mem_of_adj hab with ⟨haU, hbW⟩ | ⟨haW, hbU⟩
      · exact Or.inl ⟨haU, Set.disjoint_right.mp hUW.disjoint hbW⟩
      · exact Or.inr ⟨Set.disjoint_right.mp hUW.disjoint haW, hbU⟩
    refine ⟨U, Uᶜ,
      isNestedBipartition_of_left hUW' (Set.union_compl_self U) fun u₁ hu₁ u₂ hu₂ => ?_⟩
    by_contra! hncmp
    obtain ⟨w₁, hw₁u₁, hw₁nu₂⟩ := Set.not_subset.mp hncmp.1
    obtain ⟨w₂, hw₂u₂, hw₂nu₁⟩ := Set.not_subset.mp hncmp.2
    have hnu₁u₂ : ¬ G.Adj u₁ u₂ := fun h =>
      (hUW'.mem_of_adj h).elim (fun h' => h'.2 hu₂) (fun h' => h'.1 hu₁)
    have hw₁Uc : w₁ ∈ Uᶜ := (hUW'.mem_of_adj hw₁u₁).elim (fun h => h.2) (fun h => absurd hu₁ h.1)
    have hw₂Uc : w₂ ∈ Uᶜ := (hUW'.mem_of_adj hw₂u₂).elim (fun h => h.2) (fun h => absurd hu₂ h.1)
    have hnw₁w₂ : ¬ G.Adj w₁ w₂ := fun h =>
      (hUW'.mem_of_adj h).elim (fun h' => hw₁Uc h'.1) (fun h' => hw₂Uc h'.2)
    exact h2K2.false (twoK2GraphEmbedding hw₁u₁ hw₂u₂ hnu₁u₂ hw₂nu₁ (fun h => hw₁nu₂ h.symm) hnw₁w₂)
  · rintro ⟨U, W, hN⟩
    refine ⟨hN.1.isBipartite, ⟨fun f => ?_⟩⟩
    set a := f (.inl 0); set b := f (.inl 1); set c := f (.inr 0); set d := f (.inr 1)
    have hab : G.Adj a b := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))
    have hcd : G.Adj c d := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inr 0) (.inr 1))
    have hnac : ¬ G.Adj a c := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 0))
    have hnad : ¬ G.Adj a d := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 1))
    have hnbc : ¬ G.Adj b c := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 1) (.inr 0))
    have hnbd : ¬ G.Adj b d := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 1) (.inr 1))
    have contra : ∀ {u₁ w₁ u₂ w₂ : V}, u₁ ∈ U → u₂ ∈ U →
        G.Adj u₁ w₁ → G.Adj u₂ w₂ → ¬ G.Adj u₁ w₂ → ¬ G.Adj u₂ w₁ → False := by
      intro u₁ w₁ u₂ w₂ hu₁ hu₂ h1 h2 hn1 hn2
      rcases hN.2.2.1 hu₁ hu₂ with hsub | hsub
      · exact hn2 (hsub h1)
      · exact hn1 (hsub h2)
    rcases hN.1.mem_of_adj hab with ⟨haU, _⟩ | ⟨_, hbU⟩ <;>
      rcases hN.1.mem_of_adj hcd with ⟨hcU, _⟩ | ⟨_, hdU⟩
    · exact contra haU hcU hab hcd hnad (fun h => hnbc h.symm)
    · exact contra haU hdU hab hcd.symm hnac (fun h => hnbd h.symm)
    · exact contra hbU hcU hab.symm hcd hnbd (fun h => hnac h.symm)
    · exact contra hbU hdU hab.symm hcd.symm hnbc (fun h => hnad h.symm)

/-- Graph obtained by adding all edges within `U` (Section 3.4, line 473 / Mahadev–Peled 1995). -/
@[expose]
def addCliqueOn (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ∈ U ∧ y ∈ U ∧ x ≠ y)
  symm := ⟨fun _ _ h => by
    rcases h with hG | ⟨hx, hy, hne⟩
    · exact Or.inl hG.symm
    · exact Or.inr ⟨hy, hx, hne.symm⟩⟩
  loopless := ⟨fun x h => by
    rcases h with hG | ⟨_, _, hne⟩
    · exact G.loopless.irrefl x hG
    · exact hne rfl⟩

/-- **Mahadev–Peled (1995) reduction (Section 3.4, line 473)**: for a bipartite graph `G` with
bipartition `(U, Uᶜ)`, `G` is a bipartite chain graph iff `addCliqueOn G U` is a threshold graph. -/
theorem isBipartiteChainGraph_iff_addCliqueOn_isThresholdGraph [Finite V] {U : Set V}
    (hbip : G.IsBipartiteWith U Uᶜ) :
    IsBipartiteChainGraph G ↔ (addCliqueOn G U).IsThresholdGraph := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hsplit : (addCliqueOn G U).IsSplitPartition U Uᶜ := by
    refine SimpleGraph.isSplitPartition_compl_right_iff.mpr ⟨?_, ?_⟩
    · intro x hx y hy hne; exact Or.inr ⟨hx, hy, hne⟩
    · intro x hx y hy _ hadj
      rcases hadj with hG | ⟨hxU, _, _⟩
      · rcases hbip.mem_of_adj hG with ⟨hxU, _⟩ | ⟨_, hyU⟩
        · exact hx hxU
        · exact hy hyU
      · exact hx hxU
  constructor
  · intro hchain
    have hnested : IsNestedBipartition G U Uᶜ := by
      refine isNestedBipartition_of_left hbip (Set.union_compl_self U) fun u₁ hu₁ u₂ hu₂ => ?_
      by_contra! hncmp
      obtain ⟨w₁, hw₁u₁, hw₁nu₂⟩ := Set.not_subset.mp hncmp.1
      obtain ⟨w₂, hw₂u₂, hw₂nu₁⟩ := Set.not_subset.mp hncmp.2
      have hnw₁w₂ : ¬ G.Adj w₁ w₂ := fun h => by
        have hw₁U : w₁ ∈ Uᶜ :=
          (hbip.mem_of_adj hw₁u₁).elim (fun h' => h'.2) (fun h' => absurd hu₁ h'.1)
        have hw₂U : w₂ ∈ Uᶜ :=
          (hbip.mem_of_adj hw₂u₂).elim (fun h' => h'.2) (fun h' => absurd hu₂ h'.1)
        rcases hbip.mem_of_adj h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hw₁U h1
        · exact hw₂U h2
      have hnu₁u₂ : ¬ G.Adj u₁ u₂ := fun h =>
        (hbip.mem_of_adj h).elim (fun h' => h'.2 hu₂) (fun h' => h'.1 hu₁)
      exact hchain.2.false
        (twoK2GraphEmbedding hw₁u₁ hw₂u₂ hnu₁u₂ hw₂nu₁ (fun h => hw₁nu₂ h.symm) hnw₁w₂)
    rw [isThresholdGraph_iff_split_and_nno]
    let eW : ↥Uᶜ ≃ Fin (Fintype.card ↥Uᶜ) := Fintype.equivFin ↥Uᶜ
    let s : Equiv.Perm (Fin (Fintype.card ↥Uᶜ)) :=
      Tuple.sort (fun i => G.degree (eW.symm i).1)
    let β : Fin (Fintype.card ↥Uᶜ) ≃ ↥Uᶜ := s.trans eW.symm
    refine ⟨U, Uᶜ, hsplit, Fintype.card ↥Uᶜ, β, fun i j hij x hx => ?_⟩
    have hdeg_le : G.degree (β i).1 ≤ G.degree (β j).1 :=
      Tuple.monotone_sort (fun r => G.degree (eW.symm r).1) hij
    have hxi : G.Adj (β i).1 x := by
      rcases hx.1 with hG | ⟨hiU, _, _⟩
      · exact hG
      · exact absurd hiU (β i).2
    refine ⟨Or.inl ?_, hx.2⟩
    rcases hnested.2.2.2 (β i).2 (β j).2 with hsub | hsub
    · exact hsub hxi
    · have hfin_sub : G.neighborFinset (β j).1 ⊆ G.neighborFinset (β i).1 := fun y hy => by
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hsub hy
      have heq := Finset.eq_of_subset_of_card_le hfin_sub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
        exact hdeg_le)
      rw [← SimpleGraph.mem_neighborFinset, heq, SimpleGraph.mem_neighborFinset]
      exact hxi
  · intro hT
    obtain ⟨hP4, _, _⟩ := isThresholdGraph_iff_forbidden_and_elim.1.mp hT
    refine ⟨hbip.isBipartite, ⟨fun f => ?_⟩⟩
    set a := f (.inl 0); set b := f (.inl 1); set c := f (.inr 0); set d := f (.inr 1)
    have hab : G.Adj a b := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inl 0) (.inl 1))
    have hcd : G.Adj c d := f.map_adj_iff.mpr (by decide : twoK2Graph.Adj (.inr 0) (.inr 1))
    have hnac : ¬ G.Adj a c := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 0))
    have hnad : ¬ G.Adj a d := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 0) (.inr 1))
    have hnbc : ¬ G.Adj b c := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 1) (.inr 0))
    have hnbd : ¬ G.Adj b d := mt f.map_adj_iff.mp (by decide : ¬ twoK2Graph.Adj (.inl 1) (.inr 1))
    have mkP4 : ∀ {u₁ w₁ u₂ w₂ : V}, u₁ ∈ U → u₂ ∈ U → w₁ ∈ Uᶜ → w₂ ∈ Uᶜ →
        G.Adj w₁ u₁ → G.Adj u₂ w₂ → ¬ G.Adj w₁ u₂ → ¬ G.Adj u₁ w₂ → ¬ G.Adj w₁ w₂ →
        u₁ ≠ u₂ → False := by
      intro u₁ w₁ u₂ w₂ hu₁ hu₂ hw₁ hw₂ h1 h2 hn1 hn2 hn3 hne
      exact hP4.false
        (pathFourEmbedding (G := addCliqueOn G U)
          (Or.inl h1) (Or.inr ⟨hu₁, hu₂, hne⟩) (Or.inl h2)
          (fun h => h.elim hn1 (fun ⟨h', _, _⟩ => hw₁ h'))
          (fun h => h.elim hn3 (fun ⟨h', _, _⟩ => hw₁ h'))
          (fun h => h.elim hn2 (fun ⟨_, h', _⟩ => hw₂ h')))
    have hne_ac : a ≠ c := fun h => absurd (f.injective h) (by decide)
    have hne_ad : a ≠ d := fun h => absurd (f.injective h) (by decide)
    have hne_bc : b ≠ c := fun h => absurd (f.injective h) (by decide)
    have hne_bd : b ≠ d := fun h => absurd (f.injective h) (by decide)
    rcases hbip.mem_of_adj hab with ⟨haU, hbUc⟩ | ⟨haUc, hbU⟩ <;>
      rcases hbip.mem_of_adj hcd with ⟨hcU, hdUc⟩ | ⟨hcUc, hdU⟩
    · exact mkP4 haU hcU hbUc hdUc hab.symm hcd hnbc hnad hnbd hne_ac
    · exact mkP4 haU hdU hbUc hcUc hab.symm hcd.symm hnbd hnac hnbc hne_ad
    · exact mkP4 hbU hcU haUc hdUc hab hcd hnac hnbd hnad hne_bc
    · exact mkP4 hbU hdU haUc hcUc hab hcd.symm hnad hnbc hnac hne_bd

/-- **NO-certificate extraction (`2K_2`) from a non-chain bipartite graph (Section 3.4,
lines 475–478)**. -/
theorem nonChain_bipartite_twoK2 {U : Set V}
    (hbip : G.IsBipartiteWith U Uᶜ) (hnotC : ¬ IsBipartiteChainGraph G) :
    ∃ u₁ w₁ u₂ w₂ : V, u₁ ∈ U ∧ u₂ ∈ U ∧ w₁ ∈ Uᶜ ∧ w₂ ∈ Uᶜ ∧
      G.Adj u₁ w₁ ∧ G.Adj u₂ w₂ ∧ ¬ G.Adj u₁ w₂ ∧ ¬ G.Adj u₂ w₁ ∧
      Nonempty (twoK2Graph ↪g G) := by
  have hnotN : ¬ IsNestedBipartition G U Uᶜ := fun hN =>
    hnotC (isBipartiteChainGraph_iff_exists_nestedBipartition.mpr ⟨U, Uᶜ, hN⟩)
  have hnot_cmp : ¬ (∀ ⦃u₁⦄, u₁ ∈ U → ∀ ⦃u₂⦄, u₂ ∈ U →
      G.neighborSet u₁ ⊆ G.neighborSet u₂ ∨ G.neighborSet u₂ ⊆ G.neighborSet u₁) := fun hcmp =>
    hnotN (isNestedBipartition_of_left hbip (Set.union_compl_self U) hcmp)
  push Not at hnot_cmp
  obtain ⟨u₁, hu₁U, u₂, hu₂U, hns1, hns2⟩ := hnot_cmp
  obtain ⟨w₁, hw₁u₁, hw₁nu₂⟩ := Set.not_subset.mp hns1
  obtain ⟨w₂, hw₂u₂, hw₂nu₁⟩ := Set.not_subset.mp hns2
  have hw₁Uc : w₁ ∈ Uᶜ := (hbip.mem_of_adj hw₁u₁).elim (fun h => h.2) (fun h => absurd hu₁U h.1)
  have hw₂Uc : w₂ ∈ Uᶜ := (hbip.mem_of_adj hw₂u₂).elim (fun h => h.2) (fun h => absurd hu₂U h.1)
  have hnu₁u₂ : ¬ G.Adj u₁ u₂ := fun h =>
    (hbip.mem_of_adj h).elim (fun h' => h'.2 hu₂U) (fun h' => h'.1 hu₁U)
  have hnw₁w₂ : ¬ G.Adj w₁ w₂ := fun h =>
    (hbip.mem_of_adj h).elim (fun h' => hw₁Uc h'.1) (fun h' => hw₂Uc h'.2)
  exact ⟨u₁, w₁, u₂, w₂, hu₁U, hu₂U, hw₁Uc, hw₂Uc, hw₁u₁, hw₂u₂, hw₂nu₁, hw₁nu₂,
    ⟨twoK2GraphEmbedding hw₁u₁ hw₂u₂ hnu₁u₂ hw₂nu₁ (fun h => hw₁nu₂ h.symm) hnw₁w₂⟩⟩

/-! ### Public compiling counterexamples to the proof of Corollary 1 (`cor:cycle2`, L506–515) -/

/-- Counterexample graph `G_7` on `Fin 7`: spanning tree `T_7 = pathGraph 7`, plus non-tree edges
`{0, 6}` (fundamental odd cycle of length `7`) and `{0,
  3}` (fundamental even cycle of length `4`). -/
@[expose]
def counterexCor1Graph7 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel fun a b : Fin 7 =>
    (a.val + 1 = b.val) ∨ (a = 0 ∧ b = 6) ∨ (a = 0 ∧ b = 3)

instance instDecidableRelCounterexCor1Graph7 : DecidableRel counterexCor1Graph7.Adj := by
  intro a b
  unfold counterexCor1Graph7
  rw [SimpleGraph.fromRel_adj]
  infer_instance

/-- **Compiling counterexample 1 to the proof of Corollary 1 (`cor:cycle2`, `main.tex` L506–515)**:
in `G_7` with spanning tree `pathGraph 7`, the unique (hence minimum) fundamental odd cycle is
`(0, 1, 2, 3, 4, 5, 6, 0)` of length `2 * 3 + 1 = 7`, yet `{u_3, u_4, u_1, u_7} = {2, 3, 0, 6}`
does **NOT** induce `2K_2` because chord `{0, 3}` is present! -/
theorem cor_cycle2_proof_counterexample_c7 :
    IsSpanningForestOf (pathGraph 7) counterexCor1Graph7 ∧
      counterexCor1Graph7.Connected ∧
      (∀ a b : Fin 7, counterexCor1Graph7.Adj a b → ¬ (pathGraph 7).Adj a b →
        a.val % 2 = b.val % 2 → (a = 0 ∧ b = 6) ∨ (a = 6 ∧ b = 0)) ∧
      counterexCor1Graph7.Adj 0 6 ∧
      counterexCor1Graph7.Adj 2 3 ∧
      counterexCor1Graph7.Adj 0 3 := by
  have hle : pathGraph 7 ≤ counterexCor1Graph7 := by
    intro a b hab
    rw [SimpleGraph.pathGraph_adj] at hab
    rw [counterexCor1Graph7, SimpleGraph.fromRel_adj]
    refine ⟨?_, ?_⟩
    · rcases hab with h | h <;> intro heq <;> subst heq <;> omega
    · rcases hab with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  have hTconn : (pathGraph 7).Connected := SimpleGraph.connected_pathGraph.mpr (by decide)
  have hTacyc : (pathGraph 7).IsAcyclic := SimpleGraph.isAcyclic_pathGraph 7
  refine ⟨⟨hle, hTacyc, fun u v _ => hTconn u v⟩, hTconn.mono hle, ?_, ?_, ?_, ?_⟩
  · intro a b hab hnt hpar
    fin_cases a <;> fin_cases b <;> simp_all [counterexCor1Graph7, pathGraph_adj]
  · decide
  · decide
  · decide

/-- Counterexample graph `G_5` on `Fin 5`: spanning tree `pathGraph 5`, plus non-tree edges
`{0, 4}` (fundamental odd cycle of length `5`) and `{0,
  3}` (fundamental even cycle of length `4`). -/
@[expose]
def counterexCor1Graph5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b : Fin 5 =>
    (a.val + 1 = b.val) ∨ (a = 0 ∧ b = 4) ∨ (a = 0 ∧ b = 3)

instance instDecidableRelCounterexCor1Graph5 : DecidableRel counterexCor1Graph5.Adj := by
  intro a b
  unfold counterexCor1Graph5
  rw [SimpleGraph.fromRel_adj]
  infer_instance

/-- **Compiling counterexample 2 to the proof of Corollary 1 (`cor:cycle2`, `main.tex` L509)**:
in `G_5` with spanning tree `pathGraph 5`, the unique fundamental odd cycle has length `5`, yet
`G_5` contains NO induced `C_5` at all (chord `{0, 3}` cuts it into a triangle and a `C_4`)! -/
theorem cor_cycle2_proof_counterexample_c5 :
    IsSpanningForestOf (pathGraph 5) counterexCor1Graph5 ∧
      counterexCor1Graph5.Connected ∧
      (∀ a b : Fin 5, counterexCor1Graph5.Adj a b → ¬ (pathGraph 5).Adj a b →
        a.val % 2 = b.val % 2 → (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0)) ∧
      counterexCor1Graph5.Adj 0 3 ∧
      IsEmpty (cycleGraph 5 ↪g counterexCor1Graph5) := by
  have hle : pathGraph 5 ≤ counterexCor1Graph5 := by
    intro a b hab
    rw [SimpleGraph.pathGraph_adj] at hab
    rw [counterexCor1Graph5, SimpleGraph.fromRel_adj]
    refine ⟨?_, ?_⟩
    · rcases hab with h | h <;> intro heq <;> subst heq <;> omega
    · rcases hab with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
  have hTconn : (pathGraph 5).Connected := SimpleGraph.connected_pathGraph.mpr (by decide)
  have hTacyc : (pathGraph 5).IsAcyclic := SimpleGraph.isAcyclic_pathGraph 5
  refine ⟨⟨hle, hTacyc, fun u v _ => hTconn u v⟩, hTconn.mono hle, ?_, ?_, ⟨fun f => ?_⟩⟩
  · intro a b hab hnt hpar
    fin_cases a <;> fin_cases b <;> simp_all [counterexCor1Graph5, pathGraph_adj]
  · decide
  · have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp f.injective
    let e : cycleGraph 5 ≃g counterexCor1Graph5 :=
      { toEquiv := Equiv.ofBijective f hbij
        map_rel_iff' := f.map_rel_iff }
    have hdeg_sum : ∑ v : Fin 5, (cycleGraph 5).degree v =
        ∑ v : Fin 5, counterexCor1Graph5.degree v := by
      conv_rhs => rw [← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact (e.degree_eq v).symm
    have h1 : ∑ v : Fin 5, (cycleGraph 5).degree v = 10 := by decide
    have h2 : ∑ v : Fin 5, counterexCor1Graph5.degree v = 12 := by decide
    omega

end BipartiteChainTheory

end Papers.arxiv_2210_13057
