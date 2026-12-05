module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum $2$-edge strongly
   biconnected spanning directed subgraph problem", arXiv:2207.03401,
   https://arxiv.org/abs/2207.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03401.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Strongly Biconnected Components, Lemma 2.1, and Critical b-Bridge Bound (`arXiv:2207.03401`)

This module develops the theory of strongly biconnected components of strongly connected digraphs,
proves Lemma 2.1, establishes the existence of cross-component
edges used in Algorithm 2.2, bounds the number of blocks/SBCs by `|V| - 1`, and proves a Pósa-style
chordless-cycle upper bound `bBridgeCount D ≤ 2 * |V| - 3` on strongly biconnected
`2`-edge-connected digraphs.

## Main results

* `Papers.arxiv_2207_03401.isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected`:
  when `D` is strongly connected, its strongly biconnected components coincide with the blocks of
  its underlying undirected graph `D.toSimpleGraphInclusive`.
* `Papers.arxiv_2207_03401.sbcCount_eq_one_iff_isBiconnected` and
  `sbcCount_le_card_sub_one`: a strongly connected digraph on `n ≥ 2` vertices has at most `n - 1`
  strongly biconnected components, and has exactly `1` iff its underlying graph is biconnected.
* `sbcCount_addEdge_lt`: **Lemma 2.1**, adding an edge between two vertices in distinct strongly
  biconnected components strictly decreases the number of strongly biconnected components.
* `Papers.arxiv_2207_03401.exists_cross_sbc_edge`: whenever `G` is strongly biconnected and
  `G₁ ≤ G` is strongly connected with non-biconnected underlying graph, there exists an arc of
  `G \ G₁` joining two vertices in distinct strongly biconnected components of `G₁`.
* `Papers.arxiv_2207_03401.bBridgeCount_le_two_mul_card_sub_three`: every strongly biconnected
  `2`-edge-connected finite digraph on `n ≥ 3` vertices has at most `2 * n - 3` b-bridges.
-/

public section

open Finset Relation Set SimpleGraph

namespace Papers.arxiv_2207_03401

universe u

section InduceAndBlocks

variable {V : Type u}

/-- Inducing a digraph commutes with taking the inclusive underlying simple graph. -/
theorem toSimpleGraphInclusive_induce (D : Digraph V) (S : Set V) :
    (D.induce S).toSimpleGraphInclusive = D.toSimpleGraphInclusive.induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Subtype.ext_iff]

/-- Convert a directed adjacency list chain into an undirected walk in `D.toSimpleGraphInclusive`
whose support is a subset of the chain vertices. -/
private theorem exists_walk_toSimpleGraphInclusive_of_isChain {D : Digraph V} :
    ∀ {l : List V} {x y : V},
      l.IsChain D.Adj → l.head? = some x → l.getLast? = some y →
      ∃ q : D.toSimpleGraphInclusive.Walk x y, ∀ z ∈ q.support, z ∈ l
  | [], _, _, _, hhead, _ => by simp at hhead
  | [a], x, y, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | a :: b :: rest, x, y, hchain, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.isChain_cons_cons] at hchain
    have hlast' : (b :: rest).getLast? = some y := by
      simpa using hlast
    obtain ⟨q, hq⟩ := exists_walk_toSimpleGraphInclusive_of_isChain hchain.2 rfl hlast'
    by_cases hab : a = b
    · subst hab
      exact ⟨q, fun z hz ↦ List.mem_cons_of_mem a (hq z hz)⟩
    · have hadj : D.toSimpleGraphInclusive.Adj a b := ⟨hab, Or.inl hchain.1⟩
      refine ⟨SimpleGraph.Walk.cons hadj q, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (hq z hz)

/-- Convert `ReflTransGen D.Adj x y` into a non-empty list chain from `x` to `y`. -/
private theorem exists_isChain_of_reflTransGen {D : Digraph V} {x y : V}
    (h : ReflTransGen D.Adj x y) :
    ∃ l : List V, l.IsChain D.Adj ∧ l.head? = some x ∧ l.getLast? = some y := by
  induction h with
  | refl => exact ⟨[x], by simp, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hl, hhead, hlast⟩ := ih
    refine ⟨l ++ [c], ?_, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨hl, by simp, fun u hu v hv ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
      rw [hlast, Option.mem_def, Option.some.injEq] at hu
      rw [← hu, ← hv]
      exact hbc
    · cases l with
      | nil => simp at hhead
      | cons a rest => simpa using hhead
    · simp

/-- Convert a chain whose vertices all lie in `B` into `ReflTransGen (D.induce B).Adj`. -/
private theorem reflTransGen_induce_of_isChain {D : Digraph V} {B : Set V} :
    ∀ {l : List V} {x y : B},
      l.IsChain D.Adj → l.head? = some x.1 → l.getLast? = some y.1 →
      (∀ z ∈ l, z ∈ B) → ReflTransGen (D.induce B).Adj x y
  | [], _, _, _, hhead, _, _ => by simp at hhead
  | [a], x, y, _, hhead, hlast, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    have hxy : x = y := Subtype.ext (hhead.symm.trans hlast)
    subst hxy
    exact ReflTransGen.refl
  | a :: b :: rest, x, y, hchain, hhead, hlast, hB => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [List.isChain_cons_cons] at hchain
    have hbB : b ∈ B := hB b (List.mem_cons_of_mem a List.mem_cons_self)
    have hstep : (D.induce B).Adj x ⟨b, hbB⟩ := by
      rw [Digraph.induce_adj, ← hhead]
      exact hchain.1
    have hlast' : (b :: rest).getLast? = some y.1 := by simpa using hlast
    have hrest := reflTransGen_induce_of_isChain (x := ⟨b, hbB⟩) (y := y)
      hchain.2 rfl hlast' (fun z hz ↦ hB z (List.mem_cons_of_mem a hz))
    exact ReflTransGen.head hstep hrest

/-- Splitting a chain starting in `B` that leaves `B` at its first exit step `a ∈ B → b ∉ B`. -/
private theorem exists_first_exit_of_isChain {D : Digraph V} {B : Set V} :
    ∀ {l : List V} {x : V},
      l.IsChain D.Adj → l.head? = some x → x ∈ B → (∃ z ∈ l, z ∉ B) →
      ∃ (p₁ p₂ : List V) (a b : V),
        l = p₁ ++ [a, b] ++ p₂ ∧ a ∈ B ∧ b ∉ B ∧ D.Adj a b ∧
        (p₁ ++ [a]).IsChain D.Adj ∧ (b :: p₂).IsChain D.Adj
  | [], _, _, hhead, _, _ => by simp at hhead
  | [a], x, _, hhead, hxB, ⟨z, hz, hzB⟩ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.mem_singleton] at hz
    exact (hzB (hz ▸ hhead ▸ hxB)).elim
  | a :: b :: rest, x, hchain, hhead, hxB, ⟨z, hz, hzB⟩ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.isChain_cons_cons] at hchain
    by_cases hbB : b ∈ B
    · have hex : ∃ w ∈ b :: rest, w ∉ B := by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (hzB hxB).elim
        · exact ⟨z, hz', hzB⟩
      obtain ⟨p₁, p₂, a', b', heq, ha', hb', hadj, hp₁, hp₂⟩ :=
        exists_first_exit_of_isChain hchain.2 rfl hbB hex
      refine ⟨a :: p₁, p₂, a', b', ?_, ha', hb', hadj, ?_, hp₂⟩
      · simp [heq]
      · cases p₁ with
        | nil =>
          have hba' : b = a' := by
            have := congrArg List.head? heq
            simpa using this
          subst hba'
          exact List.isChain_cons_cons.mpr ⟨hchain.1, hp₁⟩
        | cons u us =>
          have hbu : b = u := by
            have := congrArg List.head? heq
            simpa using this
          subst hbu
          exact List.isChain_cons_cons.mpr ⟨hchain.1, hp₁⟩
    · exact ⟨[], rest, a, b, by simp, hxB, hbB, hchain.1, by simp, hchain.2⟩

/-- Splitting a chain `l` at an interior occurrence of a vertex `a ∈ l`. -/
private theorem exists_split_of_mem_isChain {D : Digraph V} :
    ∀ {l : List V} {a : V},
      l.IsChain D.Adj → a ∈ l →
      ∃ l₁ l₂ : List V, l = l₁ ++ a :: l₂ ∧ (a :: l₂).IsChain D.Adj
  | [], _, _, hmem => by simp at hmem
  | u :: rest, a, hchain, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨[], rest, rfl, hchain⟩
    · have hrest : rest.IsChain D.Adj := by
        cases rest with
        | nil => simp
        | cons v vs => exact (List.isChain_cons_cons.mp hchain).2
      obtain ⟨l₁, l₂, heq, hch₂⟩ := exists_split_of_mem_isChain hrest hmem'
      exact ⟨u :: l₁, l₂, by simp [heq], hch₂⟩

/-- If `D` is strongly connected and `B` is a block of `D.toSimpleGraphInclusive`, then `D.induce B`
is strongly connected. -/
theorem isStronglyConnected_induce_of_isBlock {D : Digraph V} (hsc : IsStronglyConnected D)
    {B : Set V} (hB : D.toSimpleGraphInclusive.IsBlock B) :
    IsStronglyConnected (D.induce B) := by
  classical
  rw [isStronglyConnected_iff] at hsc ⊢
  intro x y
  suffices ∀ n : ℕ, ∀ l : List V, l.length = n →
      l.IsChain D.Adj → l.head? = some x.1 → l.getLast? = some y.1 →
      ReflTransGen (D.induce B).Adj x y by
    obtain ⟨l, hl, hhead, hlast⟩ := exists_isChain_of_reflTransGen (hsc x.1 y.1)
    exact this l.length l rfl hl hhead hlast
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hlen hchain hhead hlast
    by_cases hall : ∀ z ∈ l, z ∈ B
    · exact reflTransGen_induce_of_isChain hchain hhead hlast hall
    · push Not at hall
      obtain ⟨p₁, p₂, a, b, heq, haB, hbB, hadj, hp₁, hp₂⟩ :=
        exists_first_exit_of_isChain hchain hhead x.2 hall
      have hab : a ≠ b := fun h ↦ hbB (h ▸ haB)
      have hadjG : D.toSimpleGraphInclusive.Adj a b := ⟨hab, Or.inl hadj⟩
      obtain ⟨C, hC, habC⟩ := hadjG.exists_isBlock_superset_pair
      have haC : a ∈ C := habC (by simp)
      have hbC : b ∈ C := habC (by simp)
      have hCB : C ≠ B := fun h ↦ hbB (h ▸ hbC)
      have hlast₂ : (b :: p₂).getLast? = some y.1 := by
        have h1 : l = (p₁ ++ [a]) ++ (b :: p₂) := by simpa [List.append_assoc] using heq
        rw [h1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
        exact hlast
      obtain ⟨q, hq⟩ := exists_walk_toSimpleGraphInclusive_of_isChain hp₂ rfl hlast₂
      have haq : a ∈ q.support := hC.mem_support_of_ne hB hCB haC haB hbC y.2 q
      have hamem : a ∈ b :: p₂ := hq a haq
      have hap₂ : a ∈ p₂ := (List.mem_cons.mp hamem).resolve_left hab
      have hp₂_chain : p₂.IsChain D.Adj := by
        cases p₂ with
        | nil => simp at hap₂
        | cons u us => exact (List.isChain_cons_cons.mp hp₂).2
      obtain ⟨q₁, q₂, hqeq, hq₂_chain⟩ := exists_split_of_mem_isChain hp₂_chain hap₂
      let l' : List V := p₁ ++ a :: q₂
      have hl'_len : l'.length < n := by
        rw [← hlen, heq, hqeq]
        simp only [l', List.length_append, List.length_cons, List.length_nil]
        omega
      have hl'_chain : l'.IsChain D.Adj := by
        have hsplit : l' = (p₁ ++ [a]) ++ q₂ := by simp [l']
        rw [hsplit, List.isChain_append]
        refine ⟨hp₁, ?_, fun u hu v hv ↦ ?_⟩
        · cases q₂ with
          | nil => simp
          | cons w ws => exact (List.isChain_cons_cons.mp hq₂_chain).2
        · have hua : u = a := by
            have hlast1 : (p₁ ++ [a]).getLast? = some a := by simp
            rw [hlast1, Option.mem_def, Option.some.injEq] at hu
            exact hu.symm
          subst hua
          cases q₂ with
          | nil => simp at hv
          | cons w ws =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
            subst hv
            exact (List.isChain_cons_cons.mp hq₂_chain).1
      have hl'_head : l'.head? = some x.1 := by
        cases p₁ with
        | nil =>
          simp only [List.nil_append, List.cons_append] at heq
          have hax : a = x.1 := by
            rw [heq] at hhead
            simpa using hhead
          simpa [l'] using hax
        | cons u us =>
          simp only [List.cons_append] at heq
          have hux : u = x.1 := by
            rw [heq] at hhead
            simpa using hhead
          simpa [l'] using hux
      have hl'_last : l'.getLast? = some y.1 := by
        rw [hqeq] at hlast₂
        have hlast_aq : (a :: q₂).getLast? = some y.1 := by
          have h2 : b :: (q₁ ++ a :: q₂) = (b :: q₁) ++ (a :: q₂) := rfl
          rw [h2, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast₂
          exact hlast₂
        simpa [l', List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using hlast_aq
      exact ih l'.length hl'_len l' rfl hl'_chain hl'_head hl'_last

/-- **Wu–Grumbach SBC–Block correspondence**: In a strongly connected digraph `D`, a vertex set
`B` is a strongly biconnected component of `D` if and only if `B` is a block of the underlying
undirected graph `D.toSimpleGraphInclusive`. -/
theorem isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected {D : Digraph V}
    (hsc : IsStronglyConnected D) (B : Set V) :
    IsStronglyBiconnectedComponent D B ↔ D.toSimpleGraphInclusive.IsBlock B := by
  rw [isStronglyBiconnectedComponent_iff, SimpleGraph.isBlock_iff, maximal_subset_iff]
  constructor
  · rintro ⟨hsb, hmax⟩
    have hbc := (isBiconnected_iff _).mp hsb.isBiconnected
    rw [toSimpleGraphInclusive_induce] at hbc
    refine ⟨hbc.1, hbc.2, fun {C} hCconn hCcut hBC ↦ ?_⟩
    obtain ⟨B', hB', hCB'⟩ := SimpleGraph.exists_isBlock_superset hCconn hCcut
    have hsb' : IsStronglyBiconnected (D.induce B') := by
      rw [isStronglyBiconnected_iff]
      refine ⟨isStronglyConnected_induce_of_isBlock hsc hB', ?_⟩
      rw [toSimpleGraphInclusive_induce, isBiconnected_iff]
      exact ⟨hB'.connected, hB'.not_isCutVertex⟩
    have hBB' : B = B' := hmax hsb' (hBC.trans hCB')
    exact Set.Subset.antisymm hBC (hBB' ▸ hCB')
  · rintro ⟨hconn, hcut, hmax⟩
    have hB : D.toSimpleGraphInclusive.IsBlock B :=
      SimpleGraph.isBlock_iff.mpr ⟨hconn, hcut, hmax⟩
    refine ⟨?_, fun C hCsb hBC ↦ ?_⟩
    · rw [isStronglyBiconnected_iff]
      refine ⟨isStronglyConnected_induce_of_isBlock hsc hB, ?_⟩
      rw [toSimpleGraphInclusive_induce, isBiconnected_iff]
      exact ⟨hconn, hcut⟩
    · have hCbc := (isBiconnected_iff _).mp hCsb.isBiconnected
      rw [toSimpleGraphInclusive_induce] at hCbc
      exact hmax hCbc.1 hCbc.2 hBC

/-- For a connected simple graph, `Set.univ` is a block iff `G` is biconnected. -/
theorem isBlock_univ_iff_isBiconnected {G : SimpleGraph V} :
    G.IsBlock Set.univ ↔ IsBiconnected G := by
  let heq : G.induce Set.univ ≃g G :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := Iff.rfl }
  constructor
  · intro hB
    rw [isBiconnected_iff]
    refine ⟨heq.connected_iff.mp hB.connected, fun v hv ↦ ?_⟩
    have hv' : (G.induce Set.univ).IsCutVertex ⟨v, trivial⟩ :=
      (SimpleGraph.Iso.isCutVertex_iff heq).mp hv
    exact hB.not_isCutVertex ⟨v, trivial⟩ hv'
  · intro hbc
    rw [SimpleGraph.isBlock_iff]
    refine ⟨heq.connected_iff.mpr hbc.connected, fun v hv ↦ ?_,
      fun _ _ _ hsub ↦ Set.Subset.antisymm hsub (Set.subset_univ _)⟩
    exact hbc.not_isCutVertex v.1 ((SimpleGraph.Iso.isCutVertex_iff heq).mpr hv)

end InduceAndBlocks

section BlockCountAndLemma21

variable {V : Type u}

/-- For a finite connected simple graph, the set of blocks has cardinality `1` iff the graph is
biconnected. -/
theorem ncard_blocks_eq_one_iff_isBiconnected [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    Set.ncard { B : Set V | G.IsBlock B } = 1 ↔ IsBiconnected G := by
  constructor
  · intro hcard
    rw [isBiconnected_iff]
    refine ⟨hconn, fun v hv ↦ ?_⟩
    obtain ⟨B, C, hB, hC, hBC, -, -⟩ := hv.exists_isBlock_ne
    have hsub : ({B, C} : Set (Set V)) ⊆ { X : Set V | G.IsBlock X } := by
      intro X hX
      rcases Set.mem_insert_iff.mp hX with rfl | hX
      · exact hB
      · exact Set.mem_singleton_iff.mp hX ▸ hC
    have h2 : 2 ≤ Set.ncard { X : Set V | G.IsBlock X } := by
      have hpair : Set.ncard ({B, C} : Set (Set V)) = 2 := Set.ncard_pair hBC
      rw [← hpair]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  · intro hbc
    have huniv : G.IsBlock Set.univ := isBlock_univ_iff_isBiconnected.mpr hbc
    have hset : { B : Set V | G.IsBlock B } = {Set.univ} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hB
        exact hB.eq_of_subset huniv.connected huniv.not_isCutVertex (Set.subset_univ B)
      · rintro rfl
        exact huniv
    rw [hset, Set.ncard_singleton]

/-- Double-counting identity on the block–cut tree of a finite connected simple graph:
`∑ B : G.BlockVertex, (ncard B - 1) = Fintype.card V - 1`. -/
private theorem sum_card_block_sub_one [Fintype V] {G : SimpleGraph V} [Fintype G.BlockVertex]
    (hconn : G.Connected) :
    ∑ B : G.BlockVertex, (Set.ncard (B : Set V) - 1) = Fintype.card V - 1 := by
  classical
  let T := G.blockCutGraph
  have htree : T.IsTree := SimpleGraph.blockCutGraph_isTree_iff.mpr hconn
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card G.BlockCutVertex := by
    have h := htree.card_edgeFinset
    have hpos : 0 < Fintype.card G.BlockCutVertex :=
      Fintype.card_pos_iff.mpr htree.1.nonempty
    omega
  have hcard_sum : Fintype.card G.BlockCutVertex =
      Fintype.card G.BlockVertex + Fintype.card G.CutVertex := Fintype.card_sum
  have hdeg_cut : ∑ c : G.CutVertex, (Finset.univ.filter fun B : G.BlockVertex ↦
      (c : V) ∈ (B : Set V)).card = T.edgeFinset.card := by
    have hsum_eq : ∑ c : G.CutVertex, (Finset.univ.filter fun B : G.BlockVertex ↦
        (c : V) ∈ (B : Set V)).card =
        (Finset.univ.filter fun p : G.CutVertex × G.BlockVertex ↦
          (p.1 : V) ∈ (p.2 : Set V)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp only [Finset.card_filter]
    rw [hsum_eq]
    refine Finset.card_bij
      (fun (p : G.CutVertex × G.BlockVertex) _ ↦ s(Sum.inr p.1, Sum.inl p.2)) ?_ ?_ ?_
    · intro p hp
      have hmem : (p.1 : V) ∈ (p.2 : Set V) := (Finset.mem_filter.mp hp).2
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (G.blockCutGraph_adj_cutVertex_block p.1 p.2).mpr hmem
    · intro p₁ _ p₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inr.inj h1) (Sum.inl.inj h2)
      · exact (Sum.inr_ne_inl h1).elim
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e with
      | h x y =>
        rw [SimpleGraph.mem_edgeSet] at he
        rcases x with B | c <;> rcases y with C | d
        · exact (G.not_blockCutGraph_adj_block_block B C he).elim
        · refine ⟨(d, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.blockCutGraph_adj_block_cutVertex B d).mp he⟩, Sym2.eq_swap⟩
        · exact ⟨(c, C), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.blockCutGraph_adj_cutVertex_block c C).mp he⟩, rfl⟩
        · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c d he).elim
  have hinc_blocks : ∑ B : G.BlockVertex, Set.ncard (B : Set V) =
      (Finset.univ.filter fun p : V × G.BlockVertex ↦ p.1 ∈ (p.2 : Set V)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  have hinc_verts : (Finset.univ.filter fun p : V × G.BlockVertex ↦ p.1 ∈ (p.2 : Set V)).card =
      ∑ v : V, (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.card_filter]
  have hsplit : ∑ v : V, (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card =
      (∑ c : G.CutVertex,
          (Finset.univ.filter fun B : G.BlockVertex ↦ (c : V) ∈ (B : Set V)).card) +
        (Fintype.card V - Fintype.card G.CutVertex) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : V ↦ G.IsCutVertex v)
      (fun v : V ↦ (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card)).symm
    rw [hpart]
    congr 1
    · exact Finset.sum_subtype (Finset.univ.filter fun v : V ↦ G.IsCutVertex v)
        (p := fun v : V ↦ G.IsCutVertex v) (fun x ↦ by simp)
        (fun v : V ↦ (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card)
    · have hnoncut : ∀ v ∈ Finset.univ.filter (fun v : V ↦ ¬ G.IsCutVertex v),
          (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card = 1 := by
        intro v hv
        have hnc : ¬ G.IsCutVertex v := (Finset.mem_filter.mp hv).2
        obtain ⟨B₀, ⟨hB₀, hvB₀⟩, huniq⟩ := G.not_isCutVertex_iff_existsUnique_isBlock_mem.mp hnc
        have hsing : (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)) =
            {⟨B₀, hB₀⟩} := by
          ext B
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hvB ↦ Subtype.ext (huniq B.1 ⟨B.2, hvB⟩), fun h ↦ h ▸ hvB₀⟩
        rw [hsing, Finset.card_singleton]
      rw [Finset.sum_congr rfl hnoncut, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard_cut : (Finset.univ.filter fun v : V ↦ G.IsCutVertex v).card =
          Fintype.card G.CutVertex :=
        (Fintype.card_subtype (fun v : V ↦ G.IsCutVertex v)).symm
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (p := fun v : V ↦ G.IsCutVertex v)
      rw [Finset.card_univ, hcard_cut] at htot
      omega
  have hsum_total : ∑ B : G.BlockVertex, Set.ncard (B : Set V) =
      Fintype.card V + Fintype.card G.BlockVertex - 1 := by
    have hcut_le : Fintype.card G.CutVertex ≤ Fintype.card V := by
      have : Fintype.card G.CutVertex = (Finset.univ.filter fun v : V ↦ G.IsCutVertex v).card :=
        Fintype.card_subtype (fun v : V ↦ G.IsCutVertex v)
      rw [this]
      exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
    omega
  have hsum_sub : ∑ B : G.BlockVertex, (Set.ncard (B : Set V) - 1) +
      Fintype.card G.BlockVertex = ∑ B : G.BlockVertex, Set.ncard (B : Set V) := by
    have h1 : ∀ B : G.BlockVertex, 1 ≤ Set.ncard (B : Set V) := fun B ↦
      Set.ncard_pos (Set.toFinite _) |>.mpr B.2.nonempty
    calc ∑ B : G.BlockVertex, (Set.ncard (B : Set V) - 1) + Fintype.card G.BlockVertex
        = ∑ B : G.BlockVertex, (Set.ncard (B : Set V) - 1) + ∑ _B : G.BlockVertex, 1 := by
          simp
      _ = ∑ B : G.BlockVertex, (Set.ncard (B : Set V) - 1 + 1) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ B : G.BlockVertex, Set.ncard (B : Set V) :=
          Finset.sum_congr rfl fun B _ ↦ Nat.sub_add_cancel (h1 B)
  have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
  omega

/-- A connected finite simple graph on at least `2` vertices has at most `|V| - 1` blocks. -/
theorem ncard_blocks_le_card_sub_one [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    Set.ncard { B : Set V | G.IsBlock B } ≤ Fintype.card V - 1 := by
  classical
  have hcard_eq : Set.ncard { B : Set V | G.IsBlock B } = Fintype.card G.BlockVertex := by
    rw [Set.ncard_eq_toFinset_card']
    convert (Fintype.card_subtype (fun B : Set V ↦ G.IsBlock B)).symm
    ext B
    simp
  rw [hcard_eq]
  have hsum := sum_card_block_sub_one hconn
  have hge1 : ∀ B : G.BlockVertex, 1 ≤ Set.ncard (B : Set V) - 1 := by
    intro B
    obtain ⟨x, hxB⟩ := B.2.nonempty
    have hnotiso : ¬ G.IsIsolated x := by
      intro hiso
      obtain ⟨y, hyx⟩ := exists_ne x
      exact SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hyx
        hiso.neighborSet_eq_empty (hconn y x)
    have hntB : (B : Set V).Nontrivial := B.2.nontrivial_of_not_isIsolated hxB hnotiso
    have h2 : 2 ≤ Set.ncard (B : Set V) := by
      obtain ⟨a, ha, b, hb, hab⟩ := hntB
      have hpair : ({a, b} : Set V) ⊆ (B : Set V) := by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact ha
        · exact Set.mem_singleton_iff.mp hz ▸ hb
      have := Set.ncard_le_ncard hpair (Set.toFinite _)
      rwa [Set.ncard_pair hab] at this
    omega
  calc Fintype.card G.BlockVertex
      = ∑ _B : G.BlockVertex, 1 := by simp
    _ ≤ ∑ B : G.BlockVertex, (Set.ncard (B : Set V) - 1) :=
        Finset.sum_le_sum fun B _ ↦ hge1 B
    _ = Fintype.card V - 1 := hsum

/-- A strongly connected digraph on `n ≥ 2` vertices has at most `n - 1` strongly biconnected
components. -/
theorem sbcCount_le_card_sub_one [Fintype V] [Nontrivial V] {D : Digraph V}
    (hsc : IsStronglyConnected D) :
    sbcCount D ≤ Fintype.card V - 1 := by
  have hset : { B : Set V | IsStronglyBiconnectedComponent D B } =
      { B : Set V | D.toSimpleGraphInclusive.IsBlock B } := by
    ext B
    exact isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc B
  rw [sbcCount_eq_ncard, hset]
  exact ncard_blocks_le_card_sub_one hsc.connected_toSimpleGraphInclusive

/-- Any strongly connected finite digraph has at most `|V|` strongly biconnected components. -/
theorem sbcCount_le_card [Fintype V] {D : Digraph V} (hsc : IsStronglyConnected D) :
    sbcCount D ≤ Fintype.card V := by
  by_cases hnt : Nontrivial V
  · exact (sbcCount_le_card_sub_one hsc).trans (Nat.sub_le _ _)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    by_cases hne : Nonempty V
    · have hconn := hsc.connected_toSimpleGraphInclusive
      have hbc : IsBiconnected D.toSimpleGraphInclusive := by
        rw [isBiconnected_iff]
        refine ⟨hconn, fun v hv ↦ ?_⟩
        obtain ⟨u, w, huv, -, -, -⟩ :=
          SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
        exact huv (Subsingleton.elim u v)
      have hset : { B : Set V | IsStronglyBiconnectedComponent D B } =
          { B : Set V | D.toSimpleGraphInclusive.IsBlock B } := by
        ext B
        exact isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc B
      rw [sbcCount_eq_ncard, hset, (ncard_blocks_eq_one_iff_isBiconnected hconn).mpr hbc]
      exact Fintype.card_pos_iff.mpr hne
    · rw [not_nonempty_iff] at hne
      have hempty : { B : Set V | IsStronglyBiconnectedComponent D B } = ∅ := by
        ext B
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hB
        obtain ⟨⟨v, _⟩⟩ := hB.isStronglyBiconnected.nonempty
        exact isEmptyElim v
      rw [sbcCount_eq_ncard, hempty, Set.ncard_empty]
      exact Nat.zero_le _

/-- For a strongly connected finite digraph on a nonempty vertex set, `sbcCount D = 1` iff its
underlying graph is biconnected (hence iff `D` is strongly biconnected). -/
theorem sbcCount_eq_one_iff_isBiconnected [Finite V] [Nonempty V] {D : Digraph V}
    (hsc : IsStronglyConnected D) :
    sbcCount D = 1 ↔ IsBiconnected D.toSimpleGraphInclusive := by
  have hset : { B : Set V | IsStronglyBiconnectedComponent D B } =
      { B : Set V | D.toSimpleGraphInclusive.IsBlock B } := by
    ext B
    exact isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc B
  rw [sbcCount_eq_ncard, hset]
  exact ncard_blocks_eq_one_iff_isBiconnected hsc.connected_toSimpleGraphInclusive

/-- For any strongly connected finite digraph on a nonempty vertex set, `1 ≤ sbcCount D`. -/
theorem one_le_sbcCount [Finite V] [Nonempty V] {D : Digraph V}
    (hsc : IsStronglyConnected D) : 1 ≤ sbcCount D := by
  have hset : { B : Set V | IsStronglyBiconnectedComponent D B } =
      { B : Set V | D.toSimpleGraphInclusive.IsBlock B } := by
    ext B
    exact isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc B
  rw [sbcCount_eq_ncard, hset]
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨B, hB, _⟩ := D.toSimpleGraphInclusive.exists_isBlock_mem v
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨B, hB⟩

/-- **Lemma 2.1**: Let `G₁` be a strongly connected finite
digraph and let `(v, w)` be a pair of vertices that do not lie in the same strongly biconnected
component of `G₁` (which automatically forces `G₁.toSimpleGraphInclusive` to be non-biconnected
and `(v, w) ∉ E(G₁)`). Then `addEdge G₁ (v, w)` has strictly fewer strongly biconnected components
than `G₁`. -/
theorem sbcCount_addEdge_lt [Finite V] {G₁ : Digraph V}
    (hsc₁ : IsStronglyConnected G₁)
    {v w : V}
    (hnotSame : ¬ ∃ B : Set V, IsStronglyBiconnectedComponent G₁ B ∧ v ∈ B ∧ w ∈ B) :
    sbcCount (addEdge G₁ (v, w)) < sbcCount G₁ := by
  classical
  let _ := Fintype.ofFinite V
  let G₂ : Digraph V := addEdge G₁ (v, w)
  have hsc₂ : IsStronglyConnected G₂ := hsc₁.mono (le_addEdge G₁ (v, w))
  let H₁ : SimpleGraph V := G₁.toSimpleGraphInclusive
  let H₂ : SimpleGraph V := G₂.toSimpleGraphInclusive
  have hHle : H₁ ≤ H₂ := Digraph.toSimpleGraphInclusive_mono (le_addEdge G₁ (v, w))
  have hne_vw : v ≠ w := by
    intro heq
    subst heq
    obtain ⟨B, hB, hvB⟩ := H₁.exists_isBlock_mem v
    exact hnotSame ⟨B,
      (isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc₁ B).mpr hB, hvB, hvB⟩
  have hne : Nonempty V := ⟨v⟩
  have hnt : Nontrivial V := ⟨⟨v, w, hne_vw⟩⟩
  have hconn₁ : H₁.Connected := hsc₁.connected_toSimpleGraphInclusive
  have hconn₂ : H₂.Connected := hsc₂.connected_toSimpleGraphInclusive
  have hnotAdj₁ : ¬ H₁.Adj v w := by
    intro hadj
    obtain ⟨B, hB, huvB⟩ := hadj.exists_isBlock_superset_pair
    exact hnotSame ⟨B,
      (isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc₁ B).mpr hB,
      huvB (by simp), huvB (by simp)⟩
  have hAdj₂ : H₂.Adj v w := ⟨hne_vw, Or.inl ((addEdge_adj G₁ (v, w) v w).mpr (Or.inr rfl))⟩
  -- Every block of `H₁` contains an edge, hence sits inside a unique block of `H₂`.
  have hex_edge₁ : ∀ B : H₁.BlockVertex, ∃ a b : V, a ∈ (B : Set V) ∧ b ∈ (B : Set V) ∧
      H₁.Adj a b := by
    intro B
    obtain ⟨x, hxB⟩ := B.2.nonempty
    have hnotiso : ¬ H₁.IsIsolated x := by
      intro hiso
      obtain ⟨y, hyx⟩ := exists_ne x
      exact SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hyx
        hiso.neighborSet_eq_empty (hconn₁ y x)
    obtain ⟨y, hyB, hxy⟩ := B.2.exists_adj_of_not_isIsolated_mem hnotiso hxB
    exact ⟨x, y, hxB, hyB, hxy⟩
  have hcontain : ∀ B : H₁.BlockVertex, ∃ C : H₂.BlockVertex, (B : Set V) ⊆ (C : Set V) := by
    intro B
    have hbcB₁ : IsBiconnected (H₁.induce (B : Set V)) :=
      (isBiconnected_iff _).mpr ⟨B.2.connected, B.2.not_isCutVertex⟩
    have hbcB : IsBiconnected (H₂.induce (B : Set V)) :=
      isBiconnected_mono (SimpleGraph.comap_monotone _ hHle) hbcB₁
    obtain ⟨C, hC, hBC⟩ := SimpleGraph.exists_isBlock_superset hbcB.connected hbcB.not_isCutVertex
    exact ⟨⟨C, hC⟩, hBC⟩
  let f : H₁.BlockVertex → H₂.BlockVertex := fun B ↦ (hcontain B).choose
  have hf_sub : ∀ B : H₁.BlockVertex, (B : Set V) ⊆ (f B : Set V) := fun B ↦
    (hcontain B).choose_spec
  -- Take a simple path `p` in `H₁` from `v` to `w`; in `H₂`, `p` together with `s(v, w)` lies in
  -- the unique block `Cvw` of `H₂` containing `{v, w}`.
  obtain ⟨p, hp⟩ := (hconn₁ v w).exists_isPath
  let p₂ : H₂.Walk v w := p.map (SimpleGraph.Hom.ofLE hHle)
  have hp₂ : p₂.IsPath := hp.map (f := SimpleGraph.Hom.ofLE hHle) (fun _ _ h ↦ h)
  have hP_conn : (H₂.induce ({v, w} ∪ {y | y ∈ p₂.support})).Connected :=
    SimpleGraph.induce_union_connected (H₂.induce_pair_connected_of_adj hAdj₂).preconnected
      p₂.connected_induce_support.preconnected ⟨v, by simp, p₂.start_mem_support⟩
  have hP_nocut : ∀ x, ¬ (H₂.induce ({v, w} ∪ {y | y ∈ p₂.support})).IsCutVertex x :=
    hp₂.not_isCutVertex_induce_union_support (H₂.induce_pair_connected_of_adj hAdj₂)
      (H₂.not_isCutVertex_induce_pair v w) (by simp) (by simp)
  obtain ⟨Cvw_set, hCvw, hP_sub⟩ := SimpleGraph.exists_isBlock_superset hP_conn hP_nocut
  let Cvw : H₂.BlockVertex := ⟨Cvw_set, hCvw⟩
  have hv_Cvw : v ∈ (Cvw : Set V) := hP_sub (Or.inl (by simp))
  have hw_Cvw : w ∈ (Cvw : Set V) := hP_sub (Or.inl (by simp))
  have hsupp_Cvw : ∀ z ∈ p.support, z ∈ (Cvw : Set V) := by
    intro z hz
    apply hP_sub
    right
    change z ∈ p₂.support
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map_of_mem hz
  -- `f` is surjective.
  have hsurj : Function.Surjective f := by
    intro C
    obtain ⟨x, hxC⟩ := C.2.nonempty
    have hnotiso : ¬ H₂.IsIsolated x := by
      intro hiso
      obtain ⟨y, hyx⟩ := exists_ne x
      exact SimpleGraph.not_reachable_of_neighborSet_right_eq_empty hyx
        hiso.neighborSet_eq_empty (hconn₂ y x)
    obtain ⟨y, hyC, hxy₂⟩ := C.2.exists_adj_of_not_isIsolated_mem hnotiso hxC
    by_cases hxy₁ : H₁.Adj x y
    · obtain ⟨B, hB, hxyB⟩ := hxy₁.exists_isBlock_superset_pair
      refine ⟨⟨B, hB⟩, Subtype.ext ?_⟩
      exact (f ⟨B, hB⟩).2.eq_of_adj_mem C.2 hxy₂
        (hf_sub ⟨B, hB⟩ (hxyB (by simp))) (hf_sub ⟨B, hB⟩ (hxyB (by simp))) hxC hyC
    · -- Then `s(x, y) = s(v, w)`, so `C = Cvw`, and the first edge of `p` lies in `H₁` and in `C`.
      have hpair : (x = v ∧ y = w) ∨ (x = w ∧ y = v) := by
        rcases hxy₂ with ⟨hxy_ne, h1 | h2⟩
        · rcases (addEdge_adj G₁ (v, w) x y).mp h1 with h1' | h1'
          · exact (hxy₁ ⟨hxy_ne, Or.inl h1'⟩).elim
          · exact Or.inl (Prod.mk.inj h1')
        · rcases (addEdge_adj G₁ (v, w) y x).mp h2 with h2' | h2'
          · exact (hxy₁ ⟨hxy_ne, Or.inr h2'⟩).elim
          · exact Or.inr (Prod.mk.inj h2').symm
      have hC_eq : C = Cvw := by
        apply Subtype.ext
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact C.2.eq_of_adj_mem Cvw.2 hAdj₂ hxC hyC hv_Cvw hw_Cvw
        · exact C.2.eq_of_adj_mem Cvw.2 hAdj₂ hyC hxC hv_Cvw hw_Cvw
      have hp_not_nil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne_vw
      have hfirst : H₁.Adj v p.snd := p.adj_snd hp_not_nil
      obtain ⟨B, hB, hBpair⟩ := hfirst.exists_isBlock_superset_pair
      refine ⟨⟨B, hB⟩, ?_⟩
      rw [hC_eq]
      apply Subtype.ext
      have hp_snd_mem : p.snd ∈ p.support := by
        cases p with
        | nil => simp
        | cons _ q => simp
      exact (f ⟨B, hB⟩).2.eq_of_adj_mem Cvw.2 (hHle hfirst)
        (hf_sub ⟨B, hB⟩ (hBpair (by simp))) (hf_sub ⟨B, hB⟩ (hBpair (by simp)))
        hv_Cvw (hsupp_Cvw p.snd hp_snd_mem)
  -- `f` is NOT injective: `p` must traverse edges from two distinct blocks of `H₁`, both mapping
  -- to `Cvw`.
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hp_not_nil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hne_vw
    have hfirst : H₁.Adj v p.snd := p.adj_snd hp_not_nil
    obtain ⟨B₀, hB₀, hB₀pair⟩ := hfirst.exists_isBlock_superset_pair
    have hp_snd_mem : p.snd ∈ p.support := by
      cases p with
      | nil => simp
      | cons _ q => simp
    have hfB₀ : f ⟨B₀, hB₀⟩ = Cvw := by
      apply Subtype.ext
      exact (f ⟨B₀, hB₀⟩).2.eq_of_adj_mem Cvw.2 (hHle hfirst)
        (hf_sub ⟨B₀, hB₀⟩ (hB₀pair (by simp))) (hf_sub ⟨B₀, hB₀⟩ (hB₀pair (by simp)))
        hv_Cvw (hsupp_Cvw p.snd hp_snd_mem)
    -- Every edge of `p` has its `H₁`-block mapped by `f` to `Cvw`, hence equals `B₀`.
    have hall_in_B₀ : ∀ {a b : V} (q : H₁.Walk a b),
        (∀ z ∈ q.support, z ∈ (Cvw : Set V)) → a ∈ B₀ → b ∈ B₀ := by
      intro a b q hq haB₀
      induction q with
      | nil => exact haB₀
      | @cons x y z hxy q' ih =>
        obtain ⟨B, hB, hBpair⟩ := hxy.exists_isBlock_superset_pair
        have hfB : f ⟨B, hB⟩ = Cvw := by
          apply Subtype.ext
          exact (f ⟨B, hB⟩).2.eq_of_adj_mem Cvw.2 (hHle hxy)
            (hf_sub ⟨B, hB⟩ (hBpair (by simp))) (hf_sub ⟨B, hB⟩ (hBpair (by simp)))
            (hq x (by simp)) (hq y (by simp))
        have hBeq : (⟨B, hB⟩ : H₁.BlockVertex) = ⟨B₀, hB₀⟩ := hinj (hfB.trans hfB₀.symm)
        have hBset : B = B₀ := congrArg Subtype.val hBeq
        have hyB₀ : y ∈ B₀ := hBset ▸ hBpair (by simp)
        exact ih (fun u hu ↦ hq u (by simp [hu])) hyB₀
    have hwB₀ : w ∈ B₀ := hall_in_B₀ p hsupp_Cvw (hB₀pair (by simp))
    exact hnotSame ⟨B₀,
      (isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc₁ B₀).mpr hB₀,
      hB₀pair (by simp), hwB₀⟩
  -- Conclude `Fintype.card H₂.BlockVertex < Fintype.card H₁.BlockVertex`.
  have hlt_card : Fintype.card H₂.BlockVertex < Fintype.card H₁.BlockVertex :=
    Fintype.card_lt_of_surjective_not_injective f hsurj hnotinj
  have hnc₁ : sbcCount G₁ = Fintype.card H₁.BlockVertex := by
    have hset : { B : Set V | IsStronglyBiconnectedComponent G₁ B } =
        { B : Set V | H₁.IsBlock B } := by
      ext B
      exact isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc₁ B
    rw [sbcCount_eq_ncard, hset, Set.ncard_eq_toFinset_card']
    convert (Fintype.card_subtype (fun B : Set V ↦ H₁.IsBlock B)).symm
    ext B
    simp
  have hnc₂ : sbcCount G₂ = Fintype.card H₂.BlockVertex := by
    have hset : { B : Set V | IsStronglyBiconnectedComponent G₂ B } =
        { B : Set V | H₂.IsBlock B } := by
      ext B
      exact isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc₂ B
    rw [sbcCount_eq_ncard, hset, Set.ncard_eq_toFinset_card']
    convert (Fintype.card_subtype (fun B : Set V ↦ H₂.IsBlock B)).symm
    ext B
    simp
  rw [hnc₁, hnc₂]
  exact hlt_card

/-- Existence of a cross-component arc in Algorithm 2.2 (lines 11–12 and 18–19): whenever `G` is
strongly biconnected and `G₁` is strongly connected with non-biconnected underlying graph, there
exists an arc `(v, w)` in `G \ G₁` whose endpoints do not belong to any common strongly
biconnected component of `G₁`. -/
theorem exists_cross_sbc_edge {G G₁ : Digraph V}
    (hG : IsStronglyBiconnected G)
    (hsc₁ : IsStronglyConnected G₁)
    (hnotbc : ¬ IsBiconnected G₁.toSimpleGraphInclusive) :
    ∃ v w : V, G.Adj v w ∧ ¬ G₁.Adj v w ∧
      ¬ ∃ B : Set V, IsStronglyBiconnectedComponent G₁ B ∧ v ∈ B ∧ w ∈ B := by
  have : Nonempty V := hG.nonempty
  let H := G.toSimpleGraphInclusive
  let H₁ := G₁.toSimpleGraphInclusive
  have hconn₁ : H₁.Connected := hsc₁.connected_toSimpleGraphInclusive
  have hcut_ex : ∃ c : V, H₁.IsCutVertex c := by
    by_contra hall
    push Not at hall
    exact hnotbc ((isBiconnected_iff H₁).mpr ⟨hconn₁, hall⟩)
  obtain ⟨c, hc⟩ := hcut_ex
  have hnotpre : ¬ (H₁.induce ({c}ᶜ : Set V)).Preconnected :=
    (isCutVertex_iff_not_preconnected hconn₁).mp hc
  have hex_pair : ∃ a b : ({c}ᶜ : Set V), ¬ (H₁.induce ({c}ᶜ : Set V)).Reachable a b := by
    by_contra hall
    push Not at hall
    exact hnotpre hall
  obtain ⟨a, b, hab⟩ := hex_pair
  let S : Set ({c}ᶜ : Set V) := { x | (H₁.induce ({c}ᶜ : Set V)).Reachable a x }
  have haS : a ∈ S := SimpleGraph.Reachable.refl a
  have hbS : b ∉ S := hab
  have hpreG : (H.induce ({c}ᶜ : Set V)).Preconnected := by
    by_contra hnot
    exact hG.isBiconnected.not_isCutVertex c
      ((isCutVertex_iff_not_preconnected hG.isBiconnected.connected).mpr hnot)
  obtain ⟨p⟩ := hpreG a b
  obtain ⟨d, -, hdS, hdnS⟩ := p.exists_boundary_dart S haS hbS
  have hadjG : H.Adj d.fst.1 d.snd.1 := SimpleGraph.induce_adj.mp d.adj
  have hnotAdj₁ : ¬ H₁.Adj d.fst.1 d.snd.1 := by
    intro hadj₁
    apply hdnS
    exact hdS.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr hadj₁))
  have hnotSame : ¬ ∃ B : Set V, IsStronglyBiconnectedComponent G₁ B ∧
      d.fst.1 ∈ B ∧ d.snd.1 ∈ B := by
    rintro ⟨B, hB, h1B, h2B⟩
    have hBlk : H₁.IsBlock B :=
      (isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected hsc₁ B).mp hB
    obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_forall_mem_support_mem_and_ne
      hBlk.connected hBlk.not_isCutVertex h1B h2B d.fst.2 d.snd.2
    have hreach : (H₁.induce ({c}ᶜ : Set V)).Reachable d.fst d.snd :=
      SimpleGraph.reachable_induce_iff.mpr ⟨q, fun y hy ↦ (hq y hy).2⟩
    exact hdnS (hdS.trans hreach)
  rcases hadjG.2 with hdir | hrev
  · refine ⟨d.fst.1, d.snd.1, hdir, fun h1 ↦ hnotAdj₁ ⟨hadjG.1, Or.inl h1⟩, hnotSame⟩
  · refine ⟨d.snd.1, d.fst.1, hrev, fun h1 ↦ hnotAdj₁ ⟨hadjG.1, Or.inr h1⟩, ?_⟩
    rintro ⟨B, hB, h2B, h1B⟩
    exact hnotSame ⟨B, hB, h1B, h2B⟩

end BlockCountAndLemma21

section BBridgeCountBound

variable {V : Type u}

/-- If `G` is biconnected and deleting edge `s(u, v)` leaves `u` and `v` reachable in `G'` and
still reachable after deleting any vertex `c ∉ {u, v}`, then `G'` is biconnected. -/
private theorem isBiconnected_deleteEdge_of_two_avoiding {G : SimpleGraph V}
    (hbc : IsBiconnected G) {u v : V}
    (huv : (G.deleteEdges {s(u, v)}).Reachable u v)
    (havoid : ∀ c : V, (hcu : c ≠ u) → (hcv : c ≠ v) →
      ((G.deleteEdges {s(u, v)}).induce ({c}ᶜ : Set V)).Reachable
        ⟨u, by simp [hcu.symm]⟩ ⟨v, by simp [hcv.symm]⟩) :
    IsBiconnected (G.deleteEdges {s(u, v)}) := by
  have : Nonempty V := hbc.connected.nonempty
  let G' := G.deleteEdges {s(u, v)}
  have hconn : G'.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hbc.connected x y
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      by_cases he : s(a, b) = s(u, v)
      · have hreach_ab : G'.Reachable a b := by
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv
          · exact huv.symm
        exact hreach_ab.trans ih
      · exact (SimpleGraph.Adj.reachable
          (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by rw [Set.mem_singleton_iff]; exact he⟩)).trans ih
  rw [isBiconnected_iff]
  refine ⟨hconn, fun c hc ↦ ?_⟩
  have hnotpre := (isCutVertex_iff_not_preconnected hconn).mp hc
  apply hnotpre
  have hpreG : (G.induce ({c}ᶜ : Set V)).Preconnected := by
    by_contra hnot
    exact hbc.not_isCutVertex c ((isCutVertex_iff_not_preconnected hbc.connected).mpr hnot)
  intro x y
  obtain ⟨p⟩ := hpreG x y
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b d hab _ ih =>
    have habG : G.Adj a.1 b.1 := SimpleGraph.induce_adj.mp hab
    by_cases he : s(a.1, b.1) = s(u, v)
    · have hreach_ab : (G'.induce ({c}ᶜ : Set V)).Reachable a b := by
        rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hcu : c ≠ u := fun h ↦ a.2 (by simp [ha, h])
          have hcv : c ≠ v := fun h ↦ b.2 (by simp [hb, h])
          have ha' : a = ⟨u, by simp [hcu.symm]⟩ := Subtype.ext ha
          have hb' : b = ⟨v, by simp [hcv.symm]⟩ := Subtype.ext hb
          rw [ha', hb']
          exact havoid c hcu hcv
        · have hcu : c ≠ u := fun h ↦ b.2 (by simp [hb, h])
          have hcv : c ≠ v := fun h ↦ a.2 (by simp [ha, h])
          have ha' : a = ⟨v, by simp [hcv.symm]⟩ := Subtype.ext ha
          have hb' : b = ⟨u, by simp [hcu.symm]⟩ := Subtype.ext hb
          rw [ha', hb']
          exact (havoid c hcu hcv).symm
      exact hreach_ab.trans ih
    · have habG' : (G'.induce ({c}ᶜ : Set V)).Adj a b :=
        SimpleGraph.induce_adj.mpr
          (SimpleGraph.deleteEdges_adj.mpr ⟨habG, by rw [Set.mem_singleton_iff]; exact he⟩)
      exact (SimpleGraph.Adj.reachable habG').trans ih

/-- Convert a list chain in a simple graph into a walk whose support equals the list. -/
private theorem exists_walk_support_eq_of_isChain {G : SimpleGraph V} :
    ∀ {l : List V} {x y : V},
      l.IsChain G.Adj → l.head? = some x → l.getLast? = some y →
      ∃ q : G.Walk x y, q.support = l
  | [], _, _, _, hhead, _ => by simp at hhead
  | [a], x, y, _, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: rest, x, y, hchain, hhead, hlast => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.isChain_cons_cons] at hchain
    have hlast' : (b :: rest).getLast? = some y := by simpa using hlast
    obtain ⟨q, hq⟩ := exists_walk_support_eq_of_isChain hchain.2 rfl hlast'
    exact ⟨SimpleGraph.Walk.cons hchain.1 q, by simp [hq]⟩

/-- The subgraph of critical edges of a biconnected graph `G` (edges whose deletion destroys
biconnectedness). -/
private def criticalEdgeGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ IsBiconnected (G.deleteEdges {s(u, v)})
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by simpa [Sym2.eq_swap] using h2⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ G.loopless.irrefl _ h1⟩

/-- Helper: every adjacent pair in a `G.Adj`-chain avoids a forbidden edge `s(u, v)` when no
consecutive indices match `s(u, v)`. -/
private theorem isChain_deleteEdge_of_isChain {G : SimpleGraph V} {u v : V} :
    ∀ {l : List V}, l.IsChain G.Adj →
      (∀ i (hi : i + 1 < l.length), s(l[i], l[i + 1]) ≠ s(u, v)) →
      l.IsChain (G.deleteEdges {s(u, v)}).Adj
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: rest, hchain, hno => by
    rw [List.isChain_cons_cons] at hchain ⊢
    refine ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hchain.1, ?_⟩,
      isChain_deleteEdge_of_isChain hchain.2 ?_⟩
    · rw [Set.mem_singleton_iff]
      exact hno 0 (by simp)
    · intro i hi
      exact hno (i + 1) (by simpa using Nat.succ_lt_succ hi)

/-- Pósa's chordless-cycle degree lemma specialized to `criticalEdgeGraph G`: every nonempty finite
vertex subset `S` contains a vertex with at most `2` critical-edge neighbors inside `S`. -/
private theorem exists_mem_card_critical_neighbors_le_two [Finite V]
    {G : SimpleGraph V} [DecidableRel (criticalEdgeGraph G).Adj]
    (hbc : IsBiconnected G) (S : Finset V) (hS : S.Nonempty) :
    ∃ x ∈ S, (S.filter fun y ↦ (criticalEdgeGraph G).Adj x y).card ≤ 2 := by
  classical
  let _ := Fintype.ofFinite V
  let F := criticalEdgeGraph G
  let Good (l : List V) : Prop := l.Nodup ∧ l.IsChain F.Adj ∧ l ≠ [] ∧ ∀ z ∈ l, z ∈ S
  have hex_len : ∃ k : ℕ, ∃ l : List V, Good l ∧ l.length = k := by
    obtain ⟨s₀, hs₀⟩ := hS
    refine ⟨1, [s₀], ⟨by simp, by simp, by simp, fun z hz ↦ ?_⟩, rfl⟩
    rw [List.mem_singleton] at hz
    exact hz ▸ hs₀
  have hbdd : ∀ k : ℕ, (∃ l : List V, Good l ∧ l.length = k) → k ≤ S.card := by
    rintro k ⟨l, ⟨hnodup, _, _, hsub⟩, rfl⟩
    have hcard : l.toFinset.card ≤ S.card :=
      Finset.card_le_card fun z hz ↦ hsub z (List.mem_toFinset.mp hz)
    rwa [List.toFinset_card_of_nodup hnodup] at hcard
  let Lset : Finset ℕ := (Finset.range (S.card + 1)).filter fun k ↦
    ∃ l : List V, Good l ∧ l.length = k
  have hLne : Lset.Nonempty := by
    obtain ⟨k, l, hl, rfl⟩ := hex_len
    exact ⟨l.length, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd _ ⟨l, hl, rfl⟩)), l, hl, rfl⟩⟩
  obtain ⟨kmax, hkmax_mem, hkmax⟩ := Lset.exists_max_image id hLne
  obtain ⟨l, ⟨hnodup, hchain, hne, hsub⟩, hlen⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hmax_len : ∀ l' : List V, Good l' → l'.length ≤ l.length := by
    intro l' hl'
    have hmem : l'.length ∈ Lset := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd _ ⟨l', hl', rfl⟩)), l', hl', rfl⟩
    have hle := hkmax l'.length hmem
    simpa [hlen] using hle
  cases hl_eq : l with
  | nil => exact (hne hl_eq).elim
  | cons x rest =>
    subst hl_eq
    have hxS : x ∈ S := hsub x List.mem_cons_self
    refine ⟨x, hxS, ?_⟩
    by_contra hgt
    push Not at hgt
    let N : Finset V := S.filter fun y ↦ F.Adj x y
    have hNgt : 2 < N.card := hgt
    have hN_in_rest : ∀ y ∈ N, y ∈ rest := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hxy⟩
      have hyx : y ≠ x := hxy.ne'
      by_contra hnot
      have hnotl : y ∉ x :: rest := by
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hyx rfl
        · exact hnot hmem'
      have hgood : Good (y :: x :: rest) := by
        refine ⟨List.nodup_cons.mpr ⟨hnotl, hnodup⟩,
          List.isChain_cons_cons.mpr ⟨hxy.symm, hchain⟩, List.cons_ne_nil _ _, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hyS
        · exact hsub z hz'
      have hle := hmax_len (y :: x :: rest) hgood
      simp at hle
    let idxFinset : Finset (Fin rest.length) :=
      Finset.univ.filter fun i : Fin rest.length ↦ rest[i.1] ∈ N
    have hidx_card : N.card ≤ idxFinset.card := by
      refine Finset.card_le_card_of_injOn (fun y ↦
        if h : y ∈ rest then ⟨rest.idxOf y, List.idxOf_lt_length_of_mem h⟩
        else ⟨0, by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
          exact List.length_pos_of_mem (hN_in_rest z hz)⟩) ?_ ?_
      · intro y hy
        have hyr : y ∈ rest := hN_in_rest y hy
        simp only [hyr, dite_true, idxFinset, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_univ, true_and, List.getElem_idxOf]
        exact hy
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : y₁ ∈ rest := hN_in_rest y₁ hy₁
        have h2 : y₂ ∈ rest := hN_in_rest y₂ hy₂
        simp only [h1, h2, dite_true, Fin.mk.injEq] at heq
        have := congrArg (fun k ↦ rest[k]?) heq
        simpa [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h1),
          List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h2)] using this
    have hidx_ge3 : 3 ≤ idxFinset.card := by omega
    obtain ⟨i₁, hi₁, hmin₁⟩ := idxFinset.exists_min_image (fun i : Fin rest.length ↦ i.1)
      (Finset.card_pos.mp (by omega))
    let idx2 := idxFinset.erase i₁
    have hidx2_ge2 : 2 ≤ idx2.card := by
      rw [Finset.card_erase_of_mem hi₁]
      omega
    obtain ⟨i₂, hi₂, hmin₂⟩ := idx2.exists_min_image (fun i : Fin rest.length ↦ i.1)
      (Finset.card_pos.mp (by omega))
    let idx3 := idx2.erase i₂
    have hidx3_ge1 : 1 ≤ idx3.card := by
      rw [Finset.card_erase_of_mem hi₂]
      omega
    obtain ⟨i₃, hi₃⟩ := Finset.card_pos.mp hidx3_ge1
    have hi₁_lt_i₂ : i₁.1 < i₂.1 := by
      have hmem2 : i₂ ∈ idxFinset := Finset.mem_of_mem_erase hi₂
      have hne12 : i₂ ≠ i₁ := Finset.ne_of_mem_erase hi₂
      have hle : i₁.1 ≤ i₂.1 := hmin₁ i₂ hmem2
      exact lt_of_le_of_ne hle fun h ↦ hne12 (Fin.ext h.symm)
    have hi₂_lt_i₃ : i₂.1 < i₃.1 := by
      have hmem3 : i₃ ∈ idx2 := Finset.mem_of_mem_erase hi₃
      have hne23 : i₃ ≠ i₂ := Finset.ne_of_mem_erase hi₃
      have hle : i₂.1 ≤ i₃.1 := hmin₂ i₃ hmem3
      exact lt_of_le_of_ne hle fun h ↦ hne23 (Fin.ext h.symm)
    have hi₂_mem : rest[i₂.1] ∈ N := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi₂)).2
    have hi₃_mem : rest[i₃.1] ∈ N :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃))).2
    let v : V := rest[i₂.1]
    let w : V := rest[i₃.1]
    have hFxv : F.Adj x v := (Finset.mem_filter.mp hi₂_mem).2
    have hFxw : F.Adj x w := (Finset.mem_filter.mp hi₃_mem).2
    let L : List V := x :: rest
    have hL_nodup : L.Nodup := hnodup
    have hL_chainG : L.IsChain G.Adj := hchain.imp fun _ _ h ↦ h.1
    have hj₂ : i₂.1 + 1 < L.length := by simp [L]
    have hj₃ : i₃.1 + 1 < L.length := by simp [L]
    have hL0 : L[0] = x := rfl
    have hLj₂ : L[i₂.1 + 1] = v := rfl
    have hLj₃ : L[i₃.1 + 1] = w := rfl
    let G' := G.deleteEdges {s(x, v)}
    let L₁ : List V := L.take (i₂.1 + 2)
    have hL₁_len : L₁.length = i₂.1 + 2 := by
      simp [L₁, Nat.min_eq_left (Nat.succ_le_of_lt hj₂)]
    have hL₁_chain : L₁.IsChain G'.Adj := by
      apply isChain_deleteEdge_of_isChain (hL_chainG.take _)
      intro k hk heq
      rw [hL₁_len] at hk
      have hk1 : k < L.length := by omega
      have hk2 : k + 1 < L.length := by omega
      have hget1 : L₁[k] = L[k] := List.getElem_take
      have hget2 : L₁[k + 1] = L[k + 1] := List.getElem_take
      rw [hget1, hget2] at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hk0 : k = 0 := (List.Nodup.getElem_inj_iff hL_nodup).mp (ha.trans hL0.symm)
        have hk1j : k + 1 = i₂.1 + 1 :=
          (List.Nodup.getElem_inj_iff hL_nodup).mp (hb.trans hLj₂.symm)
        omega
      · have hk10 : k + 1 = 0 := (List.Nodup.getElem_inj_iff hL_nodup).mp (hb.trans hL0.symm)
        omega
    have hL₁_head : L₁.head? = some x := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp [L₁, L]
    have hL₁_last : L₁.getLast? = some v := by
      rw [List.getLast?_eq_getElem?, hL₁_len]
      simp [L₁, List.getElem?_eq_getElem (by omega : i₂.1 + 1 < L₁.length), hLj₂]
    obtain ⟨q₁, hq₁⟩ := exists_walk_support_eq_of_isChain hL₁_chain hL₁_head hL₁_last
    let M : List V := (L.drop (i₂.1 + 1)).take (i₃.1 - i₂.1 + 1)
    have hM_len : M.length = i₃.1 - i₂.1 + 1 := by
      simp only [M, List.length_take, List.length_drop]
      omega
    have hM_get : ∀ (k : ℕ) (hk : k < M.length), M[k] = L[i₂.1 + 1 + k]'(by omega) := by
      intro k hk
      simp [M, List.getElem_take, List.getElem_drop]
    have hM_chainG : M.IsChain G.Adj := (hL_chainG.drop _).take _
    have hM_chainG' : M.IsChain G'.Adj := by
      apply isChain_deleteEdge_of_isChain hM_chainG
      intro k hk heq
      rw [hM_get k (by omega), hM_get (k + 1) hk] at heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · have := (List.Nodup.getElem_inj_iff hL_nodup).mp (ha.trans hL0.symm)
        omega
      · have := (List.Nodup.getElem_inj_iff hL_nodup).mp (hb.trans hL0.symm)
        omega
    have hMrev_chain : M.reverse.IsChain G'.Adj := by
      rw [List.isChain_reverse]
      exact hM_chainG'.imp fun _ _ h ↦ h.symm
    have hMrev_head : M.reverse.head? = some w := by
      rw [List.head?_reverse, List.getLast?_eq_getElem?, hM_len]
      have hsub_eq : i₃.1 - i₂.1 + 1 - 1 = i₃.1 - i₂.1 := by omega
      rw [hsub_eq]
      have hlt : i₃.1 - i₂.1 < M.length := by omega
      rw [List.getElem?_eq_getElem hlt, hM_get (i₃.1 - i₂.1) hlt]
      have hidx : i₂.1 + 1 + (i₃.1 - i₂.1) = i₃.1 + 1 := by omega
      simp [hidx, hLj₃]
    have hMrev_last : M.reverse.getLast? = some v := by
      rw [List.getLast?_reverse, List.head?_eq_getElem?]
      have hlt : 0 < M.length := by omega
      rw [List.getElem?_eq_getElem hlt, hM_get 0 hlt]
      simp [hLj₂]
    have hG'xw : G'.Adj x w := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hFxw.1, ?_⟩
      rw [Set.mem_singleton_iff]
      intro heq
      have hvw : v = w := by
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2.symm
        · exact (hFxw.1.ne h2.symm).elim
      have := (List.Nodup.getElem_inj_iff hL_nodup).mp (hLj₂.trans (hvw.trans hLj₃.symm))
      omega
    obtain ⟨q₂_tail, hq₂_tail⟩ :=
      exists_walk_support_eq_of_isChain hMrev_chain hMrev_head hMrev_last
    let q₂ : G'.Walk x v := SimpleGraph.Walk.cons hG'xw q₂_tail
    have hdisj : ∀ c : V, c ≠ x → c ≠ v → c ∉ q₁.support ∨ c ∉ q₂.support := by
      intro c hcx hcv
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hc1, hc2⟩
      rw [hq₁] at hc1
      have hc2' : c ∈ M := by
        change c ∈ x :: q₂_tail.support at hc2
        rw [List.mem_cons] at hc2
        have hcMrev : c ∈ M.reverse := by
          rw [← hq₂_tail]
          exact hc2.resolve_left hcx
        exact List.mem_reverse.mp hcMrev
      obtain ⟨k₁, hk₁, hck₁⟩ := List.getElem_of_mem hc1
      obtain ⟨k₂, hk₂, hck₂⟩ := List.getElem_of_mem hc2'
      rw [hL₁_len] at hk₁
      have h1 : L[k₁]'(by omega) = c := by simpa [L₁, List.getElem_take] using hck₁
      have h2 : L[i₂.1 + 1 + k₂]'(by omega) = c := by simpa [hM_get k₂ hk₂] using hck₂
      have heq_idx : k₁ = i₂.1 + 1 + k₂ :=
        (List.Nodup.getElem_inj_iff hL_nodup).mp (h1.trans h2.symm)
      have hk₂0 : k₂ = 0 := by omega
      have hcv_eq : c = v := by
        rw [← h2]
        simp only [hk₂0, add_zero, hLj₂]
      exact hcv hcv_eq
    have hbc' : IsBiconnected (G.deleteEdges {s(x, v)}) := by
      refine isBiconnected_deleteEdge_of_two_avoiding hbc ⟨q₁⟩ fun c hcx hcv ↦ ?_
      rcases hdisj c hcx hcv with hc1 | hc2
      · exact SimpleGraph.reachable_induce_iff.mpr ⟨q₁, fun z hz hzc ↦ hc1 (hzc ▸ hz)⟩
      · exact SimpleGraph.reachable_induce_iff.mpr ⟨q₂, fun z hz hzc ↦ hc2 (hzc ▸ hz)⟩
    exact hFxv.2 hbc'

/-- Edge-count bound on `criticalEdgeGraph G` restricted to any subset `S` with `2 ≤ S.card`. -/
private theorem card_criticalEdges_in_finset_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype (criticalEdgeGraph G).edgeSet]
    (hbc : IsBiconnected G) :
    ∀ (k : ℕ) (S : Finset V), S.card = k → 2 ≤ k →
      ((criticalEdgeGraph G).edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ S).card ≤ 2 * k - 3 := by
  classical
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ m ih =>
    intro S hcard hm
    let F := criticalEdgeGraph G
    by_cases hm2 : m + 1 = 2
    · have hS2 : S.card = 2 := hcard.trans hm2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2
      have hsub : (F.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ ({a, b} : Finset V)) ⊆ {s(a, b)} := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heF, heS⟩
        rw [SimpleGraph.mem_edgeFinset] at heF
        induction e with
        | h u w =>
          rw [SimpleGraph.mem_edgeSet] at heF
          have hu : u = a ∨ u = b := by simpa using heS u (by simp)
          have hw : w = a ∨ w = b := by simpa using heS w (by simp)
          simp only [Finset.mem_singleton]
          rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
          · exact (F.irrefl heF).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (F.irrefl heF).elim
      calc (F.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ ({a, b} : Finset V)).card
          ≤ ({s(a, b)} : Finset (Sym2 V)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ ≤ 2 * (m + 1) - 3 := by omega
    · have hm_ge2 : 2 ≤ m := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxS, hxdeg⟩ := exists_mem_card_critical_neighbors_le_two hbc S hSne
      let S' := S.erase x
      have hS'_card : S'.card = m := by
        rw [Finset.card_erase_of_mem hxS, hcard]
        omega
      have hih := ih S' hS'_card hm_ge2
      let E_all := F.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ S
      let E_old := F.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ S'
      let E_inc := (S.filter fun y ↦ F.Adj x y).image fun y ↦ s(x, y)
      have hsub : E_all ⊆ E_old ∪ E_inc := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heF, heS⟩
        by_cases hx : x ∈ e
        · apply Finset.mem_union_right
          rw [SimpleGraph.mem_edgeFinset] at heF
          induction e with
          | h u w =>
            rw [SimpleGraph.mem_edgeSet] at heF
            simp only [Sym2.mem_iff] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr
                ⟨w, Finset.mem_filter.mpr ⟨heS w (by simp), heF⟩, rfl⟩
            · exact Finset.mem_image.mpr
                ⟨u, Finset.mem_filter.mpr ⟨heS u (by simp), heF.symm⟩, Sym2.eq_swap⟩
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨heF, fun z hz ↦ ?_⟩
          exact Finset.mem_erase.mpr ⟨fun hzx ↦ hx (hzx ▸ hz), heS z hz⟩
      have hinc_le : E_inc.card ≤ 2 := (Finset.card_image_le).trans hxdeg
      have hle : E_all.card ≤ E_old.card + E_inc.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      change E_all.card ≤ 2 * (m + 1) - 3
      change E_old.card ≤ 2 * m - 3 at hih
      omega

/-- Every biconnected finite simple graph on `n ≥ 2` vertices has at most `2 * n - 3` critical
edges (edges whose deletion destroys biconnectedness). -/
theorem card_criticalEdges_le [Fintype V] {G : SimpleGraph V} (hbc : IsBiconnected G)
    (hcard : 2 ≤ Fintype.card V) :
    Set.ncard { e : Sym2 V | e ∈ G.edgeSet ∧ ¬ IsBiconnected (G.deleteEdges {e}) } ≤
      2 * Fintype.card V - 3 := by
  classical
  let F := criticalEdgeGraph G
  have h1 := card_criticalEdges_in_finset_le hbc (Fintype.card V) Finset.univ Finset.card_univ hcard
  have hfilt : (F.edgeFinset.filter fun e ↦ ∀ z ∈ e, z ∈ (Finset.univ : Finset V)) =
      F.edgeFinset := by
    ext e
    simp
  rw [hfilt] at h1
  have hset : { e : Sym2 V | e ∈ G.edgeSet ∧ ¬ IsBiconnected (G.deleteEdges {e}) } =
      (F.edgeFinset : Set (Sym2 V)) := by
    ext e
    induction e with
    | h u v =>
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Set.mem_ofPred_eq]
      rfl
  rw [hset, Set.ncard_coe_finset]
  exact h1

/-- **Upper bound on b-bridges**: Every strongly biconnected `2`-edge-connected finite digraph on
`n ≥ 3` vertices has at most `2 * n - 3` b-bridges. -/
theorem bBridgeCount_le_two_mul_card_sub_three [Fintype V] {D : Digraph V}
    (hsb : IsStronglyBiconnected D) (h2ec : IsTwoEdgeConnected D)
    (hcard : 3 ≤ Fintype.card V) :
    bBridgeCount D ≤ 2 * Fintype.card V - 3 := by
  classical
  let G := D.toSimpleGraphInclusive
  let Bset : Finset (V × V) := Finset.univ.filter fun e ↦ IsBBridge D e
  let Cset : Finset (Sym2 V) :=
    Finset.univ.filter fun e ↦ e ∈ G.edgeSet ∧ ¬ IsBiconnected (G.deleteEdges {e})
  have hBcard : bBridgeCount D = Bset.card := by
    rw [bBridgeCount_eq_ncard, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [Bset]
  have hCcard : Cset.card ≤ 2 * Fintype.card V - 3 := by
    have h := card_criticalEdges_le hsb.isBiconnected (by omega : 2 ≤ Fintype.card V)
    rw [← Set.ncard_coe_finset (s := Cset)]
    convert h using 2
    ext e
    simp only [Cset, G, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
  have hno_rev : ∀ e ∈ Bset, e.1 ≠ e.2 ∧ ¬ D.Adj e.2 e.1 ∧
      (deleteEdge D e).toSimpleGraphInclusive = G.deleteEdges {s(e.1, e.2)} := by
    intro ⟨u, v⟩ he
    have hbb : IsBBridge D (u, v) := (Finset.mem_filter.mp he).2
    have huv : D.Adj u v := hbb.adj
    have hnot_sb : ¬ IsStronglyBiconnected (deleteEdge D (u, v)) := hbb.not_isStronglyBiconnected
    have hsc_del : IsStronglyConnected (deleteEdge D (u, v)) :=
      ((isTwoEdgeConnected_iff D).mp h2ec).2 (u, v) huv
    have hne : u ≠ v := by
      intro heq
      subst heq
      apply hnot_sb
      rw [isStronglyBiconnected_iff]
      refine ⟨hsc_del, ?_⟩
      have hsame : (deleteEdge D (u, u)).toSimpleGraphInclusive = G := by
        ext a b
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, deleteEdge_adj, G]
        constructor
        · rintro ⟨hab, ⟨h1, _⟩ | ⟨h2, _⟩⟩
          · exact ⟨hab, Or.inl h1⟩
          · exact ⟨hab, Or.inr h2⟩
        · rintro ⟨hab, h1 | h2⟩
          · exact ⟨hab, Or.inl ⟨h1,
              fun hp ↦ hab ((Prod.mk.inj hp).1.trans (Prod.mk.inj hp).2.symm)⟩⟩
          · exact ⟨hab, Or.inr ⟨h2,
              fun hp ↦ hab ((Prod.mk.inj hp).2.trans (Prod.mk.inj hp).1.symm)⟩⟩
      rw [hsame]
      exact hsb.isBiconnected
    have hnot_rev : ¬ D.Adj v u := by
      intro hvu
      apply hnot_sb
      rw [isStronglyBiconnected_iff]
      refine ⟨hsc_del, ?_⟩
      have hsame : (deleteEdge D (u, v)).toSimpleGraphInclusive = G := by
        ext a b
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, deleteEdge_adj, G]
        constructor
        · rintro ⟨hab, ⟨h1, _⟩ | ⟨h2, _⟩⟩
          · exact ⟨hab, Or.inl h1⟩
          · exact ⟨hab, Or.inr h2⟩
        · rintro ⟨hab, h1 | h2⟩
          · by_cases hp : (a, b) = (u, v)
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
              exact ⟨hab, Or.inr ⟨hvu, fun hp' ↦ hne (Prod.mk.inj hp').1.symm⟩⟩
            · exact ⟨hab, Or.inl ⟨h1, hp⟩⟩
          · by_cases hp : (b, a) = (u, v)
            · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
              exact ⟨hab, Or.inl ⟨hvu, fun hp' ↦ hne (Prod.mk.inj hp').1.symm⟩⟩
            · exact ⟨hab, Or.inr ⟨h2, hp⟩⟩
      rw [hsame]
      exact hsb.isBiconnected
    refine ⟨hne, hnot_rev, ?_⟩
    ext a b
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, deleteEdge_adj,
      SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, G]
    constructor
    · rintro ⟨hab, ⟨h1, h1ne⟩ | ⟨h2, h2ne⟩⟩
      · refine ⟨⟨hab, Or.inl h1⟩, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1ne rfl
        · exact hnot_rev h1
      · refine ⟨⟨hab, Or.inr h2⟩, fun heq ↦ ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnot_rev h2
        · exact h2ne rfl
    · rintro ⟨⟨hab, h1 | h2⟩, hne_sym⟩
      · exact ⟨hab, Or.inl ⟨h1, fun hp ↦ hne_sym (by rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rfl)⟩⟩
      · exact ⟨hab, Or.inr ⟨h2, fun hp ↦
          hne_sym (by rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; exact Sym2.eq_swap)⟩⟩
  have hle : Bset.card ≤ Cset.card := by
    refine Finset.card_le_card_of_injOn (fun e : V × V ↦ s(e.1, e.2)) ?_ ?_
    · intro e he
      obtain ⟨hne, _, hgraph⟩ := hno_rev e he
      have hbb : IsBBridge D e := (Finset.mem_filter.mp he).2
      have hsc_del : IsStronglyConnected (deleteEdge D e) :=
        ((isTwoEdgeConnected_iff D).mp h2ec).2 e hbb.adj
      simp only [Finset.mem_coe, Cset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨hne, Or.inl hbb.adj⟩, fun hbc_del ↦ hbb.not_isStronglyBiconnected
        ((isStronglyBiconnected_iff _).mpr ⟨hsc_del, hgraph ▸ hbc_del⟩)⟩
    · intro e₁ he₁ e₂ he₂ heq
      obtain ⟨_, hnot_rev₁, _⟩ := hno_rev e₁ he₁
      have hadj₂ : D.Adj e₂.1 e₂.2 := (Finset.mem_filter.mp he₂).2.adj
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        apply hnot_rev₁
        rw [h1, h2]
        exact hadj₂
  rw [hBcard]
  exact hle.trans hCcard

end BBridgeCountBound

end Papers.arxiv_2207_03401

