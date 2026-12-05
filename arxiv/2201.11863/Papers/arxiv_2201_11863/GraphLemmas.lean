module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, Bhumika Mittal, Haran Mouli,
   Eric Tang, "On the existence of balanced generalized de Bruijn sequences", arXiv:2201.11863,
   https://arxiv.org/abs/2201.11863, DOI: https://doi.org/10.1016/j.disc.2023.113487. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11863.Defs

/-!
# Graph-Theoretic Lemmas for Balanced Generalized de Bruijn Sequences

This module establishes the graph-theoretic lemmas for binary de Bruijn digraphs
`deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`), directed circuits, simple cycles, and spanning
subgraphs used in the constructive existence proof for balanced and almost-balanced generalized
de Bruijn sequences:

1. **Degrees, arc counts, and Eulerian circuits**: uniform indegree and
   outdegree `2`, total arc count `2 ^ l`, degree balance, and existence of an Eulerian circuit.
2. **Edge coloring and color-balanced graph**: every vertex has out-neighbors
   of complementary terminal bits (one red `0` and one blue `1`), both in-edges of any vertex share
   its terminal bit (giving equal terminal bits on line-graph lifts), and `deBruijnDigraph` itself
   has `2 ^ (l - 1)` red and `2 ^ (l - 1)` blue arcs.
3. **Subgraph–circuit and simple-cycle bridges**: `Digraph.ofCyclePairs`, translating between
   circuits/simple cycles and subgraphs (arc count, vertex degrees, balance, red/blue arc counts,
   and degree `≤ 1` for simple cycles), and
   `Digraph.exists_circuit_of_isBalanced_of_active_reachable` realizing any nonempty balanced
   weakly-connected-on-active-vertices subgraph as a directed circuit of matching length and
   red/blue counts.
4. **Circuits and generalized de Bruijn sequences**: canonical bijections
   `circuitEquivGenDeBruijnSeqOne`, `balancedCircuitEquivBalancedGenDeBruijnSeq`, and
   `almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq` matching red/blue counts with `0`/`1`
   bit counts.
5. **Line-graph lifting**: `Cycle.liftCircuit` and `Cycle.liftCircuit_spec`
   lifting circuits in `deBruijnDigraph (Fin 2) (l - 1)` to simple cycles of equal length and
   red/blue counts in `deBruijnDigraph (Fin 2) l`, yielding
   `exists_balancedCycle_of_balancedCircuit` and
   `exists_almostBalancedCycle_of_almostBalancedCircuit`.

## Main declarations

* `deBruijnGraph_outDegree_eq_two`, `deBruijnGraph_inDegree_eq_two`, `deBruijnGraph_arcCount_eq`,
  `deBruijnGraph_isBalanced`, `deBruijnGraph_hasEulerianCircuit`.
* `deBruijnGraph_outNeighbor_lastBit_ne`, `deBruijnGraph_red_blue_out_edges`,
  `deBruijnGraph_in_edges_same_color`, `deBruijnGraph_redArcCount_eq`,
  `deBruijnGraph_blueArcCount_eq`, `deBruijnGraph_isColorBalancedSubgraph`.
* `Digraph.ofCyclePairs`, `Digraph.ofCyclePairs_le_of_chain`,
  `Digraph.arcCount_ofCyclePairs_of_nodup`, `Digraph.outDegree_ofCyclePairs_of_nodup`,
  `Digraph.inDegree_ofCyclePairs_of_nodup`, `Digraph.isBalanced_ofCyclePairs_of_nodup`,
  `Digraph.redArcCount_ofCyclePairs`, `Digraph.blueArcCount_ofCyclePairs`,
  `Digraph.outDegree_ofCyclePairs_le_one`, `Digraph.inDegree_ofCyclePairs_le_one`,
  `Digraph.exists_circuit_of_isBalanced_of_active_reachable`.
* `circuitEquivGenDeBruijnSeqOne`, `balancedCircuitEquivBalancedGenDeBruijnSeq`,
  `almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq`.
* `Cycle.liftCircuit`, `Cycle.liftCircuit_spec`, `exists_balancedCycle_of_balancedCircuit`,
  `exists_almostBalancedCycle_of_almostBalancedCircuit`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2201.11863v1`, Section 2,
lines 134–196):

* : `deBruijnGraph_outDegree_eq_two`, `deBruijnGraph_inDegree_eq_two`,
  `deBruijnGraph_arcCount_eq`.
* Unlabelled Eulerian lemma (lines 144–152): `deBruijnGraph_isBalanced`,
  `deBruijnGraph_hasEulerianCircuit`.
* : `deBruijnGraph_outNeighbor_lastBit_ne`, `deBruijnGraph_red_blue_out_edges`,
  `deBruijnGraph_in_edges_same_color`.
* Balanced-graph remark (line 173): `deBruijnGraph_redArcCount_eq`,
  `deBruijnGraph_blueArcCount_eq`, `deBruijnGraph_isColorBalancedSubgraph`.
* : `circuitEquivGenDeBruijnSeqOne`,
  `balancedCircuitEquivBalancedGenDeBruijnSeq`,
  `almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq`.
* : `Cycle.liftCircuit`, `Cycle.liftCircuit_spec`,
  `exists_balancedCycle_of_balancedCircuit`, `exists_almostBalancedCycle_of_almostBalancedCircuit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_11863

open _root_.Digraph

/-! ### Degrees, arc count, and Eulerian property of binary de Bruijn digraphs -/

section DeBruijnGraphBasics

/-- Every vertex in `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) has outdegree `2`. -/
theorem deBruijnGraph_outDegree_eq_two {l : ℕ} (hl : 2 ≤ l)
    (v : DeBruijnVertex (Fin 2) (l - 1)) :
    (deBruijnDigraph (Fin 2) (l - 1)).outDegree v = 2 := by
  simpa using _root_.Digraph.outDegree_deBruijnDigraph (Fin 2) (by omega : 1 ≤ l - 1) v

/-- Every vertex in `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) has indegree `2`. -/
theorem deBruijnGraph_inDegree_eq_two {l : ℕ} (hl : 2 ≤ l)
    (v : DeBruijnVertex (Fin 2) (l - 1)) :
    (deBruijnDigraph (Fin 2) (l - 1)).inDegree v = 2 := by
  simpa using _root_.Digraph.inDegree_deBruijnDigraph (Fin 2) (by omega : 1 ≤ l - 1) v

/-- For `2 ≤ l`, `deBruijnDigraph (Fin 2) (l - 1)` has `2 ^ l` directed arcs. -/
theorem deBruijnGraph_arcCount_eq {l : ℕ} (hl : 2 ≤ l) :
    (deBruijnDigraph (Fin 2) (l - 1)).arcCount = 2 ^ l := by
  rw [_root_.Digraph.arcCount_deBruijnDigraph (α := Fin 2) (by omega : 1 ≤ l - 1),
    Fintype.card_fin, Nat.sub_add_cancel (by omega)]

/-- For `2 ≤ l`, `deBruijnDigraph (Fin 2) (l - 1)` is degree-balanced. -/
theorem deBruijnGraph_isBalanced {l : ℕ} (hl : 2 ≤ l) :
    (deBruijnDigraph (Fin 2) (l - 1)).IsBalanced :=
  _root_.Digraph.isBalanced_deBruijnDigraph (Fin 2) (by omega : 1 ≤ l - 1)

/-- For `2 ≤ l`, `deBruijnDigraph (Fin 2) (l - 1)` admits an Eulerian circuit. -/
theorem deBruijnGraph_hasEulerianCircuit {l : ℕ} (hl : 2 ≤ l) :
    (deBruijnDigraph (Fin 2) (l - 1)).HasEulerianCircuit :=
  _root_.Digraph.hasEulerianCircuit_deBruijnDigraph (Fin 2) (by omega : 1 ≤ l - 1)

end DeBruijnGraphBasics

/-! ### Red/blue edge coloring and color-balance of `deBruijnDigraph` -/

section RedBlueColoring

private lemma deBruijnOutNeighborEquiv_eq_lastBit {l : ℕ} (hl : 2 ≤ l)
    {v w : DeBruijnVertex (Fin 2) (l - 1)} (hw : DeBruijnAdj v w) :
    deBruijnOutNeighborEquiv (by omega : 1 ≤ l - 1) v ⟨w, hw⟩ =
      deBruijnVertexLastBit hl w := by
  rw [deBruijnOutNeighborEquiv_apply, deBruijnVertexLastBit_def]
  exact Option.some.inj (by
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, show l - 1 - 1 = l - 2 by omega])

private lemma finTwo_sub_and_ne {a b : Fin 2} (hne : a ≠ b) : b = 1 - a ∧ a ≠ b := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- Distinct out-neighbors `w₁ ≠ w₂` of `v` in `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) have
complementary, hence distinct, terminal bits. -/
theorem deBruijnGraph_outNeighbor_lastBit_ne {l : ℕ} (hl : 2 ≤ l)
    {v w₁ w₂ : DeBruijnVertex (Fin 2) (l - 1)}
    (hw₁ : (deBruijnDigraph (Fin 2) (l - 1)).Adj v w₁)
    (hw₂ : (deBruijnDigraph (Fin 2) (l - 1)).Adj v w₂)
    (hne : w₁ ≠ w₂) :
    deBruijnVertexLastBit hl w₂ = 1 - deBruijnVertexLastBit hl w₁ ∧
      deBruijnVertexLastBit hl w₁ ≠ deBruijnVertexLastBit hl w₂ := by
  have hadj₁ : DeBruijnAdj v w₁ := (deBruijnDigraph_adj v w₁).mp hw₁
  have hadj₂ : DeBruijnAdj v w₂ := (deBruijnDigraph_adj v w₂).mp hw₂
  have hsub_ne : (⟨w₁, hadj₁⟩ : {w // DeBruijnAdj v w}) ≠ ⟨w₂, hadj₂⟩ :=
    fun h ↦ hne (congrArg Subtype.val h)
  have hbit_ne :
      deBruijnOutNeighborEquiv (by omega : 1 ≤ l - 1) v ⟨w₁, hadj₁⟩ ≠
        deBruijnOutNeighborEquiv (by omega : 1 ≤ l - 1) v ⟨w₂, hadj₂⟩ :=
    (deBruijnOutNeighborEquiv (by omega : 1 ≤ l - 1) v).injective.ne hsub_ne
  rw [deBruijnOutNeighborEquiv_eq_lastBit hl hadj₁,
    deBruijnOutNeighborEquiv_eq_lastBit hl hadj₂] at hbit_ne
  exact finTwo_sub_and_ne hbit_ne

private lemma existsUnique_outNeighbor_lastBit {l : ℕ} (hl : 2 ≤ l)
    (v : DeBruijnVertex (Fin 2) (l - 1)) (c : Fin 2) :
    ∃! w, (deBruijnDigraph (Fin 2) (l - 1)).Adj v w ∧ deBruijnVertexLastBit hl w = c := by
  let e := deBruijnOutNeighborEquiv (by omega : 1 ≤ l - 1) v
  refine ⟨(e.symm c).1, ⟨(deBruijnDigraph_adj _ _).mpr (e.symm c).2, ?_⟩, ?_⟩
  · rw [← deBruijnOutNeighborEquiv_eq_lastBit hl (e.symm c).2]
    exact e.apply_symm_apply c
  · rintro w ⟨hadj, hbit⟩
    have hadj' : DeBruijnAdj v w := (deBruijnDigraph_adj v w).mp hadj
    have heq : e ⟨w, hadj'⟩ = c := by
      rw [deBruijnOutNeighborEquiv_eq_lastBit hl hadj', hbit]
    exact congrArg Subtype.val ((e.eq_symm_apply).mpr heq)

/-- Every vertex `v` in `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) has a unique red (`0`)
out-neighbor and a unique blue (`1`) out-neighbor. -/
theorem deBruijnGraph_red_blue_out_edges {l : ℕ} (hl : 2 ≤ l)
    (v : DeBruijnVertex (Fin 2) (l - 1)) :
    (∃! w, (deBruijnDigraph (Fin 2) (l - 1)).Adj v w ∧ deBruijnVertexLastBit hl w = 0) ∧
      (∃! w, (deBruijnDigraph (Fin 2) (l - 1)).Adj v w ∧ deBruijnVertexLastBit hl w = 1) :=
  ⟨existsUnique_outNeighbor_lastBit hl v 0, existsUnique_outNeighbor_lastBit hl v 1⟩

/-- Every vertex `v` in `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) has two distinct in-neighbors
whose incoming arcs share the same color `deBruijnVertexLastBit hl v`, and whose line-graph lifts
share the terminal bit `deBruijnVertexLastBit hl v`. -/
theorem deBruijnGraph_in_edges_same_color {l : ℕ} (hl : 2 ≤ l)
    (v : DeBruijnVertex (Fin 2) (l - 1)) :
    (∃ c : Fin 2, ∃ u₁ u₂ : DeBruijnVertex (Fin 2) (l - 1),
      u₁ ≠ u₂ ∧ (deBruijnDigraph (Fin 2) (l - 1)).Adj u₁ v ∧
      (deBruijnDigraph (Fin 2) (l - 1)).Adj u₂ v ∧
      ∀ u, (deBruijnDigraph (Fin 2) (l - 1)).Adj u v →
        (u = u₁ ∨ u = u₂) ∧ deBruijnVertexLastBit hl v = c) ∧
    ∀ u₁ u₂ : DeBruijnVertex (Fin 2) (l - 1),
      (deBruijnDigraph (Fin 2) (l - 1)).Adj u₁ v →
      (deBruijnDigraph (Fin 2) (l - 1)).Adj u₂ v →
      (deBruijnPairToVertex (by omega : 1 ≤ l - 1) (u₁, v)).val[l - 1]'(by
        rw [(deBruijnPairToVertex _ (u₁, v)).length_val]; omega) =
        (deBruijnPairToVertex (by omega : 1 ≤ l - 1) (u₂, v)).val[l - 1]'(by
          rw [(deBruijnPairToVertex _ (u₂, v)).length_val]; omega) ∧
      (deBruijnPairToVertex (by omega : 1 ≤ l - 1) (u₁, v)).val[l - 1]'(by
        rw [(deBruijnPairToVertex _ (u₁, v)).length_val]; omega) =
        deBruijnVertexLastBit hl v := by
  let e := deBruijnInNeighborEquiv (by omega : 1 ≤ l - 1) v
  refine ⟨⟨deBruijnVertexLastBit hl v, (e.symm 0).1, (e.symm 1).1, ?_,
    (deBruijnDigraph_adj _ _).mpr (e.symm 0).2, (deBruijnDigraph_adj _ _).mpr (e.symm 1).2,
    fun u hu ↦ ?_⟩, fun u₁ u₂ _ _ ↦ ?_⟩
  · intro h
    exact Fin.zero_ne_one (e.symm.injective (Subtype.ext h))
  · have hadj : DeBruijnAdj u v := (deBruijnDigraph_adj u v).mp hu
    refine ⟨?_, rfl⟩
    rcases Fin.exists_fin_two.mp ⟨e ⟨u, hadj⟩, rfl⟩ with h0 | h1
    · exact .inl (congrArg Subtype.val ((e.eq_symm_apply).mpr h0))
    · exact .inr (congrArg Subtype.val ((e.eq_symm_apply).mpr h1))
  · rw [deBruijnVertexLastBit_deBruijnPairToVertex hl (u₁, v),
      deBruijnVertexLastBit_deBruijnPairToVertex hl (u₂, v)]
    exact ⟨rfl, rfl⟩

private lemma card_deBruijnArcs_color {l : ℕ} (hl : 2 ≤ l)
    [DecidableRel (deBruijnDigraph (Fin 2) (l - 1)).Adj] (c : Fin 2) :
    (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
      DeBruijnVertex (Fin 2) (l - 1) ↦
      (deBruijnDigraph (Fin 2) (l - 1)).Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = c).card =
      2 ^ (l - 1) := by
  have hcard :
      (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
        DeBruijnVertex (Fin 2) (l - 1) ↦
        (deBruijnDigraph (Fin 2) (l - 1)).Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = c).card =
        (Finset.univ : Finset (DeBruijnVertex (Fin 2) (l - 1))).card := by
    refine Finset.card_bij
      (fun p _ ↦ p.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ hfst ↦ ?_)
      (fun v _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hex := existsUnique_outNeighbor_lastBit hl p₁.1 c
      have huniq : p₂.2 = p₁.2 := hex.unique (hfst ▸ hp₂) hp₁
      exact Prod.ext hfst huniq.symm
    · obtain ⟨w, hw, _⟩ := existsUnique_outNeighbor_lastBit hl v c
      exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  rw [hcard, Finset.card_univ, DeBruijnVertex.card, Fintype.card_fin]

/-- For `2 ≤ l`, `deBruijnDigraph (Fin 2) (l - 1)` has `2 ^ (l - 1)` red arcs. -/
theorem deBruijnGraph_redArcCount_eq {l : ℕ} (hl : 2 ≤ l) :
    Digraph.redArcCount hl (deBruijnDigraph (Fin 2) (l - 1)) = 2 ^ (l - 1) := by
  classical
  rw [Digraph.redArcCount_eq_card_filter]
  exact card_deBruijnArcs_color hl 0

/-- For `2 ≤ l`, `deBruijnDigraph (Fin 2) (l - 1)` has `2 ^ (l - 1)` blue arcs. -/
theorem deBruijnGraph_blueArcCount_eq {l : ℕ} (hl : 2 ≤ l) :
    Digraph.blueArcCount hl (deBruijnDigraph (Fin 2) (l - 1)) = 2 ^ (l - 1) := by
  classical
  rw [Digraph.blueArcCount_eq_card_filter]
  exact card_deBruijnArcs_color hl 1

/-- For `2 ≤ l`, `deBruijnDigraph (Fin 2) (l - 1)` is itself a color-balanced subgraph. -/
theorem deBruijnGraph_isColorBalancedSubgraph {l : ℕ} (hl : 2 ≤ l) :
    Digraph.IsColorBalancedSubgraph hl (deBruijnDigraph (Fin 2) (l - 1)) := by
  rw [Digraph.isColorBalancedSubgraph_iff]
  exact ⟨le_rfl, (deBruijnGraph_redArcCount_eq hl).trans (deBruijnGraph_blueArcCount_eq hl).symm⟩

end RedBlueColoring

/-! ### Subgraph–circuit and simple-cycle bridges -/

namespace Digraph

section OfCyclePairs

private lemma mem_toMultiset_cycle_iff {V : Type*} {C : Cycle V} {x : V} :
    x ∈ C.toMultiset ↔ x ∈ C :=
  Quotient.inductionOn' C fun _ ↦ by simp

private lemma nodup_toMultiset_cycle_iff {V : Type*} {C : Cycle V} :
    C.toMultiset.Nodup ↔ C.Nodup :=
  Quotient.inductionOn' C fun l ↦ by
    rw [Cycle.mk''_eq_coe, Cycle.coe_toMultiset, Multiset.coe_nodup, Cycle.nodup_coe_iff]

private lemma toMultiset_map_cycle {V W : Type*} (C : Cycle V) (f : V → W) :
    (C.map f).toMultiset = C.toMultiset.map f :=
  Quotient.inductionOn' C fun _ ↦ rfl

private lemma nodup_pairs_of_nodup {V : Type*} {C : Cycle V} (hnd : C.Nodup) :
    C.pairs.Nodup := by
  induction C using Quotient.inductionOn' with
  | _ l =>
    rw [Cycle.mk''_eq_coe, Cycle.pairs_coe, Cycle.nodup_coe_iff]
    rw [Cycle.mk''_eq_coe, Cycle.nodup_coe_iff] at hnd
    rw [← List.map_fst_zip (by simp : l.length ≤ (l.rotate 1).length)] at hnd
    exact List.Nodup.of_map Prod.fst hnd

/-- The spanning digraph on `V` whose directed arcs are the consecutive vertex pairs of `C`. -/
def ofCyclePairs {V : Type*} (C : Cycle V) : _root_.Digraph V :=
  _root_.Digraph.ofArcSet {p | p ∈ C.pairs}

/-- Definitional unfolding of `Digraph.ofCyclePairs`. -/
theorem ofCyclePairs_def {V : Type*} (C : Cycle V) :
    ofCyclePairs C = _root_.Digraph.ofArcSet {p | p ∈ C.pairs} := rfl

/-- Adjacency in `Digraph.ofCyclePairs C` is membership in `C.pairs`. -/
@[simp, grind =]
theorem ofCyclePairs_adj {V : Type*} (C : Cycle V) (u v : V) :
    (ofCyclePairs C).Adj u v ↔ (u, v) ∈ C.pairs := by
  rw [ofCyclePairs_def, _root_.Digraph.ofArcSet_adj]; rfl

/-- The digraph of `Cycle.nil` is `⊥`. -/
@[simp]
theorem ofCyclePairs_nil {V : Type*} : ofCyclePairs (@Cycle.nil V) = ⊥ := by
  ext u v; simp

/-- If `C` forms a chain along `D.Adj`, then `ofCyclePairs C ≤ D`. -/
theorem ofCyclePairs_le_of_chain {V : Type*} {D : _root_.Digraph V} {C : Cycle V}
    (hC : C.Chain D.Adj) : ofCyclePairs C ≤ D := by
  intro u v huv
  rw [ofCyclePairs_adj] at huv
  exact Cycle.chain_iff_forall_pairs.mp hC _ huv

private lemma pairs_toMultiset_eq_filter_val {V : Type*} [Fintype V] {C : Cycle V}
    {H : _root_.Digraph V} [DecidableRel H.Adj] (hnd : C.pairs.Nodup)
    (hadj : ∀ u v, H.Adj u v ↔ (u, v) ∈ C.pairs) :
    C.pairs.toMultiset = (Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2).val := by
  refine (Multiset.Nodup.ext (nodup_toMultiset_cycle_iff.mpr hnd)
    (Finset.nodup _)).mpr fun p ↦ ?_
  rw [mem_toMultiset_cycle_iff, Finset.mem_val, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact (hadj p.1 p.2).symm

private lemma pairs_toMultiset_ofCyclePairs {V : Type*} [Fintype V] {C : Cycle V}
    [DecidableRel (ofCyclePairs C).Adj] (hnd : C.pairs.Nodup) :
    C.pairs.toMultiset = (Finset.univ.filter fun p : V × V ↦ (ofCyclePairs C).Adj p.1 p.2).val :=
  pairs_toMultiset_eq_filter_val hnd fun u v ↦ ofCyclePairs_adj C u v

/-- When `C.pairs` is duplicate-free, `(ofCyclePairs C).arcCount = C.length`. -/
theorem arcCount_ofCyclePairs_of_nodup {V : Type*} [Fintype V] {C : Cycle V}
    (hnd : C.pairs.Nodup) : (ofCyclePairs C).arcCount = C.length := by
  classical
  rw [_root_.Digraph.arcCount_eq_card_filter, Finset.card_def, ← pairs_toMultiset_ofCyclePairs hnd,
    Cycle.card_toMultiset, Cycle.length_pairs]

/-- When `C.pairs` is duplicate-free, `(ofCyclePairs C).outDegree v` equals the multiplicity of
`v` in `C.toMultiset`. -/
theorem outDegree_ofCyclePairs_of_nodup {V : Type*} [Fintype V] [DecidableEq V]
    {C : Cycle V} (hnd : C.pairs.Nodup) (v : V) :
    (ofCyclePairs C).outDegree v = C.toMultiset.count v := by
  classical
  rw [_root_.Digraph.outDegree_eq_card_filter]
  have hfst : C.toMultiset = C.pairs.toMultiset.map Prod.fst := by
    conv_lhs => rw [← Cycle.map_fst_pairs C, toMultiset_map_cycle]
  rw [hfst, pairs_toMultiset_ofCyclePairs hnd, Multiset.count_map]
  have hfilt :
      ((Finset.univ.filter fun p : V × V ↦ (ofCyclePairs C).Adj p.1 p.2).val.filter
        fun a : V × V ↦ v = a.1).card =
        (Finset.univ.filter fun p : V × V ↦ (ofCyclePairs C).Adj p.1 p.2 ∧ v = p.1).card := by
    rw [← Finset.filter_val, Finset.card_def, Finset.filter_filter]
  rw [hfilt]
  refine Finset.card_bij (fun w _ ↦ (v, w)) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw, trivial⟩
  · intro w₁ _ w₂ _ h
    exact (Prod.mk.inj h).2
  · rintro ⟨u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hadj, rfl⟩
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

/-- When `C.pairs` is duplicate-free, `(ofCyclePairs C).inDegree v` equals the multiplicity of
`v` in `C.toMultiset`. -/
theorem inDegree_ofCyclePairs_of_nodup {V : Type*} [Fintype V] [DecidableEq V]
    {C : Cycle V} (hnd : C.pairs.Nodup) (v : V) :
    (ofCyclePairs C).inDegree v = C.toMultiset.count v := by
  classical
  rw [_root_.Digraph.inDegree_eq_card_filter]
  have hsnd : C.toMultiset = C.pairs.toMultiset.map Prod.snd := by
    conv_lhs => rw [← Cycle.map_snd_pairs C, toMultiset_map_cycle]
  rw [hsnd, pairs_toMultiset_ofCyclePairs hnd, Multiset.count_map]
  have hfilt :
      ((Finset.univ.filter fun p : V × V ↦ (ofCyclePairs C).Adj p.1 p.2).val.filter
        fun a : V × V ↦ v = a.2).card =
        (Finset.univ.filter fun p : V × V ↦ (ofCyclePairs C).Adj p.1 p.2 ∧ v = p.2).card := by
    rw [← Finset.filter_val, Finset.card_def, Finset.filter_filter]
  rw [hfilt]
  refine Finset.card_bij (fun u _ ↦ (u, v)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu, trivial⟩
  · intro u₁ _ u₂ _ h
    exact (Prod.mk.inj h).1
  · rintro ⟨u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hadj, rfl⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩

/-- When `C.pairs` is duplicate-free, `ofCyclePairs C` is degree-balanced. -/
theorem isBalanced_ofCyclePairs_of_nodup {V : Type*} [Fintype V] {C : Cycle V}
    (hnd : C.pairs.Nodup) : (ofCyclePairs C).IsBalanced := by
  classical
  intro v
  rw [inDegree_ofCyclePairs_of_nodup hnd v, outDegree_ofCyclePairs_of_nodup hnd v]

private lemma card_filter_lastBit_eq_count_map {l : ℕ} (hl : 2 ≤ l)
    {C : Cycle (DeBruijnVertex (Fin 2) (l - 1))}
    {H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))} [DecidableRel H.Adj]
    (hM : C.pairs.toMultiset =
      (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
        DeBruijnVertex (Fin 2) (l - 1) ↦ H.Adj p.1 p.2).val)
    (c : Fin 2) :
    (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
      DeBruijnVertex (Fin 2) (l - 1) ↦
      H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = c).card =
      (C.pairs.map fun p ↦ deBruijnVertexLastBit hl p.2).toMultiset.count c := by
  rw [toMultiset_map_cycle, hM, Multiset.count_map, ← Finset.filter_val, Finset.card_def,
    Finset.filter_filter]
  congr 1; ext p
  simp [eq_comm]

/-- When `C.pairs` is duplicate-free, `redArcCount hl (ofCyclePairs C) = Cycle.redCount hl C`. -/
theorem redArcCount_ofCyclePairs {l : ℕ} (hl : 2 ≤ l)
    {C : Cycle (DeBruijnVertex (Fin 2) (l - 1))} (hnd : C.pairs.Nodup) :
    redArcCount hl (ofCyclePairs C) = Cycle.redCount hl C := by
  classical
  rw [redArcCount_eq_card_filter, Cycle.redCount_def]
  exact card_filter_lastBit_eq_count_map hl (pairs_toMultiset_ofCyclePairs hnd) 0

/-- When `C.pairs` is duplicate-free, `blueArcCount hl (ofCyclePairs C) = Cycle.blueCount hl C`. -/
theorem blueArcCount_ofCyclePairs {l : ℕ} (hl : 2 ≤ l)
    {C : Cycle (DeBruijnVertex (Fin 2) (l - 1))} (hnd : C.pairs.Nodup) :
    blueArcCount hl (ofCyclePairs C) = Cycle.blueCount hl C := by
  classical
  rw [blueArcCount_eq_card_filter, Cycle.blueCount_def]
  exact card_filter_lastBit_eq_count_map hl (pairs_toMultiset_ofCyclePairs hnd) 1

/-- Along a vertex-simple cycle (`C.Nodup`), every vertex has outdegree at most `1` in
`ofCyclePairs C`. -/
theorem outDegree_ofCyclePairs_le_one {V : Type*} [Fintype V] {C : Cycle V}
    (hnd : C.Nodup) (v : V) : (ofCyclePairs C).outDegree v ≤ 1 := by
  classical
  rw [outDegree_ofCyclePairs_of_nodup (nodup_pairs_of_nodup hnd) v]
  exact Multiset.nodup_iff_count_le_one.mp (nodup_toMultiset_cycle_iff.mpr hnd) v

/-- Along a vertex-simple cycle (`C.Nodup`), every vertex has indegree at most `1` in
`ofCyclePairs C`. -/
theorem inDegree_ofCyclePairs_le_one {V : Type*} [Fintype V] {C : Cycle V}
    (hnd : C.Nodup) (v : V) : (ofCyclePairs C).inDegree v ≤ 1 := by
  classical
  rw [inDegree_ofCyclePairs_of_nodup (nodup_pairs_of_nodup hnd) v]
  exact Multiset.nodup_iff_count_le_one.mp (nodup_toMultiset_cycle_iff.mpr hnd) v

end OfCyclePairs

section SubgraphToCircuit

/-- Every nonempty balanced subdigraph `H ≤ deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) whose active
vertices form a single weakly connected component in `H.toSimpleGraphInclusive` is realized by a
directed circuit `C` in `deBruijnDigraph (Fin 2) (l - 1)` of length `H.arcCount` and matching red
and blue arc counts. -/
theorem exists_circuit_of_isBalanced_of_active_reachable {l : ℕ} (hl : 2 ≤ l)
    {H : _root_.Digraph (DeBruijnVertex (Fin 2) (l - 1))}
    (hle : H ≤ deBruijnDigraph (Fin 2) (l - 1))
    (hpos : 0 < H.arcCount) (hbal : H.IsBalanced)
    (hreach : ∀ u v, H.IsActive u → H.IsActive v → H.toSimpleGraphInclusive.Reachable u v) :
    ∃ C : Cycle (DeBruijnVertex (Fin 2) (l - 1)),
      (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧
        C.length = H.arcCount ∧ Cycle.redCount hl C = redArcCount hl H ∧
        Cycle.blueCount hl C = blueArcCount hl H := by
  obtain ⟨u, w, huw⟩ := _root_.Digraph.arcCount_pos_iff.mp hpos
  have hu : H.IsActive u := _root_.Digraph.IsActive.of_adj_left huw
  obtain ⟨p, hp⟩ :=
    (H.exists_closed_isEulerianTrail_iff u).mpr ⟨hbal, fun v hv ↦ hreach u v hu hv⟩
  let C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) := _root_.Digraph.closedWalkToCycle p
  have hnd : C.pairs.Nodup :=
    (_root_.Digraph.nodup_arrows_iff_nodup_pairs_closedWalkToCycle p).mp hp.nodup_arrows
  have hof : ofCyclePairs C = H := by
    ext x y
    rw [ofCyclePairs_adj, show C = _root_.Digraph.closedWalkToCycle p from rfl,
      _root_.Digraph.pairs_closedWalkToCycle, Cycle.mem_coe_iff, List.mem_map]
    constructor
    · rintro ⟨⟨ax, ay, ae⟩, _, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ae.down
    · intro hxy
      exact ⟨⟨x, y, ⟨hxy⟩⟩, hp.mem_arrows ⟨x, y, ⟨hxy⟩⟩, rfl⟩
  have hlen : C.length = H.arcCount := by
    rw [← arcCount_ofCyclePairs_of_nodup hnd, hof]
  have hne : C ≠ Cycle.nil := by
    intro hnil
    rw [hnil, Cycle.length_nil] at hlen
    omega
  have hchain : C.Chain (deBruijnDigraph (Fin 2) (l - 1)).Adj :=
    (_root_.Digraph.chain_closedWalkToCycle p).imp (@hle)
  exact ⟨C, ⟨hne, hchain, hnd⟩, hlen,
    by rw [← redArcCount_ofCyclePairs hl hnd, hof],
    by rw [← blueArcCount_ofCyclePairs hl hnd, hof]⟩

end SubgraphToCircuit

end Digraph

/-! ### Correspondence between circuits and generalized de Bruijn sequences (`k = 1`) -/

section CircuitsAndSequences

/-- Canonical bijection between length-`n` directed circuits in `deBruijnDigraph (Fin 2) (l - 1)`
and length-`n` generalized binary de Bruijn sequences with `k = 1` (`2 ≤ l`, `0 < n`). -/
def circuitEquivGenDeBruijnSeqOne {l n : ℕ} (hl : 2 ≤ l) (hn : 0 < n) :
    { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
        (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧ C.length = n } ≃
    { s : Cycle (Fin 2) // Cycle.IsGenDeBruijnSeq n l 1 s } :=
  (cyclicDeBruijnCircuitEquivWord (Fin 2) hl hn).trans
    (Equiv.subtypeEquivRight fun _ ↦ Cycle.isGenDeBruijnSeq_iff.symm)

/-- Forward evaluation of `circuitEquivGenDeBruijnSeqOne` on a circuit `C`. -/
@[simp, grind =]
theorem circuitEquivGenDeBruijnSeqOne_apply_coe {l n : ℕ} (hl : 2 ≤ l) (hn : 0 < n)
    (C : { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
      (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧ C.length = n }) :
    (circuitEquivGenDeBruijnSeqOne hl hn C).1 =
      C.1.map (fun v ↦ v.val[0]'(by rw [v.length_val]; omega)) := rfl

/-- Inverse evaluation of `circuitEquivGenDeBruijnSeqOne` on a generalized de Bruijn sequence `s`.
-/
@[simp, grind =]
theorem circuitEquivGenDeBruijnSeqOne_symm_apply_coe {l n : ℕ} (hl : 2 ≤ l) (hn : 0 < n)
    (s : { s : Cycle (Fin 2) // Cycle.IsGenDeBruijnSeq n l 1 s }) :
    ((circuitEquivGenDeBruijnSeqOne hl hn).symm s).1 = s.1.cyclicWordToVertices (l - 1) := rfl

/-- Under `circuitEquivGenDeBruijnSeqOne`, the `0`-bit count of the resulting sequence equals the
red-arc count of the circuit `C`. -/
theorem zeroCount_circuitEquivGenDeBruijnSeqOne {l n : ℕ} (hl : 2 ≤ l) (hn : 0 < n)
    (C : { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
      (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧ C.length = n }) :
    Cycle.zeroCount (circuitEquivGenDeBruijnSeqOne hl hn C).1 = Cycle.redCount hl C.1 := by
  have htm := cyclicDeBruijnCircuitEquivWord_toMultiset (Fin 2) hl hn C
  have hcoe : (circuitEquivGenDeBruijnSeqOne hl hn C).1 =
      (cyclicDeBruijnCircuitEquivWord (Fin 2) hl hn C).1 := rfl
  rw [Cycle.zeroCount_def, hcoe, ← htm, Cycle.redCount_eq_count_map]
  rfl

/-- Under `circuitEquivGenDeBruijnSeqOne`, the `1`-bit count of the resulting sequence equals the
blue-arc count of the circuit `C`. -/
theorem oneCount_circuitEquivGenDeBruijnSeqOne {l n : ℕ} (hl : 2 ≤ l) (hn : 0 < n)
    (C : { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
      (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧ C.length = n }) :
    Cycle.oneCount (circuitEquivGenDeBruijnSeqOne hl hn C).1 = Cycle.blueCount hl C.1 := by
  have htm := cyclicDeBruijnCircuitEquivWord_toMultiset (Fin 2) hl hn C
  have hcoe : (circuitEquivGenDeBruijnSeqOne hl hn C).1 =
      (cyclicDeBruijnCircuitEquivWord (Fin 2) hl hn C).1 := rfl
  rw [Cycle.oneCount_def, hcoe, ← htm, Cycle.blueCount_eq_count_map]
  rfl

/-- Under `(circuitEquivGenDeBruijnSeqOne hl hn).symm`, the red-arc count of the resulting circuit
equals `Cycle.zeroCount s.1`. -/
theorem redCount_circuitEquivGenDeBruijnSeqOne_symm {l n : ℕ} (hl : 2 ≤ l) (hn : 0 < n)
    (s : { s : Cycle (Fin 2) // Cycle.IsGenDeBruijnSeq n l 1 s }) :
    Cycle.redCount hl ((circuitEquivGenDeBruijnSeqOne hl hn).symm s).1 = Cycle.zeroCount s.1 := by
  have h := zeroCount_circuitEquivGenDeBruijnSeqOne hl hn
    ((circuitEquivGenDeBruijnSeqOne hl hn).symm s)
  rw [(circuitEquivGenDeBruijnSeqOne hl hn).apply_symm_apply s] at h
  exact h.symm

/-- Under `(circuitEquivGenDeBruijnSeqOne hl hn).symm`, the blue-arc count of the resulting circuit
equals `Cycle.oneCount s.1`. -/
theorem blueCount_circuitEquivGenDeBruijnSeqOne_symm {l n : ℕ} (hl : 2 ≤ l) (hn : 0 < n)
    (s : { s : Cycle (Fin 2) // Cycle.IsGenDeBruijnSeq n l 1 s }) :
    Cycle.blueCount hl ((circuitEquivGenDeBruijnSeqOne hl hn).symm s).1 = Cycle.oneCount s.1 := by
  have h := oneCount_circuitEquivGenDeBruijnSeqOne hl hn
    ((circuitEquivGenDeBruijnSeqOne hl hn).symm s)
  rw [(circuitEquivGenDeBruijnSeqOne hl hn).apply_symm_apply s] at h
  exact h.symm

/-- Canonical bijection between balanced directed circuits of length `n` in
`deBruijnDigraph (Fin 2) (l - 1)` and balanced generalized de Bruijn sequences with parameters
`(n, l, 1)` (`2 ≤ l`, `0 < n`). -/
def balancedCircuitEquivBalancedGenDeBruijnSeq {l n : ℕ} (hl : 2 ≤ l) (hn : 0 < n) :
    { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
        Cycle.IsBalancedCircuit hl C ∧ C.length = n } ≃
    { s : Cycle (Fin 2) // Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n l 1 s } where
  toFun C :=
    let C₀ : { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
        (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧ C.length = n } :=
      ⟨C.1, (Cycle.isBalancedCircuit_iff hl).mp C.2.1 |>.1, C.2.2⟩
    let s₀ := circuitEquivGenDeBruijnSeqOne hl hn C₀
    ⟨s₀.1, (Cycle.isBalancedSeq_iff).mpr (by
      rw [zeroCount_circuitEquivGenDeBruijnSeqOne hl hn C₀,
        oneCount_circuitEquivGenDeBruijnSeqOne hl hn C₀]
      exact ((Cycle.isBalancedCircuit_iff hl).mp C.2.1).2), s₀.2⟩
  invFun s :=
    let s₀ : { s : Cycle (Fin 2) // Cycle.IsGenDeBruijnSeq n l 1 s } := ⟨s.1, s.2.2⟩
    let C₀ := (circuitEquivGenDeBruijnSeqOne hl hn).symm s₀
    ⟨C₀.1, (Cycle.isBalancedCircuit_iff hl).mpr ⟨C₀.2.1, by
      rw [redCount_circuitEquivGenDeBruijnSeqOne_symm hl hn s₀,
        blueCount_circuitEquivGenDeBruijnSeqOne_symm hl hn s₀]
      exact Cycle.isBalancedSeq_iff.mp s.2.1⟩, C₀.2.2⟩
  left_inv C := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((circuitEquivGenDeBruijnSeqOne hl hn).symm_apply_apply
      ⟨C.1, ((Cycle.isBalancedCircuit_iff hl).mp C.2.1).1, C.2.2⟩)
  right_inv s := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      ((circuitEquivGenDeBruijnSeqOne hl hn).apply_symm_apply ⟨s.1, s.2.2⟩)

/-- Forward evaluation of `balancedCircuitEquivBalancedGenDeBruijnSeq`. -/
@[simp, grind =]
theorem balancedCircuitEquivBalancedGenDeBruijnSeq_apply_coe {l n : ℕ} (hl : 2 ≤ l) (hn : 0 < n)
    (C : { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
      Cycle.IsBalancedCircuit hl C ∧ C.length = n }) :
    (balancedCircuitEquivBalancedGenDeBruijnSeq hl hn C).1 =
      C.1.map (fun v ↦ v.val[0]'(by rw [v.length_val]; omega)) := rfl

/-- Inverse evaluation of `balancedCircuitEquivBalancedGenDeBruijnSeq`. -/
@[simp, grind =]
theorem balancedCircuitEquivBalancedGenDeBruijnSeq_symm_apply_coe {l n : ℕ} (hl : 2 ≤ l)
    (hn : 0 < n)
    (s : { s : Cycle (Fin 2) // Cycle.IsBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n l 1 s }) :
    ((balancedCircuitEquivBalancedGenDeBruijnSeq hl hn).symm s).1 =
      s.1.cyclicWordToVertices (l - 1) := rfl

/-- Canonical bijection between almost-balanced directed circuits of length `n` in
`deBruijnDigraph (Fin 2) (l - 1)` and almost-balanced generalized de Bruijn sequences with
parameters `(n, l, 1)` (`2 ≤ l`, `0 < n`). -/
def almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq {l n : ℕ} (hl : 2 ≤ l)
    (hn : 0 < n) :
    { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
        Cycle.IsAlmostBalancedCircuit hl C ∧ C.length = n } ≃
    { s : Cycle (Fin 2) // Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n l 1 s } where
  toFun C :=
    let C₀ : { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
        (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C ∧ C.length = n } :=
      ⟨C.1, (Cycle.isAlmostBalancedCircuit_iff hl).mp C.2.1 |>.1, C.2.2⟩
    let s₀ := circuitEquivGenDeBruijnSeqOne hl hn C₀
    ⟨s₀.1, (Cycle.isAlmostBalancedSeq_iff).mpr (by
      rw [zeroCount_circuitEquivGenDeBruijnSeqOne hl hn C₀,
        oneCount_circuitEquivGenDeBruijnSeqOne hl hn C₀]
      exact ((Cycle.isAlmostBalancedCircuit_iff hl).mp C.2.1).2), s₀.2⟩
  invFun s :=
    let s₀ : { s : Cycle (Fin 2) // Cycle.IsGenDeBruijnSeq n l 1 s } := ⟨s.1, s.2.2⟩
    let C₀ := (circuitEquivGenDeBruijnSeqOne hl hn).symm s₀
    ⟨C₀.1, (Cycle.isAlmostBalancedCircuit_iff hl).mpr ⟨C₀.2.1, by
      rw [redCount_circuitEquivGenDeBruijnSeqOne_symm hl hn s₀,
        blueCount_circuitEquivGenDeBruijnSeqOne_symm hl hn s₀]
      exact Cycle.isAlmostBalancedSeq_iff.mp s.2.1⟩, C₀.2.2⟩
  left_inv C := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((circuitEquivGenDeBruijnSeqOne hl hn).symm_apply_apply
      ⟨C.1, ((Cycle.isAlmostBalancedCircuit_iff hl).mp C.2.1).1, C.2.2⟩)
  right_inv s := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      ((circuitEquivGenDeBruijnSeqOne hl hn).apply_symm_apply ⟨s.1, s.2.2⟩)

/-- Forward evaluation of `almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq`. -/
@[simp, grind =]
theorem almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq_apply_coe {l n : ℕ}
    (hl : 2 ≤ l) (hn : 0 < n)
    (C : { C : Cycle (DeBruijnVertex (Fin 2) (l - 1)) //
      Cycle.IsAlmostBalancedCircuit hl C ∧ C.length = n }) :
    (almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq hl hn C).1 =
      C.1.map (fun v ↦ v.val[0]'(by rw [v.length_val]; omega)) := rfl

/-- Inverse evaluation of `almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq`. -/
@[simp, grind =]
theorem almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq_symm_apply_coe {l n : ℕ}
    (hl : 2 ≤ l) (hn : 0 < n)
    (s : { s : Cycle (Fin 2) //
      Cycle.IsAlmostBalancedSeq s ∧ Cycle.IsGenDeBruijnSeq n l 1 s }) :
    ((almostBalancedCircuitEquivAlmostBalancedGenDeBruijnSeq hl hn).symm s).1 =
      s.1.cyclicWordToVertices (l - 1) := rfl

end CircuitsAndSequences

/-! ### Line-graph lifting from circuits to simple cycles -/

namespace Cycle

section LiftCircuit

private theorem map_map_cycle {α β γ : Type*} (g : β → γ) (f : α → β) (c : _root_.Cycle α) :
    (c.map f).map g = c.map (g ∘ f) :=
  Quotient.inductionOn' c fun l ↦ by simp [List.map_map]

private lemma castVertex_injective {l : ℕ} (hl : 2 ≤ l) :
    Function.Injective (fun w : DeBruijnVertex (Fin 2) ((l - 1) + 1) ↦
      (DeBruijnVertex.mk w.val (by rw [w.length_val]; omega) : DeBruijnVertex (Fin 2) l)) := by
  intro w₁ w₂ heq
  apply DeBruijnVertex.ext
  simpa using congrArg DeBruijnVertex.val heq

private lemma deBruijnAdj_castVertex_iff {l : ℕ} (hl : 2 ≤ l)
    (u v : DeBruijnVertex (Fin 2) ((l - 1) + 1)) :
    (deBruijnDigraph (Fin 2) l).Adj
        (DeBruijnVertex.mk u.val (by rw [u.length_val]; omega))
        (DeBruijnVertex.mk v.val (by rw [v.length_val]; omega)) ↔
      (deBruijnDigraph (Fin 2) ((l - 1) + 1)).Adj u v := by
  simp

/-- Line-graph lift of a vertex cycle `C` in `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) to a
vertex cycle in `deBruijnDigraph (Fin 2) l`, obtained by mapping each consecutive pair `(u, v)` to
the `l`-bit vertex `DeBruijnDigraph.deBruijnPairToVertex _ (u, v)`. -/
def liftCircuit {l : ℕ} (hl : 2 ≤ l) (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    _root_.Cycle (DeBruijnVertex (Fin 2) l) :=
  (C.pairs.map (deBruijnPairToVertex (by omega : 1 ≤ l - 1))).map
    fun w ↦ DeBruijnVertex.mk w.val (by rw [w.length_val]; omega)

/-- Definitional unfolding of `Cycle.liftCircuit`. -/
theorem liftCircuit_def {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    liftCircuit hl C =
      (C.pairs.map (deBruijnPairToVertex (by omega : 1 ≤ l - 1))).map
        fun w ↦ DeBruijnVertex.mk w.val (by rw [w.length_val]; omega) := rfl

/-- Lifting preserves cycle length. -/
@[simp]
theorem length_liftCircuit {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    (liftCircuit hl C).length = C.length := by
  rw [liftCircuit_def]
  induction C using Quotient.inductionOn' with
  | _ xs => simp [List.length_zip]

private lemma map_lastBit_liftCircuit {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    (liftCircuit hl C).map (deBruijnVertexLastBit (by omega : 2 ≤ l + 1)) =
      C.map (deBruijnVertexLastBit hl) := by
  rw [liftCircuit_def, map_map_cycle, map_map_cycle]
  have hf :
      (((deBruijnVertexLastBit (by omega : 2 ≤ l + 1)) ∘
        (fun w : DeBruijnVertex (Fin 2) ((l - 1) + 1) ↦
          DeBruijnVertex.mk w.val (by rw [w.length_val]; omega))) ∘
        (deBruijnPairToVertex (by omega : 1 ≤ l - 1))) =
        fun p ↦ deBruijnVertexLastBit hl p.2 := by
    funext p
    dsimp only [Function.comp]
    rw [deBruijnVertexLastBit_def]
    have hidx : (l + 1) - 2 = l - 1 := by omega
    have hval : (DeBruijnVertex.mk (deBruijnPairToVertex (by omega : 1 ≤ l - 1) p).val
        (by rw [DeBruijnVertex.length_val]; omega) : DeBruijnVertex (Fin 2) l).val[(l + 1) - 2]'(by
          rw [DeBruijnVertex.length_val]; omega) =
        (deBruijnPairToVertex (by omega : 1 ≤ l - 1) p).val[l - 1]'(by
          rw [DeBruijnVertex.length_val]; omega) :=
      Option.some.inj (by
        rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, DeBruijnVertex.val_mk, hidx])
    rw [hval]
    exact deBruijnVertexLastBit_deBruijnPairToVertex hl p
  rw [hf]
  have hsnd : C.pairs.map (fun p ↦ deBruijnVertexLastBit hl p.2) =
      (C.pairs.map Prod.snd).map (deBruijnVertexLastBit hl) :=
    (map_map_cycle (deBruijnVertexLastBit hl) Prod.snd C.pairs).symm
  rw [hsnd, _root_.Cycle.map_snd_pairs]

/-- Lifting preserves `redCount`. -/
theorem redCount_liftCircuit {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    redCount (by omega : 2 ≤ l + 1) (liftCircuit hl C) = redCount hl C := by
  rw [redCount_eq_count_map, redCount_eq_count_map, map_lastBit_liftCircuit]

/-- Lifting preserves `blueCount`. -/
theorem blueCount_liftCircuit {l : ℕ} (hl : 2 ≤ l)
    (C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))) :
    blueCount (by omega : 2 ≤ l + 1) (liftCircuit hl C) = blueCount hl C := by
  rw [blueCount_eq_count_map, blueCount_eq_count_map, map_lastBit_liftCircuit]

/-- Any directed circuit `C` in `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) lifts via
`Cycle.liftCircuit hl C` to a simple cycle in `deBruijnDigraph (Fin 2) l` of equal length, red
count, and blue count. -/
theorem liftCircuit_spec {l : ℕ} (hl : 2 ≤ l)
    {C : _root_.Cycle (DeBruijnVertex (Fin 2) (l - 1))}
    (hC : (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C) :
    (deBruijnDigraph (Fin 2) l).IsSimpleCycle (liftCircuit hl C) ∧
      (liftCircuit hl C).length = C.length ∧
      redCount (by omega : 2 ≤ l + 1) (liftCircuit hl C) = redCount hl C ∧
      blueCount (by omega : 2 ≤ l + 1) (liftCircuit hl C) = blueCount hl C := by
  obtain ⟨hsimp, -, -, -⟩ := hC.deBruijnLift (by omega : 1 ≤ l - 1)
  have hne : liftCircuit hl C ≠ _root_.Cycle.nil := by
    rw [liftCircuit_def, ne_eq, _root_.Cycle.map_eq_nil]
    exact hsimp.ne_nil
  have hnd : (liftCircuit hl C).Nodup := by
    rw [liftCircuit_def]
    have hnd0 := hsimp.nodup
    generalize C.pairs.map (deBruijnPairToVertex (by omega : 1 ≤ l - 1)) = q at hnd0 ⊢
    induction q using Quotient.inductionOn' with
    | _ xs =>
      rw [_root_.Cycle.mk''_eq_coe, _root_.Cycle.map_coe, _root_.Cycle.nodup_coe_iff]
      rw [_root_.Cycle.mk''_eq_coe, _root_.Cycle.nodup_coe_iff] at hnd0
      exact hnd0.map (castVertex_injective hl)
  have hchain : (liftCircuit hl C).Chain (deBruijnDigraph (Fin 2) l).Adj := by
    rw [liftCircuit_def, _root_.Cycle.chain_map]
    exact hsimp.chain.imp fun a b hab ↦
      (deBruijnAdj_castVertex_iff hl a b).mpr hab
  exact ⟨⟨hne, hchain, hnd⟩, length_liftCircuit hl C,
    redCount_liftCircuit hl C, blueCount_liftCircuit hl C⟩

end LiftCircuit

end Cycle

section BalancedCycleExistence

/-- If `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) has a balanced circuit of length `n`, then
`deBruijnDigraph (Fin 2) l` has a balanced simple cycle of length `n`. -/
theorem exists_balancedCycle_of_balancedCircuit {l n : ℕ} (hl : 2 ≤ l)
    (hC : ∃ C : Cycle (DeBruijnVertex (Fin 2) (l - 1)),
      Cycle.IsBalancedCircuit hl C ∧ C.length = n) :
    ∃ C' : Cycle (DeBruijnVertex (Fin 2) l),
      Cycle.IsBalancedCycle (by omega : 2 ≤ l + 1) C' ∧ C'.length = n := by
  obtain ⟨C, hC_bal, rfl⟩ := hC
  rw [Cycle.isBalancedCircuit_iff] at hC_bal
  obtain ⟨hsimp, hlen, hred, hblue⟩ := Cycle.liftCircuit_spec hl hC_bal.1
  refine ⟨Cycle.liftCircuit hl C, ?_, hlen⟩
  rw [Cycle.isBalancedCycle_iff]
  exact ⟨hsimp, by rw [hred, hblue, hC_bal.2]⟩

/-- If `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`) has an almost-balanced circuit of length `n`,
then `deBruijnDigraph (Fin 2) l` has an almost-balanced simple cycle of length `n`. -/
theorem exists_almostBalancedCycle_of_almostBalancedCircuit {l n : ℕ} (hl : 2 ≤ l)
    (hC : ∃ C : Cycle (DeBruijnVertex (Fin 2) (l - 1)),
      Cycle.IsAlmostBalancedCircuit hl C ∧ C.length = n) :
    ∃ C' : Cycle (DeBruijnVertex (Fin 2) l),
      Cycle.IsAlmostBalancedCycle (by omega : 2 ≤ l + 1) C' ∧ C'.length = n := by
  obtain ⟨C, hC_alm, rfl⟩ := hC
  rw [Cycle.isAlmostBalancedCircuit_iff] at hC_alm
  obtain ⟨hsimp, hlen, hred, hblue⟩ := Cycle.liftCircuit_spec hl hC_alm.1
  refine ⟨Cycle.liftCircuit hl C, ?_, hlen⟩
  rw [Cycle.isAlmostBalancedCycle_iff]
  exact ⟨hsimp, by rw [hred, hblue]; exact hC_alm.2⟩

end BalancedCycleExistence

end Papers.arxiv_2201_11863
