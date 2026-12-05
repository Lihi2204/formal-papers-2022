module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Dai, Lek-Heng Lim, "Rank-constrained
   Hyperbolic Programming", arXiv:2207.11299, https://arxiv.org/abs/2207.11299. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.MaxCut
public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import Papers.arxiv_2207_11299.MaxCutBasis

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# $\mathrm{NP}$-Completeness of Max-Cut and Bridge to Real Weight Matrices

Recalls the upstream `CslibFrontier` $\mathrm{NP}$-completeness theorems for unweighted
(`Cslib.Complexity.SimpleMaxCut`) and weighted (`Cslib.Complexity.MaxCut`) Max-Cut and bridges
`Cslib.Complexity.SimpleMaxCutInstance` to `weightedCutVal` / `maxWeightedCut` on `Fin n`.

## Main declarations

- `Papers.arxiv_2207_11299.SimpleMaxCutInstance`,
  `Papers.arxiv_2207_11299.encSimpleMaxCut`,
  `Papers.arxiv_2207_11299.SimpleMaxCut`,
  `Papers.arxiv_2207_11299.simpleMaxCut_npComplete`,
  `Papers.arxiv_2207_11299.maxCut_npComplete`,
  `Papers.arxiv_2207_11299.simpleGraphOfCslibGraph`,
  `Papers.arxiv_2207_11299.mem_simpleMaxCut_iff_le_maxWeightedCut`,
  `Papers.arxiv_2207_11299.simpleMaxCutAdjBool`,
  `Papers.arxiv_2207_11299.computableInPolyTime_simpleMaxCutAdjBool`.

## Source correspondence

- `main.tex` (lines 125–155, 280–601, 1319–1391).
-/

@[expose] public section

namespace Papers.arxiv_2207_11299

/-- Canonical unweighted Max-Cut instance carrier from `CslibFrontier`. -/
abbrev SimpleMaxCutInstance : Type := Cslib.Complexity.SimpleMaxCutInstance

/-- Canonical binary encoding of `SimpleMaxCutInstance` from `CslibFrontier`. -/
abbrev encSimpleMaxCut : SimpleMaxCutInstance ↪ List Bool := Cslib.Complexity.encSimpleMaxCut

/-- Canonical unweighted Max-Cut decision language from `CslibFrontier`. -/
abbrev SimpleMaxCut : Set SimpleMaxCutInstance := Cslib.Complexity.SimpleMaxCut

/-- Unconditional $\mathrm{NP}$-completeness of unweighted Max-Cut (`CslibFrontier`). -/
theorem simpleMaxCut_npComplete : Cslib.Complexity.NPComplete encSimpleMaxCut SimpleMaxCut :=
  Cslib.Complexity.SimpleMaxCut_npComplete

/-- Unconditional $\mathrm{NP}$-completeness of weighted Max-Cut (`CslibFrontier`). -/
theorem maxCut_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encMaxCut Cslib.Complexity.MaxCut :=
  Cslib.Complexity.MaxCut_npComplete

/-- Simple graph on `Fin G.distinctVertices.length` corresponding to `G.induced` via
`G.vertexEquiv`. -/
def simpleGraphOfCslibGraph (G : Cslib.Complexity.Graph) :
    SimpleGraph (Fin G.distinctVertices.length) :=
  SimpleGraph.comap G.vertexEquiv G.induced

/-- Decidable adjacency instance for `simpleGraphOfCslibGraph G`. -/
instance instDecidableRelSimpleGraphOfCslibGraph (G : Cslib.Complexity.Graph) :
    DecidableRel (simpleGraphOfCslibGraph G).Adj := fun i j ↦
  decidable_of_iff (G.adjBool (G.distinctVertices[i.1]) (G.distinctVertices[j.1]) = true) <| by
    simp only [simpleGraphOfCslibGraph, SimpleGraph.comap_adj, Cslib.Complexity.Graph.induced_adj,
      Cslib.Complexity.Graph.vertexEquiv_apply, Cslib.Complexity.Graph.adjBool_eq_true_iff,
      List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2]

/-- Boolean adjacency predicate on `Fin G.distinctVertices.length` positions of a `Cslib` graph. -/
def simpleMaxCutAdjBool (G : Cslib.Complexity.Graph) (i j : ℕ) : Bool :=
  decide (i < G.distinctVertices.length) && decide (j < G.distinctVertices.length) &&
    G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)

/-- Agreement of `simpleMaxCutAdjBool` with `(simpleGraphOfCslibGraph G).Adj`. -/
theorem simpleMaxCutAdjBool_eq_decide (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    simpleMaxCutAdjBool G i.1 j.1 = decide ((simpleGraphOfCslibGraph G).Adj i j) := by
  have hadj : (simpleGraphOfCslibGraph G).Adj i j ↔
      G.adjBool G.distinctVertices[i.1] G.distinctVertices[j.1] = true := by
    simp only [simpleGraphOfCslibGraph, SimpleGraph.comap_adj, Cslib.Complexity.Graph.induced_adj,
      Cslib.Complexity.Graph.vertexEquiv_apply, List.getD_eq_getElem _ _ i.2,
      List.getD_eq_getElem _ _ j.2, Cslib.Complexity.Graph.adjBool_eq_true_iff]
  simp only [simpleMaxCutAdjBool, i.2, j.2, decide_true, Bool.true_and,
    List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff, hadj])

section PolyTime
open Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] Cslib.Complexity.encGraph encUnary encNat encPair encBool encList

/-- `simpleMaxCutAdjBool` is computable in polynomial time (with unary indices). -/
@[fun_prop]
theorem computableInPolyTime_simpleMaxCutAdjBool :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ simpleMaxCutAdjBool p.1 p.2.1 p.2.2)
      (encPair Cslib.Complexity.encGraph (encPair encUnary encUnary)) encBool := by
  unfold simpleMaxCutAdjBool
  fun_prop

end PolyTime

/-- Exact cut-size equivalence between `G.induced` and `simpleGraphOfCslibGraph G`. -/
theorem card_interedges_simpleGraphOfCslibGraph (G : Cslib.Complexity.Graph)
    (S : Finset (Fin G.distinctVertices.length)) :
    ((simpleGraphOfCslibGraph G).interedges S Sᶜ).card =
      (G.induced.interedges (S.map G.vertexEquiv.toEmbedding)
        (S.map G.vertexEquiv.toEmbedding)ᶜ).card := by
  have hcompl : (S.map G.vertexEquiv.toEmbedding)ᶜ = Sᶜ.map G.vertexEquiv.toEmbedding := by
    ext v
    simp only [Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hv
      refine ⟨G.vertexEquiv.symm v, ?_, G.vertexEquiv.apply_symm_apply v⟩
      intro hmem
      exact hv ⟨G.vertexEquiv.symm v, hmem, G.vertexEquiv.apply_symm_apply v⟩
    · rintro ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
      exact hi (G.vertexEquiv.injective hij ▸ hj)
  rw [hcompl]
  refine Finset.card_bij (fun p _ ↦ (G.vertexEquiv p.1, G.vertexEquiv p.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    rw [SimpleGraph.mem_interedges_iff] at hp ⊢
    exact ⟨Finset.mem_map.mpr ⟨i, hp.1, rfl⟩, Finset.mem_map.mpr ⟨j, hp.2.1, rfl⟩, hp.2.2⟩
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    exact Prod.ext (G.vertexEquiv.injective (congrArg Prod.fst h))
      (G.vertexEquiv.injective (congrArg Prod.snd h))
  · rintro ⟨u, v⟩ hp
    rw [SimpleGraph.mem_interedges_iff] at hp
    rcases Finset.mem_map.mp hp.1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hp.2.1 with ⟨j, hj, rfl⟩
    refine ⟨(i, j), ?_, rfl⟩
    rw [SimpleGraph.mem_interedges_iff]
    exact ⟨hi, hj, hp.2.2⟩

/-- Exact equivalence between membership in `Cslib.Complexity.SimpleMaxCut` and the real
`maxWeightedCut` bound on `graphWeightMatrix (simpleGraphOfCslibGraph I.graph)`. -/
theorem mem_simpleMaxCut_iff_le_maxWeightedCut (I : SimpleMaxCutInstance) :
    I ∈ SimpleMaxCut ↔
      (I.bound : ℝ) ≤ maxWeightedCut (graphWeightMatrix (simpleGraphOfCslibGraph I.graph)) := by
  constructor
  · rintro ⟨T, hT⟩
    let S : Finset (Fin I.graph.distinctVertices.length) :=
      T.map I.graph.vertexEquiv.symm.toEmbedding
    have hmap : S.map I.graph.vertexEquiv.toEmbedding = T := by
      ext v
      simp [S]
    have hcut : weightedCutVal (graphWeightMatrix (simpleGraphOfCslibGraph I.graph)) S =
        ((I.graph.induced.interedges T Tᶜ).card : ℝ) := by
      rw [weightedCutVal_graphWeightMatrix, card_interedges_simpleGraphOfCslibGraph, hmap]
    exact (Nat.cast_le.mpr hT).trans (hcut ▸ weightedCutVal_le_maxWeightedCut _ S)
  · intro hle
    obtain ⟨S, hS⟩ :=
      exists_weightedCutVal_eq_maxWeightedCut (graphWeightMatrix (simpleGraphOfCslibGraph I.graph))
    refine ⟨S.map I.graph.vertexEquiv.toEmbedding, ?_⟩
    rw [← hS, weightedCutVal_graphWeightMatrix,
      card_interedges_simpleGraphOfCslibGraph] at hle
    exact_mod_cast hle

end Papers.arxiv_2207_11299
