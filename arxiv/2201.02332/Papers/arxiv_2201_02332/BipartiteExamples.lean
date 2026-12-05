module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Plantholt, Hamidreza Habibi,
   Benjamin Mussell, "On f-Derangements and Decomposing Bipartite Graphs into Paths",
   arXiv:2201.02332v1, https://arxiv.org/abs/2201.02332. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02332.BipartitePaths

/-!
# Concrete `K_{5,5}` Examples for the Bipartite Path-Decomposition Heuristic (`arXiv:2201.02332v1`)

This module formalizes Examples 1 and 2 from Section 4 of Michael Plantholt, Hamidreza Habibi,
and Benjamin Mussell, *On f-Derangements and Decomposing Bipartite Graphs into Paths*
(`arXiv:2201.02332v1`, `main.tex:221-238`), verifying both the successful `SimpleGraph.pathGraph 6`
decomposition of `K_{5,5}` (Example 1) and the failing `f`-derangement example where vertex `A`
repeats (Example 2).
-/

public section

namespace Papers.arxiv_2201_02332

section ConcreteExamples

private theorem isRegularOfDegree_completeBipartiteGraph_five
    [DecidableRel (completeBipartiteGraph (Fin 5) (Fin 5)).Adj] :
    (completeBipartiteGraph (Fin 5) (Fin 5)).IsRegularOfDegree 5 :=
  isFiveMatchingDecomp_completeBipartiteGraph_five.isRegularOfDegree_five

/-- Example 1 in Euler-tour order (`1,B,3,D,5`, `5,C,1,D,2`, `2,A,4,E,3`, `3,A,5,B,4`,
`4,C,2,E,1`), identifying `{1,2,3,4,5}` and `{A,B,C,D,E}` with `Fin 5`. -/
@[expose] def example1Tour : Fin 5 → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5
  | 0 => (0, 1, 2, 3, 4)
  | 1 => (4, 2, 0, 3, 1)
  | 2 => (1, 0, 3, 4, 2)
  | 3 => (2, 0, 4, 1, 3)
  | 4 => (3, 2, 1, 4, 0)

/-- The five length-4 paths of Example 1 chain end-to-start into a closed Euler tour. -/
theorem example1Tour_chaining (i : Fin 5) :
    (example1Tour i).2.2.2.2 = (example1Tour (i + 1)).1 := by
  fin_cases i <;> decide

/-- Example 1 indexed by start vertex `x ∈ Fin 5`. -/
@[expose] def example1Paths : Fin 5 → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5
  | 0 => (0, 1, 2, 3, 4)
  | 1 => (1, 0, 3, 4, 2)
  | 2 => (2, 0, 4, 1, 3)
  | 3 => (3, 2, 1, 4, 0)
  | 4 => (4, 2, 0, 3, 1)

/-- `example1Tour` is a cyclic reordering of `example1Paths`. -/
theorem example1Tour_eq_example1Paths :
    ∀ i : Fin 5, example1Tour i = example1Paths (example1Tour i).1 := by
  intro i
  fin_cases i <;> rfl

/-- Example 1 is a valid Step-2 decomposition of `K_{5,5} \ M` for the identity matching
`M = {1A, 2B, 3C, 4D, 5E}`. -/
theorem example1Step2Decomp :
    IsStep2Decomp (completeBipartiteGraph (Fin 5) (Fin 5)) (1 : Equiv.Perm (Fin 5))
      example1Paths where
  bipartite := le_rfl
  regular := fun {_} ↦ isRegularOfDegree_completeBipartiteGraph_five
  matching_sub := matchingGraph_le_completeBipartiteGraph 1
  start_eq := by decide
  simple := by
    simp only [isSimplePath4_iff]
    decide
  center_bijective := Finite.injective_iff_bijective.mp fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [example1Paths] at hab ⊢
  end_bijective := Finite.injective_iff_bijective.mp fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [example1Paths] at hab ⊢
  edge_injective := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  edge_iff_residual := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp only [residualGraph_adj_iff, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inr, and_self, Sum.isRight_inl, Sum.isLeft_inr,
        matchingGraph_adj_inl_inr, Equiv.Perm.coe_one, id_eq] <;>
      decide

/-- The fourth-vertex map of Example 1 is `(1 ↦ D, 2 ↦ E, 3 ↦ B, 4 ↦ E, 5 ↦ D)`. -/
theorem example1_fourthVertexMap_eq :
    fourthVertexMap example1Paths = ![3, 4, 1, 4, 3] := by
  ext x
  fin_cases x <;> rfl

/-- The fourth-vertex map of Example 1 is a `2`-max function. -/
theorem example1_isKMax_two : IsKMax 2 (fourthVertexMap example1Paths) :=
  example1Step2Decomp.isKMax_two_fourthVertexMap

/-- The identity matching `1 : Equiv.Perm (Fin 5)` is an `f`-derangement of Example 1's
fourth-vertex map. -/
theorem example1_mem_permFDerangements :
    (1 : Equiv.Perm (Fin 5)) ∈ permFDerangements (fourthVertexMap example1Paths) := by
  intro x
  fin_cases x <;> decide

/-- Attaching `M = {1A, 2B, 3C, 4D, 5E}` to Example 1 yields an explicit `5`-part
`SimpleGraph.pathGraph 6`-design of `K_{5,5}`. -/
theorem example1_isGraphDesign_completeBipartiteGraph_five :
    SimpleGraph.IsGraphDesign (completeBipartiteGraph (Fin 5) (Fin 5))
      (SimpleGraph.pathGraph 6) example1Step2Decomp.extendedSubgraph :=
  example1Step2Decomp.isGraphDesign_extended_iff_mem_permFDerangements.mpr
    example1_mem_permFDerangements

/-- Existence form of Example 1: `K_{5,5}` admits a `5`-part decomposition into paths of length
`5` (`SimpleGraph.pathGraph 6`). -/
theorem example1_hasGraphDesign_completeBipartiteGraph_five :
    SimpleGraph.HasGraphDesign (completeBipartiteGraph (Fin 5) (Fin 5))
      (SimpleGraph.pathGraph 6) 5 :=
  example1Step2Decomp.hasGraphDesign_of_mem_permFDerangements example1_mem_permFDerangements

/-- Example 2 indexed by start vertex `x ∈ Fin 5`: `(1,B,5,A,2)`, `(2,D,3,A,4)`,
`(3,E,1,D,5)`, `(4,E,2,C,1)`, `(5,C,4,B,3)`. -/
@[expose] def example2Paths : Fin 5 → Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5
  | 0 => (0, 1, 4, 0, 1)
  | 1 => (1, 3, 2, 0, 3)
  | 2 => (2, 4, 0, 3, 4)
  | 3 => (3, 4, 1, 2, 0)
  | 4 => (4, 2, 3, 1, 2)

/-- Example 2 is also a valid Step-2 decomposition of `K_{5,5} \ M` for the identity matching. -/
theorem example2Step2Decomp :
    IsStep2Decomp (completeBipartiteGraph (Fin 5) (Fin 5)) (1 : Equiv.Perm (Fin 5))
      example2Paths where
  bipartite := le_rfl
  regular := fun {_} ↦ isRegularOfDegree_completeBipartiteGraph_five
  matching_sub := matchingGraph_le_completeBipartiteGraph 1
  start_eq := by decide
  simple := by
    simp only [isSimplePath4_iff]
    decide
  center_bijective := Finite.injective_iff_bijective.mp fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [example2Paths] at hab ⊢
  end_bijective := Finite.injective_iff_bijective.mp fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [example2Paths] at hab ⊢
  edge_injective := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  edge_iff_residual := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp only [residualGraph_adj_iff, completeBipartiteGraph_adj, Sum.isLeft_inl,
        Sum.isRight_inr, and_self, Sum.isRight_inl, Sum.isLeft_inr,
        matchingGraph_adj_inl_inr, Equiv.Perm.coe_one, id_eq] <;>
      decide

/-- The fourth-vertex map of Example 2 is `(1 ↦ A, 2 ↦ A, 3 ↦ D, 4 ↦ C, 5 ↦ B)`. -/
theorem example2_fourthVertexMap_eq :
    fourthVertexMap example2Paths = ![0, 0, 3, 2, 1] := by
  ext x
  fin_cases x <;> rfl

/-- The fourth-vertex map of Example 2 is a `2`-max function. -/
theorem example2_isKMax_two : IsKMax 2 (fourthVertexMap example2Paths) :=
  example2Step2Decomp.isKMax_two_fourthVertexMap

/-- In Example 2, the identity matching fails the `f`-derangement condition at `x = 0` (`1`):
`g(1) = A = f₂(1)`. -/
theorem example2_not_mem_permFDerangements :
    (1 : Equiv.Perm (Fin 5)) ∉ permFDerangements (fourthVertexMap example2Paths) := by
  intro h
  exact h 0 rfl

/-- In Example 2, the first extended walk `(A, 1, B, 5, A, 2)` repeats vertex `A` (`Sum.inr 0`)
at positions `0` and `4` and is therefore not a simple path. -/
theorem example2_first_walk_repeats_A :
    extendedWalkVert (1 : Equiv.Perm (Fin 5)) (example2Paths 0) 0 =
      extendedWalkVert (1 : Equiv.Perm (Fin 5)) (example2Paths 0) 4 ∧
    ¬ Function.Injective (extendedWalkVert (1 : Equiv.Perm (Fin 5)) (example2Paths 0)) := by
  refine ⟨rfl, fun hinj ↦ ?_⟩
  exact absurd (hinj (a₁ := 0) (a₂ := 4) rfl) (by decide)

/-- Consequently, Step 3 applied to Example 2 does not produce a `SimpleGraph.pathGraph 6`-design
of `K_{5,5}`. -/
theorem example2_not_isGraphDesign :
    ¬ SimpleGraph.IsGraphDesign (completeBipartiteGraph (Fin 5) (Fin 5))
      (SimpleGraph.pathGraph 6) example2Step2Decomp.extendedSubgraph := by
  rw [example2Step2Decomp.isGraphDesign_extended_iff_mem_permFDerangements]
  exact example2_not_mem_permFDerangements

end ConcreteExamples

end Papers.arxiv_2201_02332
