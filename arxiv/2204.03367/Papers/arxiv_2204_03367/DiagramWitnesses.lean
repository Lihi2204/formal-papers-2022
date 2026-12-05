module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudip Bera, "A matrix for counting paths in
   acyclic colored digraphs", arXiv:2204.03367 (v2), https://arxiv.org/abs/2204.03367, DOI:
   https://doi.org/10.1007/s00373-024-02785-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03367.Defs
public import Papers.arxiv_2204_03367.LinearSubdigraph
public import Papers.arxiv_2204_03367.Singularity

import Mathlib.Tactic

/-!
# 11-Vertex Diagram Witnesses for Linear Subdigraph Involution

Concrete 11-vertex colored-digraph linear subdigraphs `LinearSubdigraph.diagram1Perm` and
`LinearSubdigraph.diagram2Perm`, their orbit counts, singularity-point sets, and complexity
witnesses illustrating the Section 3 involution (Figure 3) of Sudip Bera, *A matrix for counting
paths in acyclic colored digraphs* (`arXiv:2204.03367` (v2), `GEN_OF_STANLEY_THM_5_R_1.tex`).

## Main declarations

* `LinearSubdigraph.diagram1Perm`, `LinearSubdigraph.diagram2Perm`,
  `LinearSubdigraph.diagram1Perm_mul_swap_eq`
* `LinearSubdigraph.diagram1Perm_orbitCount`, `LinearSubdigraph.diagram2Perm_orbitCount`
* `LinearSubdigraph.isPointOfSingularity_diagram1_iff`,
  `LinearSubdigraph.isPointOfSingularity_diagram2_iff`
* `LinearSubdigraph.diagram1_points_0`, `LinearSubdigraph.diagram1_not_singular_3`,
  `LinearSubdigraph.diagram1_points_7`, `LinearSubdigraph.diagram2_points_0`,
  `LinearSubdigraph.diagram2_points_7`
* `LinearSubdigraph.diagram1Perm_isComplex`, `LinearSubdigraph.diagram2Perm_isComplex`

## Source correspondence

* Section 3, proof of Theorem 5 (Figure 3 of `GEN_OF_STANLEY_THM_5_R_1.tex` is symbolic; these
  concrete 11-vertex witnesses are retained from the earlier preprint revision as an explicit
  computational test case for `LinearSubdigraph.involution`): `LinearSubdigraph.diagram1Perm`,
  `LinearSubdigraph.diagram2Perm`, `LinearSubdigraph.diagram1Perm_mul_swap_eq`,
  `LinearSubdigraph.diagram1_points_0`, `LinearSubdigraph.diagram1_not_singular_3`,
  `LinearSubdigraph.diagram1_points_7`, `LinearSubdigraph.diagram2_points_0`,
  `LinearSubdigraph.diagram2_points_7`.

## Formalization notes

Vertices `{0, ..., 10} : Fin 11` correspond to `{1, ..., 11}` under 1-based numbering in the paper.
-/

namespace Papers.arxiv_2204_03367

namespace LinearSubdigraph

@[expose] public section

section Witness

/-- First 11-vertex colored-digraph involution example: `(0 6 5 8 9 2 1)(3 4)(7 10)`
(corresponding to `(1 7 6 9 10 3 2)(4 5)(8 11)` under 1-based numbering). -/
def diagram1Perm : Equiv.Perm (Fin 11) where
  toFun := fun
    | 0 => 6 | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 8
    | 6 => 5 | 7 => 10 | 8 => 9 | 9 => 2 | 10 => 7
  invFun := fun
    | 0 => 1 | 1 => 2 | 2 => 9 | 3 => 4 | 4 => 3 | 5 => 6
    | 6 => 0 | 7 => 10 | 8 => 5 | 9 => 8 | 10 => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Second 11-vertex colored-digraph involution example: `(0 6 5 8 9 3 4 2 1)(7 10)`
(corresponding to `(1 7 6 9 10 4 5 3 2)(8 11)` under 1-based numbering). -/
def diagram2Perm : Equiv.Perm (Fin 11) where
  toFun := fun
    | 0 => 6 | 1 => 0 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 8
    | 6 => 5 | 7 => 10 | 8 => 9 | 9 => 3 | 10 => 7
  invFun := fun
    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 9 | 4 => 3 | 5 => 6
    | 6 => 0 | 7 => 10 | 8 => 5 | 9 => 8 | 10 => 7
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Multiplying `diagram1Perm` on the right by the transposition `Equiv.swap 9 4` merges the
cycle `(0 6 5 8 9 2 1)` and `(3 4)` into `diagram2Perm`. -/
theorem diagram1Perm_mul_swap_eq :
    diagram1Perm * Equiv.swap 9 4 = diagram2Perm := by
  ext x
  fin_cases x <;> rfl

private def diagram1Orb : Fin 11 → Fin 3
  | 0 => 0 | 6 => 0 | 5 => 0 | 8 => 0 | 9 => 0 | 2 => 0 | 1 => 0
  | 3 => 1 | 4 => 1
  | 7 => 2 | 10 => 2

private def diagram1Rep : Fin 3 → Fin 11
  | 0 => 0 | 1 => 3 | 2 => 7

private lemma diagram1Orb_comp : ∀ z, diagram1Orb (diagram1Perm z) = diagram1Orb z := by
  intro z
  fin_cases z <;> rfl

private lemma diagram1Perm_sameCycle_rep (x : Fin 11) :
    diagram1Perm.SameCycle (diagram1Rep (diagram1Orb x)) x := by
  fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨1, rfl⟩

private lemma diagram1Perm_sameCycle_iff (x y : Fin 11) :
    diagram1Perm.SameCycle x y ↔ diagram1Orb x = diagram1Orb y := by
  constructor
  · intro h
    exact h.apply_eq_of_apply_eq diagram1Orb_comp
  · intro h
    have hx := diagram1Perm_sameCycle_rep x
    have hy := diagram1Perm_sameCycle_rep y
    rw [h] at hx
    exact hx.symm.trans hy

private def diagram2Orb : Fin 11 → Fin 2
  | 0 => 0 | 6 => 0 | 5 => 0 | 8 => 0 | 9 => 0 | 3 => 0 | 4 => 0 | 2 => 0 | 1 => 0
  | 7 => 1 | 10 => 1

private def diagram2Rep : Fin 2 → Fin 11
  | 0 => 0 | 1 => 7

private lemma diagram2Orb_comp : ∀ z, diagram2Orb (diagram2Perm z) = diagram2Orb z := by
  intro z
  fin_cases z <;> rfl

private lemma diagram2Perm_sameCycle_rep (x : Fin 11) :
    diagram2Perm.SameCycle (diagram2Rep (diagram2Orb x)) x := by
  fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨1, rfl⟩

private lemma diagram2Perm_sameCycle_iff (x y : Fin 11) :
    diagram2Perm.SameCycle x y ↔ diagram2Orb x = diagram2Orb y := by
  constructor
  · intro h
    exact h.apply_eq_of_apply_eq diagram2Orb_comp
  · intro h
    have hx := diagram2Perm_sameCycle_rep x
    have hy := diagram2Perm_sameCycle_rep y
    rw [h] at hx
    exact hx.symm.trans hy

/-- `diagram1Perm` has `3` cycles: `(0 6 5 8 9 2 1)`, `(3 4)`, and `(7 10)`. -/
theorem diagram1Perm_orbitCount : TauCeti.orbitCount diagram1Perm = 3 := by
  rw [TauCeti.orbitCount_def]
  let e : Quotient (Equiv.Perm.SameCycle.setoid diagram1Perm) ≃ Fin 3 :=
    { toFun := Quotient.lift diagram1Orb fun _ _ h ↦ h.apply_eq_of_apply_eq diagram1Orb_comp
      invFun := fun i ↦ Quotient.mk _ (diagram1Rep i)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        Quotient.sound (diagram1Perm_sameCycle_rep x)
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `diagram2Perm` has `2` cycles: `(0 6 5 8 9 3 4 2 1)` and `(7 10)`. -/
theorem diagram2Perm_orbitCount : TauCeti.orbitCount diagram2Perm = 2 := by
  rw [TauCeti.orbitCount_def]
  let e : Quotient (Equiv.Perm.SameCycle.setoid diagram2Perm) ≃ Fin 2 :=
    { toFun := Quotient.lift diagram2Orb fun _ _ h ↦ h.apply_eq_of_apply_eq diagram2Orb_comp
      invFun := fun i ↦ Quotient.mk _ (diagram2Rep i)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
        Quotient.sound (diagram2Perm_sameCycle_rep x)
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Explicit characterization of `IsPointOfSingularity diagram1Perm v w`. -/
theorem isPointOfSingularity_diagram1_iff (v w : Fin 11) :
    IsPointOfSingularity diagram1Perm v w ↔
      ((¬ diagram1Perm.SameCycle v w ∧ diagram1Perm w ≠ w ∧
          (∃ u : Fin 11, diagram1Perm.SameCycle v u ∧ u < w) ∧
          (∃ u : Fin 11, diagram1Perm.SameCycle v u ∧ w < u)) ∨
        (diagram1Perm.SameCycle v w ∧
          (∃ u : Fin 11, diagram1Perm.SameCycle w u ∧ u < w) ∧
          w < diagram1Perm⁻¹ w ∧ w < diagram1Perm w)) := by
  rw [isPointOfSingularity_def, isEnclosedBy_def, isIDICorner_iff,
    cycleMin_lt_iff_exists, lt_cycleMax_iff_exists, ne_cycleMin_iff_exists]

/-- Explicit characterization of `IsPointOfSingularity diagram2Perm v w`. -/
theorem isPointOfSingularity_diagram2_iff (v w : Fin 11) :
    IsPointOfSingularity diagram2Perm v w ↔
      ((¬ diagram2Perm.SameCycle v w ∧ diagram2Perm w ≠ w ∧
          (∃ u : Fin 11, diagram2Perm.SameCycle v u ∧ u < w) ∧
          (∃ u : Fin 11, diagram2Perm.SameCycle v u ∧ w < u)) ∨
        (diagram2Perm.SameCycle v w ∧
          (∃ u : Fin 11, diagram2Perm.SameCycle w u ∧ u < w) ∧
          w < diagram2Perm⁻¹ w ∧ w < diagram2Perm w)) := by
  rw [isPointOfSingularity_def, isEnclosedBy_def, isIDICorner_iff,
    cycleMin_lt_iff_exists, lt_cycleMax_iff_exists, ne_cycleMin_iff_exists]

/-- The points of singularity of the cycle `(0 6 5 8 9 2 1)` in `diagram1Perm` are
`{3, 4, 5, 7}` (corresponding to `{4, 5, 6, 8}` under 1-based numbering). -/
theorem diagram1_points_0 :
    Finset.univ.filter (IsPointOfSingularity diagram1Perm 0) = {3, 4, 5, 7} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, isPointOfSingularity_diagram1_iff, diagram1Perm_sameCycle_iff]
  fin_cases w <;> decide

/-- The cycle `(3 4)` in `diagram1Perm` has no points of singularity and is therefore not
singular. -/
theorem diagram1_not_singular_3 : ¬ IsSingularCycle diagram1Perm 3 := by
  rw [isSingularCycle_def]
  rintro ⟨w, hw⟩
  rw [isPointOfSingularity_diagram1_iff] at hw
  simp only [diagram1Perm_sameCycle_iff] at hw
  fin_cases w <;> exact absurd hw (by decide)

/-- The points of singularity of the cycle `(7 10)` in `diagram1Perm` are `{8, 9}`
(corresponding to `{9, 10}` under 1-based numbering). -/
theorem diagram1_points_7 :
    Finset.univ.filter (IsPointOfSingularity diagram1Perm 7) = {8, 9} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, isPointOfSingularity_diagram1_iff, diagram1Perm_sameCycle_iff]
  fin_cases w <;> decide

/-- The points of singularity of the cycle `(0 6 5 8 9 3 4 2 1)` in `diagram2Perm` are
`{3, 5, 7}` (corresponding to `{4, 6, 8}` under 1-based numbering). -/
theorem diagram2_points_0 :
    Finset.univ.filter (IsPointOfSingularity diagram2Perm 0) = {3, 5, 7} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, isPointOfSingularity_diagram2_iff, diagram2Perm_sameCycle_iff]
  fin_cases w <;> decide

/-- The points of singularity of the cycle `(7 10)` in `diagram2Perm` are `{8, 9}`
(corresponding to `{9, 10}` under 1-based numbering). -/
theorem diagram2_points_7 :
    Finset.univ.filter (IsPointOfSingularity diagram2Perm 7) = {8, 9} := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, isPointOfSingularity_diagram2_iff, diagram2Perm_sameCycle_iff]
  fin_cases w <;> decide

/-- `diagram1Perm` is a complex linear subdigraph. -/
theorem diagram1Perm_isComplex : IsComplex diagram1Perm := by
  rw [isComplex_iff_exists_isSingularCycle]
  refine ⟨0, 5, ?_⟩
  rw [isPointOfSingularity_diagram1_iff]
  simp only [diagram1Perm_sameCycle_iff]
  decide

/-- `diagram2Perm` is a complex linear subdigraph. -/
theorem diagram2Perm_isComplex : IsComplex diagram2Perm := by
  rw [isComplex_iff_exists_isSingularCycle]
  refine ⟨0, 3, ?_⟩
  rw [isPointOfSingularity_diagram2_iff]
  decide

end Witness

end

end LinearSubdigraph

end Papers.arxiv_2204_03367
