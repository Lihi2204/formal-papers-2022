module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Břetislav Šopík, Tomáš Strenáčik, "Tree
   edit distance for hierarchical data compatible with HMIL paradigm", arXiv:2208.00782,
   https://arxiv.org/abs/2208.00782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00782.Lemma1
public import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-!
# Recursive Algorithm and Proof of Minimum Cost (Section 4)

Formalizes Section 4 (`Algorithm for calculating the minimum cost`, `main.tex:423–485`) of
Šopík and Strenáčik (`arXiv:2208.00782`), proving that every recursive formula computes the exact
minimum-cost mapping distance `editDist` (Section 4.1) and connecting the Bag matching step to
`Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching` from `CslibFrontier`.

## Main definitions

- `kroneckerDelta`: Kronecker delta `δ(x, y)` (equation (15), `main.tex:455–460`).
- `bagCostMatrix`: square matrix `Δ` of size `max(m, n)` for Bag child matching
  (equation (17), `main.tex:467–474`).
- `matchingIndicatorCost`: indicator-matrix sum `∑_{i,j} M_{ij} Δ_{ij}` (equation (16),
  `main.tex:464`).

## Main results

- `editDist_none_none`, `editDist_removal_value`, `editDist_removal_object`,
  `editDist_removal_bag`, `editDist_insertion_value`, `editDist_insertion_object`,
  `editDist_insertion_bag`: empty-tree (equation (9)), removal (equation (10)), and insertion
  (equation (11)) rules.
- `editDist_nodes_neq`: mismatched root node types (equation (12)).
- `editDist_nodes_value`: Value-to-Value distance (equation (13)).
- `editDist_nodes_object`: Object-to-Object Kronecker-delta formula (equation (14)).
- `editDist_nodes_bag`: Bag-to-Bag minimum-cost perfect matching formula (equations (16)–(17)).
-/

public section

namespace Papers.arxiv_2208_00782

universe u

section BasicRules

variable {Num : Type u}

/-- `editDist γ T₁ T₂` is a lower bound on the cost of every edit distance mapping. -/
theorem editDist_le_mappingCost (γ : CostFunction Num) {T₁ T₂ : Option (RLT Num)}
    (M : EditMapping T₁ T₂) : editDist γ T₁ T₂ ≤ M.cost γ :=
  (isLeast_editDist_mapping γ T₁ T₂).2 ⟨M, rfl⟩

/-- Every pair of optional valid RLTs admits an optimal edit distance mapping attaining
`editDist γ T₁ T₂`. -/
theorem exists_optimal_mapping (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    ∃ M : EditMapping T₁ T₂, M.cost γ = editDist γ T₁ T₂ :=
  (isLeast_editDist_mapping γ T₁ T₂).1

/-- Edit distance is always non-negative. -/
theorem editDist_nonneg (γ : CostFunction Num) (T₁ T₂ : Option (RLT Num)) :
    0 ≤ editDist γ T₁ T₂ := by
  obtain ⟨M, hM⟩ := exists_optimal_mapping γ T₁ T₂
  rw [← hM]
  exact M.cost_nonneg γ

/-- Edit distance between two non-empty trees is at most deleting the first and inserting the
second. -/
theorem editDist_le_del_add_ins (γ : CostFunction Num) (A B : RLT Num) :
    editDist γ (some A) (some B) ≤ delTreeCost γ A.raw + insTreeCost γ B.raw := by
  have h := editDist_le_mappingCost γ (EditMapping.empty (some A) (some B))
  rwa [EditMapping.cost_empty_some_some] at h

/-- **Section 4, equation (9)** (`main.tex:428`): `d(Λ, Λ) = 0`. -/
theorem editDist_none_none (γ : CostFunction Num) :
    editDist γ none none = 0 := by
  obtain ⟨M, hM⟩ := exists_optimal_mapping γ none none
  rw [← hM, M.eq_empty_none_none, EditMapping.cost_empty_none_none]

/-- Edit distance from a non-empty tree `A` to `Λ` equals `delTreeCost γ A.raw`. -/
theorem editDist_some_none (γ : CostFunction Num) (A : RLT Num) :
    editDist γ (some A) none = delTreeCost γ A.raw := by
  obtain ⟨M, hM⟩ := exists_optimal_mapping γ (some A) none
  rw [← hM, M.eq_empty_of_right_none, EditMapping.cost_empty_some_none]

/-- Edit distance from `Λ` to a non-empty tree `B` equals `insTreeCost γ B.raw`. -/
theorem editDist_none_some (γ : CostFunction Num) (B : RLT Num) :
    editDist γ none (some B) = insTreeCost γ B.raw := by
  obtain ⟨M, hM⟩ := exists_optimal_mapping γ none (some B)
  rw [← hM, M.eq_empty_of_left_none, EditMapping.cost_empty_none_some]

/-- **Section 4, equation (10)** (`edit_distance_removal`, `main.tex:429`) for Value leaves. -/
theorem editDist_removal_value (γ : CostFunction Num) (v : JsonValue Num) :
    editDist γ (some (RLT.value v)) none = γ.delCost (.value v) := by
  rw [editDist_some_none, RLT.raw_value]
  exact delTreeCost_of_isLeaf γ (T := RawRLT.value v) trivial

/-- **Section 4, equation (10)** (`edit_distance_removal`, `main.tex:429`) for Object trees:
`d(A, Λ) = ∑_{i=1}^m d(A_i, Λ) + γ(a, λ)`. -/
theorem editDist_removal_object (γ : CostFunction Num) {cs : List (String × RawRLT Num)}
    (h : (RawRLT.object cs).IsValid) :
    editDist γ (some ⟨.object cs, h⟩) none =
      (∑ i : Fin cs.length, editDist γ (some ⟨(cs[i.val]).2,
        by cases h with | object _ _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩) none) +
      γ.delCost .object := by
  rw [editDist_some_none, delTreeCost_object]
  have hsum : ∑ i : Fin cs.length, editDist γ (some ⟨(cs[i.val]).2,
      by cases h with | object _ _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩) none =
      ∑ i : Fin cs.length, delTreeCost γ (cs[i.val]).2 :=
    Finset.sum_congr rfl fun i _ ↦ editDist_some_none γ _
  rw [hsum, add_comm]

/-- **Section 4, equation (10)** (`edit_distance_removal`, `main.tex:429`) for Bag trees:
`d(A, Λ) = ∑_{i=1}^m d(A_i, Λ) + γ(a, λ)`. -/
theorem editDist_removal_bag (γ : CostFunction Num) {cs : List (RawRLT Num)}
    (h : (RawRLT.bag cs).IsValid) :
    editDist γ (some ⟨.bag cs, h⟩) none =
      (∑ i : Fin cs.length, editDist γ (some ⟨cs[i.val],
        by cases h with | bag _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩) none) +
      γ.delCost .bag := by
  rw [editDist_some_none, delTreeCost_bag]
  have hsum : ∑ i : Fin cs.length, editDist γ (some ⟨cs[i.val],
      by cases h with | bag _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩) none =
      ∑ i : Fin cs.length, delTreeCost γ cs[i.val] :=
    Finset.sum_congr rfl fun i _ ↦ editDist_some_none γ _
  rw [hsum, add_comm]

/-- **Section 4, equation (11)** (`edit_distance_insertion`, `main.tex:430`) for Value leaves. -/
theorem editDist_insertion_value (γ : CostFunction Num) (v : JsonValue Num) :
    editDist γ none (some (RLT.value v)) = γ.insCost (.value v) := by
  rw [editDist_none_some, RLT.raw_value]
  exact insTreeCost_of_isLeaf γ (T := RawRLT.value v) trivial

/-- **Section 4, equation (11)** (`edit_distance_insertion`, `main.tex:430`) for Object trees:
`d(Λ, A) = γ(λ, a) + ∑_{i=1}^m d(Λ, A_i)`. -/
theorem editDist_insertion_object (γ : CostFunction Num) {cs : List (String × RawRLT Num)}
    (h : (RawRLT.object cs).IsValid) :
    editDist γ none (some ⟨.object cs, h⟩) =
      γ.insCost .object +
      ∑ i : Fin cs.length, editDist γ none (some ⟨(cs[i.val]).2,
        by cases h with | object _ _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩) := by
  rw [editDist_none_some, insTreeCost_object]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (editDist_none_some γ ⟨(cs[i.val]).2,
    by cases h with | object _ _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩).symm

/-- **Section 4, equation (11)** (`edit_distance_insertion`, `main.tex:430`) for Bag trees:
`d(Λ, A) = γ(λ, a) + ∑_{i=1}^m d(Λ, A_i)`. -/
theorem editDist_insertion_bag (γ : CostFunction Num) {cs : List (RawRLT Num)}
    (h : (RawRLT.bag cs).IsValid) :
    editDist γ none (some ⟨.bag cs, h⟩) =
      γ.insCost .bag +
      ∑ i : Fin cs.length, editDist γ none (some ⟨cs[i.val],
        by cases h with | bag _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩) := by
  rw [editDist_none_some, insTreeCost_bag]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (editDist_none_some γ ⟨cs[i.val],
    by cases h with | bag _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩).symm

/-- **Section 4, equation (12)** (`edit_distance_nodes_neq`, `main.tex:437`): if `ν(a) ≠ ν(b)`,
then `d(A, B) = d(A, Λ) + d(Λ, B)`. -/
theorem editDist_nodes_neq (γ : CostFunction Num) {A B : RLT Num}
    (hne : A.rootType ≠ B.rootType) :
    editDist γ (some A) (some B) = editDist γ (some A) none + editDist γ none (some B) := by
  obtain ⟨M, hM⟩ := exists_optimal_mapping γ (some A) (some B)
  have hnot : ([], []) ∉ M.pairs := by
    intro hmem
    have hst := (M.same_type ([], []) hmem).1
    simp only [optNodeTypeAt_some, RawRLT.nodeTypeAt_nil, Option.some.injEq] at hst
    exact hne (by simpa [RLT.rootType_eq_raw] using hst)
  have hempty : M.pairs = ∅ := M.eq_empty_of_root_not_mem hnot
  rw [← hM, M.cost_eq_cost_empty_of_pairs_eq_empty γ hempty, EditMapping.cost_empty_some_some,
    editDist_some_none, editDist_none_some]

/-- **Section 4, equation (13)** (`edit_distance_nodes_value`, `main.tex:441–445`): for Value
leaves `a, b`, `d(A, B) = γ(a, b)` when `τ(a) = τ(b)` and `γ(a, λ) + γ(λ, b)` when `τ(a) ≠ τ(b)`. -/
theorem editDist_nodes_value (γ : CostFunction Num) (v₁ v₂ : JsonValue Num) :
    editDist γ (some (RLT.value v₁)) (some (RLT.value v₂)) =
      if v₁.dataType = v₂.dataType then
        γ.cost (some (.value v₁)) (some (.value v₂))
      else
        γ.delCost (.value v₁) + γ.insCost (.value v₂) := by
  by_cases hτ : v₁.dataType = v₂.dataType
  · simp only [hτ, ite_true]
    refine le_antisymm ?_ ?_
    · have h := editDist_le_mappingCost γ (EditMapping.ofValuePair hτ)
      rwa [EditMapping.cost_ofValuePair] at h
    · obtain ⟨M, hM⟩ := exists_optimal_mapping γ (some (RLT.value v₁)) (some (RLT.value v₂))
      rw [← hM]
      by_cases hroot : ([], []) ∈ M.pairs
      · exact le_of_eq (M.cost_eq_value_of_root_mem γ hroot).symm
      · have hempty : M.pairs = ∅ := M.eq_empty_of_root_not_mem hroot
        rw [M.cost_eq_cost_empty_of_pairs_eq_empty γ hempty, EditMapping.cost_empty_some_some,
          RLT.raw_value, RLT.raw_value]
        rw [delTreeCost_of_isLeaf γ (T := RawRLT.value v₁) trivial,
          insTreeCost_of_isLeaf γ (T := RawRLT.value v₂) trivial]
        exact γ.cost_triangle (some (.value v₁)) (some (.value v₂)) none
          ((compatible_value_value_iff v₁ v₂).mpr hτ) trivial trivial
  · simp only [hτ, ite_false]
    obtain ⟨M, hM⟩ := exists_optimal_mapping γ (some (RLT.value v₁)) (some (RLT.value v₂))
    have hnot : ([], []) ∉ M.pairs := by
      intro hmem
      have hdt := (M.same_type ([], []) hmem).2
      simp only [optDataTypeAt_some, RLT.raw_value, RawRLT.dataTypeAt_nil,
        RawRLT.rootDataType_value, Option.some.injEq] at hdt
      exact hτ hdt
    have hempty : M.pairs = ∅ := M.eq_empty_of_root_not_mem hnot
    rw [← hM, M.cost_eq_cost_empty_of_pairs_eq_empty γ hempty, EditMapping.cost_empty_some_some,
      RLT.raw_value, RLT.raw_value]
    rw [delTreeCost_of_isLeaf γ (T := RawRLT.value v₁) trivial,
      insTreeCost_of_isLeaf γ (T := RawRLT.value v₂) trivial]
    rfl

end BasicRules

section ObjectRule

variable {Num : Type u}

/-- Kronecker delta function `δ(x, y)` (equation (15), `main.tex:455–460`). -/
@[expose] def kroneckerDelta {α : Type*} [DecidableEq α] (x y : α) : ℝ :=
  if x = y then 1 else 0

/-- Kronecker delta on equal arguments evaluates to `1`. -/
@[simp] theorem kroneckerDelta_self {α : Type*} [DecidableEq α] (x : α) :
    kroneckerDelta x x = 1 := by
  simp [kroneckerDelta]

/-- Kronecker delta on distinct arguments evaluates to `0`. -/
theorem kroneckerDelta_of_ne {α : Type*} [DecidableEq α] {x y : α} (h : x ≠ y) :
    kroneckerDelta x y = 0 := by
  simp [kroneckerDelta, h]

/-- Conditional expression for `kroneckerDelta`. -/
theorem kroneckerDelta_eq_ite {α : Type*} [DecidableEq α] (x y : α) :
    kroneckerDelta x y = if x = y then 1 else 0 := rfl

/-- Helper: rebalancing inequality when extending a partial bijection `P ⊆ P_full` where each
added pair satisfies `f ij ≤ gL ij.1 + gR ij.2`. -/
private theorem sum_partial_rebalance_le {m n : ℕ}
    {P P_full : Finset (Fin m × Fin n)} (hsub : P ⊆ P_full)
    (h11 : ∀ p₁ ∈ P_full, ∀ p₂ ∈ P_full, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)
    (f : Fin m × Fin n → ℝ) (gL : Fin m → ℝ) (gR : Fin n → ℝ)
    (hle : ∀ ij ∈ P_full \ P, f ij ≤ gL ij.1 + gR ij.2) :
    (∑ ij ∈ P_full, f ij) +
      (∑ i ∈ Finset.univ \ P_full.image Prod.fst, gL i) +
      (∑ j ∈ Finset.univ \ P_full.image Prod.snd, gR j) ≤
    (∑ ij ∈ P, f ij) +
      (∑ i ∈ Finset.univ \ P.image Prod.fst, gL i) +
      (∑ j ∈ Finset.univ \ P.image Prod.snd, gR j) := by
  have hsumP : ∑ ij ∈ P_full, f ij ≤
      (∑ ij ∈ P, f ij) + ∑ ij ∈ P_full \ P, (gL ij.1 + gR ij.2) := by
    rw [← Finset.sum_sdiff hsub, add_comm]
    exact add_le_add (le_refl _) (Finset.sum_le_sum hle)
  have hdiffL : Finset.univ \ P.image Prod.fst =
      (Finset.univ \ P_full.image Prod.fst) ∪ (P_full \ P).image Prod.fst := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hnot
      by_cases hP : ∃ ij ∈ P_full, ij.1 = i
      · obtain ⟨ij, hij, rfl⟩ := hP
        exact Or.inr ⟨ij, ⟨hij, fun ha ↦ hnot ⟨ij, ha, rfl⟩⟩, rfl⟩
      · exact Or.inl hP
    · rintro (hnot | ⟨ij, ⟨hij, hna⟩, rfl⟩)
      · rintro ⟨ab, hab, rfl⟩; exact hnot ⟨ab, hsub hab, rfl⟩
      · rintro ⟨ab, hab, heq⟩
        exact hna ((Prod.ext heq ((h11 ab (hsub hab) ij hij).mp heq)) ▸ hab)
  have hdisjL : Disjoint (Finset.univ \ P_full.image Prod.fst) ((P_full \ P).image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_image.mpr ⟨ij, (Finset.mem_sdiff.mp hij).1, rfl⟩)
  have hdiffR : Finset.univ \ P.image Prod.snd =
      (Finset.univ \ P_full.image Prod.snd) ∪ (P_full \ P).image Prod.snd := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hnot
      by_cases hP : ∃ ij ∈ P_full, ij.2 = j
      · obtain ⟨ij, hij, rfl⟩ := hP
        exact Or.inr ⟨ij, ⟨hij, fun ha ↦ hnot ⟨ij, ha, rfl⟩⟩, rfl⟩
      · exact Or.inl hP
    · rintro (hnot | ⟨ij, ⟨hij, hna⟩, rfl⟩)
      · rintro ⟨ab, hab, rfl⟩; exact hnot ⟨ab, hsub hab, rfl⟩
      · rintro ⟨ab, hab, heq⟩
        exact hna ((Prod.ext ((h11 ab (hsub hab) ij hij).mpr heq) heq) ▸ hab)
  have hdisjR : Disjoint (Finset.univ \ P_full.image Prod.snd) ((P_full \ P).image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hj2
    exact (Finset.mem_sdiff.mp hj1).2 (Finset.mem_image.mpr ⟨ij, (Finset.mem_sdiff.mp hij).1, rfl⟩)
  have hsumL : ∑ i ∈ Finset.univ \ P.image Prod.fst, gL i =
      (∑ i ∈ Finset.univ \ P_full.image Prod.fst, gL i) + ∑ ij ∈ P_full \ P, gL ij.1 := by
    rw [hdiffL, Finset.sum_union hdisjL, Finset.sum_image]
    intro a ha b hb hfst
    exact Prod.ext hfst ((h11 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1).mp hfst)
  have hsumR : ∑ j ∈ Finset.univ \ P.image Prod.snd, gR j =
      (∑ j ∈ Finset.univ \ P_full.image Prod.snd, gR j) + ∑ ij ∈ P_full \ P, gR ij.2 := by
    rw [hdiffR, Finset.sum_union hdisjR, Finset.sum_image]
    intro a ha b hb hsnd
    exact Prod.ext ((h11 a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).1).mpr hsnd) hsnd
  rw [hsumL, hsumR]
  rw [Finset.sum_add_distrib] at hsumP
  linarith

/-- Index-set form of the Object-to-Object edit distance formula (Section 4, equation (14)). -/
theorem editDist_nodes_object_pairs (γ : CostFunction Num)
    {cs₁ cs₂ : List (String × RawRLT Num)}
    (h₁ : (RawRLT.object cs₁).IsValid) (h₂ : (RawRLT.object cs₂).IsValid) :
    let P : Finset (Fin cs₁.length × Fin cs₂.length) :=
      Finset.univ.filter fun p ↦ (cs₁[p.1.val]).1 = (cs₂[p.2.val]).1
    editDist γ (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩) =
      (∑ p ∈ P, editDist γ
        (some ⟨(cs₁[p.1.val]).2,
          by cases h₁ with | object _ _ h => exact h _ (List.getElem_mem p.1.isLt)⟩)
        (some ⟨(cs₂[p.2.val]).2,
          by cases h₂ with | object _ _ h => exact h _ (List.getElem_mem p.2.isLt)⟩)) +
      (∑ i ∈ Finset.univ \ P.image Prod.fst, editDist γ
        (some ⟨(cs₁[i.val]).2,
          by cases h₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩) none) +
      (∑ j ∈ Finset.univ \ P.image Prod.snd, editDist γ none
        (some ⟨(cs₂[j.val]).2,
          by cases h₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩)) := by
  intro P
  have hnd₁ : (cs₁.map Prod.fst).Nodup := by cases h₁ with | object _ h _ => exact h
  have hnd₂ : (cs₂.map Prod.fst).Nodup := by cases h₂ with | object _ h _ => exact h
  have hcs₁ : ∀ p ∈ cs₁, p.2.IsValid := by cases h₁ with | object _ _ h => exact h
  have hcs₂ : ∀ p ∈ cs₂, p.2.IsValid := by cases h₂ with | object _ _ h => exact h
  have h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
    intro p₁ hp₁ p₂ hp₂
    have hk1 : (cs₁[p₁.1.val]).1 = (cs₂[p₁.2.val]).1 := (Finset.mem_filter.mp hp₁).2
    have hk2 : (cs₁[p₂.1.val]).1 = (cs₂[p₂.2.val]).1 := (Finset.mem_filter.mp hp₂).2
    constructor
    · intro hfst
      have h1eq : (cs₁[p₁.1.val]).1 = (cs₁[p₂.1.val]).1 :=
        congrArg (fun i : Fin cs₁.length ↦ (cs₁[i.val]).1) hfst
      have hkey : (cs₂[p₁.2.val]).1 = (cs₂[p₂.2.val]).1 := hk1.symm.trans (h1eq.trans hk2)
      have hinj := List.nodup_iff_injective_getElem.mp hnd₂
      have heq : (⟨p₁.2.val, by simp⟩ : Fin (cs₂.map Prod.fst).length) = ⟨p₂.2.val, by simp⟩ :=
        hinj (by simpa [List.getElem_map] using hkey)
      exact Fin.ext (congrArg (fun x : Fin (cs₂.map Prod.fst).length ↦ x.val) heq)
    · intro hsnd
      have h2eq : (cs₂[p₁.2.val]).1 = (cs₂[p₂.2.val]).1 :=
        congrArg (fun j : Fin cs₂.length ↦ (cs₂[j.val]).1) hsnd
      have hkey : (cs₁[p₁.1.val]).1 = (cs₁[p₂.1.val]).1 := hk1.trans (h2eq.trans hk2.symm)
      have hinj := List.nodup_iff_injective_getElem.mp hnd₁
      have heq : (⟨p₁.1.val, by simp⟩ : Fin (cs₁.map Prod.fst).length) = ⟨p₂.1.val, by simp⟩ :=
        hinj (by simpa [List.getElem_map] using hkey)
      exact Fin.ext (congrArg (fun x : Fin (cs₁.map Prod.fst).length ↦ x.val) heq)
  let c₁ : Fin cs₁.length → RLT Num := fun i ↦ ⟨(cs₁[i.val]).2, hcs₁ _ (List.getElem_mem i.isLt)⟩
  let c₂ : Fin cs₂.length → RLT Num := fun j ↦ ⟨(cs₂[j.val]).2, hcs₂ _ (List.getElem_mem j.isLt)⟩
  refine le_antisymm ?_ ?_
  · let Mchild : ∀ i j, EditMapping (some (c₁ i)) (some (c₂ j)) := fun i j ↦
      Classical.choose (exists_optimal_mapping γ (some (c₁ i)) (some (c₂ j)))
    have hMchild : ∀ i j, (Mchild i j).cost γ = editDist γ (some (c₁ i)) (some (c₂ j)) := fun i j ↦
      Classical.choose_spec (exists_optimal_mapping γ (some (c₁ i)) (some (c₂ j)))
    let M := EditMapping.ofObjChildren h₁ h₂ P h11
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) Mchild
    have hle := editDist_le_mappingCost γ M
    rw [EditMapping.cost_ofObjChildren] at hle
    have h1 : ∑ p ∈ P, (Mchild p.1 p.2).cost γ =
        ∑ p ∈ P, editDist γ (some (c₁ p.1)) (some (c₂ p.2)) :=
      Finset.sum_congr rfl fun p _ ↦ hMchild p.1 p.2
    have h2 : ∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ (cs₁[i.val]).2 =
        ∑ i ∈ Finset.univ \ P.image Prod.fst, editDist γ (some (c₁ i)) none :=
      Finset.sum_congr rfl fun i _ ↦ (editDist_some_none γ (c₁ i)).symm
    have h3 : ∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ (cs₂[j.val]).2 =
        ∑ j ∈ Finset.univ \ P.image Prod.snd, editDist γ none (some (c₂ j)) :=
      Finset.sum_congr rfl fun j _ ↦ (editDist_none_some γ (c₂ j)).symm
    simpa only [h1, h2, h3] using hle
  · obtain ⟨M, hM⟩ := exists_optimal_mapping γ (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩)
    rw [← hM]
    by_cases hroot : ([], []) ∈ M.pairs
    · rw [M.cost_eq_sum_objChildren γ hroot]
      have hsub : M.objChildPairs ⊆ P := fun p hp ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.objChildPairs_key_eq hp⟩
      have hreb := sum_partial_rebalance_le hsub h11
        (fun p ↦ editDist γ (some (c₁ p.1)) (some (c₂ p.2)))
        (fun i ↦ editDist γ (some (c₁ i)) none)
        (fun j ↦ editDist γ none (some (c₂ j)))
        (fun ij _ ↦ by
          rw [editDist_some_none, editDist_none_some]
          exact editDist_le_del_add_ins γ (c₁ ij.1) (c₂ ij.2))
      refine le_trans hreb ?_
      have h1 : ∑ p ∈ M.objChildPairs, editDist γ (some (c₁ p.1)) (some (c₂ p.2)) ≤
          ∑ p ∈ M.objChildPairs, (M.restrictObjChild p.1 p.2).cost γ :=
        Finset.sum_le_sum fun p _ ↦ editDist_le_mappingCost γ (M.restrictObjChild p.1 p.2)
      have h2 : ∑ i ∈ Finset.univ \ M.objChildPairs.image Prod.fst, editDist γ (some (c₁ i)) none =
          ∑ i ∈ Finset.univ \ M.objChildPairs.image Prod.fst, delTreeCost γ (cs₁[i.val]).2 :=
        Finset.sum_congr rfl fun i _ ↦ editDist_some_none γ (c₁ i)
      have h3 : ∑ j ∈ Finset.univ \ M.objChildPairs.image Prod.snd, editDist γ none (some (c₂ j)) =
          ∑ j ∈ Finset.univ \ M.objChildPairs.image Prod.snd, insTreeCost γ (cs₂[j.val]).2 :=
        Finset.sum_congr rfl fun j _ ↦ editDist_none_some γ (c₂ j)
      rw [h2, h3]
      linarith
    · have hempty : M.pairs = ∅ := M.eq_empty_of_root_not_mem hroot
      rw [M.cost_eq_cost_empty_of_pairs_eq_empty γ hempty, EditMapping.cost_empty_some_some,
        delTreeCost_object, insTreeCost_object]
      have hreb := sum_partial_rebalance_le (Finset.empty_subset P) h11
        (fun p ↦ editDist γ (some (c₁ p.1)) (some (c₂ p.2)))
        (fun i ↦ editDist γ (some (c₁ i)) none)
        (fun j ↦ editDist γ none (some (c₂ j)))
        (fun ij _ ↦ by
          rw [editDist_some_none, editDist_none_some]
          exact editDist_le_del_add_ins γ (c₁ ij.1) (c₂ ij.2))
      have hL : ∑ i : Fin cs₁.length, editDist γ (some (c₁ i)) none =
          ∑ i : Fin cs₁.length, delTreeCost γ (cs₁[i.val]).2 :=
        Finset.sum_congr rfl fun i _ ↦ editDist_some_none γ (c₁ i)
      have hR : ∑ j : Fin cs₂.length, editDist γ none (some (c₂ j)) =
          ∑ j : Fin cs₂.length, insTreeCost γ (cs₂[j.val]).2 :=
        Finset.sum_congr rfl fun j _ ↦ editDist_none_some γ (c₂ j)
      have hdel0 : 0 ≤ γ.delCost .object := γ.delCost_nonneg .object
      have hins0 : 0 ≤ γ.insCost .object := γ.insCost_nonneg .object
      simp only [Finset.sum_empty, Finset.image_empty, Finset.sdiff_empty, zero_add] at hreb
      rw [hL, hR] at hreb
      linarith

/-- **Section 4, equation (14)** (`edit_distance_nodes_object`, `main.tex:449–452`): exact
Kronecker-delta formula for two Object trees. -/
theorem editDist_nodes_object (γ : CostFunction Num)
    {cs₁ cs₂ : List (String × RawRLT Num)}
    (h₁ : (RawRLT.object cs₁).IsValid) (h₂ : (RawRLT.object cs₂).IsValid) :
    let κ₁ : Finset String := (cs₁.map Prod.fst).toFinset
    let κ₂ : Finset String := (cs₂.map Prod.fst).toFinset
    editDist γ (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩) =
      (∑ i : Fin cs₁.length, ∑ j : Fin cs₂.length,
        editDist γ
          (some ⟨(cs₁[i.val]).2,
            by cases h₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩)
          (some ⟨(cs₂[j.val]).2,
            by cases h₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩) *
          kroneckerDelta (cs₁[i.val]).1 (cs₂[j.val]).1) +
      (∑ k ∈ κ₁ \ κ₂, ∑ i : Fin cs₁.length,
        editDist γ
          (some ⟨(cs₁[i.val]).2,
            by cases h₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩) none *
          kroneckerDelta (cs₁[i.val]).1 k) +
      (∑ k ∈ κ₂ \ κ₁, ∑ j : Fin cs₂.length,
        editDist γ none
          (some ⟨(cs₂[j.val]).2,
            by cases h₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩) *
          kroneckerDelta (cs₂[j.val]).1 k) := by
  intro κ₁ κ₂
  rw [editDist_nodes_object_pairs γ h₁ h₂]
  set P : Finset (Fin cs₁.length × Fin cs₂.length) :=
    Finset.univ.filter fun p ↦ (cs₁[p.1.val]).1 = (cs₂[p.2.val]).1
  have hterm1 :
      ∑ p ∈ P, editDist γ
        (some ⟨(cs₁[p.1.val]).2,
          by cases h₁ with | object _ _ h => exact h _ (List.getElem_mem p.1.isLt)⟩)
        (some ⟨(cs₂[p.2.val]).2,
          by cases h₂ with | object _ _ h => exact h _ (List.getElem_mem p.2.isLt)⟩) =
      ∑ i : Fin cs₁.length, ∑ j : Fin cs₂.length,
        editDist γ
          (some ⟨(cs₁[i.val]).2,
            by cases h₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩)
          (some ⟨(cs₂[j.val]).2,
            by cases h₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩) *
          kroneckerDelta (cs₁[i.val]).1 (cs₂[j.val]).1 := by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [kroneckerDelta]
  have hterm2 :
      ∑ i ∈ Finset.univ \ P.image Prod.fst, editDist γ
        (some ⟨(cs₁[i.val]).2,
          by cases h₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩) none =
      ∑ k ∈ κ₁ \ κ₂, ∑ i : Fin cs₁.length,
        editDist γ
          (some ⟨(cs₁[i.val]).2,
            by cases h₁ with | object _ _ h => exact h _ (List.getElem_mem i.isLt)⟩) none *
          kroneckerDelta (cs₁[i.val]).1 k := by
    rw [Finset.sum_comm]
    have hfilt : Finset.univ \ P.image Prod.fst =
        Finset.univ.filter fun i : Fin cs₁.length ↦ (cs₁[i.val]).1 ∈ κ₁ \ κ₂ := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter,
        P, κ₁, κ₂, List.mem_toFinset, List.mem_map]
      have hmem1 : ∃ a ∈ cs₁, a.1 = (cs₁[i.val]).1 := ⟨cs₁[i.val], List.getElem_mem i.isLt, rfl⟩
      simp only [hmem1, true_and]
      constructor
      · rintro hnot ⟨b, hb, hbk⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
        exact hnot ⟨(i, ⟨j, hj⟩), hbk.symm, rfl⟩
      · rintro hnot ⟨⟨i', j⟩, hk, rfl⟩
        exact hnot ⟨cs₂[j.val], List.getElem_mem j.isLt, hk.symm⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : (cs₁[i.val]).1 ∈ κ₁ \ κ₂
    · simp only [hmem, ite_true, kroneckerDelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    · simp only [hmem, ite_false, kroneckerDelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  have hterm3 :
      ∑ j ∈ Finset.univ \ P.image Prod.snd, editDist γ none
        (some ⟨(cs₂[j.val]).2,
          by cases h₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩) =
      ∑ k ∈ κ₂ \ κ₁, ∑ j : Fin cs₂.length,
        editDist γ none
          (some ⟨(cs₂[j.val]).2,
            by cases h₂ with | object _ _ h => exact h _ (List.getElem_mem j.isLt)⟩) *
          kroneckerDelta (cs₂[j.val]).1 k := by
    rw [Finset.sum_comm]
    have hfilt : Finset.univ \ P.image Prod.snd =
        Finset.univ.filter fun j : Fin cs₂.length ↦ (cs₂[j.val]).1 ∈ κ₂ \ κ₁ := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter,
        P, κ₁, κ₂, List.mem_toFinset, List.mem_map]
      have hmem2 : ∃ b ∈ cs₂, b.1 = (cs₂[j.val]).1 := ⟨cs₂[j.val], List.getElem_mem j.isLt, rfl⟩
      simp only [hmem2, true_and]
      constructor
      · rintro hnot ⟨a, ha, hak⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        exact hnot ⟨(⟨i, hi⟩, j), hak, rfl⟩
      · rintro hnot ⟨⟨i, j'⟩, hk, rfl⟩
        exact hnot ⟨cs₁[i.val], List.getElem_mem i.isLt, hk⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmem : (cs₂[j.val]).1 ∈ κ₂ \ κ₁
    · simp only [hmem, ite_true, kroneckerDelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    · simp only [hmem, ite_false, kroneckerDelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [hterm1, hterm2, hterm3]

end ObjectRule

section BagRule

variable {Num : Type u}

/-- Square distance matrix `Δ` of order `max(m, n)` for matching the children of two Bag nodes
(Section 4, `main.tex:466–474`). -/
noncomputable def bagCostMatrix (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    (p : Fin (max cs₁.length cs₂.length) × Fin (max cs₁.length cs₂.length)) : ℝ :=
  if hi : p.1.val < cs₁.length then
    if hj : p.2.val < cs₂.length then
      editDist γ
        (some ⟨cs₁[p.1.val], by cases h₁ with | bag _ h => exact h _ (List.getElem_mem hi)⟩)
        (some ⟨cs₂[p.2.val], by cases h₂ with | bag _ h => exact h _ (List.getElem_mem hj)⟩)
    else
      editDist γ
        (some ⟨cs₁[p.1.val], by cases h₁ with | bag _ h => exact h _ (List.getElem_mem hi)⟩)
        none
  else
    if hj : p.2.val < cs₂.length then
      editDist γ none
        (some ⟨cs₂[p.2.val], by cases h₂ with | bag _ h => exact h _ (List.getElem_mem hj)⟩)
    else 0

/-- Evaluation of `bagCostMatrix` when both indices refer to genuine children. -/
theorem bagCostMatrix_lt_lt (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    {r c : Fin (max cs₁.length cs₂.length)}
    (hr : r.val < cs₁.length) (hc : c.val < cs₂.length) :
    bagCostMatrix γ h₁ h₂ (r, c) =
      editDist γ
        (some ⟨cs₁[r.val], by cases h₁ with | bag _ h => exact h _ (List.getElem_mem hr)⟩)
        (some ⟨cs₂[c.val], by cases h₂ with | bag _ h => exact h _ (List.getElem_mem hc)⟩) := by
  simp only [bagCostMatrix, hr, hc, dite_true]

/-- Evaluation of `bagCostMatrix` when the column is a dummy deletion column (`c ≥ n`). -/
theorem bagCostMatrix_lt_ge (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    {r c : Fin (max cs₁.length cs₂.length)}
    (hr : r.val < cs₁.length) (hc : ¬c.val < cs₂.length) :
    bagCostMatrix γ h₁ h₂ (r, c) =
      editDist γ
        (some ⟨cs₁[r.val], by cases h₁ with | bag _ h => exact h _ (List.getElem_mem hr)⟩)
        none := by
  simp only [bagCostMatrix, hr, hc, dite_true, dite_false]

/-- Evaluation of `bagCostMatrix` when the row is a dummy insertion row (`r ≥ m`). -/
theorem bagCostMatrix_ge_lt (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    {r c : Fin (max cs₁.length cs₂.length)}
    (hr : ¬r.val < cs₁.length) (hc : c.val < cs₂.length) :
    bagCostMatrix γ h₁ h₂ (r, c) =
      editDist γ none
        (some ⟨cs₂[c.val], by cases h₂ with | bag _ h => exact h _ (List.getElem_mem hc)⟩) := by
  simp only [bagCostMatrix, hr, hc, dite_true, dite_false]

/-- Every entry of `bagCostMatrix` is non-negative. -/
theorem bagCostMatrix_nonneg (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    (p : Fin (max cs₁.length cs₂.length) × Fin (max cs₁.length cs₂.length)) :
    0 ≤ bagCostMatrix γ h₁ h₂ p := by
  unfold bagCostMatrix
  split_ifs
  · exact editDist_nonneg γ _ _
  · exact editDist_nonneg γ _ _
  · exact editDist_nonneg γ _ _
  · exact le_refl 0

/-- Indicator-matrix matching cost `∑_{i,j=1}^{k} M_{ij} Δ_{ij}` (`main.tex:464`). -/
@[expose] def matchingIndicatorCost {k : ℕ} (Δ : Fin k × Fin k → ℝ)
    (M : Finset (Fin k × Fin k)) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, (if (i, j) ∈ M then (1 : ℝ) else 0) * Δ (i, j)

/-- The indicator-matrix cost `∑_{i,j} M_{ij} Δ_{ij}` equals
`Cslib.Algorithms.Lean.MaxFlow.matchingCost Δ M`. -/
theorem matchingIndicatorCost_eq_matchingCost {k : ℕ} (Δ : Fin k × Fin k → ℝ)
    (M : Finset (Fin k × Fin k)) :
    matchingIndicatorCost Δ M = Cslib.Algorithms.Lean.MaxFlow.matchingCost Δ M := by
  rw [matchingIndicatorCost, ← Fintype.sum_prod_type', Cslib.Algorithms.Lean.MaxFlow.matchingCost]
  have hM : M = Finset.univ.filter fun p ↦ p ∈ M := by ext p; simp
  conv_rhs => rw [hM, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ M <;> simp [hp]

/-- Every real cost matrix on `Fin k × Fin k` admits a minimum-cost perfect matching. -/
theorem exists_minCostPerfectMatching_real {k : ℕ} (c : Fin k × Fin k → ℝ) :
    ∃ M : Finset (Fin k × Fin k),
      Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching (fun _ ↦ true) c M := by
  classical
  let perms : Finset (Equiv.Perm (Fin k)) := Finset.univ
  have hne : perms.Nonempty := ⟨Equiv.refl _, Finset.mem_univ _⟩
  let costs := perms.image fun σ ↦
    Cslib.Algorithms.Lean.MaxFlow.matchingCost c (Cslib.Algorithms.Lean.MaxFlow.permMatching σ)
  have hcosts_ne : costs.Nonempty := hne.image _
  have hmin_mem : costs.min' hcosts_ne ∈ costs := Finset.min'_mem costs hcosts_ne
  rw [Finset.mem_image] at hmin_mem
  obtain ⟨σ₀, _, hσ₀⟩ := hmin_mem
  refine ⟨Cslib.Algorithms.Lean.MaxFlow.permMatching σ₀,
    Cslib.Algorithms.Lean.MaxFlow.isPerfectMatching_permMatching σ₀, fun M' hM' ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := Cslib.Algorithms.Lean.MaxFlow.exists_eq_permMatching hM'
  rw [hσ₀]
  exact Finset.min'_le costs _ (Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, rfl⟩)

/-- Canonical embedding `Fin m → Fin (max m n)` for Bag matching. -/
private abbrev bagEmbL (m n : ℕ) (i : Fin m) : Fin (max m n) :=
  ⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩

/-- Canonical embedding `Fin n → Fin (max m n)` for Bag matching. -/
private abbrev bagEmbR (m n : ℕ) (j : Fin n) : Fin (max m n) :=
  ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m n)⟩

private theorem bagEmbL_injective (m n : ℕ) : Function.Injective (bagEmbL m n) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin (max m n) ↦ x.val) h)

private theorem bagEmbR_injective (m n : ℕ) : Function.Injective (bagEmbR m n) :=
  fun _ _ h ↦ Fin.ext (congrArg (fun x : Fin (max m n) ↦ x.val) h)

/-- Extend any partial bijection `P ⊆ Fin m × Fin n` to a permutation on `Fin (max m n)`. -/
private theorem exists_perm_extending_partialBijection {m n : ℕ}
    (P : Finset (Fin m × Fin n))
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2) :
    ∃ σ : Equiv.Perm (Fin (max m n)),
      ∀ ij ∈ P,
        σ ⟨ij.1.val, lt_of_lt_of_le ij.1.isLt (le_max_left m n)⟩ =
          ⟨ij.2.val, lt_of_lt_of_le ij.2.isLt (le_max_right m n)⟩ := by
  classical
  let embL := bagEmbL m n
  let embR := bagEmbR m n
  let S : Finset (Fin (max m n)) := P.image fun ij ↦ embL ij.1
  let T : Finset (Fin (max m n)) := P.image fun ij ↦ embR ij.2
  have hinjL : Set.InjOn (fun ij : Fin m × Fin n ↦ embL ij.1) P := fun a ha b hb heq ↦
    Prod.ext (bagEmbL_injective m n heq) ((h11 a ha b hb).mp (bagEmbL_injective m n heq))
  have hinjR : Set.InjOn (fun ij : Fin m × Fin n ↦ embR ij.2) P := fun a ha b hb heq ↦
    Prod.ext ((h11 a ha b hb).mpr (bagEmbR_injective m n heq)) (bagEmbR_injective m n heq)
  have hcardST : S.card = T.card := by
    rw [Finset.card_image_of_injOn hinjL, Finset.card_image_of_injOn hinjR]
  have hcard_compl : (Finset.univ \ S).card = (Finset.univ \ T).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ, hcardST]
  let eFree : (Finset.univ \ S : Finset (Fin (max m n))) ≃
      (Finset.univ \ T : Finset (Fin (max m n))) :=
    Finset.equivOfCardEq hcard_compl
  let toFun : Fin (max m n) → Fin (max m n) := fun x ↦
    if hx : x ∈ S then
      let p := Classical.choose (Finset.mem_image.mp hx)
      embR p.2
    else
      (eFree ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
  let invFun : Fin (max m n) → Fin (max m n) := fun y ↦
    if hy : y ∈ T then
      let p := Classical.choose (Finset.mem_image.mp hy)
      embL p.1
    else
      (eFree.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1
  have htoFun_mem_T : ∀ x (hx : x ∈ S), toFun x ∈ T := by
    intro x hx
    simp only [toFun, hx, dite_true]
    exact Finset.mem_image.mpr ⟨_, (Classical.choose_spec (Finset.mem_image.mp hx)).1, rfl⟩
  have htoFun_not_T : ∀ x (hx : x ∉ S), toFun x ∉ T := by
    intro x hx
    simp only [toFun, hx, dite_false]
    exact (Finset.mem_sdiff.mp (eFree ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : x ∈ S
    · have hy : toFun x ∈ T := htoFun_mem_T x hx
      simp only [invFun, hy, dite_true]
      have hp1 := Classical.choose_spec (Finset.mem_image.mp hx)
      have hp2 := Classical.choose_spec (Finset.mem_image.mp hy)
      have hto : toFun x = embR (Classical.choose (Finset.mem_image.mp hx)).2 := by
        simp [toFun, hx]
      have hpeq : Classical.choose (Finset.mem_image.mp hy) =
          Classical.choose (Finset.mem_image.mp hx) :=
        hinjR hp2.1 hp1.1 (hp2.2.trans hto)
      rw [hpeq]
      exact hp1.2
    · have hy : toFun x ∉ T := htoFun_not_T x hx
      simp only [invFun, hy, dite_false]
      have hsub : (⟨toFun x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩ :
          (Finset.univ \ T : Finset (Fin (max m n)))) =
          eFree ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩ := by
        apply Subtype.ext
        simp [toFun, hx]
      rw [hsub, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro y
    by_cases hy : y ∈ T
    · have hx : invFun y ∈ S := by
        simp only [invFun, hy, dite_true]
        exact Finset.mem_image.mpr ⟨_, (Classical.choose_spec (Finset.mem_image.mp hy)).1, rfl⟩
      simp only [toFun, hx, dite_true]
      have hp1 := Classical.choose_spec (Finset.mem_image.mp hy)
      have hp2 := Classical.choose_spec (Finset.mem_image.mp hx)
      have hinv : invFun y = embL (Classical.choose (Finset.mem_image.mp hy)).1 := by
        simp [invFun, hy]
      have hpeq : Classical.choose (Finset.mem_image.mp hx) =
          Classical.choose (Finset.mem_image.mp hy) :=
        hinjL hp2.1 hp1.1 (hp2.2.trans hinv)
      rw [hpeq]
      exact hp1.2
    · have hx : invFun y ∉ S := by
        simp only [invFun, hy, dite_false]
        exact (Finset.mem_sdiff.mp
          (eFree.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
      simp only [toFun, hx, dite_false]
      have hsub : (⟨invFun y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩ :
          (Finset.univ \ S : Finset (Fin (max m n)))) =
          eFree.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩ := by
        apply Subtype.ext
        simp [invFun, hy]
      rw [hsub, Equiv.apply_symm_apply]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun ij hij ↦ ?_⟩
  have hx : embL ij.1 ∈ S := Finset.mem_image.mpr ⟨ij, hij, rfl⟩
  change toFun (embL ij.1) = embR ij.2
  simp only [toFun, hx, dite_true]
  have hp := Classical.choose_spec (Finset.mem_image.mp hx)
  have hpeq : Classical.choose (Finset.mem_image.mp hx) = ij := hinjL hp.1 hij hp.2
  rw [hpeq]

/-- Helper: any permutation `σ : Equiv.Perm (Fin (max m n))` induces a valid Bag edit distance
mapping whose cost equals `∑ r, bagCostMatrix γ h₁ h₂ (r, σ r)`. -/
private theorem editDist_bag_le_permCost (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    (σ : Equiv.Perm (Fin (max cs₁.length cs₂.length))) :
    editDist γ (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩) ≤
      ∑ r : Fin (max cs₁.length cs₂.length), bagCostMatrix γ h₁ h₂ (r, σ r) := by
  classical
  have hcs₁ : ∀ c ∈ cs₁, c.IsValid := by cases h₁ with | bag _ h => exact h
  have hcs₂ : ∀ c ∈ cs₂, c.IsValid := by cases h₂ with | bag _ h => exact h
  let m := cs₁.length
  let n := cs₂.length
  let k := max m n
  let embL : Fin m → Fin k := bagEmbL m n
  let embR : Fin n → Fin k := bagEmbR m n
  have hembL : Function.Injective embL := bagEmbL_injective m n
  have hembR : Function.Injective embR := bagEmbR_injective m n
  let c₁ : Fin m → RLT Num := fun i ↦ ⟨cs₁[i.val], hcs₁ _ (List.getElem_mem i.isLt)⟩
  let c₂ : Fin n → RLT Num := fun j ↦ ⟨cs₂[j.val], hcs₂ _ (List.getElem_mem j.isLt)⟩
  let P : Finset (Fin m × Fin n) := Finset.univ.filter fun ij ↦ σ (embL ij.1) = embR ij.2
  have h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
    intro p₁ hp₁ p₂ hp₂
    have e1 := (Finset.mem_filter.mp hp₁).2
    have e2 := (Finset.mem_filter.mp hp₂).2
    exact ⟨fun hfst ↦ hembR (by rw [← e1, hfst, e2]),
      fun hsnd ↦ hembL (σ.injective (by rw [e1, hsnd, ← e2]))⟩
  let Mchild : ∀ i j, EditMapping (some (c₁ i)) (some (c₂ j)) := fun i j ↦
    Classical.choose (exists_optimal_mapping γ (some (c₁ i)) (some (c₂ j)))
  have hMchild : ∀ i j, (Mchild i j).cost γ = editDist γ (some (c₁ i)) (some (c₂ j)) := fun i j ↦
    Classical.choose_spec (exists_optimal_mapping γ (some (c₁ i)) (some (c₂ j)))
  let M := EditMapping.ofBagChildren h₁ h₂ P h11 Mchild
  have hle := editDist_le_mappingCost γ M
  rw [EditMapping.cost_ofBagChildren] at hle
  refine le_trans hle (le_of_eq ?_)
  let R1 : Finset (Fin k) := Finset.univ.filter fun r ↦ r.val < m ∧ (σ r).val < n
  let R2 : Finset (Fin k) := Finset.univ.filter fun r ↦ r.val < m ∧ ¬(σ r).val < n
  let R3 : Finset (Fin k) := Finset.univ.filter fun r ↦ ¬r.val < m
  have hpart : (∑ r : Fin k, bagCostMatrix γ h₁ h₂ (r, σ r)) =
      (∑ r ∈ R1, bagCostMatrix γ h₁ h₂ (r, σ r)) +
      (∑ r ∈ R2, bagCostMatrix γ h₁ h₂ (r, σ r)) +
      (∑ r ∈ R3, bagCostMatrix γ h₁ h₂ (r, σ r)) := by
    have hu12 : Disjoint R1 R2 := by
      rw [Finset.disjoint_left]; intro r h1' h2'
      exact (Finset.mem_filter.mp h2').2.2 (Finset.mem_filter.mp h1').2.2
    have hu123 : Disjoint (R1 ∪ R2) R3 := by
      rw [Finset.disjoint_left]; intro r h12 h3'
      rcases Finset.mem_union.mp h12 with h1' | h2'
      · exact (Finset.mem_filter.mp h3').2 (Finset.mem_filter.mp h1').2.1
      · exact (Finset.mem_filter.mp h3').2 (Finset.mem_filter.mp h2').2.1
    have huniv : Finset.univ = (R1 ∪ R2) ∪ R3 := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, R1, R2, R3,
        true_iff]
      by_cases hm : r.val < m
      · by_cases hn : (σ r).val < n
        · exact Or.inl (Or.inl ⟨hm, hn⟩)
        · exact Or.inl (Or.inr ⟨hm, hn⟩)
      · exact Or.inr hm
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hu123, Finset.sum_union hu12]
  rw [hpart]
  have h1eq : ∑ p ∈ P, (Mchild p.1 p.2).cost γ = ∑ r ∈ R1, bagCostMatrix γ h₁ h₂ (r, σ r) := by
    refine Finset.sum_bij (fun p _ ↦ embL p.1) ?_ ?_ ?_ ?_
    · intro p hp
      have heq := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.isLt, ?_⟩
      rw [heq]; exact p.2.isLt
    · intro a ha b hb hfst
      exact Prod.ext (hembL hfst) ((h11 a ha b hb).mp (hembL hfst))
    · intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨hm, hn⟩
      refine ⟨(⟨r.val, hm⟩, ⟨(σ r).val, hn⟩), ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl⟩
    · intro p hp
      have heq := (Finset.mem_filter.mp hp).2
      rw [hMchild, heq, bagCostMatrix_lt_lt γ h₁ h₂ p.1.isLt p.2.isLt]
  have h2eq : ∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ cs₁[i.val] =
      ∑ r ∈ R2, bagCostMatrix γ h₁ h₂ (r, σ r) := by
    refine Finset.sum_bij (fun i _ ↦ embL i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_sdiff, Finset.mem_image] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, fun hn ↦ hi.2 ?_⟩
      exact ⟨(i, ⟨(σ (embL i)).val, hn⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl⟩, rfl⟩
    · intro a _ b _ hab
      exact hembL hab
    · intro r hr
      rcases (Finset.mem_filter.mp hr).2 with ⟨hm, hnn⟩
      refine ⟨⟨r.val, hm⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      intro hmem
      obtain ⟨⟨i', j⟩, hij, hfi⟩ := Finset.mem_image.mp hmem
      have hσ : σ r = embR j := by
        have h1' := (Finset.mem_filter.mp hij).2
        have hr_eq : embL i' = r := Fin.ext (congrArg (fun x : Fin m ↦ x.val) hfi)
        rwa [hr_eq] at h1'
      exact hnn (hσ ▸ j.isLt)
    · intro i hi
      rw [Finset.mem_sdiff, Finset.mem_image] at hi
      have hnn : ¬(σ (embL i)).val < cs₂.length := fun hn ↦ hi.2
        ⟨(i, ⟨(σ (embL i)).val, hn⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext rfl⟩, rfl⟩
      rw [bagCostMatrix_lt_ge γ h₁ h₂ i.isLt hnn]
      exact (editDist_some_none γ (c₁ i)).symm
  have h3eq : ∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ cs₂[j.val] =
      ∑ r ∈ R3, bagCostMatrix γ h₁ h₂ (r, σ r) := by
    refine Finset.sum_bij (fun j _ ↦ σ.symm (embR j)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_sdiff, Finset.mem_image] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm ↦ hj.2 ?_⟩
      refine ⟨(⟨(σ.symm (embR j)).val, hm⟩, j),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hsub : embL ⟨(σ.symm (embR j)).val, hm⟩ = σ.symm (embR j) := Fin.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
    · intro a _ b _ hab
      exact hembR (σ.symm.injective hab)
    · intro r hr
      have hnm : ¬r.val < m := (Finset.mem_filter.mp hr).2
      have hlt_n : (σ r).val < n := by
        have hrk : r.val < max m n := r.isLt
        have hσk : (σ r).val < max m n := (σ r).isLt
        omega
      refine ⟨⟨(σ r).val, hlt_n⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro hmem
        obtain ⟨⟨i, j'⟩, hij, hfj⟩ := Finset.mem_image.mp hmem
        have hσeq := (Finset.mem_filter.mp hij).2
        have hj' : embR j' = σ r := Fin.ext (congrArg (fun x : Fin n ↦ x.val) hfj)
        have hreq : embL i = r := σ.injective (hσeq.trans hj')
        exact hnm (hreq ▸ i.isLt)
      · exact σ.symm_apply_apply r
    · intro j hj
      rw [Finset.mem_sdiff, Finset.mem_image] at hj
      have hnm : ¬(σ.symm (embR j)).val < cs₁.length := fun hm ↦ hj.2
        ⟨(⟨(σ.symm (embR j)).val, hm⟩, j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hsub : embL ⟨(σ.symm (embR j)).val, hm⟩ = σ.symm (embR j) := Fin.ext rfl
            rw [hsub, Equiv.apply_symm_apply]⟩,
          rfl⟩
      rw [Equiv.apply_symm_apply, bagCostMatrix_ge_lt γ h₁ h₂ hnm j.isLt]
      exact (editDist_none_some γ (c₂ j)).symm
  rw [h1eq, h2eq, h3eq]

/-- Helper: given any partial bijection `P ⊆ Fin m × Fin n` and ANY permutation `σ` on
`Fin (max m n)` extending `P`, the permutation cost `∑ r, bagCostMatrix (r, σ r)` is bounded
above by the partial-matching cost. -/
private theorem permCost_le_partialBagCost (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    (P : Finset (Fin cs₁.length × Fin cs₂.length))
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)
    (σ : Equiv.Perm (Fin (max cs₁.length cs₂.length)))
    (hext : ∀ ij ∈ P,
      σ ⟨ij.1.val, lt_of_lt_of_le ij.1.isLt (le_max_left cs₁.length cs₂.length)⟩ =
        ⟨ij.2.val, lt_of_lt_of_le ij.2.isLt (le_max_right cs₁.length cs₂.length)⟩) :
    (∑ r : Fin (max cs₁.length cs₂.length), bagCostMatrix γ h₁ h₂ (r, σ r)) ≤
      (∑ p ∈ P, editDist γ
        (some ⟨cs₁[p.1.val],
          by cases h₁ with | bag _ h => exact h _ (List.getElem_mem p.1.isLt)⟩)
        (some ⟨cs₂[p.2.val],
          by cases h₂ with | bag _ h => exact h _ (List.getElem_mem p.2.isLt)⟩)) +
      (∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ cs₁[i.val]) +
      (∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ cs₂[j.val]) := by
  classical
  have hcs₁ : ∀ c ∈ cs₁, c.IsValid := by cases h₁ with | bag _ h => exact h
  have hcs₂ : ∀ c ∈ cs₂, c.IsValid := by cases h₂ with | bag _ h => exact h
  let m := cs₁.length
  let n := cs₂.length
  let k := max m n
  let embL : Fin m → Fin k := bagEmbL m n
  let embR : Fin n → Fin k := bagEmbR m n
  have hembL : Function.Injective embL := bagEmbL_injective m n
  have hembR : Function.Injective embR := bagEmbR_injective m n
  let c₁ : Fin m → RLT Num := fun i ↦ ⟨cs₁[i.val], hcs₁ _ (List.getElem_mem i.isLt)⟩
  let c₂ : Fin n → RLT Num := fun j ↦ ⟨cs₂[j.val], hcs₂ _ (List.getElem_mem j.isLt)⟩
  let S : Finset (Fin k) := P.image fun p ↦ embL p.1
  let T : Finset (Fin k) := P.image fun p ↦ embR p.2
  have hpart : (∑ r : Fin k, bagCostMatrix γ h₁ h₂ (r, σ r)) =
      (∑ r ∈ S, bagCostMatrix γ h₁ h₂ (r, σ r)) +
      (∑ r ∈ Finset.univ \ S, bagCostMatrix γ h₁ h₂ (r, σ r)) :=
    (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _)
  rw [hpart]
  have hS_eq : ∑ r ∈ S, bagCostMatrix γ h₁ h₂ (r, σ r) =
      ∑ p ∈ P, editDist γ (some (c₁ p.1)) (some (c₂ p.2)) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hext p hp, bagCostMatrix_lt_lt γ h₁ h₂ p.1.isLt p.2.isLt]
    · intro a ha b hb hfst
      exact Prod.ext (hembL hfst) ((h11 a ha b hb).mp (hembL hfst))
  let leftTerm : Fin k → ℝ := fun r ↦
    if hr : r.val < cs₁.length then delTreeCost γ cs₁[r.val] else 0
  let rightTerm : Fin k → ℝ := fun c ↦
    if hc : c.val < cs₂.length then insTreeCost γ cs₂[c.val] else 0
  have hbound : ∀ r ∈ Finset.univ \ S,
      bagCostMatrix γ h₁ h₂ (r, σ r) ≤ leftTerm r + rightTerm (σ r) := by
    intro r _
    by_cases hm : r.val < cs₁.length
    · by_cases hn : (σ r).val < cs₂.length
      · rw [bagCostMatrix_lt_lt γ h₁ h₂ hm hn]
        simp only [leftTerm, rightTerm, hm, hn, dite_true]
        exact editDist_le_del_add_ins γ (c₁ ⟨r.val, hm⟩) (c₂ ⟨(σ r).val, hn⟩)
      · rw [bagCostMatrix_lt_ge γ h₁ h₂ hm hn]
        simp only [leftTerm, rightTerm, hm, hn, dite_true, dite_false, add_zero]
        exact le_of_eq (editDist_some_none γ (c₁ ⟨r.val, hm⟩))
    · by_cases hn : (σ r).val < cs₂.length
      · rw [bagCostMatrix_ge_lt γ h₁ h₂ hm hn]
        simp only [leftTerm, rightTerm, hm, hn, dite_false, dite_true, zero_add]
        exact le_of_eq (editDist_none_some γ (c₂ ⟨(σ r).val, hn⟩))
      · simp only [bagCostMatrix, leftTerm, rightTerm, hm, hn, dite_false, add_zero]
        exact le_refl 0
  have hcompl_le : ∑ r ∈ Finset.univ \ S, bagCostMatrix γ h₁ h₂ (r, σ r) ≤
      (∑ r ∈ Finset.univ \ S, leftTerm r) + (∑ r ∈ Finset.univ \ S, rightTerm (σ r)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hbound
  have hL_eq : ∑ r ∈ Finset.univ \ S, leftTerm r =
      ∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ cs₁[i.val] := by
    let U₁ := (Finset.univ \ S).filter fun r : Fin k ↦ r.val < cs₁.length
    have hzero : ∑ r ∈ Finset.univ \ S, leftTerm r = ∑ r ∈ U₁, leftTerm r := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_).symm
      have hnm : ¬r.val < cs₁.length := fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hr, hm⟩)
      simp [leftTerm, hnm]
    rw [hzero]
    refine (Finset.sum_bij (fun i _ ↦ embL i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_sdiff, Finset.mem_image] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, i.isLt⟩
      intro hS
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hS
      exact hi.2 ⟨p, hp, hembL hpeq⟩
    · intro a _ b _ hab
      exact hembL hab
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrS, hm⟩
      refine ⟨⟨r.val, hm⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      intro hmem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_sdiff.mp hrS).2
        (Finset.mem_image.mpr ⟨p, hp, Fin.ext (congrArg (fun x : Fin m ↦ x.val) hpeq)⟩)
    · intro i _
      have hi : i.val < cs₁.length := i.isLt
      simp only [leftTerm, embL, hi, dite_true]
  have hσ_image : (Finset.univ \ S).image σ = Finset.univ \ T := by
    ext c
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, S, T]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rintro ⟨p, hp, hpeq⟩
      have hrp : r = embL p.1 := σ.injective ((hext p hp).trans hpeq).symm
      exact hr ⟨p, hp, hrp.symm⟩
    · intro hc
      refine ⟨σ.symm c, ?_, Equiv.apply_symm_apply σ c⟩
      rintro ⟨p, hp, hpeq⟩
      have hc' : embR p.2 = c := by
        have h1' : σ (embL p.1) = embR p.2 := hext p hp
        rw [← h1', hpeq, Equiv.apply_symm_apply]
      exact hc ⟨p, hp, hc'⟩
  have hR_eq : ∑ r ∈ Finset.univ \ S, rightTerm (σ r) =
      ∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ cs₂[j.val] := by
    have himg : ∑ c ∈ Finset.univ \ T, rightTerm c = ∑ r ∈ Finset.univ \ S, rightTerm (σ r) := by
      rw [← hσ_image, Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
    rw [← himg]
    let U₂ := (Finset.univ \ T).filter fun c : Fin k ↦ c.val < cs₂.length
    have hzero : ∑ c ∈ Finset.univ \ T, rightTerm c = ∑ c ∈ U₂, rightTerm c := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun c hc hnot ↦ ?_).symm
      have hnn : ¬c.val < cs₂.length := fun hn ↦ hnot (Finset.mem_filter.mpr ⟨hc, hn⟩)
      simp [rightTerm, hnn]
    rw [hzero]
    refine (Finset.sum_bij (fun j _ ↦ embR j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_sdiff, Finset.mem_image] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, j.isLt⟩
      intro hT
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hT
      exact hj.2 ⟨p, hp, hembR hpeq⟩
    · intro a _ b _ hab
      exact hembR hab
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcT, hn⟩
      refine ⟨⟨c.val, hn⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      intro hmem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_sdiff.mp hcT).2
        (Finset.mem_image.mpr ⟨p, hp, Fin.ext (congrArg (fun x : Fin n ↦ x.val) hpeq)⟩)
    · intro j _
      have hj : j.val < cs₂.length := j.isLt
      simp only [rightTerm, embR, hj, dite_true]
  rw [hS_eq]
  rw [hL_eq, hR_eq] at hcompl_le
  linarith

/-- **Section 4, equation (16)** (`edit_distance_nodes_bag`, `main.tex:464–476`): for two Bag
trees and any minimum-cost perfect matching `M` of `bagCostMatrix γ h₁ h₂`, the tree edit
distance equals `∑_{i,j=1}^{max(m, n)} M_{ij} Δ_{ij}`. -/
theorem editDist_nodes_bag (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    {M : Finset (Fin (max cs₁.length cs₂.length) × Fin (max cs₁.length cs₂.length))}
    (hM : Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching (fun _ ↦ true)
      (bagCostMatrix γ h₁ h₂) M) :
    editDist γ (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩) =
      matchingIndicatorCost (bagCostMatrix γ h₁ h₂) M := by
  rw [matchingIndicatorCost_eq_matchingCost]
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, rfl⟩ := Cslib.Algorithms.Lean.MaxFlow.exists_eq_permMatching hM.1
    rw [Cslib.Algorithms.Lean.MaxFlow.matchingCost_permMatching]
    exact editDist_bag_le_permCost γ h₁ h₂ σ
  · obtain ⟨Mopt, hMopt⟩ := exists_optimal_mapping γ (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩)
    rw [← hMopt]
    by_cases hroot : ([], []) ∈ Mopt.pairs
    · let P := Mopt.bagChildPairs
      have h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
        intro p₁ hp₁ p₂ hp₂
        have ha := (Finset.mem_filter.mp hp₁).2
        have hb := (Finset.mem_filter.mp hp₂).2
        have h12 := Mopt.one_to_one _ ha _ hb
        exact ⟨fun hfst ↦ Fin.ext (List.cons.inj (h12.mp (by rw [hfst]))).1,
          fun hsnd ↦ Fin.ext (List.cons.inj (h12.mpr (by rw [hsnd]))).1⟩
      obtain ⟨σ, hext⟩ := exists_perm_extending_partialBijection P h11
      have hmin := hM.2 (Cslib.Algorithms.Lean.MaxFlow.permMatching σ)
        (Cslib.Algorithms.Lean.MaxFlow.isPerfectMatching_permMatching σ)
      rw [Cslib.Algorithms.Lean.MaxFlow.matchingCost_permMatching] at hmin
      refine le_trans hmin (le_trans (permCost_le_partialBagCost γ h₁ h₂ P h11 σ hext) ?_)
      rw [Mopt.cost_eq_sum_bagChildren γ hroot]
      have hchild_le :
          ∑ p ∈ P, editDist γ
            (some ⟨cs₁[p.1.val],
              by cases h₁ with | bag _ h => exact h _ (List.getElem_mem p.1.isLt)⟩)
            (some ⟨cs₂[p.2.val],
              by cases h₂ with | bag _ h => exact h _ (List.getElem_mem p.2.isLt)⟩) ≤
          ∑ p ∈ P, (Mopt.restrictBagChild p.1 p.2).cost γ :=
        Finset.sum_le_sum fun p _ ↦ editDist_le_mappingCost γ (Mopt.restrictBagChild p.1 p.2)
      linarith
    · have hempty : Mopt.pairs = ∅ := Mopt.eq_empty_of_root_not_mem hroot
      rw [Mopt.cost_eq_cost_empty_of_pairs_eq_empty γ hempty, EditMapping.cost_empty_some_some,
        delTreeCost_bag, insTreeCost_bag]
      have hmin := hM.2 (Cslib.Algorithms.Lean.MaxFlow.permMatching (Equiv.refl _))
        (Cslib.Algorithms.Lean.MaxFlow.isPerfectMatching_permMatching _)
      rw [Cslib.Algorithms.Lean.MaxFlow.matchingCost_permMatching] at hmin
      have hle := permCost_le_partialBagCost γ h₁ h₂ (∅ : Finset _) (by simp) (Equiv.refl _)
        (by simp)
      simp only [Finset.sum_empty, Finset.image_empty, Finset.sdiff_empty, zero_add] at hle
      have hdel0 : 0 ≤ γ.delCost .bag := γ.delCost_nonneg .bag
      have hins0 : 0 ≤ γ.insCost .bag := γ.insCost_nonneg .bag
      linarith

/-- Equivalent form of `editDist_nodes_bag` expressed directly with
`Cslib.Algorithms.Lean.MaxFlow.matchingCost`. -/
theorem editDist_nodes_bag_matchingCost (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    {M : Finset (Fin (max cs₁.length cs₂.length) × Fin (max cs₁.length cs₂.length))}
    (hM : Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching (fun _ ↦ true)
      (bagCostMatrix γ h₁ h₂) M) :
    editDist γ (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩) =
      Cslib.Algorithms.Lean.MaxFlow.matchingCost (bagCostMatrix γ h₁ h₂) M := by
  rw [editDist_nodes_bag γ h₁ h₂ hM, matchingIndicatorCost_eq_matchingCost]

end BagRule

end Papers.arxiv_2208_00782
