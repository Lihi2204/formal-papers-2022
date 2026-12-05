module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Non-Geometric
   Cospectral Mates of Line Graphs with a Linear Representation", arXiv:2204.09355,
   https://arxiv.org/abs/2204.09355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

/-!
# WQH-Switching and Cospectrality

Formalization of the WQH-switching operation and its cospectrality lemma from Section 1 of
Ferdinand Ihringer, *"Non-Geometric Cospectral Mates of Line Graphs with a Linear Representation"*
(`arXiv:2204.09355`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.09355».wqhSwitchVertex`: switching-vertex predicate for `x ∉ C₁ ∪ C₂`
  whose neighborhood intersection with `C₁ ∪ C₂` equals `C₁` or `C₂`.
- `Papers.«arxiv-2204.09355».wqhSwitch`: WQH-switching of a simple graph `Γ` across `(C₁, C₂)`,
  with symmetry/involutive properties (`wqhSwitch_comm`, `wqhSwitch_empty`, `wqhSwitch_wqhSwitch`)
  and decidable adjacency (`instDecidableRelWqhSwitchAdj`).
- `Papers.«arxiv-2204.09355».wqhSwitchVector`, `Papers.«arxiv-2204.09355».wqhSwitchMatrix`:
  the switching indicator vector `1_{C₁} - 1_{C₂}` and rational orthogonal reflection matrix
  `Q = I - m⁻¹ u uᵀ`.
- `Papers.«arxiv-2204.09355».wqhSwitch_areCospectral`,
  `Papers.«arxiv-2204.09355».wqhSwitch_areGeneralizedCospectral`: under the WQH partition,
  regularity, and exterior neighborhood hypotheses, `Γ` and `wqhSwitch Γ C₁ C₂` are cospectral
  (and generalized cospectral).
- Concrete witnesses on `Fin 7` (a non-isomorphic cospectral mate produced by WQH-switching)
  and on `Fin 6` (a counterexample showing cospectrality can fail when `C₁ ∪ C₂` is not regular).

## Source correspondence

Corresponds to `main.tex`, Section 1 (WQH-switching lemma).

## Formalization notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2204_09355

open scoped Matrix

/-! ### 1. WQH-Switching Operation -/

section WQHSwitchDef

variable {X : Type*}

/-- A vertex `x : X` is a **WQH-switching vertex** of `Γ` relative to `(C₁, C₂)` if `x ∉ C₁ ∪ C₂`
and `Γ.neighborSet x ∩ (C₁ ∪ C₂)` equals `C₁` or `C₂`. -/
def wqhSwitchVertex (Γ : SimpleGraph X) (C₁ C₂ : Set X) (x : X) : Prop :=
  x ∉ C₁ ∪ C₂ ∧ (Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁ ∨ Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂)

/-- Definitional unfolding of `wqhSwitchVertex`. -/
theorem wqhSwitchVertex_def (Γ : SimpleGraph X) (C₁ C₂ : Set X) (x : X) :
    wqhSwitchVertex Γ C₁ C₂ x =
      (x ∉ C₁ ∪ C₂ ∧
        (Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁ ∨ Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂)) :=
  rfl

/-- Equivalence characterization of `wqhSwitchVertex`. -/
@[simp, grind =]
theorem wqhSwitchVertex_iff (Γ : SimpleGraph X) (C₁ C₂ : Set X) (x : X) :
    wqhSwitchVertex Γ C₁ C₂ x ↔
      x ∉ C₁ ∪ C₂ ∧ (Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁ ∨ Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂) :=
  Iff.rfl

/-- Symmetry of `wqhSwitchVertex` in `C₁` and `C₂`. -/
theorem wqhSwitchVertex_comm (Γ : SimpleGraph X) (C₁ C₂ : Set X) (x : X) :
    wqhSwitchVertex Γ C₁ C₂ x ↔ wqhSwitchVertex Γ C₂ C₁ x := by
  simp only [wqhSwitchVertex_iff, Set.union_comm, or_comm]

/-- **WQH-switching** of a simple graph `Γ` with respect to `(C₁, C₂)`: for each `x ∉ C₁ ∪ C₂`
whose neighborhood in `C₁ ∪ C₂` equals `C₁` or `C₂`, adjacency between `x` and `C₁ ∪ C₂` is
toggled; all other adjacencies are preserved. -/
def wqhSwitch (Γ : SimpleGraph X) (C₁ C₂ : Set X) : SimpleGraph X where
  Adj x y :=
    x ≠ y ∧
      (((wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
        (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)) ↔ ¬ Γ.Adj x y)
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by rw [or_comm]; exact h.2.trans (not_congr (Γ.adj_comm x y))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `(wqhSwitch Γ C₁ C₂).Adj`. -/
theorem wqhSwitch_def (Γ : SimpleGraph X) (C₁ C₂ : Set X) (x y : X) :
    (wqhSwitch Γ C₁ C₂).Adj x y =
      (x ≠ y ∧
        (((wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
          (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)) ↔ ¬ Γ.Adj x y)) :=
  rfl

/-- Equivalence characterization of adjacency in `wqhSwitch Γ C₁ C₂`. -/
@[simp, grind =]
theorem wqhSwitch_adj (Γ : SimpleGraph X) (C₁ C₂ : Set X) (x y : X) :
    (wqhSwitch Γ C₁ C₂).Adj x y ↔
      x ≠ y ∧
        (((wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
          (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)) ↔ ¬ Γ.Adj x y) :=
  Iff.rfl

/-- Case-split characterization of adjacency in `wqhSwitch Γ C₁ C₂`. -/
theorem wqhSwitch_adj_iff (Γ : SimpleGraph X) (C₁ C₂ : Set X) (x y : X) :
    (wqhSwitch Γ C₁ C₂).Adj x y ↔
      x ≠ y ∧
        ((((wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
            (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)) ∧ ¬ Γ.Adj x y) ∨
          (¬ ((wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
            (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)) ∧ Γ.Adj x y)) := by
  rw [wqhSwitch_adj]
  exact and_congr_right fun _ ↦ by tauto

/-- Adjacency between two vertices inside `C₁ ∪ C₂` is unchanged by `wqhSwitch`. -/
theorem wqhSwitch_adj_of_mem_union {Γ : SimpleGraph X} {C₁ C₂ : Set X} {x y : X}
    (hx : x ∈ C₁ ∪ C₂) (hy : y ∈ C₁ ∪ C₂) :
    (wqhSwitch Γ C₁ C₂).Adj x y ↔ Γ.Adj x y := by
  rw [wqhSwitch_adj_iff]
  have hnot :
      ¬ ((wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
          (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)) := by
    rintro (⟨hxw, _⟩ | ⟨hyw, _⟩)
    · exact hxw.1 hx
    · exact hyw.1 hy
  simp only [hnot, false_and, not_false_eq_true, true_and, false_or]
  exact ⟨And.right, fun h ↦ ⟨Γ.ne_of_adj h, h⟩⟩

/-- Adjacency between two vertices outside `C₁ ∪ C₂` is unchanged by `wqhSwitch`. -/
theorem wqhSwitch_adj_of_notMem_union {Γ : SimpleGraph X} {C₁ C₂ : Set X} {x y : X}
    (hx : x ∉ C₁ ∪ C₂) (hy : y ∉ C₁ ∪ C₂) :
    (wqhSwitch Γ C₁ C₂).Adj x y ↔ Γ.Adj x y := by
  rw [wqhSwitch_adj_iff]
  have hnot :
      ¬ ((wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
          (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)) := by
    rintro (⟨_, hyu⟩ | ⟨_, hxu⟩)
    · exact hy hyu
    · exact hx hxu
  simp only [hnot, false_and, not_false_eq_true, true_and, false_or]
  exact ⟨And.right, fun h ↦ ⟨Γ.ne_of_adj h, h⟩⟩

/-- Adjacency between a WQH-switching vertex `x` and `y ∈ C₁ ∪ C₂` is toggled by `wqhSwitch`. -/
theorem wqhSwitch_adj_of_switchVertex {Γ : SimpleGraph X} {C₁ C₂ : Set X} {x y : X}
    (hx : wqhSwitchVertex Γ C₁ C₂ x) (hy : y ∈ C₁ ∪ C₂) :
    (wqhSwitch Γ C₁ C₂).Adj x y ↔ ¬ Γ.Adj x y := by
  rw [wqhSwitch_adj_iff]
  have hne : x ≠ y := fun h ↦ hx.1 (h ▸ hy)
  have hsw :
      (wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
        (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂) :=
    Or.inl ⟨hx, hy⟩
  simp only [hne, ne_eq, not_false_eq_true, hsw, true_and, not_true_eq_false, false_and, or_false]

/-- Adjacency between a non-switching vertex `x` (`¬ wqhSwitchVertex Γ C₁ C₂ x`) and
`y ∈ C₁ ∪ C₂` is unchanged by `wqhSwitch`. -/
theorem wqhSwitch_adj_of_not_switchVertex {Γ : SimpleGraph X} {C₁ C₂ : Set X} {x y : X}
    (hy : y ∈ C₁ ∪ C₂) (hn : ¬ wqhSwitchVertex Γ C₁ C₂ x) :
    (wqhSwitch Γ C₁ C₂).Adj x y ↔ Γ.Adj x y := by
  rw [wqhSwitch_adj_iff]
  have hnot :
      ¬ ((wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
          (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)) := by
    rintro (⟨hxw, _⟩ | ⟨hyw, _⟩)
    · exact hn hxw
    · exact hyw.1 hy
  simp only [hnot, false_and, not_false_eq_true, true_and, false_or]
  exact ⟨And.right, fun h ↦ ⟨Γ.ne_of_adj h, h⟩⟩

/-- Swapping `C₁` and `C₂` leaves `wqhSwitch` unchanged. -/
theorem wqhSwitch_comm (Γ : SimpleGraph X) (C₁ C₂ : Set X) :
    wqhSwitch Γ C₁ C₂ = wqhSwitch Γ C₂ C₁ := by
  ext x y
  simp only [wqhSwitch_adj, wqhSwitchVertex_comm, Set.union_comm]

/-- WQH-switching at `(∅, ∅)` is the identity operation. -/
@[simp, grind =]
theorem wqhSwitch_empty (Γ : SimpleGraph X) : wqhSwitch Γ ∅ ∅ = Γ := by
  ext x y
  simp only [wqhSwitch_adj, Set.union_self, Set.mem_empty_iff_false, and_false, or_self,
    false_iff, not_not]
  exact ⟨And.right, fun h ↦ ⟨Γ.ne_of_adj h, h⟩⟩

private lemma neighborSet_inter_union_wqhSwitch_of_disjoint {Γ : SimpleGraph X}
    {C₁ C₂ : Set X} (h₁₂ : Disjoint C₁ C₂) {x : X} (hx : x ∉ C₁ ∪ C₂) :
    (Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁ →
      (wqhSwitch Γ C₁ C₂).neighborSet x ∩ (C₁ ∪ C₂) = C₂) ∧
    (Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂ →
      (wqhSwitch Γ C₁ C₂).neighborSet x ∩ (C₁ ∪ C₂) = C₁) ∧
    (¬ wqhSwitchVertex Γ C₁ C₂ x →
      (wqhSwitch Γ C₁ C₂).neighborSet x ∩ (C₁ ∪ C₂) = Γ.neighborSet x ∩ (C₁ ∪ C₂)) := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hsw : wqhSwitchVertex Γ C₁ C₂ x := ⟨hx, Or.inl h1⟩
    ext y
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
    refine ⟨fun ⟨hadj, hyu⟩ ↦ ?_, fun hy2 ↦ ?_⟩
    · have hna : ¬ Γ.Adj x y := (wqhSwitch_adj_of_switchVertex hsw hyu).mp hadj
      rcases hyu with hy1 | hy2
      · exact (hna (h1 ▸ hy1).1).elim
      · exact hy2
    · have hyu : y ∈ C₁ ∪ C₂ := Or.inr hy2
      refine ⟨(wqhSwitch_adj_of_switchVertex hsw hyu).mpr fun hadj ↦ ?_, hyu⟩
      have hy1 : y ∈ C₁ := by
        rw [← h1]
        exact ⟨hadj, hyu⟩
      exact (Set.disjoint_left.mp h₁₂) hy1 hy2
  · have hsw : wqhSwitchVertex Γ C₁ C₂ x := ⟨hx, Or.inr h2⟩
    ext y
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
    refine ⟨fun ⟨hadj, hyu⟩ ↦ ?_, fun hy1 ↦ ?_⟩
    · have hna : ¬ Γ.Adj x y := (wqhSwitch_adj_of_switchVertex hsw hyu).mp hadj
      rcases hyu with hy1 | hy2
      · exact hy1
      · exact (hna (h2 ▸ hy2).1).elim
    · have hyu : y ∈ C₁ ∪ C₂ := Or.inl hy1
      refine ⟨(wqhSwitch_adj_of_switchVertex hsw hyu).mpr fun hadj ↦ ?_, hyu⟩
      have hy2 : y ∈ C₂ := by
        rw [← h2]
        exact ⟨hadj, hyu⟩
      exact (Set.disjoint_left.mp h₁₂) hy1 hy2
  · ext y
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
    exact ⟨fun ⟨hadj, hyu⟩ ↦ ⟨(wqhSwitch_adj_of_not_switchVertex hyu h3).mp hadj, hyu⟩,
      fun ⟨hadj, hyu⟩ ↦ ⟨(wqhSwitch_adj_of_not_switchVertex hyu h3).mpr hadj, hyu⟩⟩

/-- When `C₁` and `C₂` are disjoint, `wqhSwitch` is an involution. -/
theorem wqhSwitch_wqhSwitch {Γ : SimpleGraph X} {C₁ C₂ : Set X} (h₁₂ : Disjoint C₁ C₂) :
    wqhSwitch (wqhSwitch Γ C₁ C₂) C₁ C₂ = Γ := by
  classical
  have hsw_iff : ∀ x : X,
      wqhSwitchVertex (wqhSwitch Γ C₁ C₂) C₁ C₂ x ↔ wqhSwitchVertex Γ C₁ C₂ x := by
    intro x
    by_cases hx : x ∈ C₁ ∪ C₂
    · simp [wqhSwitchVertex_iff, hx]
    · obtain ⟨hA, hB, hC⟩ := neighborSet_inter_union_wqhSwitch_of_disjoint h₁₂ hx
      refine ⟨fun h ↦ ⟨hx, ?_⟩, fun h ↦ ⟨hx, ?_⟩⟩
      · by_contra hnot
        have hnot' : ¬ wqhSwitchVertex Γ C₁ C₂ x := fun hw ↦ hnot hw.2
        rw [wqhSwitchVertex_iff, hC hnot'] at h
        exact hnot h.2
      · rcases h.2 with h1 | h2
        · exact Or.inr (hA h1)
        · exact Or.inl (hB h2)
  ext x y
  rw [wqhSwitch_adj, wqhSwitch_adj]
  simp only [hsw_iff]
  by_cases hne : x = y
  · subst hne; simp
  · by_cases hp :
        (wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
          (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)
    · simp only [hne, ne_eq, not_false_eq_true, hp, true_iff, not_not, true_and]
    · simp only [hne, ne_eq, not_false_eq_true, hp, false_iff, not_not, not_false_eq_true,
        true_and]

/-- Decidability of `wqhSwitchVertex Γ C₁ C₂ x` when `X` is finite and predicates are decidable. -/
instance instDecidableWqhSwitchVertex [Fintype X] (Γ : SimpleGraph X) [DecidableRel Γ.Adj]
    (C₁ C₂ : Set X) [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)] (x : X) :
    Decidable (wqhSwitchVertex Γ C₁ C₂ x) :=
  let hiff (S : Set X) :
      (∀ z : X, (Γ.Adj x z ∧ (z ∈ C₁ ∨ z ∈ C₂)) ↔ z ∈ S) ↔
        Γ.neighborSet x ∩ (C₁ ∪ C₂) = S := by
    simp only [Set.ext_iff, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_union]
  let c1 : Decidable (Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁) := decidable_of_iff _ (hiff C₁)
  let c2 : Decidable (Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂) := decidable_of_iff _ (hiff C₂)
  @instDecidableAnd _ _
    (inferInstanceAs (Decidable (x ∉ C₁ ∪ C₂)))
    (@instDecidableOr _ _ c1 c2)

/-- Decidability of adjacency in `wqhSwitch Γ C₁ C₂` when `X` is finite and predicates are
decidable. -/
instance instDecidableRelWqhSwitchAdj [Fintype X] [DecidableEq X] (Γ : SimpleGraph X)
    [DecidableRel Γ.Adj] (C₁ C₂ : Set X) [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)] :
    DecidableRel (wqhSwitch Γ C₁ C₂).Adj :=
  fun x y ↦ decidable_of_iff
    (x ≠ y ∧
      (((wqhSwitchVertex Γ C₁ C₂ x ∧ y ∈ C₁ ∪ C₂) ∨
        (wqhSwitchVertex Γ C₁ C₂ y ∧ x ∈ C₁ ∪ C₂)) ↔ ¬ Γ.Adj x y))
    (wqhSwitch_adj Γ C₁ C₂ x y).symm

end WQHSwitchDef

/-! ### 2. Induced Regularity and Neighborhood Counts -/

section RegularityHelpers

variable {X : Type*}

/-- Degree of a vertex `⟨x, hx⟩` in an induced subgraph `Γ.induce S` equals the cardinality of
`Γ.neighborSet x ∩ S`. -/
theorem induce_degree_eq (Γ : SimpleGraph X) (S : Set X) [(Γ.induce S).LocallyFinite]
    {x : X} (hx : x ∈ S) :
    (Γ.induce S).degree ⟨x, hx⟩ = (Γ.neighborSet x ∩ S).ncard := by
  rw [← (Γ.induce S).card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun y ↦ ⟨y.1.1, y.2, y.1.2⟩
      invFun := fun z ↦ ⟨⟨z.1, z.2.2⟩, z.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- An induced subgraph `Γ.induce S` is `d`-regular if and only if every `x ∈ S` has exactly `d`
`Γ`-neighbors in `S`. -/
theorem induce_isRegularOfDegree_iff_ncard (Γ : SimpleGraph X) (S : Set X)
    [(Γ.induce S).LocallyFinite] (d : ℕ) :
    (Γ.induce S).IsRegularOfDegree d ↔ ∀ x ∈ S, (Γ.neighborSet x ∩ S).ncard = d := by
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · rw [← induce_degree_eq Γ S hx]
    exact h ⟨x, hx⟩
  · rw [induce_degree_eq Γ S x.2]
    exact h x.1 x.2

private lemma card_filter_eq_ncard [Fintype X] (S : Set X) [DecidablePred (· ∈ S)] :
    (Finset.univ.filter (· ∈ S)).card = S.ncard := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma sum_adjMatrix_filter_eq_ncard [Fintype X] (Γ : SimpleGraph X) [DecidableRel Γ.Adj]
    (S : Set X) [DecidablePred (· ∈ S)] (x : X) :
    ∑ y ∈ Finset.univ.filter (· ∈ S), Γ.adjMatrix ℚ x y =
      ((Γ.neighborSet x ∩ S).ncard : ℚ) := by
  classical
  simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, Finset.filter_filter]
  congr 1
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext y
  simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, and_comm]

end RegularityHelpers

/-! ### 3. Switching Matrix and Cospectrality Proof -/

section WQHMatrixAndSpectrum

variable {X : Type*}

/-- The switching indicator vector `u = 1_{C₁} - 1_{C₂}` over `ℚ`. -/
def wqhSwitchVector (C₁ C₂ : Set X) [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)]
    (x : X) : ℚ :=
  if x ∈ C₁ then 1 else if x ∈ C₂ then -1 else 0

/-- Definitional unfolding of `wqhSwitchVector`. -/
theorem wqhSwitchVector_def (C₁ C₂ : Set X) [DecidablePred (· ∈ C₁)]
    [DecidablePred (· ∈ C₂)] (x : X) :
    wqhSwitchVector C₁ C₂ x = if x ∈ C₁ then 1 else if x ∈ C₂ then -1 else 0 :=
  rfl

@[simp]
theorem wqhSwitchVector_of_mem_left {C₁ C₂ : Set X} [DecidablePred (· ∈ C₁)]
    [DecidablePred (· ∈ C₂)] {x : X} (hx : x ∈ C₁) :
    wqhSwitchVector C₁ C₂ x = 1 := by
  simp [wqhSwitchVector_def, hx]

@[simp]
theorem wqhSwitchVector_of_mem_right {C₁ C₂ : Set X} [DecidablePred (· ∈ C₁)]
    [DecidablePred (· ∈ C₂)] (h₁₂ : Disjoint C₁ C₂) {x : X} (hx : x ∈ C₂) :
    wqhSwitchVector C₁ C₂ x = -1 := by
  have hx1 : x ∉ C₁ := Set.disjoint_right.mp h₁₂ hx
  simp [wqhSwitchVector_def, hx1, hx]

@[simp]
theorem wqhSwitchVector_of_notMem {C₁ C₂ : Set X} [DecidablePred (· ∈ C₁)]
    [DecidablePred (· ∈ C₂)] {x : X} (hx : x ∉ C₁ ∪ C₂) :
    wqhSwitchVector C₁ C₂ x = 0 := by
  simp only [Set.mem_union, not_or] at hx
  simp [wqhSwitchVector_def, hx.1, hx.2]

/-- The rational reflection matrix `Q = I - m⁻¹ u uᵀ` associated with `(C₁, C₂)`, where
`m = C₁.ncard` and `u = wqhSwitchVector C₁ C₂`. -/
noncomputable def wqhSwitchMatrix [DecidableEq X] (C₁ C₂ : Set X)
    [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)] : Matrix X X ℚ :=
  1 - (C₁.ncard : ℚ)⁻¹ • Matrix.vecMulVec (wqhSwitchVector C₁ C₂) (wqhSwitchVector C₁ C₂)

/-- Definitional unfolding of `wqhSwitchMatrix`. -/
theorem wqhSwitchMatrix_def [DecidableEq X] (C₁ C₂ : Set X) [DecidablePred (· ∈ C₁)]
    [DecidablePred (· ∈ C₂)] :
    wqhSwitchMatrix C₁ C₂ =
      1 - (C₁.ncard : ℚ)⁻¹ • Matrix.vecMulVec (wqhSwitchVector C₁ C₂) (wqhSwitchVector C₁ C₂) :=
  rfl

/-- Symmetry of `wqhSwitchMatrix C₁ C₂`. -/
theorem isSymm_wqhSwitchMatrix [DecidableEq X] (C₁ C₂ : Set X)
    [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)] :
    (wqhSwitchMatrix C₁ C₂).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, wqhSwitchMatrix_def, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm, mul_comm]

private lemma dotProduct_wqhSwitchVector_self [Fintype X] {C₁ C₂ : Set X}
    [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)]
    (h₁₂ : Disjoint C₁ C₂) (hcard : C₁.ncard = C₂.ncard) :
    wqhSwitchVector C₁ C₂ ⬝ᵥ wqhSwitchVector C₁ C₂ = 2 * (C₁.ncard : ℚ) := by
  classical
  let S₁ : Finset X := Finset.univ.filter (· ∈ C₁)
  let S₂ : Finset X := Finset.univ.filter (· ∈ C₂)
  have hS₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Set.disjoint_left.mp h₁₂) (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  rw [dotProduct, ← Finset.sum_add_sum_compl (S₁ ∪ S₂), Finset.sum_union hS₁₂]
  have h1 : ∑ x ∈ S₁, wqhSwitchVector C₁ C₂ x * wqhSwitchVector C₁ C₂ x = (C₁.ncard : ℚ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by
      rw [wqhSwitchVector_of_mem_left (Finset.mem_filter.mp hx).2, mul_one]]
    simp [S₁, card_filter_eq_ncard]
  have h2s : ∑ x ∈ S₂, wqhSwitchVector C₁ C₂ x * wqhSwitchVector C₁ C₂ x = ∑ _x ∈ S₂, (1 : ℚ) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [wqhSwitchVector_of_mem_right h₁₂ (Finset.mem_filter.mp hx).2]; norm_num
  have h2 : ∑ x ∈ S₂, wqhSwitchVector C₁ C₂ x * wqhSwitchVector C₁ C₂ x = (C₁.ncard : ℚ) := by
    rw [h2s]; simp [S₂, card_filter_eq_ncard, hcard]
  have h3 : ∑ x ∈ (S₁ ∪ S₂)ᶜ, wqhSwitchVector C₁ C₂ x * wqhSwitchVector C₁ C₂ x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnx : x ∉ C₁ ∪ C₂ := by
      simpa [S₁, S₂] using Finset.mem_compl.mp hx
    rw [wqhSwitchVector_of_notMem hnx, mul_zero]
  rw [h1, h2, h3]; ring

private lemma dotProduct_wqhSwitchVector_one [Fintype X] {C₁ C₂ : Set X}
    [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)]
    (h₁₂ : Disjoint C₁ C₂) (hcard : C₁.ncard = C₂.ncard) :
    wqhSwitchVector C₁ C₂ ⬝ᵥ (1 : X → ℚ) = 0 := by
  classical
  let S₁ : Finset X := Finset.univ.filter (· ∈ C₁)
  let S₂ : Finset X := Finset.univ.filter (· ∈ C₂)
  have hS₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Set.disjoint_left.mp h₁₂) (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  rw [dotProduct, ← Finset.sum_add_sum_compl (S₁ ∪ S₂), Finset.sum_union hS₁₂]
  have h1 : ∑ x ∈ S₁, wqhSwitchVector C₁ C₂ x * (1 : X → ℚ) x = (C₁.ncard : ℚ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by
      rw [Pi.one_apply, mul_one, wqhSwitchVector_of_mem_left (Finset.mem_filter.mp hx).2]]
    simp [S₁, card_filter_eq_ncard]
  have h2 : ∑ x ∈ S₂, wqhSwitchVector C₁ C₂ x * (1 : X → ℚ) x = -(C₁.ncard : ℚ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by
      rw [Pi.one_apply, mul_one, wqhSwitchVector_of_mem_right h₁₂ (Finset.mem_filter.mp hx).2]]
    simp [S₂, card_filter_eq_ncard, hcard]
  have h3 : ∑ x ∈ (S₁ ∪ S₂)ᶜ, wqhSwitchVector C₁ C₂ x * (1 : X → ℚ) x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnx : x ∉ C₁ ∪ C₂ := by
      simpa [S₁, S₂] using Finset.mem_compl.mp hx
    rw [wqhSwitchVector_of_notMem hnx, zero_mul]
  rw [h1, h2, h3]; ring

/-- `wqhSwitchMatrix C₁ C₂` is an orthogonal involution (`Q * Q = 1`) whenever `C₁` and `C₂` are
disjoint of equal cardinality. -/
theorem wqhSwitchMatrix_mul_self [Fintype X] [DecidableEq X] {C₁ C₂ : Set X}
    [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)]
    (h₁₂ : Disjoint C₁ C₂) (hcard : C₁.ncard = C₂.ncard) :
    wqhSwitchMatrix C₁ C₂ * wqhSwitchMatrix C₁ C₂ = 1 := by
  let u := wqhSwitchVector C₁ C₂
  let c : ℚ := (C₁.ncard : ℚ)⁻¹
  let U : Matrix X X ℚ := Matrix.vecMulVec u u
  have hUU : U * U = (2 * (C₁.ncard : ℚ)) • U := by
    ext x z
    simp only [U, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ y : X, (u x * u y) * (u y * u z)
        = (∑ y : X, u y * u y) * (u x * u z) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ ↦ by ring
      _ = (2 * (C₁.ncard : ℚ)) * (u x * u z) := by
            rw [← dotProduct, dotProduct_wqhSwitchVector_self h₁₂ hcard]
  change (1 - c • U) * (1 - c • U) = 1
  simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hUU, smul_smul]
  by_cases hm : C₁.ncard = 0
  · simp [c, hm]
  · have hmQ : (C₁.ncard : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hc2 : c * (c * (2 * (C₁.ncard : ℚ))) = 2 * c := by
      dsimp [c]; field_simp [hmQ]
    rw [hc2]
    ext x z
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- `wqhSwitchMatrix C₁ C₂` fixes the all-ones vector `1`. -/
theorem wqhSwitchMatrix_mulVec_one [Fintype X] [DecidableEq X] {C₁ C₂ : Set X}
    [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)]
    (h₁₂ : Disjoint C₁ C₂) (hcard : C₁.ncard = C₂.ncard) :
    wqhSwitchMatrix C₁ C₂ *ᵥ (1 : X → ℚ) = 1 := by
  ext x
  simp only [wqhSwitchMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : Matrix.vecMulVec (wqhSwitchVector C₁ C₂) (wqhSwitchVector C₁ C₂) *ᵥ (1 : X → ℚ) =
      0 := by
    ext y
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.zero_apply]
    calc ∑ z : X, (wqhSwitchVector C₁ C₂ y * wqhSwitchVector C₁ C₂ z) * (1 : X → ℚ) z
        = wqhSwitchVector C₁ C₂ y * (wqhSwitchVector C₁ C₂ ⬝ᵥ (1 : X → ℚ)) := by
            rw [dotProduct, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by ring
      _ = 0 := by rw [dotProduct_wqhSwitchVector_one h₁₂ hcard, mul_zero]
  rw [hmul]; simp

private lemma adjMatrix_mulVec_wqhSwitchVector [Fintype X] (Γ : SimpleGraph X)
    [DecidableRel Γ.Adj] {C₁ C₂ : Set X} [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)]
    (h₁₂ : Disjoint C₁ C₂) (x : X) :
    (Γ.adjMatrix ℚ *ᵥ wqhSwitchVector C₁ C₂) x =
      ((Γ.neighborSet x ∩ C₁).ncard : ℚ) - ((Γ.neighborSet x ∩ C₂).ncard : ℚ) := by
  classical
  let S₁ : Finset X := Finset.univ.filter (· ∈ C₁)
  let S₂ : Finset X := Finset.univ.filter (· ∈ C₂)
  have hS₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Set.disjoint_left.mp h₁₂) (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_sum_compl (S₁ ∪ S₂), Finset.sum_union hS₁₂]
  have h1 : ∑ y ∈ S₁, Γ.adjMatrix ℚ x y * wqhSwitchVector C₁ C₂ y =
      ((Γ.neighborSet x ∩ C₁).ncard : ℚ) := by
    rw [Finset.sum_congr rfl fun y hy ↦ by
      rw [wqhSwitchVector_of_mem_left (Finset.mem_filter.mp hy).2, mul_one]]
    exact sum_adjMatrix_filter_eq_ncard Γ C₁ x
  have h2 : ∑ y ∈ S₂, Γ.adjMatrix ℚ x y * wqhSwitchVector C₁ C₂ y =
      -((Γ.neighborSet x ∩ C₂).ncard : ℚ) := by
    rw [Finset.sum_congr rfl fun y hy ↦ by
      rw [wqhSwitchVector_of_mem_right h₁₂ (Finset.mem_filter.mp hy).2, mul_neg_one]]
    rw [Finset.sum_neg_distrib, sum_adjMatrix_filter_eq_ncard Γ C₂ x]
  have h3 : ∑ y ∈ (S₁ ∪ S₂)ᶜ, Γ.adjMatrix ℚ x y * wqhSwitchVector C₁ C₂ y = 0 := by
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hny : y ∉ C₁ ∪ C₂ := by simpa [S₁, S₂] using Finset.mem_compl.mp hy
    rw [wqhSwitchVector_of_notMem hny, mul_zero]
  rw [h1, h2, h3]; ring

private lemma ncard_neighborSet_inter_union_eq_add [Finite X] (Γ : SimpleGraph X)
    {C₁ C₂ : Set X} (h₁₂ : Disjoint C₁ C₂) (x : X) :
    (Γ.neighborSet x ∩ (C₁ ∪ C₂)).ncard =
      (Γ.neighborSet x ∩ C₁).ncard + (Γ.neighborSet x ∩ C₂).ncard := by
  rw [Set.inter_union_distrib_left]
  exact Set.ncard_union_eq (h₁₂.mono Set.inter_subset_right Set.inter_subset_right)
    (Set.toFinite _) (Set.toFinite _)

private lemma adjMatrix_mul_vecMulVec_apply [Fintype X] (A : Matrix X X ℚ) (u : X → ℚ)
    (x z : X) :
    (A * Matrix.vecMulVec u u) x z = (A *ᵥ u) x * u z := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma vecMulVec_mul_adjMatrix_apply [Fintype X] {A : Matrix X X ℚ} (hA : A.IsSymm)
    (u : X → ℚ) (x z : X) :
    (Matrix.vecMulVec u u * A) x z = u x * (A *ᵥ u) z := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hyz : A y z = A z y := congr_fun (congr_fun hA z) y
  rw [hyz]; ring

private lemma vecMulVec_mul_adjMatrix_mul_vecMulVec_apply [Fintype X] (A : Matrix X X ℚ)
    (u : X → ℚ) (x z : X) :
    (Matrix.vecMulVec u u * A * Matrix.vecMulVec u u) x z =
      (u ⬝ᵥ (A *ᵥ u)) * (u x * u z) := by
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
  calc ∑ y : X, (∑ w : X, (u x * u w) * A w y) * (u y * u z)
      = ∑ y : X, ∑ w : X, u y * (A w y * u w) * (u x * u z) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun w _ ↦ by ring
    _ = ∑ y : X, (u y * ∑ w : X, A w y * u w) * (u x * u z) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          symm
          rw [Finset.mul_sum, Finset.sum_mul]
    _ = (∑ y : X, u y * ∑ w : X, A w y * u w) * (u x * u z) := by rw [← Finset.sum_mul]
    _ = (∑ w : X, u w * ∑ y : X, A w y * u y) * (u x * u z) := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Under the WQH-switching hypotheses, conjugation by `wqhSwitchMatrix C₁ C₂` sends
`Γ.adjMatrix ℚ` to `(wqhSwitch Γ C₁ C₂).adjMatrix ℚ`. -/
theorem adjMatrix_wqhSwitch [Fintype X] [DecidableEq X] (Γ : SimpleGraph X) [DecidableRel Γ.Adj]
    (C₁ C₂ D : Set X) [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)]
    (h₁₂ : Disjoint C₁ C₂) (h₁D : Disjoint C₁ D) (h₂D : Disjoint C₂ D)
    (huniv : C₁ ∪ C₂ ∪ D = Set.univ) (hcard : C₁.ncard = C₂.ncard)
    (hreg_parts : ∃ d : ℕ, (Γ.induce C₁).IsRegularOfDegree d ∧
      (Γ.induce C₂).IsRegularOfDegree d)
    (hreg_union : ∃ d' : ℕ, (Γ.induce (C₁ ∪ C₂)).IsRegularOfDegree d')
    (hx : ∀ x ∈ D, (Γ.neighborSet x ∩ C₁).ncard = (Γ.neighborSet x ∩ C₂).ncard ∨
      Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁ ∨ Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂) :
    (wqhSwitch Γ C₁ C₂).adjMatrix ℚ =
      wqhSwitchMatrix C₁ C₂ * Γ.adjMatrix ℚ * wqhSwitchMatrix C₁ C₂ := by
  by_cases hm : C₁.ncard = 0
  · have hQ : wqhSwitchMatrix C₁ C₂ = 1 := by
      rw [wqhSwitchMatrix_def, hm, Nat.cast_zero, inv_zero, zero_smul, sub_zero]
    have hC1 : C₁ = ∅ := (Set.ncard_eq_zero (Set.toFinite C₁)).mp hm
    have hC2 : C₂ = ∅ := (Set.ncard_eq_zero (Set.toFinite C₂)).mp (hcard.symm.trans hm)
    rw [hQ, one_mul, mul_one]
    ext x z
    simp only [SimpleGraph.adjMatrix_apply, hC1, hC2, wqhSwitch_empty]
  obtain ⟨d, hreg1, hreg2⟩ := hreg_parts
  obtain ⟨d', hreg12⟩ := hreg_union
  rw [induce_isRegularOfDegree_iff_ncard] at hreg1 hreg2 hreg12
  let u := wqhSwitchVector C₁ C₂
  let A := Γ.adjMatrix ℚ
  let c : ℚ := (C₁.ncard : ℚ)⁻¹
  let U : Matrix X X ℚ := Matrix.vecMulVec u u
  let lam : ℚ := 2 * (d : ℚ) - (d' : ℚ)
  have hmQ : (C₁.ncard : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hAu_mem : ∀ x ∈ C₁ ∪ C₂, (A *ᵥ u) x = lam * u x := by
    intro x hxu
    rw [adjMatrix_mulVec_wqhSwitchVector Γ h₁₂ x]
    have hsum : (Γ.neighborSet x ∩ C₁).ncard + (Γ.neighborSet x ∩ C₂).ncard = d' := by
      rw [← ncard_neighborSet_inter_union_eq_add Γ h₁₂ x]
      exact hreg12 x hxu
    rcases hxu with hx1 | hx2
    · have hc1 : (Γ.neighborSet x ∩ C₁).ncard = d := hreg1 x hx1
      dsimp [u]
      rw [wqhSwitchVector_of_mem_left hx1, mul_one]
      have hQ1 : ((Γ.neighborSet x ∩ C₁).ncard : ℚ) = d := by exact_mod_cast hc1
      have hQ2 : ((Γ.neighborSet x ∩ C₂).ncard : ℚ) = (d' : ℚ) - (d : ℚ) := by
        have hs : ((Γ.neighborSet x ∩ C₁).ncard : ℚ) + ((Γ.neighborSet x ∩ C₂).ncard : ℚ) =
            (d' : ℚ) := by
          exact_mod_cast hsum
        linarith
      dsimp [lam]; linarith
    · have hc2 : (Γ.neighborSet x ∩ C₂).ncard = d := hreg2 x hx2
      dsimp [u]
      rw [wqhSwitchVector_of_mem_right h₁₂ hx2, mul_neg_one]
      have hQ2 : ((Γ.neighborSet x ∩ C₂).ncard : ℚ) = d := by exact_mod_cast hc2
      have hQ1 : ((Γ.neighborSet x ∩ C₁).ncard : ℚ) = (d' : ℚ) - (d : ℚ) := by
        have hs : ((Γ.neighborSet x ∩ C₁).ncard : ℚ) + ((Γ.neighborSet x ∩ C₂).ncard : ℚ) =
            (d' : ℚ) := by
          exact_mod_cast hsum
        linarith
      dsimp [lam]; linarith
  have hdot : u ⬝ᵥ (A *ᵥ u) = 2 * (C₁.ncard : ℚ) * lam := by
    let S₁ : Finset X := Finset.univ.filter (· ∈ C₁)
    let S₂ : Finset X := Finset.univ.filter (· ∈ C₂)
    have hS₁₂ : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Set.disjoint_left.mp h₁₂) (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2
    rw [dotProduct, ← Finset.sum_add_sum_compl (S₁ ∪ S₂), Finset.sum_union hS₁₂]
    have hs1_eq : ∑ y ∈ S₁, u y * (A *ᵥ u) y = ∑ _y ∈ S₁, lam :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hy1 : y ∈ C₁ := (Finset.mem_filter.mp hy).2
        rw [hAu_mem y (Or.inl hy1)]
        dsimp [u]
        rw [wqhSwitchVector_of_mem_left hy1, one_mul, mul_one]
    have hs1 : ∑ y ∈ S₁, u y * (A *ᵥ u) y = (C₁.ncard : ℚ) * lam := by
      rw [hs1_eq, Finset.sum_const, card_filter_eq_ncard, nsmul_eq_mul]
    have hs2_eq : ∑ y ∈ S₂, u y * (A *ᵥ u) y = ∑ _y ∈ S₂, lam :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hy2 : y ∈ C₂ := (Finset.mem_filter.mp hy).2
        rw [hAu_mem y (Or.inr hy2)]
        dsimp [u]
        rw [wqhSwitchVector_of_mem_right h₁₂ hy2]; ring
    have hs2 : ∑ y ∈ S₂, u y * (A *ᵥ u) y = (C₁.ncard : ℚ) * lam := by
      rw [hs2_eq, Finset.sum_const, card_filter_eq_ncard, hcard, nsmul_eq_mul]
    have hs3 : ∑ y ∈ (S₁ ∪ S₂)ᶜ, u y * (A *ᵥ u) y = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hny : y ∉ C₁ ∪ C₂ := by simpa [S₁, S₂] using Finset.mem_compl.mp hy
      dsimp [u]
      rw [wqhSwitchVector_of_notMem hny, zero_mul]
    rw [hs1, hs2, hs3]; ring
  have hQAQ : ∀ x z : X,
      (wqhSwitchMatrix C₁ C₂ * A * wqhSwitchMatrix C₁ C₂) x z =
        A x z - c * u x * (A *ᵥ u) z - c * (A *ᵥ u) x * u z +
          2 * c * lam * u x * u z := by
    intro x z
    change ((1 - c • U) * A * (1 - c • U)) x z = _
    rw [sub_mul, one_mul, Matrix.smul_mul, mul_sub, mul_one, sub_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [vecMulVec_mul_adjMatrix_apply Γ.isSymm_adjMatrix u x z,
      adjMatrix_mul_vecMulVec_apply A u x z,
      vecMulVec_mul_adjMatrix_mul_vecMulVec_apply A u x z, hdot]
    have hc2 : c * (c * (2 * (C₁.ncard : ℚ) * lam)) = 2 * c * lam := by
      dsimp [c]; field_simp [hmQ]
    calc A x z - c * (u x * (A *ᵥ u) z) -
          (c * ((A *ᵥ u) x * u z) - c * (c * (2 * (C₁.ncard : ℚ) * lam * (u x * u z))))
        = A x z - c * u x * (A *ᵥ u) z - c * (A *ᵥ u) x * u z +
            (c * (c * (2 * (C₁.ncard : ℚ) * lam))) * u x * u z := by ring
      _ = A x z - c * u x * (A *ᵥ u) z - c * (A *ᵥ u) x * u z +
            2 * c * lam * u x * u z := by rw [hc2]
  have hD_eq : D = (C₁ ∪ C₂)ᶜ := by
    ext x
    refine ⟨fun hxD hxu ↦ ?_, fun hnx ↦ ?_⟩
    · rcases hxu with hx1 | hx2
      · exact (Set.disjoint_left.mp h₁D) hx1 hxD
      · exact (Set.disjoint_left.mp h₂D) hx2 hxD
    · have hxu : x ∈ C₁ ∪ C₂ ∪ D := by rw [huniv]; trivial
      exact (Set.mem_union _ _ _).mp hxu |>.resolve_left hnx
  have hAu_notMem : ∀ x : X, x ∉ C₁ ∪ C₂ →
      (Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁ → (A *ᵥ u) x = (C₁.ncard : ℚ)) ∧
      (Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂ → (A *ᵥ u) x = -(C₁.ncard : ℚ)) ∧
      (¬ wqhSwitchVertex Γ C₁ C₂ x → (A *ᵥ u) x = 0) := by
    intro x hnx
    have hxD : x ∈ D := hD_eq.symm ▸ hnx
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
    · rw [adjMatrix_mulVec_wqhSwitchVector Γ h₁₂ x]
      have hi1 : Γ.neighborSet x ∩ C₁ = C₁ := by
        ext y; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
        refine ⟨And.right, fun hy1 ↦ ⟨(h1 ▸ hy1).1, hy1⟩⟩
      have hi2 : Γ.neighborSet x ∩ C₂ = ∅ := by
        ext y; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hadj hy2
        have hy1 : y ∈ C₁ := by
          rw [← h1]
          exact ⟨hadj, Or.inr hy2⟩
        exact (Set.disjoint_left.mp h₁₂) hy1 hy2
      rw [hi1, hi2, Set.ncard_empty, Nat.cast_zero, sub_zero]
    · rw [adjMatrix_mulVec_wqhSwitchVector Γ h₁₂ x]
      have hi2 : Γ.neighborSet x ∩ C₂ = C₂ := by
        ext y; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet]
        refine ⟨And.right, fun hy2 ↦ ⟨(h2 ▸ hy2).1, hy2⟩⟩
      have hi1 : Γ.neighborSet x ∩ C₁ = ∅ := by
        ext y; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hadj hy1
        have hy2 : y ∈ C₂ := by
          rw [← h2]
          exact ⟨hadj, Or.inl hy1⟩
        exact (Set.disjoint_left.mp h₁₂) hy1 hy2
      rw [hi1, hi2, Set.ncard_empty, Nat.cast_zero, zero_sub, hcard]
    · rw [adjMatrix_mulVec_wqhSwitchVector Γ h₁₂ x]
      rcases hx x hxD with heq | h1 | h2
      · rw [heq, sub_self]
      · exact (h3 ⟨hnx, Or.inl h1⟩).elim
      · exact (h3 ⟨hnx, Or.inr h2⟩).elim
  have hcross : ∀ x z : X, x ∉ C₁ ∪ C₂ → z ∈ C₁ ∪ C₂ →
      ((wqhSwitch Γ C₁ C₂).adjMatrix ℚ x z =
        (wqhSwitchMatrix C₁ C₂ * A * wqhSwitchMatrix C₁ C₂) x z) := by
    intro x z hnx hzu
    rw [hQAQ x z]
    dsimp [u]
    rw [wqhSwitchVector_of_notMem hnx]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    by_cases hsw : wqhSwitchVertex Γ C₁ C₂ x
    · have hsw_adj : (wqhSwitch Γ C₁ C₂).Adj x z ↔ ¬ Γ.Adj x z :=
        wqhSwitch_adj_of_switchVertex hsw hzu
      rcases hsw.2 with h1 | h2
      · have hAx := (hAu_notMem x hnx).1 h1
        rw [hAx]
        rcases hzu with hz1 | hz2
        · have hadj : Γ.Adj x z := (h1 ▸ hz1).1
          have hna : ¬ (wqhSwitch Γ C₁ C₂).Adj x z := fun h ↦ hsw_adj.mp h hadj
          simp only [A, SimpleGraph.adjMatrix_apply, hna, hadj, ↓reduceIte,
            wqhSwitchVector_of_mem_left hz1]
          dsimp [c]; field_simp [hmQ]; ring
        · have hna : ¬ Γ.Adj x z := fun hadj ↦ by
            have hz1 : z ∈ C₁ := by
              rw [← h1]
              exact ⟨hadj, Or.inr hz2⟩
            exact (Set.disjoint_left.mp h₁₂) hz1 hz2
          have hadj' : (wqhSwitch Γ C₁ C₂).Adj x z := hsw_adj.mpr hna
          simp only [A, SimpleGraph.adjMatrix_apply, hadj', hna, ↓reduceIte,
            wqhSwitchVector_of_mem_right h₁₂ hz2]
          dsimp [c]; field_simp [hmQ]; ring
      · have hAx := (hAu_notMem x hnx).2.1 h2
        rw [hAx]
        rcases hzu with hz1 | hz2
        · have hna : ¬ Γ.Adj x z := fun hadj ↦ by
            have hz2 : z ∈ C₂ := by
              rw [← h2]
              exact ⟨hadj, Or.inl hz1⟩
            exact (Set.disjoint_left.mp h₁₂) hz1 hz2
          have hadj' : (wqhSwitch Γ C₁ C₂).Adj x z := hsw_adj.mpr hna
          simp only [A, SimpleGraph.adjMatrix_apply, hadj', hna, ↓reduceIte,
            wqhSwitchVector_of_mem_left hz1]
          dsimp [c]; field_simp [hmQ]; ring
        · have hadj : Γ.Adj x z := (h2 ▸ hz2).1
          have hna : ¬ (wqhSwitch Γ C₁ C₂).Adj x z := fun h ↦ hsw_adj.mp h hadj
          simp only [A, SimpleGraph.adjMatrix_apply, hna, hadj, ↓reduceIte,
            wqhSwitchVector_of_mem_right h₁₂ hz2]
          dsimp [c]; field_simp [hmQ]; ring
    · have hAx := (hAu_notMem x hnx).2.2 hsw
      rw [hAx, mul_zero, zero_mul, sub_zero]
      simp only [A, SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_not_switchVertex hzu hsw]
  ext x z
  by_cases hxu : x ∈ C₁ ∪ C₂ <;> by_cases hzu : z ∈ C₁ ∪ C₂
  · rw [hQAQ x z, hAu_mem x hxu, hAu_mem z hzu]
    have hzero : A x z - c * u x * (lam * u z) - c * (lam * u x) * u z +
        2 * c * lam * u x * u z = A x z := by ring
    rw [hzero]
    simp only [A, SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_mem_union hxu hzu]
  · have hsym_mat : (wqhSwitchMatrix C₁ C₂ * A * wqhSwitchMatrix C₁ C₂) x z =
        (wqhSwitchMatrix C₁ C₂ * A * wqhSwitchMatrix C₁ C₂) z x := by
      have hT : (wqhSwitchMatrix C₁ C₂ * A * wqhSwitchMatrix C₁ C₂)ᵀ =
          wqhSwitchMatrix C₁ C₂ * A * wqhSwitchMatrix C₁ C₂ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, isSymm_wqhSwitchMatrix C₁ C₂,
          Γ.isSymm_adjMatrix, Matrix.mul_assoc]
      exact congr_fun (congr_fun hT z) x
    rw [hsym_mat, ← hcross z x hzu hxu]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  · exact hcross x z hxu hzu
  · rw [hQAQ x z]
    dsimp [u]
    rw [wqhSwitchVector_of_notMem hxu, wqhSwitchVector_of_notMem hzu]
    simp only [mul_zero, zero_mul, sub_zero, add_zero]
    simp only [A, SimpleGraph.adjMatrix_apply, wqhSwitch_adj_of_notMem_union hxu hzu]

/-- **WQH-Switching Lemma**: under the partition, regularity, and exterior neighborhood
hypotheses, `Γ` and `wqhSwitch Γ C₁ C₂` are cospectral. -/
theorem wqhSwitch_areCospectral {X : Type*} [Fintype X] [DecidableEq X] (Γ : SimpleGraph X)
    [DecidableRel Γ.Adj] (C₁ C₂ D : Set X) [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)]
    (h₁₂ : Disjoint C₁ C₂) (h₁D : Disjoint C₁ D) (h₂D : Disjoint C₂ D)
    (huniv : C₁ ∪ C₂ ∪ D = Set.univ) (hcard : C₁.ncard = C₂.ncard)
    (hreg_parts : ∃ d : ℕ, (Γ.induce C₁).IsRegularOfDegree d ∧
      (Γ.induce C₂).IsRegularOfDegree d)
    (hreg_union : ∃ d' : ℕ, (Γ.induce (C₁ ∪ C₂)).IsRegularOfDegree d')
    (hx : ∀ x ∈ D, (Γ.neighborSet x ∩ C₁).ncard = (Γ.neighborSet x ∩ C₂).ncard ∨
      Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁ ∨ Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂) :
    Γ.AreCospectral (wqhSwitch Γ C₁ C₂) := by
  rw [SimpleGraph.areCospectral_iff_charpoly_rat]
  rw [adjMatrix_wqhSwitch Γ C₁ C₂ D h₁₂ h₁D h₂D huniv hcard hreg_parts hreg_union hx,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    wqhSwitchMatrix_mul_self h₁₂ hcard, one_mul]

/-- Explicit-degree convenience form of `wqhSwitch_areCospectral`. -/
theorem wqhSwitch_areCospectral_of_regular {X : Type*} [Fintype X] [DecidableEq X]
    (Γ : SimpleGraph X) [DecidableRel Γ.Adj] (C₁ C₂ D : Set X)
    [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₂)] {d d' : ℕ}
    (h₁₂ : Disjoint C₁ C₂) (h₁D : Disjoint C₁ D) (h₂D : Disjoint C₂ D)
    (huniv : C₁ ∪ C₂ ∪ D = Set.univ) (hcard : C₁.ncard = C₂.ncard)
    (hreg1 : (Γ.induce C₁).IsRegularOfDegree d)
    (hreg2 : (Γ.induce C₂).IsRegularOfDegree d)
    (hreg12 : (Γ.induce (C₁ ∪ C₂)).IsRegularOfDegree d')
    (hx : ∀ x ∈ D, (Γ.neighborSet x ∩ C₁).ncard = (Γ.neighborSet x ∩ C₂).ncard ∨
      Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁ ∨ Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂) :
    Γ.AreCospectral (wqhSwitch Γ C₁ C₂) :=
  wqhSwitch_areCospectral Γ C₁ C₂ D h₁₂ h₁D h₂D huniv hcard ⟨d, hreg1, hreg2⟩ ⟨d', hreg12⟩ hx

private lemma adjMatrix_compl_rat {X : Type*} [DecidableEq X] (G : SimpleGraph X)
    [DecidableRel G.Adj] :
    Gᶜ.adjMatrix ℚ =
      Matrix.vecMulVec (1 : X → ℚ) (1 : X → ℚ) - (1 : Matrix X X ℚ) - G.adjMatrix ℚ := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.one_apply, mul_one, Matrix.one_apply,
    SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : G.Adj x y <;> simp [hxy, hadj]

/-- Because `wqhSwitchMatrix C₁ C₂` fixes the all-ones vector, WQH-switching also preserves the
complement spectrum, yielding **generalized cospectrality**. -/
theorem wqhSwitch_areGeneralizedCospectral {X : Type*} [Fintype X] [DecidableEq X]
    (Γ : SimpleGraph X) [DecidableRel Γ.Adj] (C₁ C₂ D : Set X) [DecidablePred (· ∈ C₁)]
    [DecidablePred (· ∈ C₂)]
    (h₁₂ : Disjoint C₁ C₂) (h₁D : Disjoint C₁ D) (h₂D : Disjoint C₂ D)
    (huniv : C₁ ∪ C₂ ∪ D = Set.univ) (hcard : C₁.ncard = C₂.ncard)
    (hreg_parts : ∃ d : ℕ, (Γ.induce C₁).IsRegularOfDegree d ∧
      (Γ.induce C₂).IsRegularOfDegree d)
    (hreg_union : ∃ d' : ℕ, (Γ.induce (C₁ ∪ C₂)).IsRegularOfDegree d')
    (hx : ∀ x ∈ D, (Γ.neighborSet x ∩ C₁).ncard = (Γ.neighborSet x ∩ C₂).ncard ∨
      Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₁ ∨ Γ.neighborSet x ∩ (C₁ ∪ C₂) = C₂) :
    Γ.AreGeneralizedCospectral (wqhSwitch Γ C₁ C₂) := by
  have hcos := wqhSwitch_areCospectral Γ C₁ C₂ D h₁₂ h₁D h₂D huniv hcard hreg_parts hreg_union hx
  rw [SimpleGraph.areGeneralizedCospectral_iff]
  refine ⟨hcos, ?_⟩
  rw [SimpleGraph.areCospectral_iff_charpoly_rat]
  let Q := wqhSwitchMatrix C₁ C₂
  have hQQ : Q * Q = 1 := wqhSwitchMatrix_mul_self h₁₂ hcard
  have hQ1 : Q *ᵥ (1 : X → ℚ) = 1 := wqhSwitchMatrix_mulVec_one h₁₂ hcard
  have hQsymm : ∀ a b : X, Q a b = Q b a :=
    fun a b ↦ congr_fun (congr_fun (isSymm_wqhSwitchMatrix C₁ C₂) b) a
  have hJ : Q * Matrix.vecMulVec (1 : X → ℚ) (1 : X → ℚ) * Q =
      Matrix.vecMulVec (1 : X → ℚ) (1 : X → ℚ) := by
    ext x z
    have hrow : (1 : X → ℚ) ᵥ* Q = 1 := by
      ext y
      simp_rw [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul, hQsymm _ y]
      simpa [Matrix.mulVec, dotProduct] using congr_fun hQ1 y
    calc (Q * Matrix.vecMulVec (1 : X → ℚ) (1 : X → ℚ) * Q) x z
        = (Q * (Matrix.vecMulVec (1 : X → ℚ) (1 : X → ℚ) * Q)) x z := by rw [Matrix.mul_assoc]
      _ = ∑ y : X, Q x y * ∑ w : X, ((1 : X → ℚ) y * (1 : X → ℚ) w) * Q w z := by
            simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      _ = ∑ y : X, (Q x y * (1 : X → ℚ) y) * ∑ w : X, ((1 : X → ℚ) w * Q w z) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ ↦ by ring
      _ = (∑ y : X, Q x y * (1 : X → ℚ) y) * (∑ w : X, (1 : X → ℚ) w * Q w z) := by
            rw [← Finset.sum_mul]
      _ = (Q *ᵥ (1 : X → ℚ)) x * ((1 : X → ℚ) ᵥ* Q) z := rfl
      _ = (Matrix.vecMulVec (1 : X → ℚ) (1 : X → ℚ)) x z := by rw [hQ1, hrow]; rfl
  have hconj : ((wqhSwitch Γ C₁ C₂)ᶜ).adjMatrix ℚ = Q * Γᶜ.adjMatrix ℚ * Q := by
    rw [adjMatrix_compl_rat, adjMatrix_compl_rat,
      adjMatrix_wqhSwitch Γ C₁ C₂ D h₁₂ h₁D h₂D huniv hcard hreg_parts hreg_union hx,
      mul_sub, mul_sub, sub_mul, sub_mul, hJ, mul_one, hQQ]
  rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQQ, one_mul]

end WQHMatrixAndSpectrum

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Boolean adjacency function for the `7`-vertex WQH-switching witness `exampleGraph7`. -/
def graph7Adj (x y : Fin 7) : Bool :=
  (x == 0 && y == 1) || (x == 1 && y == 0) ||
  (x == 2 && y == 3) || (x == 3 && y == 2) ||
  (x == 4 && (y == 0 || y == 1)) || ((x == 0 || x == 1) && y == 4) ||
  (x == 5 && (y == 0 || y == 2)) || ((x == 0 || x == 2) && y == 5) ||
  (x == 6 && (y == 0 || y == 3)) || ((x == 0 || x == 3) && y == 6)

/-- Concrete `7`-vertex graph with partition `C₁ = {0, 1}`, `C₂ = {2, 3}`, `D = {4, 5, 6}`:
edges `0-1`, `2-3`, `4-0`, `4-1`, `5-0`, `5-2`, `6-0`, `6-3`. -/
def exampleGraph7 : SimpleGraph (Fin 7) where
  Adj x y := graph7Adj x y = true
  symm := ⟨fun x y h ↦ by revert x y h; decide⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

instance instDecidableRelExampleGraph7Adj : DecidableRel exampleGraph7.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (graph7Adj x y = true))

/-- First switching part `{0, 1}` on `Fin 7`. -/
def setC1Fin7 : Set (Fin 7) := {x | x = 0 ∨ x = 1}

/-- Second switching part `{2, 3}` on `Fin 7`. -/
def setC2Fin7 : Set (Fin 7) := {x | x = 2 ∨ x = 3}

/-- Exterior part `{4, 5, 6}` on `Fin 7`. -/
def setDFin7 : Set (Fin 7) := {x | x = 4 ∨ x = 5 ∨ x = 6}

instance instDecidablePredSetC1Fin7 : DecidablePred (· ∈ setC1Fin7) := fun x ↦
  inferInstanceAs (Decidable (x = 0 ∨ x = 1))

instance instDecidablePredSetC2Fin7 : DecidablePred (· ∈ setC2Fin7) := fun x ↦
  inferInstanceAs (Decidable (x = 2 ∨ x = 3))

instance instDecidablePredSetDFin7 : DecidablePred (· ∈ setDFin7) := fun x ↦
  inferInstanceAs (Decidable (x = 4 ∨ x = 5 ∨ x = 6))

private lemma ncard_neighbor_inter_eq_filter_card {X : Type*} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (S : Set X) [DecidablePred (· ∈ S)] (x : X) :
    (G.neighborSet x ∩ S).ncard =
      (Finset.univ.filter fun y : X ↦ G.Adj x y ∧ y ∈ S).card := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Positive witness: `exampleGraph7` and `wqhSwitch exampleGraph7 setC1Fin7 setC2Fin7` are
generalized cospectral (and hence cospectral). -/
theorem exampleGraph7_areGeneralizedCospectral_wqhSwitch :
    exampleGraph7.AreGeneralizedCospectral (wqhSwitch exampleGraph7 setC1Fin7 setC2Fin7) := by
  refine wqhSwitch_areGeneralizedCospectral exampleGraph7 setC1Fin7 setC2Fin7 setDFin7
    ?_ ?_ ?_ ?_ ?_ ⟨1, ?_, ?_⟩ ⟨1, ?_⟩ ?_
  · rw [Set.disjoint_left]; intro x hx1 hx2; revert x hx1 hx2; decide
  · rw [Set.disjoint_left]; intro x hx1 hxD; revert x hx1 hxD; decide
  · rw [Set.disjoint_left]; intro x hx2 hxD; revert x hx2 hxD; decide
  · ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]; fin_cases x <;> decide
  · rw [← card_filter_eq_ncard, ← card_filter_eq_ncard]; decide
  · rw [induce_isRegularOfDegree_iff_ncard]
    intro x hx
    rw [ncard_neighbor_inter_eq_filter_card]
    fin_cases x <;> simp only [setC1Fin7, Set.mem_ofPred_eq] at hx <;>
      first | (exfalso; revert hx; decide) | decide
  · rw [induce_isRegularOfDegree_iff_ncard]
    intro x hx
    rw [ncard_neighbor_inter_eq_filter_card]
    fin_cases x <;> simp only [setC2Fin7, Set.mem_ofPred_eq] at hx <;>
      first | (exfalso; revert hx; decide) | decide
  · rw [induce_isRegularOfDegree_iff_ncard]
    intro x hx
    rw [ncard_neighbor_inter_eq_filter_card]
    fin_cases x <;> simp only [Set.mem_union, setC1Fin7, setC2Fin7, Set.mem_ofPred_eq] at hx <;>
      first | (exfalso; revert hx; decide) | decide
  · intro x hx
    fin_cases x <;> simp only [setDFin7, Set.mem_ofPred_eq] at hx
    any_goals (exfalso; revert hx; decide)
    · right; left
      ext z; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_union]
      fin_cases z <;> decide
    · left
      rw [ncard_neighbor_inter_eq_filter_card, ncard_neighbor_inter_eq_filter_card]; decide
    · left
      rw [ncard_neighbor_inter_eq_filter_card, ncard_neighbor_inter_eq_filter_card]; decide

/-- Positive witness: `wqhSwitch exampleGraph7 setC1Fin7 setC2Fin7` is a non-isomorphic
cospectral mate of `exampleGraph7` (the maximum degree drops from `4` to `3`). -/
theorem exampleGraph7_isEmpty_iso_wqhSwitch :
    IsEmpty (exampleGraph7 ≃g wqhSwitch exampleGraph7 setC1Fin7 setC2Fin7) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg0 : exampleGraph7.degree 0 = 4 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    decide
  have hdeg_le : ∀ v : Fin 7, (wqhSwitch exampleGraph7 setC1Fin7 setC2Fin7).degree v ≤ 3 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  have heq := e.degree_eq 0
  have hle := hdeg_le (e 0)
  omega

/-- Boolean adjacency function for the `6`-vertex sharpness counterexample `exampleGraph6`. -/
def graph6Adj (x y : Fin 6) : Bool :=
  (x == 0 && (y == 2 || y == 3 || y == 4 || y == 5)) ||
  ((x == 2 || x == 3 || x == 4 || x == 5) && y == 0) ||
  (x == 1 && y == 4) || (x == 4 && y == 1) ||
  (x == 3 && y == 5) || (x == 5 && y == 3)

/-- Concrete `6`-vertex graph with partition `C₁ = {0, 1}`, `C₂ = {2, 3}`, `D = {4, 5}`:
edges `0-2`, `0-3`, `4-0`, `4-1`, `5-0`, `5-3`. Every hypothesis of WQH-switching holds except
regularity of the induced subgraph on `C₁ ∪ C₂`. -/
def exampleGraph6 : SimpleGraph (Fin 6) where
  Adj x y := graph6Adj x y = true
  symm := ⟨fun x y h ↦ by revert x y h; decide⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

instance instDecidableRelExampleGraph6Adj : DecidableRel exampleGraph6.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (graph6Adj x y = true))

/-- First switching part `{0, 1}` on `Fin 6`. -/
def setC1Fin6 : Set (Fin 6) := {x | x = 0 ∨ x = 1}

/-- Second switching part `{2, 3}` on `Fin 6`. -/
def setC2Fin6 : Set (Fin 6) := {x | x = 2 ∨ x = 3}

/-- Exterior part `{4, 5}` on `Fin 6`. -/
def setDFin6 : Set (Fin 6) := {x | x = 4 ∨ x = 5}

instance instDecidablePredSetC1Fin6 : DecidablePred (· ∈ setC1Fin6) := fun x ↦
  inferInstanceAs (Decidable (x = 0 ∨ x = 1))

instance instDecidablePredSetC2Fin6 : DecidablePred (· ∈ setC2Fin6) := fun x ↦
  inferInstanceAs (Decidable (x = 2 ∨ x = 3))

instance instDecidablePredSetDFin6 : DecidablePred (· ∈ setDFin6) := fun x ↦
  inferInstanceAs (Decidable (x = 4 ∨ x = 5))

/-- Negative witness (hypothesis sharpness): `exampleGraph6` satisfies the partition, equal-size,
equal-part-degree (`0`), and exterior neighborhood conditions, fails regularity on `C₁ ∪ C₂`, and
is not cospectral with `wqhSwitch exampleGraph6 setC1Fin6 setC2Fin6`. -/
theorem exampleGraph6_not_areCospectral_wqhSwitch :
    (Disjoint setC1Fin6 setC2Fin6 ∧ Disjoint setC1Fin6 setDFin6 ∧
      Disjoint setC2Fin6 setDFin6 ∧ setC1Fin6 ∪ setC2Fin6 ∪ setDFin6 = Set.univ) ∧
    setC1Fin6.ncard = setC2Fin6.ncard ∧
    ((exampleGraph6.induce setC1Fin6).IsRegularOfDegree 0 ∧
      (exampleGraph6.induce setC2Fin6).IsRegularOfDegree 0) ∧
    (∀ x ∈ setDFin6,
      (exampleGraph6.neighborSet x ∩ setC1Fin6).ncard =
        (exampleGraph6.neighborSet x ∩ setC2Fin6).ncard ∨
      exampleGraph6.neighborSet x ∩ (setC1Fin6 ∪ setC2Fin6) = setC1Fin6 ∨
      exampleGraph6.neighborSet x ∩ (setC1Fin6 ∪ setC2Fin6) = setC2Fin6) ∧
    (∀ d' : ℕ, ¬ (exampleGraph6.induce (setC1Fin6 ∪ setC2Fin6)).IsRegularOfDegree d') ∧
    ¬ exampleGraph6.AreCospectral (wqhSwitch exampleGraph6 setC1Fin6 setC2Fin6) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx1 hx2; revert x hx1 hx2; decide
  · rw [Set.disjoint_left]; intro x hx1 hxD; revert x hx1 hxD; decide
  · rw [Set.disjoint_left]; intro x hx2 hxD; revert x hx2 hxD; decide
  · ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]; fin_cases x <;> decide
  · rw [← card_filter_eq_ncard, ← card_filter_eq_ncard]; decide
  · rw [induce_isRegularOfDegree_iff_ncard]
    intro x hx
    rw [ncard_neighbor_inter_eq_filter_card]
    fin_cases x <;> simp only [setC1Fin6, Set.mem_ofPred_eq] at hx <;>
      first | (exfalso; revert hx; decide) | decide
  · rw [induce_isRegularOfDegree_iff_ncard]
    intro x hx
    rw [ncard_neighbor_inter_eq_filter_card]
    fin_cases x <;> simp only [setC2Fin6, Set.mem_ofPred_eq] at hx <;>
      first | (exfalso; revert hx; decide) | decide
  · intro x hx
    fin_cases x <;> simp only [setDFin6, Set.mem_ofPred_eq] at hx
    any_goals (exfalso; revert hx; decide)
    · right; left
      ext z; simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_union]
      fin_cases z <;> decide
    · left
      rw [ncard_neighbor_inter_eq_filter_card, ncard_neighbor_inter_eq_filter_card]; decide
  · intro d' hreg
    rw [induce_isRegularOfDegree_iff_ncard] at hreg
    have h0 := hreg 0 (by decide)
    have h1 := hreg 1 (by decide)
    rw [ncard_neighbor_inter_eq_filter_card] at h0 h1
    have h0' : (Finset.univ.filter fun y : Fin 6 ↦
        exampleGraph6.Adj 0 y ∧ y ∈ setC1Fin6 ∪ setC2Fin6).card = 2 := by decide
    have h1' : (Finset.univ.filter fun y : Fin 6 ↦
        exampleGraph6.Adj 1 y ∧ y ∈ setC1Fin6 ∪ setC2Fin6).card = 0 := by decide
    omega
  · intro hcos
    have htr := hcos.trace_adjMatrix_pow_nat_eq 4
    have hne : ((exampleGraph6.adjMatrix ℕ) ^ 4).trace ≠
        (((wqhSwitch exampleGraph6 setC1Fin6 setC2Fin6).adjMatrix ℕ) ^ 4).trace := by
      decide
    exact hne htr

end Witnesses

end Papers.arxiv_2204_09355
