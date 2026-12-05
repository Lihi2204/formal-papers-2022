module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Hallman, Ilse C. F. Ipsen,
   "Precision-aware deterministic and probabilistic error bounds for floating point summation",
   arXiv:2203.15928v3, https://arxiv.org/abs/2203.15928, DOI:
   https://doi.org/10.1007/s00211-023-01370-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Trees for Floating-Point Summation

This module defines computational trees (`CompTree`) for general pairwise floating-point summation,
their descendant partial order (`DescendantEq`, `StrictDescendant`, `InternalLt`), linear ancestor
chains, node and tree heights, leaf-pair node counts, exact and floating-point evaluations, and
the canonical sequential and power-of-two pairwise computational trees under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_15928.TreeVertex`, `Papers.arxiv_2203_15928.card_treeVertex`,
  `Papers.arxiv_2203_15928.CompTree`, `Papers.arxiv_2203_15928.CompTree.root`,
  `Papers.arxiv_2203_15928.CompTree.childEquiv`,
  `Papers.arxiv_2203_15928.CompTree.existsUnique_parent`,
  `Papers.arxiv_2203_15928.vertexRank`.
- `Papers.arxiv_2203_15928.CompTree.DescendantEq`,
  `Papers.arxiv_2203_15928.CompTree.StrictDescendant`,
  `Papers.arxiv_2203_15928.CompTree.InternalLt`,
  `Papers.arxiv_2203_15928.CompTree.InternalLe`,
  `Papers.arxiv_2203_15928.CompTree.strictAncestors`,
  `Papers.arxiv_2203_15928.CompTree.ancestorsFrom`,
  `Papers.arxiv_2203_15928.CompTree.nodeHeight`,
  `Papers.arxiv_2203_15928.CompTree.height`,
  `Papers.arxiv_2203_15928.CompTree.card_strictAncestorChains`.
- `Papers.arxiv_2203_15928.CompTree.IsLeafPairNode`,
  `Papers.arxiv_2203_15928.CompTree.numLeafPairNodes`,
  `Papers.arxiv_2203_15928.CompTree.numNonLeafParentNodes`,
  `Papers.arxiv_2203_15928.CompTree.sequential`,
  `Papers.arxiv_2203_15928.CompTree.pairwisePow2`.
- `Papers.arxiv_2203_15928.CompTree.leafSet`,
  `Papers.arxiv_2203_15928.CompTree.exactVertexSum`,
  `Papers.arxiv_2203_15928.CompTree.exactPartialSum`,
  `Papers.arxiv_2203_15928.CompTree.exactSum`,
  `Papers.arxiv_2203_15928.CompTree.computedVertexSum`,
  `Papers.arxiv_2203_15928.CompTree.computedPartialSum`,
  `Papers.arxiv_2203_15928.CompTree.computedSum`,
  `Papers.arxiv_2203_15928.CompTree.vertexForwardError`,
  `Papers.arxiv_2203_15928.CompTree.forwardError`.

## Source correspondence

- `main.tex`:
  - , , : `TreeVertex`, `CompTree`,
    `CompTree.DescendantEq`, `CompTree.height`, `CompTree.sequential`, `CompTree.pairwisePow2`,
    `CompTree.exactSum`, `CompTree.computedSum`, `CompTree.forwardError`.
  - ,  (combinatorial prerequisites):
    `CompTree.numLeafPairNodes`, `CompTree.numNonLeafParentNodes`,
    `CompTree.card_strictAncestorChains`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15928

/-! ### Computational tree structure, parent bijection, and topological rank -/

/-- Vertices of a computational tree on `n` inputs: `Sum.inl i` represents input leaf `x_{i+1}`
and `Sum.inr k` represents internal pairwise-sum node `s_{k+2}`. -/
abbrev TreeVertex (n : ℕ) : Type := Fin n ⊕ Fin (n - 1)

/-- A computational tree on `n ≥ 1` inputs has `2 * n - 1` vertices. -/
theorem card_treeVertex {n : ℕ} (hn : 1 ≤ n) : Fintype.card (TreeVertex n) = 2 * n - 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

/-- Topological binary computational tree on `n ≥ 1` inputs. -/
@[ext]
structure CompTree (n : ℕ) where
  /-- The tree sums at least one input. -/
  one_le : 1 ≤ n
  /-- Left child of internal node `k`. -/
  leftChild : Fin (n - 1) → TreeVertex n
  /-- Right child of internal node `k`. -/
  rightChild : Fin (n - 1) → TreeVertex n
  /-- Any internal left child of `k` has strictly smaller topological index than `k`. -/
  left_lt : ∀ (k j : Fin (n - 1)), leftChild k = Sum.inr j → j < k
  /-- Any internal right child of `k` has strictly smaller topological index than `k`. -/
  right_lt : ∀ (k j : Fin (n - 1)), rightChild k = Sum.inr j → j < k
  /-- The left and right children of each internal node `k` are distinct. -/
  left_ne_right : ∀ k : Fin (n - 1), leftChild k ≠ rightChild k
  /-- Every vertex appears at most once as a left or right child across all internal nodes. -/
  child_inj : ∀ (k₁ k₂ : Fin (n - 1)) (b₁ b₂ : Bool),
    (if b₁ then leftChild k₁ else rightChild k₁) =
      (if b₂ then leftChild k₂ else rightChild k₂) →
    k₁ = k₂ ∧ b₁ = b₂

/-- Topological rank of a vertex: `0` on leaves and `k + 1` on internal node `k`. -/
def vertexRank {n : ℕ} : TreeVertex n → ℕ
  | Sum.inl _ => 0
  | Sum.inr k => k.val + 1

theorem vertexRank_def {n : ℕ} (v : TreeVertex n) :
    vertexRank v = match v with | Sum.inl _ => 0 | Sum.inr k => k.val + 1 := by rfl

@[simp, grind =]
theorem vertexRank_inl {n : ℕ} (i : Fin n) : vertexRank (Sum.inl i : TreeVertex n) = 0 := by rfl

@[simp, grind =]
theorem vertexRank_inr {n : ℕ} (k : Fin (n - 1)) :
    vertexRank (Sum.inr k : TreeVertex n) = k.val + 1 := by rfl

theorem vertexRank_le {n : ℕ} (v : TreeVertex n) : vertexRank v ≤ n - 1 := by
  cases v with
  | inl _ => simp
  | inr k => simp only [vertexRank_inr]; omega

namespace CompTree

variable {n : ℕ}

/-- Root vertex of a computational tree: final internal sum `n - 2` when `2 ≤ n`, else leaf `0`. -/
def root (T : CompTree n) : TreeVertex n :=
  if hn : 2 ≤ n then Sum.inr ⟨n - 2, by omega⟩ else Sum.inl ⟨0, T.one_le⟩

theorem root_def (T : CompTree n) :
    T.root = if hn : 2 ≤ n then Sum.inr ⟨n - 2, by omega⟩ else Sum.inl ⟨0, T.one_le⟩ := by rfl

theorem root_of_two_le (T : CompTree n) (hn : 2 ≤ n) :
    T.root = Sum.inr ⟨n - 2, by omega⟩ := by rw [root_def]; split_ifs; rfl

theorem root_of_eq_one (T : CompTree n) (hn : n = 1) :
    T.root = Sum.inl ⟨0, T.one_le⟩ := by
  rw [root_def]; split_ifs with h2
  · omega
  · rfl

theorem vertexRank_leftChild_lt (T : CompTree n) (k : Fin (n - 1)) :
    vertexRank (T.leftChild k) < vertexRank (Sum.inr k : TreeVertex n) := by
  cases h : T.leftChild k with
  | inl _ => simp
  | inr j => have := T.left_lt k j h; simp only [vertexRank_inr]; omega

theorem vertexRank_rightChild_lt (T : CompTree n) (k : Fin (n - 1)) :
    vertexRank (T.rightChild k) < vertexRank (Sum.inr k : TreeVertex n) := by
  cases h : T.rightChild k with
  | inl _ => simp
  | inr j => have := T.right_lt k j h; simp only [vertexRank_inr]; omega

/-- Child selector of internal node `k` (`true` for left child, `false` for right child). -/
def childSlot (T : CompTree n) (k : Fin (n - 1)) (b : Bool) : TreeVertex n :=
  if b then T.leftChild k else T.rightChild k

@[simp, grind =]
theorem childSlot_true (T : CompTree n) (k : Fin (n - 1)) : T.childSlot k true = T.leftChild k :=
  by rfl

@[simp, grind =]
theorem childSlot_false (T : CompTree n) (k : Fin (n - 1)) : T.childSlot k false = T.rightChild k :=
  by rfl

theorem vertexRank_childSlot_lt (T : CompTree n) (k : Fin (n - 1)) (b : Bool) :
    vertexRank (T.childSlot k b) < vertexRank (Sum.inr k : TreeVertex n) := by
  cases b
  · exact T.vertexRank_rightChild_lt k
  · exact T.vertexRank_leftChild_lt k

theorem childSlot_ne_root (T : CompTree n) (k : Fin (n - 1)) (b : Bool) :
    T.childSlot k b ≠ T.root := by
  by_cases hn : 2 ≤ n
  · rw [T.root_of_two_le hn]; intro heq
    have hrk := T.vertexRank_childSlot_lt k b
    rw [heq, vertexRank_inr, vertexRank_inr] at hrk; simp only at hrk; omega
  · exact Fin.elim0 ⟨k.val, by omega⟩

/-- Map sending `(k, b)` to the non-root vertex `if b then T.leftChild k else T.rightChild k`. -/
def childToNonRoot (T : CompTree n) (p : Fin (n - 1) × Bool) :
    {v : TreeVertex n // v ≠ T.root} :=
  ⟨if p.2 then T.leftChild p.1 else T.rightChild p.1, T.childSlot_ne_root p.1 p.2⟩

theorem childToNonRoot_bijective (T : CompTree n) : Function.Bijective T.childToNonRoot := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h ↦ ?_, ?_⟩
  · obtain ⟨rfl, rfl⟩ := T.child_inj k₁ k₂ b₁ b₂ (congrArg Subtype.val h); rfl
  · have hsub : Fintype.card {v : TreeVertex n // v ≠ T.root} =
        Fintype.card (TreeVertex n) - 1 := by simp [Fintype.card_subtype_compl]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hsub, card_treeVertex T.one_le]
    have := T.one_le; omega

/-- Equivalence between child slots `Fin (n - 1) × Bool` and non-root vertices. -/
noncomputable def childEquiv (T : CompTree n) :
    Fin (n - 1) × Bool ≃ {v : TreeVertex n // v ≠ T.root} :=
  Equiv.ofBijective T.childToNonRoot T.childToNonRoot_bijective

@[simp, grind =]
theorem coe_childEquiv_apply (T : CompTree n) (p : Fin (n - 1) × Bool) :
    (T.childEquiv p : TreeVertex n) = if p.2 then T.leftChild p.1 else T.rightChild p.1 := by rfl

/-- Every non-root vertex has a unique parent internal node and left/right child indicator. -/
theorem existsUnique_parent (T : CompTree n) {v : TreeVertex n} (hv : v ≠ T.root) :
    ∃! p : Fin (n - 1) × Bool, (if p.2 then T.leftChild p.1 else T.rightChild p.1) = v := by
  obtain ⟨p, hp⟩ := T.childToNonRoot_bijective.surjective ⟨v, hv⟩
  refine ⟨p, congrArg Subtype.val hp, fun q hq ↦ ?_⟩
  exact T.childToNonRoot_bijective.injective (Subtype.ext (hq.trans (congrArg Subtype.val hp).symm))

/-- Every non-root internal node `j` has a unique parent internal node `k` with `j < k`. -/
theorem existsUnique_internal_parent (T : CompTree n) {j : Fin (n - 1)}
    (hj : (Sum.inr j : TreeVertex n) ≠ T.root) :
    ∃! p : Fin (n - 1) × Bool,
      (if p.2 then T.leftChild p.1 else T.rightChild p.1) = Sum.inr j ∧ j < p.1 := by
  obtain ⟨p, hp, huniq⟩ := T.existsUnique_parent hj
  refine ⟨p, ⟨hp, ?_⟩, fun q hq ↦ huniq q hq.1⟩
  cases hb : p.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp; exact T.right_lt p.1 j hp
  · simp only [hb, ↓reduceIte] at hp; exact T.left_lt p.1 j hp

/-! ### Descendant partial order, linear ancestor chains, and tree height -/

/-- Boolean decision procedure for the reflexive-transitive descendant relation `u ⪯ v`. -/
def decideDescendantEq (T : CompTree n) (u : TreeVertex n) : TreeVertex n → Bool
  | Sum.inl i => decide (u = Sum.inl i)
  | Sum.inr k =>
    decide (u = Sum.inr k) || T.decideDescendantEq u (T.leftChild k) ||
      T.decideDescendantEq u (T.rightChild k)
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

/-- Reflexive-transitive descendant relation `u ⪯ v` in computational tree `T`. -/
def DescendantEq (T : CompTree n) (u v : TreeVertex n) : Prop := T.decideDescendantEq u v = true

/-- Strict descendant relation `u ≺ v` in computational tree `T`. -/
def StrictDescendant (T : CompTree n) (u v : TreeVertex n) : Prop := T.DescendantEq u v ∧ u ≠ v

/-- Strict descendant relation restricted to internal pairwise-sum nodes (`j ≺ k`). -/
def InternalLt (T : CompTree n) (j k : Fin (n - 1)) : Prop :=
  T.StrictDescendant (Sum.inr j) (Sum.inr k)

/-- Reflexive-transitive descendant relation restricted to internal nodes (`j ⪯ k`). -/
def InternalLe (T : CompTree n) (j k : Fin (n - 1)) : Prop :=
  T.DescendantEq (Sum.inr j) (Sum.inr k)

instance instDecidableRelDescendantEq (T : CompTree n) : DecidableRel T.DescendantEq :=
  fun u v ↦ inferInstanceAs (Decidable (T.decideDescendantEq u v = true))

instance instDecidableRelStrictDescendant (T : CompTree n) : DecidableRel T.StrictDescendant :=
  fun u v ↦ inferInstanceAs (Decidable (T.DescendantEq u v ∧ u ≠ v))

instance instDecidableRelInternalLt (T : CompTree n) : DecidableRel T.InternalLt :=
  fun j k ↦ inferInstanceAs (Decidable (T.StrictDescendant (Sum.inr j) (Sum.inr k)))

instance instDecidableRelInternalLe (T : CompTree n) : DecidableRel T.InternalLe :=
  fun j k ↦ inferInstanceAs (Decidable (T.DescendantEq (Sum.inr j) (Sum.inr k)))

theorem strictDescendant_iff (T : CompTree n) (u v : TreeVertex n) :
    T.StrictDescendant u v ↔ T.DescendantEq u v ∧ u ≠ v := by rfl

theorem internalLt_def (T : CompTree n) (j k : Fin (n - 1)) :
    T.InternalLt j k = T.StrictDescendant (Sum.inr j) (Sum.inr k) := by rfl

theorem internalLe_def (T : CompTree n) (j k : Fin (n - 1)) :
    T.InternalLe j k = T.DescendantEq (Sum.inr j) (Sum.inr k) := by rfl

@[simp, grind =]
theorem descendantEq_inl (T : CompTree n) (u : TreeVertex n) (i : Fin n) :
    T.DescendantEq u (Sum.inl i) ↔ u = Sum.inl i := by
  unfold DescendantEq decideDescendantEq; simp

theorem descendantEq_inr (T : CompTree n) (u : TreeVertex n) (k : Fin (n - 1)) :
    T.DescendantEq u (Sum.inr k) ↔
      u = Sum.inr k ∨ T.DescendantEq u (T.leftChild k) ∨ T.DescendantEq u (T.rightChild k) := by
  unfold DescendantEq; rw [decideDescendantEq]; simp [Bool.or_eq_true, or_assoc]

@[simp]
theorem descendantEq_refl (T : CompTree n) (v : TreeVertex n) : T.DescendantEq v v := by
  cases v with
  | inl _ => simp
  | inr k => rw [descendantEq_inr]; exact Or.inl rfl

@[simp]
theorem not_strictDescendant_inl (T : CompTree n) (u : TreeVertex n) (i : Fin n) :
    ¬ T.StrictDescendant u (Sum.inl i) := by
  rw [strictDescendant_iff, descendantEq_inl]; rintro ⟨rfl, hne⟩; exact hne rfl

private theorem eq_or_vertexRank_lt_of_descendantEq (T : CompTree n) :
    ∀ {u v : TreeVertex n}, T.DescendantEq u v → u = v ∨ vertexRank u < vertexRank v
  | u, Sum.inl i, h => Or.inl ((T.descendantEq_inl u i).mp h)
  | u, Sum.inr k, h => by
    rcases (T.descendantEq_inr u k).mp h with rfl | hl | hr
    · exact Or.inl rfl
    · rcases T.eq_or_vertexRank_lt_of_descendantEq hl with rfl | hlt
      · exact Or.inr (T.vertexRank_leftChild_lt k)
      · exact Or.inr (lt_trans hlt (T.vertexRank_leftChild_lt k))
    · rcases T.eq_or_vertexRank_lt_of_descendantEq hr with rfl | hlt
      · exact Or.inr (T.vertexRank_rightChild_lt k)
      · exact Or.inr (lt_trans hlt (T.vertexRank_rightChild_lt k))
termination_by _ v _ => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

theorem vertexRank_le_of_descendantEq {T : CompTree n} {u v : TreeVertex n}
    (h : T.DescendantEq u v) : vertexRank u ≤ vertexRank v := by
  rcases T.eq_or_vertexRank_lt_of_descendantEq h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt hlt

theorem StrictDescendant.vertexRank_lt {T : CompTree n} {u v : TreeVertex n}
    (h : T.StrictDescendant u v) : vertexRank u < vertexRank v := by
  rcases T.eq_or_vertexRank_lt_of_descendantEq h.1 with rfl | hlt
  · exact absurd rfl h.2
  · exact hlt

/-- Topological ordering of internal nodes: `j ≺ k` implies `j < k`. -/
theorem InternalLt.lt {T : CompTree n} {j k : Fin (n - 1)} (h : T.InternalLt j k) : j < k := by
  have hrk := h.vertexRank_lt; simp only [vertexRank_inr] at hrk; omega

theorem strictDescendant_inr (T : CompTree n) (u : TreeVertex n) (k : Fin (n - 1)) :
    T.StrictDescendant u (Sum.inr k) ↔
      T.DescendantEq u (T.leftChild k) ∨ T.DescendantEq u (T.rightChild k) := by
  rw [strictDescendant_iff, descendantEq_inr]
  refine ⟨fun ⟨h, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | hl | hr
    · exact absurd rfl hne
    · exact Or.inl hl
    · exact Or.inr hr
  · rcases h with hl | hr
    · exact ⟨Or.inr (Or.inl hl), fun heq ↦ by
        subst heq
        exact not_lt_of_ge (vertexRank_le_of_descendantEq hl) (T.vertexRank_leftChild_lt k)⟩
    · exact ⟨Or.inr (Or.inr hr), fun heq ↦ by
        subst heq
        exact not_lt_of_ge (vertexRank_le_of_descendantEq hr) (T.vertexRank_rightChild_lt k)⟩

theorem strictDescendant_childSlot (T : CompTree n) (k : Fin (n - 1)) (b : Bool) :
    T.StrictDescendant (T.childSlot k b) (Sum.inr k) := by
  rw [strictDescendant_inr]; cases b
  · exact Or.inr (T.descendantEq_refl _)
  · exact Or.inl (T.descendantEq_refl _)

theorem strictDescendant_leftChild (T : CompTree n) (k : Fin (n - 1)) :
    T.StrictDescendant (T.leftChild k) (Sum.inr k) := T.strictDescendant_childSlot k true

theorem strictDescendant_rightChild (T : CompTree n) (k : Fin (n - 1)) :
    T.StrictDescendant (T.rightChild k) (Sum.inr k) := T.strictDescendant_childSlot k false

theorem descendantEq_antisymm (T : CompTree n) {u v : TreeVertex n}
    (huv : T.DescendantEq u v) (hvu : T.DescendantEq v u) : u = v := by
  by_contra hne
  exact lt_asymm (StrictDescendant.vertexRank_lt ⟨huv, hne⟩)
    (StrictDescendant.vertexRank_lt ⟨hvu, Ne.symm hne⟩)

@[simp]
theorem strictDescendant_irrefl (T : CompTree n) (v : TreeVertex n) : ¬ T.StrictDescendant v v :=
  fun h ↦ h.2 rfl

theorem descendantEq_trans (T : CompTree n) :
    ∀ {u v w : TreeVertex n}, T.DescendantEq u v → T.DescendantEq v w → T.DescendantEq u w
  | _, _, Sum.inl i, huv, hvw => by
    rw [descendantEq_inl] at hvw ⊢; subst hvw; exact (T.descendantEq_inl _ i).mp huv
  | u, v, Sum.inr k, huv, hvw => by
    rw [descendantEq_inr] at hvw ⊢
    rcases hvw with rfl | hl | hr
    · exact (T.descendantEq_inr u k).mp huv
    · exact Or.inr (Or.inl (T.descendantEq_trans huv hl))
    · exact Or.inr (Or.inr (T.descendantEq_trans huv hr))
termination_by _ _ w _ _ => vertexRank w
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

theorem StrictDescendant.trans {T : CompTree n} {u v w : TreeVertex n}
    (huv : T.StrictDescendant u v) (hvw : T.StrictDescendant v w) : T.StrictDescendant u w :=
  ⟨T.descendantEq_trans huv.1 hvw.1, fun heq ↦ by
    subst heq; exact lt_asymm huv.vertexRank_lt hvw.vertexRank_lt⟩

theorem InternalLt.trans {T : CompTree n} {i j k : Fin (n - 1)}
    (hij : T.InternalLt i j) (hjk : T.InternalLt j k) : T.InternalLt i k :=
  StrictDescendant.trans hij hjk

@[simp]
theorem internalLt_irrefl (T : CompTree n) (k : Fin (n - 1)) : ¬ T.InternalLt k k :=
  T.strictDescendant_irrefl (Sum.inr k)

/-- Partial-order structure induced by `T.DescendantEq` and `T.StrictDescendant` on vertices. -/
@[instance_reducible]
def descendantPartialOrder (T : CompTree n) : PartialOrder (TreeVertex n) where
  le := T.DescendantEq
  lt := T.StrictDescendant
  le_refl := T.descendantEq_refl
  le_trans _ _ _ := T.descendantEq_trans
  lt_iff_le_not_ge u v := by
    rw [strictDescendant_iff]
    exact ⟨fun ⟨huv, hne⟩ ↦ ⟨huv, fun hvu ↦ hne (T.descendantEq_antisymm huv hvu)⟩,
      fun ⟨huv, hnvu⟩ ↦ ⟨huv, fun heq ↦ hnvu (heq ▸ T.descendantEq_refl u)⟩⟩
  le_antisymm _ _ := T.descendantEq_antisymm

/-- Partial-order structure induced by `T.InternalLe` and `T.InternalLt` on internal nodes. -/
@[instance_reducible]
def internalPartialOrder (T : CompTree n) : PartialOrder (Fin (n - 1)) where
  le := T.InternalLe
  lt := T.InternalLt
  le_refl k := T.descendantEq_refl (Sum.inr k)
  le_trans _ _ _ := T.descendantEq_trans
  lt_iff_le_not_ge j k := by
    rw [internalLt_def, internalLe_def, internalLe_def, strictDescendant_iff]
    exact ⟨fun ⟨hjk, hne⟩ ↦ ⟨hjk, fun hkj ↦ hne (T.descendantEq_antisymm hjk hkj)⟩,
      fun ⟨hjk, hnkj⟩ ↦ ⟨hjk, fun heq ↦ hnkj (by rw [← heq]; exact T.descendantEq_refl _)⟩⟩
  le_antisymm _ _ hjk hkj := Sum.inr.inj (T.descendantEq_antisymm hjk hkj)

/-- Every vertex in `T` is a descendant-or-equal of `T.root`. -/
theorem descendantEq_root (T : CompTree n) (v : TreeVertex n) : T.DescendantEq v T.root := by
  by_cases hv : v = T.root
  · subst hv; exact T.descendantEq_refl _
  · obtain ⟨⟨p, b⟩, hp, -⟩ := T.existsUnique_parent hv
    have hchild : T.StrictDescendant v (Sum.inr p) := by
      rw [← hp]; exact T.strictDescendant_childSlot p b
    have hrk := hchild.vertexRank_lt
    have hbound := vertexRank_le (Sum.inr p : TreeVertex n)
    exact T.descendantEq_trans hchild.1 (T.descendantEq_root (Sum.inr p))
termination_by n - vertexRank v
decreasing_by omega

@[simp]
theorem not_strictDescendant_of_root (T : CompTree n) (v : TreeVertex n) :
    ¬ T.StrictDescendant T.root v :=
  fun h ↦ h.2 (T.descendantEq_antisymm h.1 (T.descendantEq_root v))

theorem strictDescendant_iff_parent_descendantEq (T : CompTree n) {u : TreeVertex n}
    {p : Fin (n - 1)} {b : Bool} (hp : T.childSlot p b = u) (v : TreeVertex n) :
    T.StrictDescendant u v ↔ T.DescendantEq (Sum.inr p) v := by
  constructor
  · intro huv
    exact match v, huv with
    | Sum.inl i, huv => False.elim (T.not_strictDescendant_inl u i huv)
    | Sum.inr k, huv => by
      rcases (T.strictDescendant_inr u k).mp huv with hl | hr
      · by_cases heq : u = T.leftChild k
        · rcases T.child_inj p k b true (by simpa [childSlot] using hp.trans heq) with ⟨rfl, _⟩
          exact T.descendantEq_refl _
        · exact T.descendantEq_trans
            ((T.strictDescendant_iff_parent_descendantEq hp (T.leftChild k)).mp ⟨hl, heq⟩)
            (T.strictDescendant_leftChild k).1
      · by_cases heq : u = T.rightChild k
        · rcases T.child_inj p k b false (by simpa [childSlot] using hp.trans heq) with ⟨rfl, _⟩
          exact T.descendantEq_refl _
        · exact T.descendantEq_trans
            ((T.strictDescendant_iff_parent_descendantEq hp (T.rightChild k)).mp ⟨hr, heq⟩)
            (T.strictDescendant_rightChild k).1
  · intro hpv
    have hup : T.StrictDescendant u (Sum.inr p) := by
      rw [← hp]; exact T.strictDescendant_childSlot p b
    exact ⟨T.descendantEq_trans hup.1 hpv, fun huv ↦ by
      subst huv; exact not_lt_of_ge (vertexRank_le_of_descendantEq hpv) hup.vertexRank_lt⟩
termination_by vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

theorem descendantEq_total_of_common_descendant (T : CompTree n) (u x y : TreeVertex n)
    (hux : T.DescendantEq u x) (huy : T.DescendantEq u y) :
    T.DescendantEq x y ∨ T.DescendantEq y x := by
  by_cases h1 : u = x
  · subst h1; exact Or.inl huy
  · by_cases h2 : u = y
    · subst h2; exact Or.inr hux
    · have hu_ne : u ≠ T.root := fun hr ↦ by
        subst hr; exact T.not_strictDescendant_of_root x ⟨hux, h1⟩
      obtain ⟨⟨p, b⟩, hp, -⟩ := T.existsUnique_parent hu_ne
      have hp' : T.childSlot p b = u := hp
      have hpx := (T.strictDescendant_iff_parent_descendantEq hp' x).mp ⟨hux, h1⟩
      have hpy := (T.strictDescendant_iff_parent_descendantEq hp' y).mp ⟨huy, h2⟩
      have hrk : vertexRank u < vertexRank (Sum.inr p : TreeVertex n) := by
        rw [← hp']; exact T.vertexRank_childSlot_lt p b
      have hbound := vertexRank_le (Sum.inr p : TreeVertex n)
      exact T.descendantEq_total_of_common_descendant (Sum.inr p) x y hpx hpy
termination_by n - vertexRank u
decreasing_by omega

theorem not_descendantEq_left_and_right (T : CompTree n) (k : Fin (n - 1)) (u : TreeVertex n)
    (hl : T.DescendantEq u (T.leftChild k)) (hr : T.DescendantEq u (T.rightChild k)) : False := by
  rcases T.descendantEq_total_of_common_descendant u (T.leftChild k) (T.rightChild k) hl hr with
    hlr | hrl
  · have hkr := (T.strictDescendant_iff_parent_descendantEq (T.childSlot_true k)
      (T.rightChild k)).mp ⟨hlr, T.left_ne_right k⟩
    exact not_lt_of_ge (vertexRank_le_of_descendantEq hkr) (T.vertexRank_rightChild_lt k)
  · have hkl := (T.strictDescendant_iff_parent_descendantEq (T.childSlot_false k)
      (T.leftChild k)).mp ⟨hrl, (T.left_ne_right k).symm⟩
    exact not_lt_of_ge (vertexRank_le_of_descendantEq hkl) (T.vertexRank_leftChild_lt k)

/-- Finset of strict internal ancestors `{m : Fin (n - 1) | v ≺ Sum.inr m}` of vertex `v`. -/
def strictAncestors (T : CompTree n) (v : TreeVertex n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun m ↦ T.StrictDescendant v (Sum.inr m))

/-- Finset of weak internal ancestors `{m : Fin (n - 1) | v ⪯ Sum.inr m}` of vertex `v`. -/
def ancestorsFrom (T : CompTree n) (v : TreeVertex n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun m ↦ T.DescendantEq v (Sum.inr m))

@[simp, grind =]
theorem mem_strictAncestors (T : CompTree n) (v : TreeVertex n) (m : Fin (n - 1)) :
    m ∈ T.strictAncestors v ↔ T.StrictDescendant v (Sum.inr m) := by simp [strictAncestors]

@[simp, grind =]
theorem mem_ancestorsFrom (T : CompTree n) (v : TreeVertex n) (m : Fin (n - 1)) :
    m ∈ T.ancestorsFrom v ↔ T.DescendantEq v (Sum.inr m) := by simp [ancestorsFrom]

@[simp]
theorem ancestorsFrom_inl_eq_strictAncestors (T : CompTree n) (i : Fin n) :
    T.ancestorsFrom (Sum.inl i) = T.strictAncestors (Sum.inl i) := by
  ext m; simp [strictDescendant_iff]

theorem ancestorsFrom_inr_eq_insert (T : CompTree n) (k : Fin (n - 1)) :
    T.ancestorsFrom (Sum.inr k) = insert k (T.strictAncestors (Sum.inr k)) := by
  ext m
  simp only [mem_ancestorsFrom, Finset.mem_insert, mem_strictAncestors, strictDescendant_iff]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [Ne.symm hmk, hmk]

theorem notMem_strictAncestors_self (T : CompTree n) (k : Fin (n - 1)) :
    k ∉ T.strictAncestors (Sum.inr k) := by simp

@[simp]
theorem strictAncestors_root (T : CompTree n) : T.strictAncestors T.root = ∅ := by ext m; simp

theorem strictAncestors_of_parent (T : CompTree n) {u : TreeVertex n} {p : Fin (n - 1)} {b : Bool}
    (hp : T.childSlot p b = u) :
    T.strictAncestors u = insert p (T.strictAncestors (Sum.inr p)) := by
  rw [← T.ancestorsFrom_inr_eq_insert p]
  ext m; simp [T.strictDescendant_iff_parent_descendantEq hp (Sum.inr m)]

private theorem card_strictAncestors_of_parent (T : CompTree n) {u : TreeVertex n}
    {p : Fin (n - 1)} {b : Bool} (hp : T.childSlot p b = u) :
    (T.strictAncestors u).card = (T.strictAncestors (Sum.inr p)).card + 1 := by
  rw [T.strictAncestors_of_parent hp,
    Finset.card_insert_of_notMem (T.notMem_strictAncestors_self p)]

/-- Linear ordering of `ancestorsFrom v`: `InternalLt` agrees with `<` on `ancestorsFrom v`. -/
theorem internalLt_iff_lt_of_mem_ancestorsFrom (T : CompTree n) {v : TreeVertex n}
    {a b : Fin (n - 1)} (ha : a ∈ T.ancestorsFrom v) (hb : b ∈ T.ancestorsFrom v) :
    T.InternalLt a b ↔ a < b := by
  refine ⟨InternalLt.lt, fun hab ↦ ?_⟩
  rw [mem_ancestorsFrom] at ha hb
  rcases T.descendantEq_total_of_common_descendant v (Sum.inr a) (Sum.inr b) ha hb with
    hab_tree | hba_tree
  · exact ⟨hab_tree, fun h ↦ (ne_of_lt hab) (Sum.inr.inj h)⟩
  · have hba : T.InternalLt b a := ⟨hba_tree, fun h ↦ (ne_of_gt hab) (Sum.inr.inj h)⟩
    exact absurd hba.lt (not_lt_of_gt hab)

theorem internalLt_trichotomous_of_mem_ancestorsFrom (T : CompTree n) {v : TreeVertex n}
    {a b : Fin (n - 1)} (ha : a ∈ T.ancestorsFrom v) (hb : b ∈ T.ancestorsFrom v) :
    T.InternalLt a b ∨ a = b ∨ T.InternalLt b a := by
  rw [T.internalLt_iff_lt_of_mem_ancestorsFrom ha hb,
    T.internalLt_iff_lt_of_mem_ancestorsFrom hb ha]
  exact lt_trichotomy a b

/-- Linear ordering of `strictAncestors v`: `InternalLt` agrees with `<` on `strictAncestors v`. -/
theorem internalLt_iff_lt_of_mem_strictAncestors (T : CompTree n) {v : TreeVertex n}
    {a b : Fin (n - 1)} (ha : a ∈ T.strictAncestors v) (hb : b ∈ T.strictAncestors v) :
    T.InternalLt a b ↔ a < b :=
  T.internalLt_iff_lt_of_mem_ancestorsFrom
    ((T.mem_ancestorsFrom v a).mpr ((T.mem_strictAncestors v a).mp ha).1)
    ((T.mem_ancestorsFrom v b).mpr ((T.mem_strictAncestors v b).mp hb).1)

theorem internalLt_trichotomous_of_mem_strictAncestors (T : CompTree n) {v : TreeVertex n}
    {a b : Fin (n - 1)} (ha : a ∈ T.strictAncestors v) (hb : b ∈ T.strictAncestors v) :
    T.InternalLt a b ∨ a = b ∨ T.InternalLt b a := by
  rw [T.internalLt_iff_lt_of_mem_strictAncestors ha hb,
    T.internalLt_iff_lt_of_mem_strictAncestors hb ha]
  exact lt_trichotomy a b

/-- Height of a vertex in `T`: `0` on leaves, `1 + max (left height) (right height)` on internal. -/
def nodeHeight (T : CompTree n) : TreeVertex n → ℕ
  | Sum.inl _ => 0
  | Sum.inr k => 1 + max (T.nodeHeight (T.leftChild k)) (T.nodeHeight (T.rightChild k))
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

/-- Height of computational tree `T`, defined as the height of its root vertex. -/
def height (T : CompTree n) : ℕ := T.nodeHeight T.root

theorem height_def (T : CompTree n) : T.height = T.nodeHeight T.root := by rfl

@[simp, grind =]
theorem nodeHeight_inl (T : CompTree n) (i : Fin n) : T.nodeHeight (Sum.inl i) = 0 := by
  unfold nodeHeight; rfl

@[simp, grind =]
theorem nodeHeight_inr (T : CompTree n) (k : Fin (n - 1)) :
    T.nodeHeight (Sum.inr k) =
      1 + max (T.nodeHeight (T.leftChild k)) (T.nodeHeight (T.rightChild k)) := by
  rw [nodeHeight]

theorem one_le_nodeHeight_inr (T : CompTree n) (k : Fin (n - 1)) :
    1 ≤ T.nodeHeight (Sum.inr k) := by rw [nodeHeight_inr]; omega

private theorem succ_nodeHeight_childSlot_le (T : CompTree n) (k : Fin (n - 1)) (b : Bool) :
    1 + T.nodeHeight (T.childSlot k b) ≤ T.nodeHeight (Sum.inr k) := by
  rw [nodeHeight_inr]; cases b <;> simp

/-- Fundamental depth-plus-height bound: `#(strictAncestors v) + nodeHeight v ≤ height`. -/
theorem card_strictAncestors_add_nodeHeight_le_height (T : CompTree n) (v : TreeVertex n) :
    (T.strictAncestors v).card + T.nodeHeight v ≤ T.height := by
  by_cases hv : v = T.root
  · subst hv; simp [height_def]
  · obtain ⟨⟨p, b⟩, hp, -⟩ := T.existsUnique_parent hv
    have hp' : T.childSlot p b = v := hp
    have hcard := T.card_strictAncestors_of_parent hp'
    have hh : 1 + T.nodeHeight v ≤ T.nodeHeight (Sum.inr p) := by
      rw [← hp']; exact T.succ_nodeHeight_childSlot_le p b
    have hrk : vertexRank v < vertexRank (Sum.inr p : TreeVertex n) := by
      rw [← hp']; exact T.vertexRank_childSlot_lt p b
    have hbound := vertexRank_le (Sum.inr p : TreeVertex n)
    have ih := T.card_strictAncestors_add_nodeHeight_le_height (Sum.inr p)
    omega
termination_by n - vertexRank v
decreasing_by omega

/-- For every leaf `i : Fin n`, `(T.ancestorsFrom (Sum.inl i)).card ≤ T.height`. -/
theorem card_ancestorsFrom_inl_le_height (T : CompTree n) (i : Fin n) :
    (T.ancestorsFrom (Sum.inl i)).card ≤ T.height := by
  simpa using T.card_strictAncestors_add_nodeHeight_le_height (Sum.inl i)

/-- For every internal node `k : Fin (n - 1)`, `#(strictAncestors (Sum.inr k)) ≤ T.height - 1`. -/
theorem card_strictAncestors_inr_le_height_sub_one (T : CompTree n) (k : Fin (n - 1)) :
    (T.strictAncestors (Sum.inr k)).card ≤ T.height - 1 := by
  have h := T.card_strictAncestors_add_nodeHeight_le_height (Sum.inr k)
  have h1 := T.one_le_nodeHeight_inr k
  omega

/-- For every internal node `k : Fin (n - 1)`, `#(strictAncestors (Sum.inr k)) ≤ T.height`. -/
theorem card_strictAncestors_inr_le_height (T : CompTree n) (k : Fin (n - 1)) :
    (T.strictAncestors (Sum.inr k)).card ≤ T.height := by
  have h := T.card_strictAncestors_add_nodeHeight_le_height (Sum.inr k); omega

private theorem exists_leaf_descendant_attaining_nodeHeight (T : CompTree n) :
    ∀ v : TreeVertex n, ∃ i : Fin n,
      T.DescendantEq (Sum.inl i) v ∧
        (T.strictAncestors (Sum.inl i)).card = (T.strictAncestors v).card + T.nodeHeight v
  | Sum.inl i => ⟨i, T.descendantEq_refl _, by simp⟩
  | Sum.inr k => by
    by_cases hlr : T.nodeHeight (T.rightChild k) ≤ T.nodeHeight (T.leftChild k)
    · obtain ⟨i, hi_desc, hi_card⟩ :=
        T.exists_leaf_descendant_attaining_nodeHeight (T.leftChild k)
      refine ⟨i, T.descendantEq_trans hi_desc (T.strictDescendant_leftChild k).1, ?_⟩
      rw [hi_card, T.card_strictAncestors_of_parent (T.childSlot_true k), nodeHeight_inr,
        max_eq_left hlr]; omega
    · have hrl : T.nodeHeight (T.leftChild k) ≤ T.nodeHeight (T.rightChild k) := le_of_not_ge hlr
      obtain ⟨i, hi_desc, hi_card⟩ :=
        T.exists_leaf_descendant_attaining_nodeHeight (T.rightChild k)
      refine ⟨i, T.descendantEq_trans hi_desc (T.strictDescendant_rightChild k).1, ?_⟩
      rw [hi_card, T.card_strictAncestors_of_parent (T.childSlot_false k), nodeHeight_inr,
        max_eq_right hrl]; omega
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

theorem exists_leaf_card_strictAncestors_eq_height (T : CompTree n) :
    ∃ i : Fin n, (T.strictAncestors (Sum.inl i)).card = T.height := by
  obtain ⟨i, -, hcard⟩ := T.exists_leaf_descendant_attaining_nodeHeight T.root
  exact ⟨i, by simpa [height_def] using hcard⟩

/-- Every internal node `k` has a strict-descendant input leaf `i`, so
`T.strictAncestors (Sum.inr k) ⊆ T.ancestorsFrom (Sum.inl i)`. -/
theorem exists_leaf_strictDescendant_inr (T : CompTree n) (k : Fin (n - 1)) :
    ∃ i : Fin n, T.StrictDescendant (Sum.inl i) (Sum.inr k) ∧
      T.strictAncestors (Sum.inr k) ⊆ T.ancestorsFrom (Sum.inl i) := by
  obtain ⟨i, hi_desc, -⟩ := T.exists_leaf_descendant_attaining_nodeHeight (Sum.inr k)
  have hstrict : T.StrictDescendant (Sum.inl i) (Sum.inr k) := ⟨hi_desc, by simp⟩
  exact ⟨i, hstrict, fun m hm ↦ (T.mem_ancestorsFrom _ m).mpr
    (StrictDescendant.trans hstrict ((T.mem_strictAncestors _ m).mp hm)).1⟩

/-- Predicate that `c : Fin r → Fin (n - 1)` is a strictly increasing ancestor chain above `v`. -/
def IsStrictAncestorChain (T : CompTree n) (v : TreeVertex n) {r : ℕ}
    (c : Fin r → Fin (n - 1)) : Prop :=
  (∀ i : Fin r, c i ∈ T.strictAncestors v) ∧ ∀ i j : Fin r, i < j → T.InternalLt (c i) (c j)

instance instDecidablePredIsStrictAncestorChain (T : CompTree n) (v : TreeVertex n) (r : ℕ) :
    DecidablePred (T.IsStrictAncestorChain v (r := r)) :=
  fun c ↦ inferInstanceAs (Decidable ((∀ i, c i ∈ T.strictAncestors v) ∧
    ∀ i j, i < j → T.InternalLt (c i) (c j)))

/-- Finset of all strictly increasing ancestor chains of length `r` above vertex `v`. -/
def strictAncestorChains (T : CompTree n) (v : TreeVertex n) (r : ℕ) :
    Finset (Fin r → Fin (n - 1)) :=
  Finset.univ.filter (T.IsStrictAncestorChain v)

@[simp, grind =]
theorem mem_strictAncestorChains (T : CompTree n) (v : TreeVertex n) {r : ℕ}
    (c : Fin r → Fin (n - 1)) :
    c ∈ T.strictAncestorChains v r ↔ T.IsStrictAncestorChain v c := by simp [strictAncestorChains]

theorem isStrictAncestorChain_iff_strictMono (T : CompTree n) (v : TreeVertex n) {r : ℕ}
    (c : Fin r → Fin (n - 1)) :
    T.IsStrictAncestorChain v c ↔ (∀ i, c i ∈ T.strictAncestors v) ∧ StrictMono c :=
  ⟨fun ⟨hm, hlt⟩ ↦ ⟨hm, fun i j hij ↦ (hlt i j hij).lt⟩,
    fun ⟨hm, hmono⟩ ↦ ⟨hm, fun i j hij ↦
      (T.internalLt_iff_lt_of_mem_strictAncestors (hm i) (hm j)).mpr (hmono hij)⟩⟩

/-- Order-enumeration bijection between `r`-element subsets of `strictAncestors v` and strictly
increasing ancestor chains above `v`. -/
def strictAncestorChainEquivPowersetCard (T : CompTree n) (v : TreeVertex n) (r : ℕ) :
    {c : Fin r → Fin (n - 1) // c ∈ T.strictAncestorChains v r} ≃
      {s : Finset (Fin (n - 1)) // s ∈ (T.strictAncestors v).powersetCard r} where
  toFun c := ⟨Finset.univ.image c.1, by
    have hc := (T.isStrictAncestorChain_iff_strictMono v c.1).mp
      ((T.mem_strictAncestorChains v c.1).mp c.2)
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩; exact hc.1 i
    · rw [Finset.card_image_of_injective _ hc.2.injective, Finset.card_univ, Fintype.card_fin]⟩
  invFun s := ⟨fun i ↦ s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2 i, by
    rw [mem_strictAncestorChains, isStrictAncestorChain_iff_strictMono]
    have hs := Finset.mem_powersetCard.mp s.2
    exact ⟨fun i ↦ hs.1 (Finset.orderEmbOfFin_mem s.1 hs.2 i),
      (s.1.orderEmbOfFin hs.2).strictMono⟩⟩
  left_inv c := by
    apply Subtype.ext
    have hc := (T.isStrictAncestorChain_iff_strictMono v c.1).mp
      ((T.mem_strictAncestorChains v c.1).mp c.2)
    have hcard : (Finset.univ.image c.1).card = r := by
      rw [Finset.card_image_of_injective _ hc.2.injective, Finset.card_univ, Fintype.card_fin]
    exact (Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Finset.mem_image_of_mem c.1 (Finset.mem_univ i)) hc.2).symm
  right_inv s :=
    Subtype.ext (Finset.image_orderEmbOfFin_univ s.1 (Finset.mem_powersetCard.mp s.2).2)

@[simp]
theorem card_strictAncestorChains (T : CompTree n) (v : TreeVertex n) (r : ℕ) :
    (T.strictAncestorChains v r).card = Nat.choose (T.strictAncestors v).card r := by
  rw [← Fintype.card_coe, Fintype.card_congr (T.strictAncestorChainEquivPowersetCard v r),
    Fintype.card_coe, Finset.card_powersetCard]

theorem card_strictAncestorChains_inr_le (T : CompTree n) (k : Fin (n - 1)) (r : ℕ) :
    (T.strictAncestorChains (Sum.inr k) r).card ≤ Nat.choose T.height r := by
  rw [card_strictAncestorChains]
  exact Nat.choose_le_choose r (T.card_strictAncestors_inr_le_height k)

theorem card_strictAncestorChains_inr_eq_zero_of_height_le (T : CompTree n) (k : Fin (n - 1))
    {r : ℕ} (hr : T.height ≤ r) :
    (T.strictAncestorChains (Sum.inr k) r).card = 0 := by
  rw [card_strictAncestorChains]
  apply Nat.choose_eq_zero_of_lt
  have h1 := T.card_strictAncestors_add_nodeHeight_le_height (Sum.inr k)
  have h2 := T.one_le_nodeHeight_inr k
  omega

theorem sum_strictAncestorChains_prod (T : CompTree n) (v : TreeVertex n) (r : ℕ)
    (w : Fin (n - 1) → ℝ) :
    ∑ c ∈ T.strictAncestorChains v r, ∏ i : Fin r, w (c i) =
      ∑ s ∈ (T.strictAncestors v).powersetCard r, ∏ m ∈ s, w m := by
  rw [← Finset.sum_coe_sort (T.strictAncestorChains v r),
    ← Finset.sum_coe_sort ((T.strictAncestors v).powersetCard r)]
  refine Fintype.sum_equiv (T.strictAncestorChainEquivPowersetCard v r) _ _ fun c ↦ ?_
  have hc := (T.isStrictAncestorChain_iff_strictMono v c.1).mp
    ((T.mem_strictAncestorChains v c.1).mp c.2)
  change ∏ i : Fin r, w (c.1 i) = ∏ m ∈ Finset.univ.image c.1, w m
  rw [Finset.prod_image fun i _ j _ hij ↦ hc.2.injective hij]

/-! ### Leaf-pair node counts (`L` and `\tilde{n}`) -/

/-- An internal node `k` is a leaf-pair node if both of its children are input leaves. -/
def IsLeafPairNode (T : CompTree n) (k : Fin (n - 1)) : Prop :=
  (∃ i : Fin n, T.leftChild k = Sum.inl i) ∧ ∃ j : Fin n, T.rightChild k = Sum.inl j

theorem isLeafPairNode_def (T : CompTree n) (k : Fin (n - 1)) :
    T.IsLeafPairNode k =
      ((∃ i : Fin n, T.leftChild k = Sum.inl i) ∧ ∃ j : Fin n, T.rightChild k = Sum.inl j) := by
  rfl

instance instDecidablePredIsLeafPairNode (T : CompTree n) : DecidablePred T.IsLeafPairNode :=
  fun k ↦ inferInstanceAs (Decidable ((∃ i, T.leftChild k = Sum.inl i) ∧
    ∃ j, T.rightChild k = Sum.inl j))

/-- Number `L` of internal nodes whose children are both leaves. -/
def numLeafPairNodes (T : CompTree n) : ℕ := (Finset.univ.filter T.IsLeafPairNode).card

/-- Number `\tilde{n} = (n - 1) - L` of internal nodes with at least one internal child. -/
def numNonLeafParentNodes (T : CompTree n) : ℕ :=
  (Finset.univ.filter (fun k ↦ ¬ T.IsLeafPairNode k)).card

theorem numLeafPairNodes_def (T : CompTree n) :
    T.numLeafPairNodes = (Finset.univ.filter T.IsLeafPairNode).card := by rfl

theorem numNonLeafParentNodes_def (T : CompTree n) :
    T.numNonLeafParentNodes = (Finset.univ.filter (fun k ↦ ¬ T.IsLeafPairNode k)).card := by rfl

theorem numLeafPairNodes_add_numNonLeafParentNodes (T : CompTree n) :
    T.numLeafPairNodes + T.numNonLeafParentNodes = n - 1 := by
  rw [numLeafPairNodes_def, numNonLeafParentNodes_def, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, Fintype.card_fin]

theorem numNonLeafParentNodes_eq_sub (T : CompTree n) :
    T.numNonLeafParentNodes = n - 1 - T.numLeafPairNodes := by
  have := T.numLeafPairNodes_add_numNonLeafParentNodes; omega

theorem isLeafPairNode_zero (T : CompTree n) (hn : 2 ≤ n) :
    T.IsLeafPairNode ⟨0, by omega⟩ := by
  refine ⟨?_, ?_⟩
  · cases h : T.leftChild ⟨0, by omega⟩ with
    | inl i => exact ⟨i, rfl⟩
    | inr j => exact absurd (T.left_lt ⟨0, by omega⟩ j h) (Nat.not_lt_zero j.val)
  · cases h : T.rightChild ⟨0, by omega⟩ with
    | inl i => exact ⟨i, rfl⟩
    | inr j => exact absurd (T.right_lt ⟨0, by omega⟩ j h) (Nat.not_lt_zero j.val)

theorem one_le_numLeafPairNodes (T : CompTree n) (hn : 2 ≤ n) : 1 ≤ T.numLeafPairNodes :=
  Finset.one_le_card.mpr ⟨⟨0, by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.isLeafPairNode_zero hn⟩⟩

theorem numNonLeafParentNodes_le_sub_two (T : CompTree n) (hn : 2 ≤ n) :
    T.numNonLeafParentNodes ≤ n - 2 := by
  have h1 := T.numNonLeafParentNodes_eq_sub; have h2 := T.one_le_numLeafPairNodes hn; omega

theorem numNonLeafParentNodes_lt (T : CompTree n) : T.numNonLeafParentNodes < n := by
  have h1 := T.numNonLeafParentNodes_eq_sub; have hn := T.one_le; omega

/-! ### Exact and floating-point evaluation of general summation -/

/-- Set of input leaves in the subtree rooted at vertex `v`. -/
def leafSet (T : CompTree n) : TreeVertex n → Finset (Fin n)
  | Sum.inl i => {i}
  | Sum.inr k => T.leafSet (T.leftChild k) ∪ T.leafSet (T.rightChild k)
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

@[simp, grind =]
theorem leafSet_inl (T : CompTree n) (i : Fin n) : T.leafSet (Sum.inl i) = {i} := by
  unfold leafSet; rfl

@[simp, grind =]
theorem leafSet_inr (T : CompTree n) (k : Fin (n - 1)) :
    T.leafSet (Sum.inr k) = T.leafSet (T.leftChild k) ∪ T.leafSet (T.rightChild k) := by
  rw [leafSet]

@[simp, grind =]
theorem mem_leafSet_iff (T : CompTree n) (i : Fin n) :
    ∀ v : TreeVertex n, i ∈ T.leafSet v ↔ T.DescendantEq (Sum.inl i) v
  | Sum.inl _ => by simp
  | Sum.inr k => by
    rw [leafSet_inr, Finset.mem_union, T.mem_leafSet_iff i (T.leftChild k),
      T.mem_leafSet_iff i (T.rightChild k), descendantEq_inr]; simp
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

theorem disjoint_leafSet_children (T : CompTree n) (k : Fin (n - 1)) :
    Disjoint (T.leafSet (T.leftChild k)) (T.leafSet (T.rightChild k)) := by
  rw [Finset.disjoint_left]; intro i hl hr
  exact T.not_descendantEq_left_and_right k (Sum.inl i)
    ((T.mem_leafSet_iff i _).mp hl) ((T.mem_leafSet_iff i _).mp hr)

@[simp, grind =]
theorem leafSet_root (T : CompTree n) : T.leafSet T.root = Finset.univ := by
  ext i; simp [T.descendantEq_root (Sum.inl i)]

/-- Exact evaluation at vertex `v` for inputs `x : Fin n → ℝ`. -/
def exactVertexSum (T : CompTree n) (x : Fin n → ℝ) : TreeVertex n → ℝ
  | Sum.inl i => x i
  | Sum.inr k => T.exactVertexSum x (T.leftChild k) + T.exactVertexSum x (T.rightChild k)
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

@[simp, grind =]
theorem exactVertexSum_inl (T : CompTree n) (x : Fin n → ℝ) (i : Fin n) :
    T.exactVertexSum x (Sum.inl i) = x i := by unfold exactVertexSum; rfl

@[simp, grind =]
theorem exactVertexSum_inr (T : CompTree n) (x : Fin n → ℝ) (k : Fin (n - 1)) :
    T.exactVertexSum x (Sum.inr k) =
      T.exactVertexSum x (T.leftChild k) + T.exactVertexSum x (T.rightChild k) := by
  rw [exactVertexSum]

/-- Exact partial sum `s_k` at internal node `k : Fin (n - 1)`. -/
def exactPartialSum (T : CompTree n) (x : Fin n → ℝ) (k : Fin (n - 1)) : ℝ :=
  T.exactVertexSum x (Sum.inr k)

theorem exactPartialSum_def (T : CompTree n) (x : Fin n → ℝ) (k : Fin (n - 1)) :
    T.exactPartialSum x k = T.exactVertexSum x (Sum.inr k) := by rfl

/-- Exact total sum `s_n` evaluated at the root of `T`. -/
def exactSum (T : CompTree n) (x : Fin n → ℝ) : ℝ := T.exactVertexSum x T.root

theorem exactSum_def (T : CompTree n) (x : Fin n → ℝ) :
    T.exactSum x = T.exactVertexSum x T.root := by rfl

theorem exactVertexSum_eq_sum_leafSet (T : CompTree n) (x : Fin n → ℝ) :
    ∀ v : TreeVertex n, T.exactVertexSum x v = ∑ i ∈ T.leafSet v, x i
  | Sum.inl _ => by simp
  | Sum.inr k => by
    rw [exactVertexSum_inr, leafSet_inr, Finset.sum_union (T.disjoint_leafSet_children k),
      T.exactVertexSum_eq_sum_leafSet x (T.leftChild k),
      T.exactVertexSum_eq_sum_leafSet x (T.rightChild k)]
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

theorem exactPartialSum_eq_sum_leafSet (T : CompTree n) (x : Fin n → ℝ) (k : Fin (n - 1)) :
    T.exactPartialSum x k = ∑ i ∈ T.leafSet (Sum.inr k), x i :=
  T.exactVertexSum_eq_sum_leafSet x (Sum.inr k)

@[simp, grind =]
theorem exactSum_eq_sum (T : CompTree n) (x : Fin n → ℝ) : T.exactSum x = ∑ i : Fin n, x i := by
  rw [exactSum_def, T.exactVertexSum_eq_sum_leafSet x T.root, leafSet_root]

/-- Floating-point evaluation at vertex `v` for inputs `x` and local addition roundoffs `δ`. -/
def computedVertexSum (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) : TreeVertex n → ℝ
  | Sum.inl i => x i
  | Sum.inr k =>
    FloatingPoint.flAdd (T.computedVertexSum x δ (T.leftChild k))
      (T.computedVertexSum x δ (T.rightChild k)) (δ k)
termination_by v => vertexRank v
decreasing_by
  · exact T.vertexRank_leftChild_lt k
  · exact T.vertexRank_rightChild_lt k

@[simp, grind =]
theorem computedVertexSum_inl (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) (i : Fin n) :
    T.computedVertexSum x δ (Sum.inl i) = x i := by unfold computedVertexSum; rfl

@[simp, grind =]
theorem computedVertexSum_inr (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) :
    T.computedVertexSum x δ (Sum.inr k) =
      FloatingPoint.flAdd (T.computedVertexSum x δ (T.leftChild k))
        (T.computedVertexSum x δ (T.rightChild k)) (δ k) := by rw [computedVertexSum]

/-- Computed floating-point partial sum `\widehat{s}_k` at internal node `k`. -/
def computedPartialSum (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) : ℝ := T.computedVertexSum x δ (Sum.inr k)

theorem computedPartialSum_def (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) : T.computedPartialSum x δ k = T.computedVertexSum x δ (Sum.inr k) := by rfl

/-- Computed floating-point total sum `\widehat{s}_n` at the root of `T`. -/
def computedSum (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) : ℝ :=
  T.computedVertexSum x δ T.root

theorem computedSum_def (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) :
    T.computedSum x δ = T.computedVertexSum x δ T.root := by rfl

/-- Forward error `e_v = \widehat{s}_v - s_v` at an arbitrary vertex `v`. -/
def vertexForwardError (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (v : TreeVertex n) : ℝ := T.computedVertexSum x δ v - T.exactVertexSum x v

theorem vertexForwardError_def (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (v : TreeVertex n) :
    T.vertexForwardError x δ v = T.computedVertexSum x δ v - T.exactVertexSum x v := by rfl

@[simp, grind =]
theorem vertexForwardError_inl (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (i : Fin n) : T.vertexForwardError x δ (Sum.inl i) = 0 := by
  rw [vertexForwardError_def, computedVertexSum_inl, exactVertexSum_inl, sub_self]

theorem vertexForwardError_inr (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ)
    (k : Fin (n - 1)) :
    T.vertexForwardError x δ (Sum.inr k) =
      (T.vertexForwardError x δ (T.leftChild k) + T.vertexForwardError x δ (T.rightChild k)) *
        (1 + δ k) + T.exactPartialSum x k * δ k := by
  simp only [vertexForwardError_def, computedVertexSum_inr, exactVertexSum_inr,
    FloatingPoint.flAdd_def, exactPartialSum_def]
  ring

/-- Forward error `e_n = \widehat{s}_n - s_n` of general summation on `T`. -/
def forwardError (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) : ℝ :=
  T.computedSum x δ - T.exactSum x

theorem forwardError_def (T : CompTree n) (x : Fin n → ℝ) (δ : Fin (n - 1) → ℝ) :
    T.forwardError x δ = T.computedSum x δ - T.exactSum x := by rfl

theorem forwardError_eq_vertexForwardError_root (T : CompTree n) (x : Fin n → ℝ)
    (δ : Fin (n - 1) → ℝ) :
    T.forwardError x δ = T.vertexForwardError x δ T.root := by rfl

/-! ### Concrete computational trees: sequential and power-of-two pairwise summation -/

/-- Sequential (left-to-right recursive) computational tree on `n ≥ 1` inputs. -/
def sequential (n : ℕ) (hn : 1 ≤ n) : CompTree n where
  one_le := hn
  leftChild k := if k.val = 0 then Sum.inl ⟨0, hn⟩ else Sum.inr ⟨k.val - 1, by omega⟩
  rightChild k := Sum.inl ⟨k.val + 1, by omega⟩
  left_lt k j h := by
    by_cases hk : k.val = 0
    · simp [hk] at h
    · simp only [hk, ↓reduceIte, Sum.inr.injEq] at h
      subst h; rw [Fin.lt_def]; simp only; omega
  right_lt _ _ h := by cases h
  left_ne_right k := by by_cases hk : k.val = 0 <;> simp [hk, Fin.ext_iff]
  child_inj k₁ k₂ b₁ b₂ h := by
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Fin.mk.injEq] at h
      exact ⟨Fin.ext (by omega), rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hk₂ : k₂.val = 0
      · simp only [hk₂, ↓reduceIte, Sum.inl.injEq, Fin.mk.injEq] at h; omega
      · simp [hk₂] at h
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hk₁ : k₁.val = 0
      · simp only [hk₁, ↓reduceIte, Sum.inl.injEq, Fin.mk.injEq] at h; omega
      · simp [hk₁] at h
    · simp only [↓reduceIte] at h
      by_cases hk₁ : k₁.val = 0 <;> by_cases hk₂ : k₂.val = 0
      · exact ⟨Fin.ext (by omega), rfl⟩
      · simp [hk₁, hk₂] at h
      · simp [hk₁, hk₂] at h
      · simp only [hk₁, hk₂, ↓reduceIte, Sum.inr.injEq, Fin.mk.injEq] at h
        exact ⟨Fin.ext (by omega), rfl⟩

private theorem sequential_nodeHeight_inr {n : ℕ} (hn : 1 ≤ n) (k : Fin (n - 1)) :
    (sequential n hn).nodeHeight (Sum.inr k) = k.val + 1 := by
  obtain ⟨kval, hklt⟩ := k
  induction kval with
  | zero =>
    rw [nodeHeight_inr]
    have hL : (sequential n hn).leftChild ⟨0, hklt⟩ = Sum.inl ⟨0, hn⟩ := rfl
    have hR : (sequential n hn).rightChild ⟨0, hklt⟩ = Sum.inl ⟨1, by omega⟩ := rfl
    rw [hL, hR, nodeHeight_inl, nodeHeight_inl]; rfl
  | succ m ih =>
    rw [nodeHeight_inr]
    have hL : (sequential n hn).leftChild ⟨m + 1, hklt⟩ = Sum.inr ⟨m, by omega⟩ := by
      simp [sequential]
    have hR : (sequential n hn).rightChild ⟨m + 1, hklt⟩ = Sum.inl ⟨m + 2, by omega⟩ := rfl
    rw [hL, hR, ih (by omega), nodeHeight_inl]; simp only; omega

@[simp]
theorem height_sequential (n : ℕ) (hn : 1 ≤ n) : (sequential n hn).height = n - 1 := by
  rw [height_def]
  by_cases hn2 : 2 ≤ n
  · rw [(sequential n hn).root_of_two_le hn2, sequential_nodeHeight_inr hn ⟨n - 2, by omega⟩]
    simp only; omega
  · rw [(sequential n hn).root_of_eq_one (by omega), nodeHeight_inl]; omega

theorem isLeafPairNode_sequential_iff {n : ℕ} (hn : 1 ≤ n) (k : Fin (n - 1)) :
    (sequential n hn).IsLeafPairNode k ↔ k.val = 0 := by
  rw [isLeafPairNode_def]
  refine ⟨fun ⟨⟨i, hi⟩, _⟩ ↦ ?_, fun hk ↦ ⟨⟨⟨0, hn⟩, by simp [sequential, hk]⟩, ⟨_, rfl⟩⟩⟩
  by_cases hk : k.val = 0
  · exact hk
  · simp [sequential, hk] at hi

@[simp]
theorem numLeafPairNodes_sequential {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n) :
    (sequential n hn).numLeafPairNodes = 1 := by
  rw [numLeafPairNodes_def]
  have hfilter : Finset.univ.filter (sequential n hn).IsLeafPairNode = {⟨0, by omega⟩} := by
    ext k; simp [isLeafPairNode_sequential_iff, Fin.ext_iff]
  rw [hfilter, Finset.card_singleton]

@[simp]
theorem numNonLeafParentNodes_sequential {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n) :
    (sequential n hn).numNonLeafParentNodes = n - 2 := by
  rw [numNonLeafParentNodes_eq_sub, numLeafPairNodes_sequential hn hn2]; omega

theorem exactPartialSum_sequential {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (k : Fin (n - 1)) :
    (sequential n hn).exactPartialSum x k = ∑ j : Fin n with j.val ≤ k.val + 1, x j := by
  obtain ⟨kval, hklt⟩ := k
  induction kval with
  | zero =>
    rw [exactPartialSum_def, exactVertexSum_inr]
    have hL : (sequential n hn).leftChild ⟨0, hklt⟩ = Sum.inl ⟨0, hn⟩ := rfl
    have hR : (sequential n hn).rightChild ⟨0, hklt⟩ = Sum.inl ⟨1, by omega⟩ := rfl
    rw [hL, hR, exactVertexSum_inl, exactVertexSum_inl]
    have hset : ({j : Fin n | j.val ≤ 1} : Finset (Fin n)) = {⟨0, hn⟩, ⟨1, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]; omega
    change x ⟨0, hn⟩ + x ⟨1, by omega⟩ = ∑ j ∈ ({j : Fin n | j.val ≤ 1} : Finset (Fin n)), x j
    rw [hset, Finset.sum_pair (by simp [Fin.ext_iff])]
  | succ m ih =>
    rw [exactPartialSum_def, exactVertexSum_inr]
    have hL : (sequential n hn).leftChild ⟨m + 1, hklt⟩ = Sum.inr ⟨m, by omega⟩ := by
      simp [sequential]
    have hR : (sequential n hn).rightChild ⟨m + 1, hklt⟩ = Sum.inl ⟨m + 2, by omega⟩ := rfl
    rw [hL, hR, ← exactPartialSum_def, ih (by omega), exactVertexSum_inl]
    have hset : ({j : Fin n | j.val ≤ m + 2} : Finset (Fin n)) =
        insert ⟨m + 2, by omega⟩ ({j : Fin n | j.val ≤ m + 1} : Finset (Fin n)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotMem : (⟨m + 2, by omega⟩ : Fin n) ∉ ({j : Fin n | j.val ≤ m + 1} : Finset (Fin n)) :=
      by simp
    change (∑ j ∈ ({j : Fin n | j.val ≤ m + 1} : Finset (Fin n)), x j) + x ⟨m + 2, by omega⟩ =
      ∑ j ∈ ({j : Fin n | j.val ≤ m + 2} : Finset (Fin n)), x j
    rw [hset, Finset.sum_insert hnotMem, add_comm]

private theorem two_mul_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : 2 * 2 ^ (m - 1) = 2 ^ m := by
  cases m with
  | zero => omega
  | succ k => simp [pow_succ, mul_comm]

private theorem one_le_of_fin_pow_sub_one {m : ℕ} (k : Fin (2 ^ m - 1)) : 1 ≤ m := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ _ => omega

private def pairwisePow2Child {m : ℕ} (k : Fin (2 ^ m - 1)) (b : Bool) : TreeVertex (2 ^ m) :=
  if hk : k.val < 2 ^ (m - 1) then
    Sum.inl ⟨2 * k.val + (if b then 0 else 1), by
      have hpow := two_mul_pow_sub_one (one_le_of_fin_pow_sub_one k)
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
  else
    Sum.inr ⟨2 * (k.val - 2 ^ (m - 1)) + (if b then 0 else 1), by
      have hpow := two_mul_pow_sub_one (one_le_of_fin_pow_sub_one k)
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

/-- Balanced binary pairwise computational tree on `2 ^ m` inputs in level-by-level bottom-up
topological order. -/
def pairwisePow2 (m : ℕ) : CompTree (2 ^ m) where
  one_le := Nat.one_le_two_pow
  leftChild k := pairwisePow2Child k true
  rightChild k := pairwisePow2Child k false
  left_lt k j h := by
    have hpow := two_mul_pow_sub_one (one_le_of_fin_pow_sub_one k)
    by_cases hk : k.val < 2 ^ (m - 1)
    · simp [pairwisePow2Child, hk] at h
    · simp only [pairwisePow2Child, hk, ↓reduceDIte, ↓reduceIte, add_zero, Sum.inr.injEq] at h
      subst h; rw [Fin.lt_def]; simp only; omega
  right_lt k j h := by
    have hpow := two_mul_pow_sub_one (one_le_of_fin_pow_sub_one k)
    by_cases hk : k.val < 2 ^ (m - 1)
    · simp [pairwisePow2Child, hk] at h
    · simp only [pairwisePow2Child, hk, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
        Sum.inr.injEq] at h
      subst h; rw [Fin.lt_def]; simp only; omega
  left_ne_right k := by
    by_cases hk : k.val < 2 ^ (m - 1) <;> simp [pairwisePow2Child, hk, Fin.ext_iff]
  child_inj k₁ k₂ b₁ b₂ h := by
    have hslot : ∀ (k : Fin (2 ^ m - 1)) (b : Bool),
        (if b then pairwisePow2Child k true else pairwisePow2Child k false) =
          pairwisePow2Child k b := fun k b ↦ by cases b <;> rfl
    rw [hslot k₁ b₁, hslot k₂ b₂] at h
    by_cases hk₁ : k₁.val < 2 ^ (m - 1) <;> by_cases hk₂ : k₂.val < 2 ^ (m - 1)
    · simp only [pairwisePow2Child, hk₁, hk₂, ↓reduceDIte, Sum.inl.injEq, Fin.mk.injEq] at h
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
        refine ⟨Fin.ext (by omega), ?_⟩ <;> try rfl
      all_goals omega
    · simp [pairwisePow2Child, hk₁, hk₂] at h
    · simp [pairwisePow2Child, hk₁, hk₂] at h
    · simp only [pairwisePow2Child, hk₁, hk₂, ↓reduceDIte, Sum.inr.injEq, Fin.mk.injEq] at h
      cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
        refine ⟨Fin.ext (by omega), ?_⟩ <;> try rfl
      all_goals omega

private def shiftPow2Vertex (m : ℕ) : TreeVertex (2 ^ m) → TreeVertex (2 ^ (m + 1))
  | Sum.inl i => Sum.inr ⟨i.val, by have := Nat.one_le_two_pow (n := m); simp [pow_succ]; omega⟩
  | Sum.inr q => Sum.inr ⟨2 ^ m + q.val, by
      have := Nat.one_le_two_pow (n := m); simp [pow_succ]; omega⟩

private theorem nodeHeight_shiftPow2Vertex (m : ℕ) :
    ∀ v : TreeVertex (2 ^ m),
      (pairwisePow2 (m + 1)).nodeHeight (shiftPow2Vertex m v) = (pairwisePow2 m).nodeHeight v + 1
  | Sum.inl i => by
    have hi : i.val < 2 ^ m := i.isLt
    let idx : Fin (2 ^ (m + 1) - 1) :=
      ⟨i.val, by have := Nat.one_le_two_pow (n := m); simp [pow_succ]; omega⟩
    rw [nodeHeight_inl]
    change (pairwisePow2 (m + 1)).nodeHeight (Sum.inr idx) = 0 + 1
    rw [nodeHeight_inr]
    have hL : (pairwisePow2 (m + 1)).leftChild idx =
        Sum.inl ⟨2 * i.val, by simp [pow_succ]; omega⟩ := by
      simp [pairwisePow2, pairwisePow2Child, idx, hi]
    have hR : (pairwisePow2 (m + 1)).rightChild idx =
        Sum.inl ⟨2 * i.val + 1, by simp [pow_succ]; omega⟩ := by
      simp [pairwisePow2, pairwisePow2Child, idx, hi]
    rw [hL, hR, nodeHeight_inl, nodeHeight_inl]; rfl
  | Sum.inr q => by
    have hpow := two_mul_pow_sub_one (one_le_of_fin_pow_sub_one q)
    have hnot : ¬ (2 ^ m + q.val < 2 ^ m) := by omega
    let idx : Fin (2 ^ (m + 1) - 1) :=
      ⟨2 ^ m + q.val, by have := Nat.one_le_two_pow (n := m); simp [pow_succ]; omega⟩
    change (pairwisePow2 (m + 1)).nodeHeight (Sum.inr idx) =
      (pairwisePow2 m).nodeHeight (Sum.inr q) + 1
    rw [nodeHeight_inr, nodeHeight_inr]
    have hL : (pairwisePow2 (m + 1)).leftChild idx =
        shiftPow2Vertex m ((pairwisePow2 m).leftChild q) := by
      simp only [pairwisePow2, pairwisePow2Child, idx, Nat.add_sub_cancel, hnot, ↓reduceDIte,
        ↓reduceIte, add_zero]
      by_cases hq : q.val < 2 ^ (m - 1) <;> simp [hq, shiftPow2Vertex]; omega
    have hR : (pairwisePow2 (m + 1)).rightChild idx =
        shiftPow2Vertex m ((pairwisePow2 m).rightChild q) := by
      simp only [pairwisePow2, pairwisePow2Child, idx, Nat.add_sub_cancel, hnot, ↓reduceDIte,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hq : q.val < 2 ^ (m - 1) <;> simp [hq, shiftPow2Vertex]; omega
    rw [hL, hR, nodeHeight_shiftPow2Vertex m ((pairwisePow2 m).leftChild q),
      nodeHeight_shiftPow2Vertex m ((pairwisePow2 m).rightChild q)]
    omega
termination_by v => vertexRank v
decreasing_by
  · exact (pairwisePow2 m).vertexRank_leftChild_lt q
  · exact (pairwisePow2 m).vertexRank_rightChild_lt q

@[simp]
theorem height_pairwisePow2 : ∀ m : ℕ, (pairwisePow2 m).height = m
  | 0 => by rw [height_def, (pairwisePow2 0).root_of_eq_one rfl, nodeHeight_inl]
  | m + 1 => by
    have hroot : (pairwisePow2 (m + 1)).root = shiftPow2Vertex m (pairwisePow2 m).root := by
      have h2next : 2 ≤ 2 ^ (m + 1) := by
        have := Nat.one_le_two_pow (n := m); simp [pow_succ]; omega
      rw [(pairwisePow2 (m + 1)).root_of_two_le h2next]
      by_cases hm : 2 ≤ 2 ^ m
      · rw [(pairwisePow2 m).root_of_two_le hm]
        simp only [shiftPow2Vertex, Sum.inr.injEq, Fin.mk.injEq, pow_succ]; omega
      · have hm0 : m = 0 := by
          cases m with
          | zero => rfl
          | succ k => have := Nat.one_le_two_pow (n := k); simp only [pow_succ] at hm; omega
        subst hm0; rw [(pairwisePow2 0).root_of_eq_one rfl]; simp [shiftPow2Vertex]
    rw [height_def, hroot, nodeHeight_shiftPow2Vertex m, ← height_def, height_pairwisePow2 m]

theorem isLeafPairNode_pairwisePow2_iff {m : ℕ} (k : Fin (2 ^ m - 1)) :
    (pairwisePow2 m).IsLeafPairNode k ↔ k.val < 2 ^ (m - 1) := by
  rw [isLeafPairNode_def]
  by_cases hk : k.val < 2 ^ (m - 1) <;> simp [pairwisePow2, pairwisePow2Child, hk]

@[simp]
theorem numLeafPairNodes_pairwisePow2 {m : ℕ} (hm : 1 ≤ m) :
    (pairwisePow2 m).numLeafPairNodes = 2 ^ (m - 1) := by
  have hpow := two_mul_pow_sub_one hm
  let emb : Fin (2 ^ (m - 1)) ↪ Fin (2 ^ m - 1) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hset : Finset.univ.filter (pairwisePow2 m).IsLeafPairNode = Finset.univ.map emb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isLeafPairNode_pairwisePow2_iff,
      Finset.mem_map]
    exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ by rw [← ha]; exact a.isLt⟩
  rw [numLeafPairNodes_def, hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem pairwisePow2_leftChild_of_ge {m : ℕ} (k : Fin (2 ^ m - 1)) (hk : 2 ^ (m - 1) ≤ k.val) :
    (pairwisePow2 m).leftChild k = Sum.inr ⟨2 * (k.val - 2 ^ (m - 1)), by
      have hpow := two_mul_pow_sub_one (one_le_of_fin_pow_sub_one k); omega⟩ := by
  have hnot : ¬ k.val < 2 ^ (m - 1) := not_lt_of_ge hk
  simp [pairwisePow2, pairwisePow2Child, hnot]

theorem pairwisePow2_rightChild_of_ge {m : ℕ} (k : Fin (2 ^ m - 1)) (hk : 2 ^ (m - 1) ≤ k.val) :
    (pairwisePow2 m).rightChild k = Sum.inr ⟨2 * (k.val - 2 ^ (m - 1)) + 1, by
      have hpow := two_mul_pow_sub_one (one_le_of_fin_pow_sub_one k); omega⟩ := by
  have hnot : ¬ k.val < 2 ^ (m - 1) := not_lt_of_ge hk
  simp [pairwisePow2, pairwisePow2Child, hnot]

end CompTree

end Papers.arxiv_2203_15928
