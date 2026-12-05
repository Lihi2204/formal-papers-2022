module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DenseGraphLimits.Commonality
public import PaperLib.Combinatorics.DenseGraphLimits.KernelDensity
public import PaperLib.Combinatorics.DenseGraphLimits.Operations
public import PaperLib.Combinatorics.ExtremalGraphTheory.SidorenkoConjecture
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Interval.Set.Defs

import PaperLib.Combinatorics.DenseGraphLimits.KernelOperations
import Mathlib.Combinatorics.SimpleGraph.Maps
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural

/-!
# Common Pairs of Graphs: Core Definitions and Open Problems

This module introduces the foundational definitions, graph operations, and open problems from
Natalie Behague, Natasha Morrison, and Jonathan A. Noel, *Common Pairs of Graphs*
(`arXiv:2208.02045`).

## Main declarations

- `Papers.arxiv_2208_02045.IsCommonPair`: off-diagonal `(p₁, p₂)`-commonality of a pair of
  nonempty-edge graphs `(H₁, H₂)`.
- `Papers.arxiv_2208_02045.isCommonPair_half_self_iff_isCommon`: equivalence between `(H, H)`
  being `(1/2, 1/2)`-common and `H` being common (`SimpleGraph.IsCommon`).
- `Papers.arxiv_2208_02045.commonSet`: the commonality set `π(H₁, H₂) ⊆ (0, 1)`.
- `Papers.arxiv_2208_02045.sigmaGraph`, `Papers.arxiv_2208_02045.replicateGraph`: finite
  indexed disjoint unions `⊔ i, F i` and `s`-fold disjoint unions `s · H`.
- `Papers.arxiv_2208_02045.IsCommonTuple`: multicolour `(p₁, …, pₖ)`-commonality.
- `Papers.arxiv_2208_02045.expansionExpr`: algebraic perturbation expansion sum appearing in
  the perturbation characterization of `(p₁, p₂)`-commonality.
- `Papers.arxiv_2208_02045.blowup`: graph blow-ups replacing each vertex with an independent
  set.
- `Papers.arxiv_2208_02045.IntervalConjecture`,
  `Papers.arxiv_2208_02045.SidorenkoCommonAllQuestion`,
  `Papers.arxiv_2208_02045.SidorenkoCommonSomeQuestion`,
  `Papers.arxiv_2208_02045.CFourCFiveProblem`,
  `Papers.arxiv_2208_02045.KFourBarrierConjecture`,
  `Papers.arxiv_2208_02045.KFourExceptionalSubgraphConjecture`,
  `Papers.arxiv_2208_02045.KFourExceptionalInducedConjecture`,
  `Papers.arxiv_2208_02045.KFourBlowUpConjecture`: open conjectures and questions posed in the
  paper.

## Source correspondence

- `common1.tex:784-788` -> `IsCommonPair`.
- `common1.tex:790` (observation relating `defn:commonPair` to common graphs) ->
  `isCommonPair_half_self_iff_isCommon`.
- `common1.tex:797` (`\pi(H_1, H_2)`) -> `commonSet`.
- `common1.tex:800, 1396` -> `IntervalConjecture`.
- `common1.tex:810, 1398` -> `SidorenkoCommonAllQuestion`,
  `SidorenkoCommonSomeQuestion`.
- `common1.tex:833, 1401` -> `CFourCFiveProblem`.
- `common1.tex:841, 1403` -> `KFourBarrierConjecture`.
- `common1.tex:868, 892` (disjoint union `\bigsqcup` and `s \cdot F`) -> `sigmaGraph`,
  `replicateGraph`.
- `common1.tex:922` -> `expansionExpr`.
- `common1.tex:1339-1343` -> `IsCommonTuple`.
- `common1.tex:1408-1411` ->
  `KFourExceptionalSubgraphConjecture`, `KFourExceptionalInducedConjecture`.
- `common1.tex:1415-1420` -> `blowup`, `KFourBlowUpConjecture`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_02045

open MeasureTheory Set
open TauCeti.DenseGraphLimits

open scoped unitInterval

section CommonPair

/-- A pair of nonempty-edge graphs `(H₁, H₂)` is `(p₁, p₂)`-common (for `p₁, p₂ ∈ (0, 1)` with
`p₁ + p₂ = 1`) if every complementary pair of unit-interval graphons `W₁ + W₂ = 1` satisfies
`p₁ / e(H₁) + p₂ / e(H₂) ≤`
`t(H₁, W₁) / (e(H₁) p₁^(e(H₁) - 1)) + t(H₂, W₂) / (e(H₂) p₂^(e(H₂) - 1))`. -/
def IsCommonPair {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (p₁ p₂ : ℝ) : Prop :=
  0 < p₁ ∧ 0 < p₂ ∧ p₁ + p₂ = 1 ∧ H₁ ≠ ⊥ ∧ H₂ ≠ ⊥ ∧
  ∀ W₁ W₂ : Graphon I (volume : Measure I),
    (∀ x y : I, W₁ x y + W₂ x y = 1) →
    p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ) ≤
      homDensity H₁ W₁ / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
      homDensity H₂ W₂ / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1))

/-- Definitional unfolding of `IsCommonPair`. -/
theorem isCommonPair_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (p₁ p₂ : ℝ) :
    IsCommonPair H₁ H₂ p₁ p₂ =
      (0 < p₁ ∧ 0 < p₂ ∧ p₁ + p₂ = 1 ∧ H₁ ≠ ⊥ ∧ H₂ ≠ ⊥ ∧
      ∀ W₁ W₂ : Graphon I (volume : Measure I),
        (∀ x y : I, W₁ x y + W₂ x y = 1) →
        p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ) ≤
          homDensity H₁ W₁ / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
          homDensity H₂ W₂ / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1))) := by
  rfl

section Accessors

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
  [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] {p₁ p₂ : ℝ}

/-- If `(H₁, H₂)` is `(p₁, p₂)`-common, then `0 < p₁`. -/
theorem IsCommonPair.pos_left (h : IsCommonPair H₁ H₂ p₁ p₂) : 0 < p₁ := h.1

/-- If `(H₁, H₂)` is `(p₁, p₂)`-common, then `0 < p₂`. -/
theorem IsCommonPair.pos_right (h : IsCommonPair H₁ H₂ p₁ p₂) : 0 < p₂ := h.2.1

/-- If `(H₁, H₂)` is `(p₁, p₂)`-common, then `p₁ + p₂ = 1`. -/
theorem IsCommonPair.add_eq_one (h : IsCommonPair H₁ H₂ p₁ p₂) : p₁ + p₂ = 1 := h.2.2.1

/-- If `(H₁, H₂)` is `(p₁, p₂)`-common, then `p₁ < 1`. -/
theorem IsCommonPair.lt_one_left (h : IsCommonPair H₁ H₂ p₁ p₂) : p₁ < 1 := by
  linarith [h.pos_right, h.add_eq_one]

/-- If `(H₁, H₂)` is `(p₁, p₂)`-common, then `p₂ < 1`. -/
theorem IsCommonPair.lt_one_right (h : IsCommonPair H₁ H₂ p₁ p₂) : p₂ < 1 := by
  linarith [h.pos_left, h.add_eq_one]

/-- If `(H₁, H₂)` is `(p₁, p₂)`-common, then `H₁ ≠ ⊥`. -/
theorem IsCommonPair.ne_bot_left (h : IsCommonPair H₁ H₂ p₁ p₂) : H₁ ≠ ⊥ := h.2.2.2.1

/-- If `(H₁, H₂)` is `(p₁, p₂)`-common, then `H₂ ≠ ⊥`. -/
theorem IsCommonPair.ne_bot_right (h : IsCommonPair H₁ H₂ p₁ p₂) : H₂ ≠ ⊥ := h.2.2.2.2.1

/-- Evaluation of `IsCommonPair` on a complementary pair `W₁ + W₂ = 1`. -/
theorem IsCommonPair.le_of_sum_eq_one (h : IsCommonPair H₁ H₂ p₁ p₂)
    {W₁ W₂ : Graphon I (volume : Measure I)} (hsum : ∀ x y : I, W₁ x y + W₂ x y = 1) :
    p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ) ≤
      homDensity H₁ W₁ / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
      homDensity H₂ W₂ / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1)) :=
  h.2.2.2.2.2 W₁ W₂ hsum

/-- Evaluation of `IsCommonPair` on `W` and `W.compl`. -/
theorem IsCommonPair.le_compl (h : IsCommonPair H₁ H₂ p₁ p₂)
    (W : Graphon I (volume : Measure I)) :
    p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ) ≤
      homDensity H₁ W / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
      homDensity H₂ W.compl / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1)) :=
  h.le_of_sum_eq_one fun x y ↦ by simp

end Accessors

/-- Equivalent characterization of `(p₁, p₂)`-commonality using `W` and `W.compl`. -/
theorem isCommonPair_iff_compl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (p₁ p₂ : ℝ) :
    IsCommonPair H₁ H₂ p₁ p₂ ↔
      0 < p₁ ∧ 0 < p₂ ∧ p₁ + p₂ = 1 ∧ H₁ ≠ ⊥ ∧ H₂ ≠ ⊥ ∧
      ∀ W : Graphon I (volume : Measure I),
        p₁ / (H₁.edgeFinset.card : ℝ) + p₂ / (H₂.edgeFinset.card : ℝ) ≤
          homDensity H₁ W / ((H₁.edgeFinset.card : ℝ) * p₁ ^ (H₁.edgeFinset.card - 1)) +
          homDensity H₂ W.compl / ((H₂.edgeFinset.card : ℝ) * p₂ ^ (H₂.edgeFinset.card - 1)) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun W ↦ h.le_compl W⟩, ?_⟩
  rintro ⟨hp₁, hp₂, hsum, hH₁, hH₂, hW⟩
  refine ⟨hp₁, hp₂, hsum, hH₁, hH₂, fun W₁ W₂ hW₁₂ ↦ ?_⟩
  have hcompl : W₂ = W₁.compl := Graphon.ext fun x y ↦ by linarith [hW₁₂ x y, W₁.compl_apply x y]
  rw [hcompl]
  exact hW W₁

/-- Symmetry of `(p₁, p₂)`-commonality under swapping both graphs and weights. -/
theorem isCommonPair_symm {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (p₁ p₂ : ℝ) :
    IsCommonPair H₁ H₂ p₁ p₂ ↔ IsCommonPair H₂ H₁ p₂ p₁ := by
  constructor <;> intro h
  · refine ⟨h.2.1, h.1, by linarith [h.2.2.1], h.2.2.2.2.1, h.2.2.2.1, fun W₁ W₂ hW ↦ ?_⟩
    have hle := h.le_of_sum_eq_one (W₁ := W₂) (W₂ := W₁) (fun x y ↦ by linarith [hW x y])
    linarith
  · refine ⟨h.2.1, h.1, by linarith [h.2.2.1], h.2.2.2.2.1, h.2.2.2.1, fun W₁ W₂ hW ↦ ?_⟩
    have hle := h.le_of_sum_eq_one (W₁ := W₂) (W₂ := W₁) (fun x y ↦ by linarith [hW x y])
    linarith

/-- Isomorphism invariance of `IsCommonPair`. -/
theorem isCommonPair_congr {V₁ V₂ V₁' V₂' : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₁'] [Fintype V₂']
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {H₁' : SimpleGraph V₁'} {H₂' : SimpleGraph V₂'}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    [DecidableRel H₁'.Adj] [DecidableRel H₂'.Adj]
    (e₁ : H₁ ≃g H₁') (e₂ : H₂ ≃g H₂') (p₁ p₂ : ℝ) :
    IsCommonPair H₁ H₂ p₁ p₂ ↔ IsCommonPair H₁' H₂' p₁ p₂ := by
  have he1 : H₁.edgeFinset.card = H₁'.edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    exact Fintype.card_congr e₁.mapEdgeSet
  have he2 : H₂.edgeFinset.card = H₂'.edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    exact Fintype.card_congr e₂.mapEdgeSet
  have hbot1 : H₁ ≠ ⊥ ↔ H₁' ≠ ⊥ := by
    simp only [ne_eq, ← SimpleGraph.edgeFinset_eq_empty, ← Finset.card_eq_zero, he1]
  have hbot2 : H₂ ≠ ⊥ ↔ H₂' ≠ ⊥ := by
    simp only [ne_eq, ← SimpleGraph.edgeFinset_eq_empty, ← Finset.card_eq_zero, he2]
  simp only [isCommonPair_def, hbot1, hbot2, he1, he2,
    homDensity_eq_of_iso e₁, homDensity_eq_of_iso e₂]

/-- For a nonempty-edge graph `H`, `(H, H)` is `(1/2, 1/2)`-common if and only if `H` is common
(`SimpleGraph.IsCommon`). -/
theorem isCommonPair_half_self_iff_isCommon {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H ≠ ⊥) :
    IsCommonPair H H (1 / 2) (1 / 2) ↔ H.IsCommon := by
  rw [isCommonPair_iff_compl, isCommon_iff_forall_homDensity_add_compl_unitInterval]
  have hepos : (0 : ℕ) < H.edgeFinset.card :=
    Finset.card_pos.mpr (by rwa [SimpleGraph.edgeFinset_nonempty])
  have heR : (0 : ℝ) < H.edgeFinset.card := Nat.cast_pos.mpr hepos
  have hden : (0 : ℝ) < (H.edgeFinset.card : ℝ) * ((1 / 2 : ℝ) ^ (H.edgeFinset.card - 1)) := by
    positivity
  have hpow : (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) =
      (1 / 2 : ℝ) ^ (H.edgeFinset.card - 1) := by
    have hsub : (1 : ℤ) - (H.edgeFinset.card : ℤ) = -((H.edgeFinset.card - 1 : ℕ) : ℤ) := by
      omega
    rw [hsub, zpow_neg, zpow_natCast, ← inv_pow, one_div]
  have h1 : (1 / 2 : ℝ) / (H.edgeFinset.card : ℝ) + (1 / 2 : ℝ) / (H.edgeFinset.card : ℝ) =
      (1 / 2 : ℝ) ^ (H.edgeFinset.card - 1) /
        ((H.edgeFinset.card : ℝ) * (1 / 2 : ℝ) ^ (H.edgeFinset.card - 1)) := by
    field_simp [heR.ne']
    norm_num
  constructor
  · intro ⟨_, _, _, _, _, hW⟩ W
    have hle := hW W
    rw [h1, ← add_div, div_le_div_iff_of_pos_right hden] at hle
    linarith [hle, hpow]
  · intro hW
    refine ⟨by norm_num, by norm_num, by norm_num, hH, hH, fun W ↦ ?_⟩
    have hle := hW W
    rw [hpow] at hle
    rw [h1, ← add_div, div_le_div_iff_of_pos_right hden]
    exact hle

/-- The commonality set `π(H₁, H₂) = {p ∈ (0, 1) | (H₁, H₂) is (p, 1 - p)-common}`. -/
def commonSet {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] : Set ℝ :=
  {p : ℝ | IsCommonPair H₁ H₂ p (1 - p)}

/-- Definitional unfolding of `commonSet`. -/
theorem commonSet_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] :
    commonSet H₁ H₂ = {p : ℝ | IsCommonPair H₁ H₂ p (1 - p)} := by
  rfl

@[simp]
theorem mem_commonSet {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (p : ℝ) :
    p ∈ commonSet H₁ H₂ ↔ IsCommonPair H₁ H₂ p (1 - p) := by
  rfl

/-- Every element of `commonSet H₁ H₂` lies in `(0, 1)`. -/
theorem commonSet_subset_Ioo {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] :
    commonSet H₁ H₂ ⊆ Set.Ioo 0 1 := by
  intro p hp
  rw [mem_commonSet] at hp
  exact ⟨hp.pos_left, hp.lt_one_left⟩

end CommonPair

section DisjointUnions

/-- Disjoint union of an indexed family `F : ∀ i : Fin s, SimpleGraph (V i)`. -/
def sigmaGraph {s : ℕ} {V : Fin s → Type*} (F : ∀ i, SimpleGraph (V i)) :
    SimpleGraph ((i : Fin s) × V i) where
  Adj p q := ∃ h : p.1 = q.1, (F q.1).Adj (h ▸ p.2) q.2
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩
    dsimp only at h hadj
    subst h
    exact ⟨rfl, (F i).adj_symm hadj⟩⟩
  loopless := ⟨by
    intro p ⟨_, hadj⟩
    exact (F p.1).loopless.irrefl p.2 hadj⟩

@[simp]
theorem sigmaGraph_adj {s : ℕ} {V : Fin s → Type*} (F : ∀ i, SimpleGraph (V i))
    (p q : (i : Fin s) × V i) :
    (sigmaGraph F).Adj p q ↔ ∃ h : p.1 = q.1, (F q.1).Adj (h ▸ p.2) q.2 := by
  rfl

instance instDecidableRelSigmaGraphAdj {s : ℕ} {V : Fin s → Type*} (F : ∀ i, SimpleGraph (V i))
    [∀ i, DecidableRel (F i).Adj] :
    DecidableRel (sigmaGraph F).Adj := fun p q ↦
  if h : p.1 = q.1 then
    decidable_of_iff ((F q.1).Adj (h ▸ p.2) q.2)
      ⟨fun ha ↦ (sigmaGraph_adj F p q).mpr ⟨h, ha⟩,
       fun ha ↦ by
         rw [sigmaGraph_adj] at ha
         rcases ha with ⟨_, hadj⟩
         exact hadj⟩
  else
    isFalse (by
      rw [sigmaGraph_adj]
      rintro ⟨h', _⟩
      exact h h')

/-- Disjoint union of `s` copies of `H` (`s · H`). -/
def replicateGraph (s : ℕ) {V : Type*} (H : SimpleGraph V) : SimpleGraph (Fin s × V) where
  Adj p q := p.1 = q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, H.adj_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h.2⟩

@[simp]
theorem replicateGraph_adj (s : ℕ) {V : Type*} (H : SimpleGraph V) (p q : Fin s × V) :
    (replicateGraph s H).Adj p q ↔ p.1 = q.1 ∧ H.Adj p.2 q.2 := by
  rfl

instance instDecidableRelReplicateGraphAdj (s : ℕ) {V : Type*} (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    DecidableRel (replicateGraph s H).Adj := fun p q ↦
  decidable_of_iff (p.1 = q.1 ∧ H.Adj p.2 q.2) (replicateGraph_adj s H p q).symm

/-- `replicateGraph s H` is isomorphic to `sigmaGraph (fun _ : Fin s ↦ H)`. -/
def replicateGraphIsoSigmaGraph (s : ℕ) {V : Type*} (H : SimpleGraph V) :
    replicateGraph s H ≃g sigmaGraph (fun _ : Fin s ↦ H) where
  toFun p := ⟨p.1, p.2⟩
  invFun p := (p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro ⟨i, u⟩ ⟨j, v⟩
    change (sigmaGraph (fun _ : Fin s ↦ H)).Adj ⟨i, u⟩ ⟨j, v⟩ ↔
      (replicateGraph s H).Adj (i, u) (j, v)
    simp only [sigmaGraph_adj, replicateGraph_adj]
    constructor
    · rintro ⟨h, hadj⟩
      rcases h with rfl
      exact ⟨rfl, hadj⟩
    · rintro ⟨rfl, hadj⟩
      exact ⟨rfl, hadj⟩

private def sigmaGraphSuccFun {s : ℕ} {V : Fin (s + 1) → Type*} :
    ((i : Fin (s + 1)) × V i) → ((i : Fin s) × V i.castSucc) ⊕ V (Fin.last s)
  | ⟨⟨k, hk⟩, x⟩ =>
    if h : k < s then Sum.inl ⟨⟨k, h⟩, x⟩
    else
      have hlast : (⟨k, hk⟩ : Fin (s + 1)) = Fin.last s :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp h))
      Sum.inr (hlast ▸ x)

private def sigmaGraphSuccInv {s : ℕ} {V : Fin (s + 1) → Type*} :
    ((i : Fin s) × V i.castSucc) ⊕ V (Fin.last s) → (i : Fin (s + 1)) × V i
  | Sum.inl q => ⟨q.1.castSucc, q.2⟩
  | Sum.inr v => ⟨Fin.last s, v⟩

/-- Splitting `sigmaGraph` on `Fin (s + 1)` into `sigmaGraph` on `Fin s` plus the last component. -/
def sigmaGraphSuccIso {s : ℕ} {V : Fin (s + 1) → Type*} (F : ∀ i, SimpleGraph (V i)) :
    sigmaGraph F ≃g sigmaGraph (fun i : Fin s ↦ F i.castSucc) ⊕g F (Fin.last s) where
  toFun := sigmaGraphSuccFun
  invFun := sigmaGraphSuccInv
  left_inv p := by
    rcases p with ⟨⟨k, hk⟩, x⟩
    by_cases h : k < s
    · simp only [sigmaGraphSuccFun, h, ↓reduceDIte, sigmaGraphSuccInv]
      exact Sigma.ext (Fin.ext rfl) HEq.rfl
    · simp only [sigmaGraphSuccFun, h, ↓reduceDIte, sigmaGraphSuccInv]
      refine Sigma.ext
        (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp h))).symm ?_
      exact (eqRec_heq _ _).symm.symm
  right_inv q := by
    rcases q with ⟨⟨k, hk⟩, x⟩ | v
    · simp only [sigmaGraphSuccInv, sigmaGraphSuccFun, Fin.val_castSucc, hk, ↓reduceDIte]
    · simp only [sigmaGraphSuccInv, sigmaGraphSuccFun, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte]
  map_rel_iff' := by
    intro ⟨⟨ka, hka⟩, xa⟩ ⟨⟨kb, hkb⟩, xb⟩
    change (sigmaGraph (fun i : Fin s ↦ F i.castSucc) ⊕g F (Fin.last s)).Adj
      (sigmaGraphSuccFun ⟨⟨ka, hka⟩, xa⟩) (sigmaGraphSuccFun ⟨⟨kb, hkb⟩, xb⟩) ↔
      (sigmaGraph F).Adj ⟨⟨ka, hka⟩, xa⟩ ⟨⟨kb, hkb⟩, xb⟩
    by_cases ha : ka < s <;> by_cases hb : kb < s
    · simp only [sigmaGraphSuccFun, ha, hb, ↓reduceDIte, SimpleGraph.sum_adj, sigmaGraph_adj]
      constructor
      · rintro ⟨hcast, hadj⟩
        have hk : ka = kb := by simpa using congrArg Fin.val hcast
        subst hk
        exact ⟨rfl, hadj⟩
      · rintro ⟨heq, hadj⟩
        have hk : ka = kb := congrArg Fin.val heq
        subst hk
        exact ⟨rfl, hadj⟩
    · simp only [sigmaGraphSuccFun, ha, hb, ↓reduceDIte, SimpleGraph.sum_adj, sigmaGraph_adj]
      constructor
      · exact False.elim
      · rintro ⟨heq, _⟩
        have hk : ka = kb := congrArg Fin.val heq
        omega
    · simp only [sigmaGraphSuccFun, ha, hb, ↓reduceDIte, SimpleGraph.sum_adj, sigmaGraph_adj]
      constructor
      · exact False.elim
      · rintro ⟨heq, _⟩
        have hk : ka = kb := congrArg Fin.val heq
        omega
    · simp only [sigmaGraphSuccFun, ha, hb, ↓reduceDIte, SimpleGraph.sum_adj, sigmaGraph_adj]
      have hkaeq : (⟨ka, hka⟩ : Fin (s + 1)) = Fin.last s :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hka) (Nat.not_lt.mp ha))
      have hkbeq : (⟨kb, hkb⟩ : Fin (s + 1)) = Fin.last s :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hkb) (Nat.not_lt.mp hb))
      constructor
      · intro hadj
        have heq : (⟨ka, hka⟩ : Fin (s + 1)) = ⟨kb, hkb⟩ := hkaeq.trans hkbeq.symm
        refine ⟨heq, ?_⟩
        cases hkaeq
        cases hkbeq
        exact hadj
      · rintro ⟨heq, hadj⟩
        cases heq
        cases hkbeq
        exact hadj

/-- Number of edges in `SimpleGraph.sum G H`. -/
private theorem card_edgeFinset_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊕g H).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  classical
  have hinjL : Function.Injective (Sym2.map (Sum.inl : V → V ⊕ W)) :=
    Sym2.map.injective Sum.inl_injective
  have hinjR : Function.Injective (Sym2.map (Sum.inr : W → V ⊕ W)) :=
    Sym2.map.injective Sum.inr_injective
  have hunion : (G ⊕g H).edgeFinset =
      G.edgeFinset.map ⟨Sym2.map Sum.inl, hinjL⟩ ∪
        H.edgeFinset.map ⟨Sym2.map Sum.inr, hinjR⟩ := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    rcases a with a | a <;> rcases b with b | b
    · constructor
      · intro hab
        exact Or.inl ⟨s(a, b), hab, rfl⟩
      · rintro (⟨e', he', hmap⟩ | ⟨e', _, hmap⟩)
        · induction e' using Sym2.ind with | _ u v =>
          rw [Sym2.map_mk] at hmap
          rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact he'
          · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact G.adj_symm he'
        · induction e' using Sym2.ind with | _ u v =>
          rw [Sym2.map_mk] at hmap
          rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
    · rw [SimpleGraph.sum_adj]
      dsimp only
      constructor
      · exact False.elim
      · rintro (⟨e', _, hmap⟩ | ⟨e', _, hmap⟩) <;>
          · induction e' using Sym2.ind with | _ u v =>
            rw [Sym2.map_mk] at hmap
            rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · rw [SimpleGraph.sum_adj]
      dsimp only
      constructor
      · exact False.elim
      · rintro (⟨e', _, hmap⟩ | ⟨e', _, hmap⟩) <;>
          · induction e' using Sym2.ind with | _ u v =>
            rw [Sym2.map_mk] at hmap
            rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    · constructor
      · intro hab
        exact Or.inr ⟨s(a, b), hab, rfl⟩
      · rintro (⟨e', _, hmap⟩ | ⟨e', he', hmap⟩)
        · induction e' using Sym2.ind with | _ u v =>
          rw [Sym2.map_mk] at hmap
          rcases Sym2.eq_iff.mp hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
        · induction e' using Sym2.ind with | _ u v =>
          rw [Sym2.map_mk] at hmap
          rcases Sym2.eq_iff.mp hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · cases Sum.inr.inj h1; cases Sum.inr.inj h2; exact he'
          · cases Sum.inr.inj h1; cases Sum.inr.inj h2; exact H.adj_symm he'
  have hdisj : Disjoint (G.edgeFinset.map ⟨Sym2.map Sum.inl, hinjL⟩)
      (H.edgeFinset.map ⟨Sym2.map Sum.inr, hinjR⟩) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_map.mp he1 with ⟨e1, _, rfl⟩
    rcases Finset.mem_map.mp he2 with ⟨e2, _, h⟩
    induction e1 using Sym2.ind with | _ u1 v1 =>
    induction e2 using Sym2.ind with | _ u2 v2 =>
    simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Number of edges in `sigmaGraph F`. -/
theorem card_edgeFinset_sigmaGraph {s : ℕ} {V : Fin s → Type*} [∀ i, Fintype (V i)]
    (F : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (F i).Adj] :
    (sigmaGraph F).edgeFinset.card = ∑ i : Fin s, (F i).edgeFinset.card := by
  induction s with
  | zero =>
    have hbot : sigmaGraph F = ⊥ := by
      ext a b
      exact Fin.elim0 a.1
    simp [hbot]
  | succ n ih =>
    have heq : (sigmaGraph F).edgeFinset.card =
        (sigmaGraph (fun i : Fin n ↦ F i.castSucc) ⊕g F (Fin.last n)).edgeFinset.card := by
      rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
      exact Fintype.card_congr (sigmaGraphSuccIso F).mapEdgeSet
    rw [heq, card_edgeFinset_sum, ih, Fin.sum_univ_castSucc]

/-- Homomorphism density of `sigmaGraph F` factors as the product over `i : Fin s`. -/
theorem homDensity_sigmaGraph {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℕ} {V : Fin s → Type*} [∀ i, Fintype (V i)]
    (F : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (F i).Adj] (W : Graphon Ω μ) :
    homDensity (sigmaGraph F) W = ∏ i : Fin s, homDensity (F i) W := by
  induction s with
  | zero =>
    have hbot : sigmaGraph F = ⊥ := by
      ext a b
      exact Fin.elim0 a.1
    have hedge : (sigmaGraph F).edgeFinset = ∅ := by
      rw [SimpleGraph.edgeFinset_eq_empty]
      exact hbot
    rw [homDensity_def, hedge]
    simp
  | succ n ih =>
    rw [homDensity_eq_of_iso (sigmaGraphSuccIso F).symm, homDensity_sum, ih,
      Fin.prod_univ_castSucc]

/-- Number of edges in `replicateGraph s H`. -/
theorem card_edgeFinset_replicateGraph (s : ℕ) {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (replicateGraph s H).edgeFinset.card = s * H.edgeFinset.card := by
  have heq : (replicateGraph s H).edgeFinset.card =
      (sigmaGraph (fun _ : Fin s ↦ H)).edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    exact Fintype.card_congr (replicateGraphIsoSigmaGraph s H).mapEdgeSet
  rw [heq, card_edgeFinset_sigmaGraph]
  simp

/-- Homomorphism density of `replicateGraph s H` equals `homDensity H W ^ s`. -/
theorem homDensity_replicateGraph {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : ℕ) {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : Graphon Ω μ) :
    homDensity (replicateGraph s H) W = homDensity H W ^ s := by
  rw [homDensity_eq_of_iso (replicateGraphIsoSigmaGraph s H).symm, homDensity_sigmaGraph]
  simp

end DisjointUnions

section ExpansionAndMulticolour

/-- The algebraic perturbation sum from `lem:expansionLem` (`eq:expansionBound`):
`∑_{|E|≥2} t(H₁[E], U) / (e(H₁) p₁^{|E|-1}) +
∑_{|E|≥2} (-1)^{|E|} t(H₂[E], U) / (e(H₂) p₂^{|E|-1})`. -/
noncomputable def expansionExpr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (p₁ p₂ : ℝ)
    (U : SymmKernel I (volume : Measure I)) : ℝ :=
  (∑ E ∈ H₁.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
    kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₁))) U /
      ((H₁.edgeFinset.card : ℝ) * p₁ ^ (E.card - 1))) +
  ∑ E ∈ H₂.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
    (-1 : ℝ) ^ E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂))) U /
      ((H₂.edgeFinset.card : ℝ) * p₂ ^ (E.card - 1))

/-- Definitional unfolding of `expansionExpr`. -/
theorem expansionExpr_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (p₁ p₂ : ℝ)
    (U : SymmKernel I (volume : Measure I)) :
    expansionExpr H₁ H₂ p₁ p₂ U =
      (∑ E ∈ H₁.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
        kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₁))) U /
          ((H₁.edgeFinset.card : ℝ) * p₁ ^ (E.card - 1))) +
      ∑ E ∈ H₂.edgeFinset.powerset.filter (fun E ↦ 2 ≤ E.card),
        (-1 : ℝ) ^ E.card * kernelHomDensity (SimpleGraph.fromEdgeSet (E : Set (Sym2 V₂))) U /
          ((H₂.edgeFinset.card : ℝ) * p₂ ^ (E.card - 1)) := by
  rfl

/-- Multicolour `(p₁, …, pₖ)`-commonality (`defn:commonMulticol`): for `k ≥ 2`, positive weights
`∑ p_i = 1`, and nonempty-edge graphs `H_i`, every partition `∑ W_i = 1` of unit-interval
graphons satisfies `∑ p_i / e(H_i) ≤ ∑ t(H_i, W_i) / (e(H_i) p_i^{e(H_i)-1})`. -/
def IsCommonTuple {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj] (p : Fin k → ℝ) : Prop :=
  2 ≤ k ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ (∀ i, H i ≠ ⊥) ∧
  ∀ W : Fin k → Graphon I (volume : Measure I),
    (∀ x y : I, ∑ i, W i x y = 1) →
    ∑ i, p i / ((H i).edgeFinset.card : ℝ) ≤
      ∑ i, homDensity (H i) (W i) /
        (((H i).edgeFinset.card : ℝ) * (p i) ^ ((H i).edgeFinset.card - 1))

/-- Definitional unfolding of `IsCommonTuple`. -/
theorem isCommonTuple_def {k : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (H : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (H i).Adj] (p : Fin k → ℝ) :
    IsCommonTuple H p =
      (2 ≤ k ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ (∀ i, H i ≠ ⊥) ∧
      ∀ W : Fin k → Graphon I (volume : Measure I),
        (∀ x y : I, ∑ i, W i x y = 1) →
        ∑ i, p i / ((H i).edgeFinset.card : ℝ) ≤
          ∑ i, homDensity (H i) (W i) /
            (((H i).edgeFinset.card : ℝ) * (p i) ^ ((H i).edgeFinset.card - 1))) := by
  rfl

/-- Graph blow-up obtained by replacing each vertex `v` of `F` with an independent set of size
`m v`, joining two vertices `(v, i)` and `(w, j)` iff `F.Adj v w`. -/
def blowup {V : Type*} (F : SimpleGraph V) (m : V → ℕ) :
    SimpleGraph ((v : V) × Fin (m v)) where
  Adj p q := F.Adj p.1 q.1
  symm := ⟨fun _ _ h ↦ F.adj_symm h⟩
  loopless := ⟨fun _ h ↦ F.loopless.irrefl _ h⟩

@[simp]
theorem blowup_adj {V : Type*} (F : SimpleGraph V) (m : V → ℕ)
    (p q : (v : V) × Fin (m v)) :
    (blowup F m).Adj p q ↔ F.Adj p.1 q.1 := by
  rfl

instance instDecidableRelBlowupAdj {V : Type*} (F : SimpleGraph V) [DecidableRel F.Adj]
    (m : V → ℕ) :
    DecidableRel (blowup F m).Adj := fun p q ↦
  decidable_of_iff (F.Adj p.1 q.1) (blowup_adj F m p q).symm

end ExpansionAndMulticolour

section OpenProblems

/-- Conjecture: for every pair of finite graphs `(H₁, H₂)`, the set
`π(H₁, H₂)` is an interval. -/
def IntervalConjecture.{u, v} : Prop :=
  ∀ {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂)
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj],
    (commonSet H₁ H₂).OrdConnected

/-- Question (, part 1): if `(H, H)` is `(p, 1 - p)`-common for all `p ∈ (0, 1)`,
must `H` be Sidorenko? -/
def SidorenkoCommonAllQuestion.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
    H ≠ ⊥ → (∀ p ∈ Set.Ioo (0 : ℝ) 1, p ∈ commonSet H H) → H.IsSidorenko

/-- Question (, part 2): if `(H, H)` is `(p, 1 - p)`-common for some
`p ∈ (0, 1) \ {1/2}`, must `H` be Sidorenko? -/
def SidorenkoCommonSomeQuestion.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
    H ≠ ⊥ → (∃ p ∈ Set.Ioo (0 : ℝ) 1, p ≠ 1 / 2 ∧ p ∈ commonSet H H) → H.IsSidorenko

/-- Open problem: determine the commonality set
`π(C₄, C₅) = commonSet (cycleGraph 4) (cycleGraph 5)`. -/
def CFourCFiveProblem : Set ℝ :=
  commonSet (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5)

/-- Definitional unfolding of `CFourCFiveProblem`. -/
theorem cFourCFiveProblem_def :
    CFourCFiveProblem = commonSet (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5) := by
  rfl

/-- Conjecture: every nonempty-edge `K₄`-free graph `H₁` belongs to a
`(p, 1 - p)`-common pair `(H₁, H₂)` for some graph `H₂` and `p ∈ (0, 1)`. -/
def KFourBarrierConjecture.{u} : Prop :=
  ∀ {V₁ : Type u} [Fintype V₁] (H₁ : SimpleGraph V₁) [DecidableRel H₁.Adj],
    H₁ ≠ ⊥ → H₁.CliqueFree 4 →
    ∃ (n : ℕ) (H₂ : SimpleGraph (Fin n)) (_ : DecidableRel H₂.Adj) (p : ℝ),
      p ∈ commonSet H₁ H₂

/-- Conjecture (, part 1): every `K₄`-free graph is a subgraph of a
connected common graph. -/
def KFourExceptionalSubgraphConjecture.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (F : SimpleGraph V),
    F.CliqueFree 4 →
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.Connected ∧ H.IsCommon ∧ Nonempty (F.Copy H)

/-- Conjecture (, part 2): every `K₄`-free graph is an induced
subgraph of a connected common graph. -/
def KFourExceptionalInducedConjecture.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (F : SimpleGraph V),
    F.CliqueFree 4 →
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (S : Set (Fin n)),
      H.Connected ∧ H.IsCommon ∧ Nonempty (F ≃g H.induce S)

/-- Conjecture: every nonempty-edge `K₄`-free graph admits a blow-up
(with positive independent-set sizes) that is common. -/
def KFourBlowUpConjecture.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (F : SimpleGraph V),
    F ≠ ⊥ → F.CliqueFree 4 →
    ∃ (m : V → ℕ), (∀ v, 0 < m v) ∧ (blowup F m).IsCommon

end OpenProblems

end Papers.arxiv_2208_02045
