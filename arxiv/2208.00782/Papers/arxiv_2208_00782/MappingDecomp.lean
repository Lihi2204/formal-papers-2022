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

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2208_00782.Mapping

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Child-Level Decomposition and Reconstruction of Edit Mappings

Decomposes root-preserving edit distance mappings `(M, A, B)` between Object-rooted or Bag-rooted
RLTs into matched child pairs and restricted child mappings, provides inverse constructors from
child mappings, and constructs zero-cost mappings for HMIL-equivalent trees.

## Main definitions

- `EditMapping.restrictObjChild`, `EditMapping.restrictBagChild`: restriction of a mapping to a
  pair of child subtrees.
- `EditMapping.objChildPairs`, `EditMapping.bagChildPairs`: matched child index pairs `(i, j)`.
- `EditMapping.ofObjChildren`, `EditMapping.ofBagChildren`, `EditMapping.ofValuePair`: mapping
  constructors for Object, Bag, and Value roots.

## Main results

- `EditMapping.objChildPairs_key_eq`: matched Object child pairs share identical edge labels.
- `EditMapping.cost_eq_sum_objChildren`, `EditMapping.cost_eq_sum_bagChildren`: exact cost
  decomposition of root-preserving mappings.
- `EditMapping.cost_ofObjChildren`, `EditMapping.cost_ofBagChildren`: exact cost of reconstructed
  mappings.
- `EditMapping.exists_zero_cost_of_rltEquiv`, `EditMapping.exists_zero_cost_of_optRLTEquiv`:
  HMIL-equivalent trees admit zero-cost edit distance mappings.
-/

public section

namespace Papers.arxiv_2208_00782

universe u

section Helpers

/-- Shared algebraic reindexing helper used by both `cost_ofObjChildren` and
`cost_ofBagChildren`. -/
private theorem sum_childPairs_rebalance {m n : ℕ}
    {P P_act : Finset (Fin m × Fin n)}
    (hP_sub : P_act ⊆ P)
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)
    (f : Fin m × Fin n → ℝ) (gL : Fin m → ℝ) (gR : Fin n → ℝ)
    (hdrop : ∀ ij ∈ P \ P_act, f ij = gL ij.1 + gR ij.2) :
    (∑ ij ∈ P_act, f ij) +
      (∑ i ∈ Finset.univ \ P_act.image Prod.fst, gL i) +
      (∑ j ∈ Finset.univ \ P_act.image Prod.snd, gR j) =
    (∑ ij ∈ P, f ij) +
      (∑ i ∈ Finset.univ \ P.image Prod.fst, gL i) +
      (∑ j ∈ Finset.univ \ P.image Prod.snd, gR j) := by
  have hsumP : ∑ ij ∈ P, f ij =
      (∑ ij ∈ P_act, f ij) + (∑ ij ∈ P \ P_act, (gL ij.1 + gR ij.2)) := by
    rw [← Finset.sum_sdiff hP_sub, add_comm]
    congr 1
    exact Finset.sum_congr rfl hdrop
  have hdiffL : Finset.univ \ P_act.image Prod.fst =
      (Finset.univ \ P.image Prod.fst) ∪ (P \ P_act).image Prod.fst := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hnot
      by_cases hP : ∃ ij ∈ P, ij.1 = i
      · obtain ⟨ij, hij, rfl⟩ := hP
        exact Or.inr ⟨ij, ⟨hij, fun ha ↦ hnot ⟨ij, ha, rfl⟩⟩, rfl⟩
      · exact Or.inl hP
    · rintro (hnot | ⟨ij, ⟨hij, hna⟩, rfl⟩)
      · rintro ⟨ab, hab, rfl⟩
        exact hnot ⟨ab, hP_sub hab, rfl⟩
      · rintro ⟨ab, hab, heq⟩
        have h2 : ab.2 = ij.2 := (h11 ab (hP_sub hab) ij hij).mp heq
        exact hna ((Prod.ext heq h2) ▸ hab)
  have hdisjL : Disjoint (Finset.univ \ P.image Prod.fst) ((P \ P_act).image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_sdiff] at hi1
    rw [Finset.mem_image] at hi2
    obtain ⟨ij, hij, rfl⟩ := hi2
    exact hi1.2 (Finset.mem_image.mpr ⟨ij, (Finset.mem_sdiff.mp hij).1, rfl⟩)
  have hdiffR : Finset.univ \ P_act.image Prod.snd =
      (Finset.univ \ P.image Prod.snd) ∪ (P \ P_act).image Prod.snd := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hnot
      by_cases hP : ∃ ij ∈ P, ij.2 = j
      · obtain ⟨ij, hij, rfl⟩ := hP
        exact Or.inr ⟨ij, ⟨hij, fun ha ↦ hnot ⟨ij, ha, rfl⟩⟩, rfl⟩
      · exact Or.inl hP
    · rintro (hnot | ⟨ij, ⟨hij, hna⟩, rfl⟩)
      · rintro ⟨ab, hab, rfl⟩
        exact hnot ⟨ab, hP_sub hab, rfl⟩
      · rintro ⟨ab, hab, heq⟩
        have h1 : ab.1 = ij.1 := (h11 ab (hP_sub hab) ij hij).mpr heq
        exact hna ((Prod.ext h1 heq) ▸ hab)
  have hdisjR : Disjoint (Finset.univ \ P.image Prod.snd) ((P \ P_act).image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_sdiff] at hj1
    rw [Finset.mem_image] at hj2
    obtain ⟨ij, hij, rfl⟩ := hj2
    exact hj1.2 (Finset.mem_image.mpr ⟨ij, (Finset.mem_sdiff.mp hij).1, rfl⟩)
  have hinjL : Set.InjOn Prod.fst (↑(P \ P_act) : Set (Fin m × Fin n)) := by
    intro a ha b hb hfst
    have ha1 := (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).1
    have hb1 := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).1
    exact Prod.ext hfst ((h11 a ha1 b hb1).mp hfst)
  have hinjR : Set.InjOn Prod.snd (↑(P \ P_act) : Set (Fin m × Fin n)) := by
    intro a ha b hb hsnd
    have ha1 := (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).1
    have hb1 := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).1
    exact Prod.ext ((h11 a ha1 b hb1).mpr hsnd) hsnd
  rw [hsumP, Finset.sum_add_distrib, hdiffL, Finset.sum_union hdisjL, Finset.sum_image hinjL,
    hdiffR, Finset.sum_union hdisjR, Finset.sum_image hinjR]
  linarith

end Helpers

section ChildDecomposition

variable {Num : Type u}

/-- Extract the restricted child mapping between child `i` of an Object root and child `j` of an
Object root. -/
def EditMapping.restrictObjChild {cs₁ cs₂ : List (String × RawRLT Num)}
    {h₁ : (RawRLT.object cs₁).IsValid} {h₂ : (RawRLT.object cs₂).IsValid}
    (M : EditMapping (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩))
    (i : Fin cs₁.length) (j : Fin cs₂.length) :
    EditMapping
      (some ⟨(cs₁[i.val]).2,
        by cases h₁ with | object _ _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩)
      (some ⟨(cs₂[j.val]).2,
        by cases h₂ with | object _ _ hcs => exact hcs _ (List.getElem_mem j.isLt)⟩) where
  pairs := ((cs₁[i.val]).2.positions ×ˢ (cs₂[j.val]).2.positions).filter
    fun p ↦ (i.val :: p.1, j.val :: p.2) ∈ M.pairs
  mem_positions p hp := by
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1
  same_type p hp := by
    rw [Finset.mem_filter] at hp
    have hst := M.same_type _ hp.2
    simpa [RawRLT.nodeTypeAt_object_cons cs₁ i.isLt, RawRLT.nodeTypeAt_object_cons cs₂ j.isLt,
      RawRLT.dataTypeAt_object_cons cs₁ i.isLt, RawRLT.dataTypeAt_object_cons cs₂ j.isLt] using hst
  one_to_one p₁ hp₁ p₂ hp₂ := by
    rw [Finset.mem_filter] at hp₁ hp₂
    have h12 := M.one_to_one _ hp₁.2 _ hp₂.2
    simpa using h12
  parent_mem p hp := by
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hmem⟩
    cases h1p : p.1 with
    | nil =>
      have hlen : (i.val :: p.1).length = (j.val :: p.2).length := M.length_eq_of_mem hmem
      simp only [h1p, List.length_cons, List.length_nil, Nat.succ.injEq] at hlen
      exact Or.inl ⟨rfl, List.eq_nil_of_length_eq_zero hlen.symm⟩
    | cons a r₁ =>
      have hlen : (i.val :: p.1).length = (j.val :: p.2).length := M.length_eq_of_mem hmem
      cases h2p : p.2 with
      | nil => simp [h1p, h2p] at hlen
      | cons b r₂ =>
        rcases M.parent_mem _ hmem with ⟨h0, _⟩ | ⟨_, _, hpar⟩
        · cases h0
        · rw [h1p, h2p, List.dropLast_cons_of_ne_nil (List.cons_ne_nil a r₁),
            List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r₂)] at hpar
          refine Or.inr ⟨List.cons_ne_nil a r₁, List.cons_ne_nil b r₂,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩⟩
          · rw [← h1p]; exact RawRLT.dropLast_mem_positions hp1
          · rw [← h2p]; exact RawRLT.dropLast_mem_positions hp2
          · simpa [h1p, h2p] using hpar
  edge_label_eq p hp hne hobj := by
    rw [Finset.mem_filter] at hp
    have hlen : (i.val :: p.1).length = (j.val :: p.2).length := M.length_eq_of_mem hp.2
    have hne2 : p.2 ≠ [] := by
      intro h0
      simp only [h0, List.length_cons, List.length_nil, Nat.succ.injEq] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen)
    have hobj' : optNodeTypeAt (some ⟨.object cs₁, h₁⟩) (i.val :: p.1).dropLast = some .object := by
      rw [List.dropLast_cons_of_ne_nil hne]
      simpa [RawRLT.nodeTypeAt_object_cons cs₁ i.isLt] using hobj
    have hedge := M.edge_label_eq _ hp.2 (List.cons_ne_nil _ _) hobj'
    simpa [RawRLT.edgeLabelAt_object_cons_of_ne_nil cs₁ i.isLt hne,
      RawRLT.edgeLabelAt_object_cons_of_ne_nil cs₂ j.isLt hne2] using hedge

/-- Extract the restricted child mapping between child `i` of a Bag root and child `j` of a Bag
root. -/
def EditMapping.restrictBagChild {cs₁ cs₂ : List (RawRLT Num)}
    {h₁ : (RawRLT.bag cs₁).IsValid} {h₂ : (RawRLT.bag cs₂).IsValid}
    (M : EditMapping (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩))
    (i : Fin cs₁.length) (j : Fin cs₂.length) :
    EditMapping
      (some ⟨cs₁[i.val],
        by cases h₁ with | bag _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩)
      (some ⟨cs₂[j.val],
        by cases h₂ with | bag _ hcs => exact hcs _ (List.getElem_mem j.isLt)⟩) where
  pairs := (cs₁[i.val].positions ×ˢ cs₂[j.val].positions).filter
    fun p ↦ (i.val :: p.1, j.val :: p.2) ∈ M.pairs
  mem_positions p hp := by
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1
  same_type p hp := by
    rw [Finset.mem_filter] at hp
    have hst := M.same_type _ hp.2
    simpa [RawRLT.nodeTypeAt_bag_cons cs₁ i.isLt, RawRLT.nodeTypeAt_bag_cons cs₂ j.isLt,
      RawRLT.dataTypeAt_bag_cons cs₁ i.isLt, RawRLT.dataTypeAt_bag_cons cs₂ j.isLt] using hst
  one_to_one p₁ hp₁ p₂ hp₂ := by
    rw [Finset.mem_filter] at hp₁ hp₂
    have h12 := M.one_to_one _ hp₁.2 _ hp₂.2
    simpa using h12
  parent_mem p hp := by
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hmem⟩
    cases h1p : p.1 with
    | nil =>
      have hlen : (i.val :: p.1).length = (j.val :: p.2).length := M.length_eq_of_mem hmem
      simp only [h1p, List.length_cons, List.length_nil, Nat.succ.injEq] at hlen
      exact Or.inl ⟨rfl, List.eq_nil_of_length_eq_zero hlen.symm⟩
    | cons a r₁ =>
      have hlen : (i.val :: p.1).length = (j.val :: p.2).length := M.length_eq_of_mem hmem
      cases h2p : p.2 with
      | nil => simp [h1p, h2p] at hlen
      | cons b r₂ =>
        rcases M.parent_mem _ hmem with ⟨h0, _⟩ | ⟨_, _, hpar⟩
        · cases h0
        · rw [h1p, h2p, List.dropLast_cons_of_ne_nil (List.cons_ne_nil a r₁),
            List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r₂)] at hpar
          refine Or.inr ⟨List.cons_ne_nil a r₁, List.cons_ne_nil b r₂,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩⟩
          · rw [← h1p]; exact RawRLT.dropLast_mem_positions hp1
          · rw [← h2p]; exact RawRLT.dropLast_mem_positions hp2
          · simpa [h1p, h2p] using hpar
  edge_label_eq p hp hne hobj := by
    rw [Finset.mem_filter] at hp
    have hlen : (i.val :: p.1).length = (j.val :: p.2).length := M.length_eq_of_mem hp.2
    have hne2 : p.2 ≠ [] := by
      intro h0
      simp only [h0, List.length_cons, List.length_nil, Nat.succ.injEq] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen)
    have hobj' : optNodeTypeAt (some ⟨.bag cs₁, h₁⟩) (i.val :: p.1).dropLast = some .object := by
      rw [List.dropLast_cons_of_ne_nil hne]
      simpa [RawRLT.nodeTypeAt_bag_cons cs₁ i.isLt] using hobj
    have hedge := M.edge_label_eq _ hp.2 (List.cons_ne_nil _ _) hobj'
    simpa [RawRLT.edgeLabelAt_bag_cons_of_ne_nil cs₁ i.isLt hne,
      RawRLT.edgeLabelAt_bag_cons_of_ne_nil cs₂ j.isLt hne2] using hedge

/-- Matched child index pairs `(i, j)` induced by a mapping between two Object trees. -/
@[expose] def EditMapping.objChildPairs {cs₁ cs₂ : List (String × RawRLT Num)}
    {h₁ : (RawRLT.object cs₁).IsValid} {h₂ : (RawRLT.object cs₂).IsValid}
    (M : EditMapping (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩)) :
    Finset (Fin cs₁.length × Fin cs₂.length) :=
  Finset.univ.filter fun p ↦ ([p.1.val], [p.2.val]) ∈ M.pairs

/-- Matched child index pairs `(i, j)` induced by a mapping between two Bag trees. -/
@[expose] def EditMapping.bagChildPairs {cs₁ cs₂ : List (RawRLT Num)}
    {h₁ : (RawRLT.bag cs₁).IsValid} {h₂ : (RawRLT.bag cs₂).IsValid}
    (M : EditMapping (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩)) :
    Finset (Fin cs₁.length × Fin cs₂.length) :=
  Finset.univ.filter fun p ↦ ([p.1.val], [p.2.val]) ∈ M.pairs

/-- If `(i, j) ∈ M.objChildPairs`, then the restricted child mapping preserves roots. -/
theorem EditMapping.nil_mem_pairs_restrictObjChild {cs₁ cs₂ : List (String × RawRLT Num)}
    {h₁ : (RawRLT.object cs₁).IsValid} {h₂ : (RawRLT.object cs₂).IsValid}
    (M : EditMapping (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩))
    {i : Fin cs₁.length} {j : Fin cs₂.length} (hij : (i, j) ∈ M.objChildPairs) :
    ([], []) ∈ (M.restrictObjChild i j).pairs :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨RawRLT.nil_mem_positions _, RawRLT.nil_mem_positions _⟩,
    (Finset.mem_filter.mp hij).2⟩

/-- If `(i, j) ∈ M.bagChildPairs`, then the restricted child mapping preserves roots. -/
theorem EditMapping.nil_mem_pairs_restrictBagChild {cs₁ cs₂ : List (RawRLT Num)}
    {h₁ : (RawRLT.bag cs₁).IsValid} {h₂ : (RawRLT.bag cs₂).IsValid}
    (M : EditMapping (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩))
    {i : Fin cs₁.length} {j : Fin cs₂.length} (hij : (i, j) ∈ M.bagChildPairs) :
    ([], []) ∈ (M.restrictBagChild i j).pairs :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨RawRLT.nil_mem_positions _, RawRLT.nil_mem_positions _⟩,
    (Finset.mem_filter.mp hij).2⟩

/-- Every matched child pair `(i, j)` of two Object trees has identical edge labels. -/
theorem EditMapping.objChildPairs_key_eq {cs₁ cs₂ : List (String × RawRLT Num)}
    {h₁ : (RawRLT.object cs₁).IsValid} {h₂ : (RawRLT.object cs₂).IsValid}
    (M : EditMapping (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩))
    {p : Fin cs₁.length × Fin cs₂.length} (hp : p ∈ M.objChildPairs) :
    (cs₁[p.1.val]).1 = (cs₂[p.2.val]).1 := by
  rw [EditMapping.objChildPairs, Finset.mem_filter] at hp
  have hedge := M.edge_label_eq _ hp.2 (List.cons_ne_nil _ _) (by simp)
  simp only [optEdgeLabelAt_some, RawRLT.edgeLabelAt_object_singleton cs₁ p.1.isLt,
    RawRLT.edgeLabelAt_object_singleton cs₂ p.2.isLt, Option.some.injEq] at hedge
  exact hedge

/-- Cost decomposition of a root-preserving mapping between two Object trees. -/
theorem EditMapping.cost_eq_sum_objChildren (γ : CostFunction Num)
    {cs₁ cs₂ : List (String × RawRLT Num)}
    {h₁ : (RawRLT.object cs₁).IsValid} {h₂ : (RawRLT.object cs₂).IsValid}
    (M : EditMapping (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩))
    (hroot : ([], []) ∈ M.pairs) :
    M.cost γ =
      (∑ p ∈ M.objChildPairs, (M.restrictObjChild p.1 p.2).cost γ) +
      (∑ i ∈ Finset.univ \ M.objChildPairs.image Prod.fst, delTreeCost γ (cs₁[i.val]).2) +
      (∑ j ∈ Finset.univ \ M.objChildPairs.image Prod.snd, insTreeCost γ (cs₂[j.val]).2) := by
  let P := M.objChildPairs
  have hpairs_eq : M.pairs = insert ([], [])
      (P.biUnion fun ij ↦
        (M.restrictObjChild ij.1 ij.2).pairs.image fun q ↦ (ij.1.val :: q.1, ij.2.val :: q.2)) := by
    ext ⟨v, w⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, P,
      EditMapping.objChildPairs, EditMapping.restrictObjChild, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · intro hvw
      cases v with
      | nil =>
        have hlen := M.length_eq_of_mem hvw
        exact Or.inl (Prod.ext rfl (List.eq_nil_of_length_eq_zero hlen.symm))
      | cons i q₁ =>
        cases w with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons j q₂ =>
          have hpos := M.mem_positions _ hvw
          simp only [optPositions_some, RawRLT.cons_mem_positions_object] at hpos
          obtain ⟨⟨hi, hq1⟩, ⟨hj, hq2⟩⟩ := hpos
          refine Or.inr ⟨(⟨i, hi⟩, ⟨j, hj⟩), M.head_mem_of_cons_mem hvw,
            (q₁, q₂), ⟨⟨hq1, hq2⟩, hvw⟩, rfl⟩
    · rintro (h0 | ⟨⟨i, j⟩, _, ⟨q₁, q₂⟩, ⟨_, hmem⟩, heq⟩)
      · exact h0 ▸ hroot
      · injection heq with h1 h2
        subst h1; subst h2
        exact hmem
  have hnil_notMem_biUnion : ([], []) ∉ P.biUnion fun ij ↦
      (M.restrictObjChild ij.1 ij.2).pairs.image fun q ↦ (ij.1.val :: q.1, ij.2.val :: q.2) := by
    simp
  have hdisj_pairs : (P : Set (Fin cs₁.length × Fin cs₂.length)).PairwiseDisjoint fun ij ↦
      (M.restrictObjChild ij.1 ij.2).pairs.image fun q ↦ (ij.1.val :: q.1, ij.2.val :: q.2) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp1 hp2
    obtain ⟨q₁, _, rfl⟩ := hp1
    obtain ⟨q₂, _, heq⟩ := hp2
    have h1 := (List.cons.inj (Prod.mk.inj heq).1).1
    have h2 := (List.cons.inj (Prod.mk.inj heq).2).1
    exact hab (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
  have hsum_pairs :
      ∑ p ∈ M.pairs,
        γ.cost (optNodeLabelAt (some ⟨.object cs₁, h₁⟩) p.1)
          (optNodeLabelAt (some ⟨.object cs₂, h₂⟩) p.2) =
      ∑ ij ∈ P, ∑ q ∈ (M.restrictObjChild ij.1 ij.2).pairs,
        γ.cost ((cs₁[ij.1.val]).2.nodeLabelAt q.1) ((cs₂[ij.2.val]).2.nodeLabelAt q.2) := by
    rw [hpairs_eq, Finset.sum_insert hnil_notMem_biUnion, Finset.sum_biUnion hdisj_pairs]
    have hroot_zero : γ.cost (optNodeLabelAt (some ⟨.object cs₁, h₁⟩) [])
        (optNodeLabelAt (some ⟨.object cs₂, h₂⟩) []) = 0 := by
      simpa using γ.cost_self (some .object)
    rw [hroot_zero, zero_add]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [RawRLT.nodeLabelAt_object_cons cs₁ ij.1.isLt,
        RawRLT.nodeLabelAt_object_cons cs₂ ij.2.isLt]
    · intro x _ y _ hxy
      exact Prod.ext (List.cons.inj (Prod.mk.inj hxy).1).2 (List.cons.inj (Prod.mk.inj hxy).2).2
  have hunmL_eq : M.unmatchedLeft =
      (P.biUnion fun ij ↦ (M.restrictObjChild ij.1 ij.2).unmatchedLeft.image (ij.1.val :: ·)) ∪
      ((Finset.univ \ P.image Prod.fst).biUnion fun i ↦
        (cs₁[i.val]).2.positions.image (i.val :: ·)) := by
    ext v
    simp only [EditMapping.unmatchedLeft_eq_sdiff, optPositions_some, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, P, EditMapping.objChildPairs,
      EditMapping.restrictObjChild, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
    constructor
    · rintro ⟨hv, hnot⟩
      cases v with
      | nil => exact absurd ⟨([], []), hroot, rfl⟩ hnot
      | cons i q =>
        rw [RawRLT.cons_mem_positions_object] at hv
        obtain ⟨hi, hq⟩ := hv
        by_cases hm : ∃ j : Fin cs₂.length, ([i], [j.val]) ∈ M.pairs
        · obtain ⟨j, hj⟩ := hm
          refine Or.inl ⟨(⟨i, hi⟩, j), hj, q, ⟨hq, ?_⟩, rfl⟩
          rintro ⟨⟨q', r⟩, ⟨⟨_, _⟩, hmem⟩, rfl⟩
          exact hnot ⟨(i :: q', j.val :: r), hmem, rfl⟩
        · refine Or.inr ⟨⟨i, hi⟩, ?_, q, hq, rfl⟩
          rintro ⟨⟨i', j⟩, hij, hi_eq⟩
          dsimp only at hi_eq
          have : i' = ⟨i, hi⟩ := hi_eq
          subst this
          exact hm ⟨j, hij⟩
    · rintro (⟨⟨i, j⟩, hij, q, ⟨hq, hqnot⟩, rfl⟩ | ⟨i, hino, q, hq, rfl⟩)
      · refine ⟨(RawRLT.cons_mem_positions_object cs₁ i.val q).mpr ⟨i.isLt, hq⟩, ?_⟩
        rintro ⟨⟨v', w⟩, hvw, hv_eq⟩
        dsimp only at hv_eq
        subst hv_eq
        cases w with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons j' r =>
          have hhd := M.head_mem_of_cons_mem hvw
          have hjeq : j' = j.val := by
            have := (M.one_to_one _ hhd _ hij).mp rfl
            injection this
          subst hjeq
          have hwpos := (M.mem_positions _ hvw).2
          rw [optPositions_some, RawRLT.cons_mem_positions_object] at hwpos
          exact hqnot ⟨(q, r), ⟨⟨hq, hwpos.2⟩, hvw⟩, rfl⟩
      · refine ⟨(RawRLT.cons_mem_positions_object cs₁ i.val q).mpr ⟨i.isLt, hq⟩, ?_⟩
        rintro ⟨⟨v', w⟩, hvw, hv_eq⟩
        dsimp only at hv_eq
        subst hv_eq
        cases w with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons j r =>
          have hhd := M.head_mem_of_cons_mem hvw
          have hwpos := (M.mem_positions _ hvw).2
          rw [optPositions_some, RawRLT.cons_mem_positions_object] at hwpos
          exact hino ⟨(i, ⟨j, hwpos.1⟩), hhd, rfl⟩
  have hsum_unmL :
      ∑ v ∈ M.unmatchedLeft, γ.cost (optNodeLabelAt (some ⟨.object cs₁, h₁⟩) v) none =
        (∑ ij ∈ P, ∑ q ∈ (M.restrictObjChild ij.1 ij.2).unmatchedLeft,
          γ.cost ((cs₁[ij.1.val]).2.nodeLabelAt q) none) +
        (∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ (cs₁[i.val]).2) := by
    rw [hunmL_eq, Finset.sum_union]
    · congr 1
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [RawRLT.nodeLabelAt_object_cons cs₁ ij.1.isLt]
        · intro a ha b hb hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          have h1 : a.1 = b.1 := Fin.ext (List.cons.inj heq).1.symm
          have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          have h2 : a.2 = b.2 := by
            have := (M.one_to_one _ ha' _ hb').mp (by rw [h1])
            exact Fin.ext (List.cons.inj this).1
          exact hab (Prod.ext h1 h2)
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [RawRLT.nodeLabelAt_object_cons cs₁ i.isLt]
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          exact hab (Fin.ext (List.cons.inj heq).1.symm)
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_biUnion] at hv1 hv2
      obtain ⟨ij, hij, hv1⟩ := hv1
      obtain ⟨i, hi, hv2⟩ := hv2
      rw [Finset.mem_image] at hv1 hv2
      obtain ⟨_, _, rfl⟩ := hv1
      obtain ⟨_, _, heq⟩ := hv2
      have hieq : i = ij.1 := Fin.ext (List.cons.inj heq).1
      rw [Finset.mem_sdiff] at hi
      exact hi.2 (Finset.mem_image.mpr ⟨ij, hij, hieq.symm⟩)
  have hunmR_eq : M.unmatchedRight =
      (P.biUnion fun ij ↦ (M.restrictObjChild ij.1 ij.2).unmatchedRight.image (ij.2.val :: ·)) ∪
      ((Finset.univ \ P.image Prod.snd).biUnion fun j ↦
        (cs₂[j.val]).2.positions.image (j.val :: ·)) := by
    ext w
    simp only [EditMapping.unmatchedRight_eq_sdiff, optPositions_some, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, P, EditMapping.objChildPairs,
      EditMapping.restrictObjChild, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
    constructor
    · rintro ⟨hw, hnot⟩
      cases w with
      | nil => exact absurd ⟨([], []), hroot, rfl⟩ hnot
      | cons j r =>
        rw [RawRLT.cons_mem_positions_object] at hw
        obtain ⟨hj, hr⟩ := hw
        by_cases hm : ∃ i : Fin cs₁.length, ([i.val], [j]) ∈ M.pairs
        · obtain ⟨i, hi⟩ := hm
          refine Or.inl ⟨(i, ⟨j, hj⟩), hi, r, ⟨hr, ?_⟩, rfl⟩
          rintro ⟨⟨q, r'⟩, ⟨⟨_, _⟩, hmem⟩, rfl⟩
          exact hnot ⟨(i.val :: q, j :: r'), hmem, rfl⟩
        · refine Or.inr ⟨⟨j, hj⟩, ?_, r, hr, rfl⟩
          rintro ⟨⟨i, j'⟩, hij, hj_eq⟩
          dsimp only at hj_eq
          have : j' = ⟨j, hj⟩ := hj_eq
          subst this
          exact hm ⟨i, hij⟩
    · rintro (⟨⟨i, j⟩, hij, r, ⟨hr, hrnot⟩, rfl⟩ | ⟨j, hjno, r, hr, rfl⟩)
      · refine ⟨(RawRLT.cons_mem_positions_object cs₂ j.val r).mpr ⟨j.isLt, hr⟩, ?_⟩
        rintro ⟨⟨v, w'⟩, hvw, hw_eq⟩
        dsimp only at hw_eq
        subst hw_eq
        cases v with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons i' q =>
          have hhd := M.head_mem_of_cons_mem hvw
          have hieq : i' = i.val := by
            have := (M.one_to_one _ hhd _ hij).mpr rfl
            injection this
          subst hieq
          have hvpos := (M.mem_positions _ hvw).1
          rw [optPositions_some, RawRLT.cons_mem_positions_object] at hvpos
          exact hrnot ⟨(q, r), ⟨⟨hvpos.2, hr⟩, hvw⟩, rfl⟩
      · refine ⟨(RawRLT.cons_mem_positions_object cs₂ j.val r).mpr ⟨j.isLt, hr⟩, ?_⟩
        rintro ⟨⟨v, w'⟩, hvw, hw_eq⟩
        dsimp only at hw_eq
        subst hw_eq
        cases v with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons i q =>
          have hhd := M.head_mem_of_cons_mem hvw
          have hvpos := (M.mem_positions _ hvw).1
          rw [optPositions_some, RawRLT.cons_mem_positions_object] at hvpos
          exact hjno ⟨(⟨i, hvpos.1⟩, j), hhd, rfl⟩
  have hsum_unmR :
      ∑ w ∈ M.unmatchedRight, γ.cost none (optNodeLabelAt (some ⟨.object cs₂, h₂⟩) w) =
        (∑ ij ∈ P, ∑ r ∈ (M.restrictObjChild ij.1 ij.2).unmatchedRight,
          γ.cost none ((cs₂[ij.2.val]).2.nodeLabelAt r)) +
        (∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ (cs₂[j.val]).2) := by
    rw [hunmR_eq, Finset.sum_union]
    · congr 1
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [RawRLT.nodeLabelAt_object_cons cs₂ ij.2.isLt]
        · intro a ha b hb hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          have h2 : a.2 = b.2 := Fin.ext (List.cons.inj heq).1.symm
          have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          have h1 : a.1 = b.1 := by
            have := (M.one_to_one _ ha' _ hb').mpr (by rw [h2])
            exact Fin.ext (List.cons.inj this).1
          exact hab (Prod.ext h1 h2)
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [RawRLT.nodeLabelAt_object_cons cs₂ j.isLt]
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          exact hab (Fin.ext (List.cons.inj heq).1.symm)
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_biUnion] at hw1 hw2
      obtain ⟨ij, hij, hw1⟩ := hw1
      obtain ⟨j, hj, hw2⟩ := hw2
      rw [Finset.mem_image] at hw1 hw2
      obtain ⟨_, _, rfl⟩ := hw1
      obtain ⟨_, _, heq⟩ := hw2
      have hjeq : j = ij.2 := Fin.ext (List.cons.inj heq).1
      rw [Finset.mem_sdiff] at hj
      exact hj.2 (Finset.mem_image.mpr ⟨ij, hij, hjeq.symm⟩)
  simp only [EditMapping.cost_eq_sum]
  rw [hsum_pairs, hsum_unmL, hsum_unmR]
  simp only [optNodeLabelAt_some, Finset.sum_add_distrib]
  linarith

/-- Cost decomposition of a root-preserving mapping between two Bag trees. -/
theorem EditMapping.cost_eq_sum_bagChildren (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    {h₁ : (RawRLT.bag cs₁).IsValid} {h₂ : (RawRLT.bag cs₂).IsValid}
    (M : EditMapping (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩))
    (hroot : ([], []) ∈ M.pairs) :
    M.cost γ =
      (∑ p ∈ M.bagChildPairs, (M.restrictBagChild p.1 p.2).cost γ) +
      (∑ i ∈ Finset.univ \ M.bagChildPairs.image Prod.fst, delTreeCost γ cs₁[i.val]) +
      (∑ j ∈ Finset.univ \ M.bagChildPairs.image Prod.snd, insTreeCost γ cs₂[j.val]) := by
  let P := M.bagChildPairs
  have hpairs_eq : M.pairs = insert ([], [])
      (P.biUnion fun ij ↦
        (M.restrictBagChild ij.1 ij.2).pairs.image fun q ↦ (ij.1.val :: q.1, ij.2.val :: q.2)) := by
    ext ⟨v, w⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, P,
      EditMapping.bagChildPairs, EditMapping.restrictBagChild, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · intro hvw
      cases v with
      | nil =>
        have hlen := M.length_eq_of_mem hvw
        exact Or.inl (Prod.ext rfl (List.eq_nil_of_length_eq_zero hlen.symm))
      | cons i q₁ =>
        cases w with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons j q₂ =>
          have hpos := M.mem_positions _ hvw
          simp only [optPositions_some, RawRLT.cons_mem_positions_bag] at hpos
          obtain ⟨⟨hi, hq1⟩, ⟨hj, hq2⟩⟩ := hpos
          refine Or.inr ⟨(⟨i, hi⟩, ⟨j, hj⟩), M.head_mem_of_cons_mem hvw,
            (q₁, q₂), ⟨⟨hq1, hq2⟩, hvw⟩, rfl⟩
    · rintro (h0 | ⟨⟨i, j⟩, _, ⟨q₁, q₂⟩, ⟨_, hmem⟩, heq⟩)
      · exact h0 ▸ hroot
      · injection heq with h1 h2
        subst h1; subst h2
        exact hmem
  have hnil_notMem_biUnion : ([], []) ∉ P.biUnion fun ij ↦
      (M.restrictBagChild ij.1 ij.2).pairs.image fun q ↦ (ij.1.val :: q.1, ij.2.val :: q.2) := by
    simp
  have hdisj_pairs : (P : Set (Fin cs₁.length × Fin cs₂.length)).PairwiseDisjoint fun ij ↦
      (M.restrictBagChild ij.1 ij.2).pairs.image fun q ↦ (ij.1.val :: q.1, ij.2.val :: q.2) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp1 hp2
    obtain ⟨q₁, _, rfl⟩ := hp1
    obtain ⟨q₂, _, heq⟩ := hp2
    have h1 := (List.cons.inj (Prod.mk.inj heq).1).1
    have h2 := (List.cons.inj (Prod.mk.inj heq).2).1
    exact hab (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
  have hsum_pairs :
      ∑ p ∈ M.pairs,
        γ.cost (optNodeLabelAt (some ⟨.bag cs₁, h₁⟩) p.1)
          (optNodeLabelAt (some ⟨.bag cs₂, h₂⟩) p.2) =
      ∑ ij ∈ P, ∑ q ∈ (M.restrictBagChild ij.1 ij.2).pairs,
        γ.cost (cs₁[ij.1.val].nodeLabelAt q.1) (cs₂[ij.2.val].nodeLabelAt q.2) := by
    rw [hpairs_eq, Finset.sum_insert hnil_notMem_biUnion, Finset.sum_biUnion hdisj_pairs]
    have hroot_zero : γ.cost (optNodeLabelAt (some ⟨.bag cs₁, h₁⟩) [])
        (optNodeLabelAt (some ⟨.bag cs₂, h₂⟩) []) = 0 := by
      simpa using γ.cost_self (some .bag)
    rw [hroot_zero, zero_add]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [RawRLT.nodeLabelAt_bag_cons cs₁ ij.1.isLt,
        RawRLT.nodeLabelAt_bag_cons cs₂ ij.2.isLt]
    · intro x _ y _ hxy
      exact Prod.ext (List.cons.inj (Prod.mk.inj hxy).1).2 (List.cons.inj (Prod.mk.inj hxy).2).2
  have hunmL_eq : M.unmatchedLeft =
      (P.biUnion fun ij ↦ (M.restrictBagChild ij.1 ij.2).unmatchedLeft.image (ij.1.val :: ·)) ∪
      ((Finset.univ \ P.image Prod.fst).biUnion fun i ↦
        cs₁[i.val].positions.image (i.val :: ·)) := by
    ext v
    simp only [EditMapping.unmatchedLeft_eq_sdiff, optPositions_some, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, P, EditMapping.bagChildPairs,
      EditMapping.restrictBagChild, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
    constructor
    · rintro ⟨hv, hnot⟩
      cases v with
      | nil => exact absurd ⟨([], []), hroot, rfl⟩ hnot
      | cons i q =>
        rw [RawRLT.cons_mem_positions_bag] at hv
        obtain ⟨hi, hq⟩ := hv
        by_cases hm : ∃ j : Fin cs₂.length, ([i], [j.val]) ∈ M.pairs
        · obtain ⟨j, hj⟩ := hm
          refine Or.inl ⟨(⟨i, hi⟩, j), hj, q, ⟨hq, ?_⟩, rfl⟩
          rintro ⟨⟨q', r⟩, ⟨⟨_, _⟩, hmem⟩, rfl⟩
          exact hnot ⟨(i :: q', j.val :: r), hmem, rfl⟩
        · refine Or.inr ⟨⟨i, hi⟩, ?_, q, hq, rfl⟩
          rintro ⟨⟨i', j⟩, hij, hi_eq⟩
          dsimp only at hi_eq
          have : i' = ⟨i, hi⟩ := hi_eq
          subst this
          exact hm ⟨j, hij⟩
    · rintro (⟨⟨i, j⟩, hij, q, ⟨hq, hqnot⟩, rfl⟩ | ⟨i, hino, q, hq, rfl⟩)
      · refine ⟨(RawRLT.cons_mem_positions_bag cs₁ i.val q).mpr ⟨i.isLt, hq⟩, ?_⟩
        rintro ⟨⟨v', w⟩, hvw, hv_eq⟩
        dsimp only at hv_eq
        subst hv_eq
        cases w with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons j' r =>
          have hhd := M.head_mem_of_cons_mem hvw
          have hjeq : j' = j.val := by
            have := (M.one_to_one _ hhd _ hij).mp rfl
            injection this
          subst hjeq
          have hwpos := (M.mem_positions _ hvw).2
          rw [optPositions_some, RawRLT.cons_mem_positions_bag] at hwpos
          exact hqnot ⟨(q, r), ⟨⟨hq, hwpos.2⟩, hvw⟩, rfl⟩
      · refine ⟨(RawRLT.cons_mem_positions_bag cs₁ i.val q).mpr ⟨i.isLt, hq⟩, ?_⟩
        rintro ⟨⟨v', w⟩, hvw, hv_eq⟩
        dsimp only at hv_eq
        subst hv_eq
        cases w with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons j r =>
          have hhd := M.head_mem_of_cons_mem hvw
          have hwpos := (M.mem_positions _ hvw).2
          rw [optPositions_some, RawRLT.cons_mem_positions_bag] at hwpos
          exact hino ⟨(i, ⟨j, hwpos.1⟩), hhd, rfl⟩
  have hsum_unmL :
      ∑ v ∈ M.unmatchedLeft, γ.cost (optNodeLabelAt (some ⟨.bag cs₁, h₁⟩) v) none =
        (∑ ij ∈ P, ∑ q ∈ (M.restrictBagChild ij.1 ij.2).unmatchedLeft,
          γ.cost (cs₁[ij.1.val].nodeLabelAt q) none) +
        (∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ cs₁[i.val]) := by
    rw [hunmL_eq, Finset.sum_union]
    · congr 1
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [RawRLT.nodeLabelAt_bag_cons cs₁ ij.1.isLt]
        · intro a ha b hb hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          have h1 : a.1 = b.1 := Fin.ext (List.cons.inj heq).1.symm
          have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          have h2 : a.2 = b.2 := by
            have := (M.one_to_one _ ha' _ hb').mp (by rw [h1])
            exact Fin.ext (List.cons.inj this).1
          exact hab (Prod.ext h1 h2)
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [RawRLT.nodeLabelAt_bag_cons cs₁ i.isLt]
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          exact hab (Fin.ext (List.cons.inj heq).1.symm)
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [Finset.mem_biUnion] at hv1 hv2
      obtain ⟨ij, hij, hv1⟩ := hv1
      obtain ⟨i, hi, hv2⟩ := hv2
      rw [Finset.mem_image] at hv1 hv2
      obtain ⟨_, _, rfl⟩ := hv1
      obtain ⟨_, _, heq⟩ := hv2
      have hieq : i = ij.1 := Fin.ext (List.cons.inj heq).1
      rw [Finset.mem_sdiff] at hi
      exact hi.2 (Finset.mem_image.mpr ⟨ij, hij, hieq.symm⟩)
  have hunmR_eq : M.unmatchedRight =
      (P.biUnion fun ij ↦ (M.restrictBagChild ij.1 ij.2).unmatchedRight.image (ij.2.val :: ·)) ∪
      ((Finset.univ \ P.image Prod.snd).biUnion fun j ↦
        cs₂[j.val].positions.image (j.val :: ·)) := by
    ext w
    simp only [EditMapping.unmatchedRight_eq_sdiff, optPositions_some, Finset.mem_sdiff,
      Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, P, EditMapping.bagChildPairs,
      EditMapping.restrictBagChild, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
    constructor
    · rintro ⟨hw, hnot⟩
      cases w with
      | nil => exact absurd ⟨([], []), hroot, rfl⟩ hnot
      | cons j r =>
        rw [RawRLT.cons_mem_positions_bag] at hw
        obtain ⟨hj, hr⟩ := hw
        by_cases hm : ∃ i : Fin cs₁.length, ([i.val], [j]) ∈ M.pairs
        · obtain ⟨i, hi⟩ := hm
          refine Or.inl ⟨(i, ⟨j, hj⟩), hi, r, ⟨hr, ?_⟩, rfl⟩
          rintro ⟨⟨q, r'⟩, ⟨⟨_, _⟩, hmem⟩, rfl⟩
          exact hnot ⟨(i.val :: q, j :: r'), hmem, rfl⟩
        · refine Or.inr ⟨⟨j, hj⟩, ?_, r, hr, rfl⟩
          rintro ⟨⟨i, j'⟩, hij, hj_eq⟩
          dsimp only at hj_eq
          have : j' = ⟨j, hj⟩ := hj_eq
          subst this
          exact hm ⟨i, hij⟩
    · rintro (⟨⟨i, j⟩, hij, r, ⟨hr, hrnot⟩, rfl⟩ | ⟨j, hjno, r, hr, rfl⟩)
      · refine ⟨(RawRLT.cons_mem_positions_bag cs₂ j.val r).mpr ⟨j.isLt, hr⟩, ?_⟩
        rintro ⟨⟨v, w'⟩, hvw, hw_eq⟩
        dsimp only at hw_eq
        subst hw_eq
        cases v with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons i' q =>
          have hhd := M.head_mem_of_cons_mem hvw
          have hieq : i' = i.val := by
            have := (M.one_to_one _ hhd _ hij).mpr rfl
            injection this
          subst hieq
          have hvpos := (M.mem_positions _ hvw).1
          rw [optPositions_some, RawRLT.cons_mem_positions_bag] at hvpos
          exact hrnot ⟨(q, r), ⟨⟨hvpos.2, hr⟩, hvw⟩, rfl⟩
      · refine ⟨(RawRLT.cons_mem_positions_bag cs₂ j.val r).mpr ⟨j.isLt, hr⟩, ?_⟩
        rintro ⟨⟨v, w'⟩, hvw, hw_eq⟩
        dsimp only at hw_eq
        subst hw_eq
        cases v with
        | nil =>
          have hlen := M.length_eq_of_mem hvw
          simp at hlen
        | cons i q =>
          have hhd := M.head_mem_of_cons_mem hvw
          have hvpos := (M.mem_positions _ hvw).1
          rw [optPositions_some, RawRLT.cons_mem_positions_bag] at hvpos
          exact hjno ⟨(⟨i, hvpos.1⟩, j), hhd, rfl⟩
  have hsum_unmR :
      ∑ w ∈ M.unmatchedRight, γ.cost none (optNodeLabelAt (some ⟨.bag cs₂, h₂⟩) w) =
        (∑ ij ∈ P, ∑ r ∈ (M.restrictBagChild ij.1 ij.2).unmatchedRight,
          γ.cost none (cs₂[ij.2.val].nodeLabelAt r)) +
        (∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ cs₂[j.val]) := by
    rw [hunmR_eq, Finset.sum_union]
    · congr 1
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [RawRLT.nodeLabelAt_bag_cons cs₂ ij.2.isLt]
        · intro a ha b hb hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          have h2 : a.2 = b.2 := Fin.ext (List.cons.inj heq).1.symm
          have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          have h1 : a.1 = b.1 := by
            have := (M.one_to_one _ ha' _ hb').mpr (by rw [h2])
            exact Fin.ext (List.cons.inj this).1
          exact hab (Prod.ext h1 h2)
      · rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [RawRLT.nodeLabelAt_bag_cons cs₂ j.isLt]
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rw [Finset.mem_image] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          exact hab (Fin.ext (List.cons.inj heq).1.symm)
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_biUnion] at hw1 hw2
      obtain ⟨ij, hij, hw1⟩ := hw1
      obtain ⟨j, hj, hw2⟩ := hw2
      rw [Finset.mem_image] at hw1 hw2
      obtain ⟨_, _, rfl⟩ := hw1
      obtain ⟨_, _, heq⟩ := hw2
      have hjeq : j = ij.2 := Fin.ext (List.cons.inj heq).1
      rw [Finset.mem_sdiff] at hj
      exact hj.2 (Finset.mem_image.mpr ⟨ij, hij, hjeq.symm⟩)
  simp only [EditMapping.cost_eq_sum]
  rw [hsum_pairs, hsum_unmL, hsum_unmR]
  simp only [optNodeLabelAt_some, Finset.sum_add_distrib]
  linarith

/-- Reconstruct an edit distance mapping between two Object trees from a partial matching `P` of
key-equal child pairs and a family of child mappings `Mchild`. -/
def EditMapping.ofObjChildren {cs₁ cs₂ : List (String × RawRLT Num)}
    (h₁ : (RawRLT.object cs₁).IsValid) (h₂ : (RawRLT.object cs₂).IsValid)
    (P : Finset (Fin cs₁.length × Fin cs₂.length))
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)
    (hkey : ∀ p ∈ P, (cs₁[p.1.val]).1 = (cs₂[p.2.val]).1)
    (Mchild : ∀ (i : Fin cs₁.length) (j : Fin cs₂.length),
      EditMapping
        (some ⟨(cs₁[i.val]).2,
          by cases h₁ with | object _ _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩)
        (some ⟨(cs₂[j.val]).2,
          by cases h₂ with | object _ _ hcs => exact hcs _ (List.getElem_mem j.isLt)⟩)) :
    EditMapping (some ⟨.object cs₁, h₁⟩) (some ⟨.object cs₂, h₂⟩) where
  pairs := insert ([], [])
    (P.biUnion fun ij ↦ (Mchild ij.1 ij.2).pairs.image fun q ↦ (ij.1.val :: q.1, ij.2.val :: q.2))
  mem_positions p hp := by
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact ⟨RawRLT.nil_mem_positions _, RawRLT.nil_mem_positions _⟩
    · rw [Finset.mem_biUnion] at hp
      obtain ⟨ij, _, hp⟩ := hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hpos := (Mchild ij.1 ij.2).mem_positions q hq
      exact ⟨(RawRLT.cons_mem_positions_object cs₁ ij.1.val q.1).mpr ⟨ij.1.isLt, hpos.1⟩,
        (RawRLT.cons_mem_positions_object cs₂ ij.2.val q.2).mpr ⟨ij.2.isLt, hpos.2⟩⟩
  same_type p hp := by
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · simp
    · rw [Finset.mem_biUnion] at hp
      obtain ⟨ij, _, hp⟩ := hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hst := (Mchild ij.1 ij.2).same_type q hq
      simpa [RawRLT.nodeTypeAt_object_cons cs₁ ij.1.isLt,
        RawRLT.nodeTypeAt_object_cons cs₂ ij.2.isLt,
        RawRLT.dataTypeAt_object_cons cs₁ ij.1.isLt,
        RawRLT.dataTypeAt_object_cons cs₂ ij.2.isLt] using hst
  one_to_one p₁ hp₁ p₂ hp₂ := by
    rw [Finset.mem_insert] at hp₁ hp₂
    rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
    · simp
    · rw [Finset.mem_biUnion] at hp₂
      obtain ⟨_, _, hp₂⟩ := hp₂
      rw [Finset.mem_image] at hp₂
      obtain ⟨_, _, rfl⟩ := hp₂
      simp
    · rw [Finset.mem_biUnion] at hp₁
      obtain ⟨_, _, hp₁⟩ := hp₁
      rw [Finset.mem_image] at hp₁
      obtain ⟨_, _, rfl⟩ := hp₁
      simp
    · rw [Finset.mem_biUnion] at hp₁ hp₂
      obtain ⟨ij₁, hij₁, hp₁⟩ := hp₁
      obtain ⟨ij₂, hij₂, hp₂⟩ := hp₂
      rw [Finset.mem_image] at hp₁ hp₂
      obtain ⟨q₁, hq₁, rfl⟩ := hp₁
      obtain ⟨q₂, hq₂, rfl⟩ := hp₂
      constructor
      · intro hfst
        have hi : ij₁.1 = ij₂.1 := Fin.ext (List.cons.inj hfst).1
        have hj : ij₁.2 = ij₂.2 := (h11 ij₁ hij₁ ij₂ hij₂).mp hi
        have hij : ij₁ = ij₂ := Prod.ext hi hj
        subst hij
        have hq2 := ((Mchild ij₁.1 ij₁.2).one_to_one q₁ hq₁ q₂ hq₂).mp (List.cons.inj hfst).2
        simp [hq2]
      · intro hsnd
        have hj : ij₁.2 = ij₂.2 := Fin.ext (List.cons.inj hsnd).1
        have hi : ij₁.1 = ij₂.1 := (h11 ij₁ hij₁ ij₂ hij₂).mpr hj
        have hij : ij₁ = ij₂ := Prod.ext hi hj
        subst hij
        have hq1 := ((Mchild ij₁.1 ij₁.2).one_to_one q₁ hq₁ q₂ hq₂).mpr (List.cons.inj hsnd).2
        simp [hq1]
  parent_mem p hp := by
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [Finset.mem_biUnion] at hp
      obtain ⟨ij, hij, hp⟩ := hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rcases (Mchild ij.1 ij.2).parent_mem q hq with ⟨h1q, h2q⟩ | ⟨h1q, h2q, hpar⟩
      · refine Or.inr ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩
        simp [h1q, h2q]
      · refine Or.inr ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, Finset.mem_insert_of_mem ?_⟩
        rw [List.dropLast_cons_of_ne_nil h1q, List.dropLast_cons_of_ne_nil h2q]
        exact Finset.mem_biUnion.mpr ⟨ij, hij, Finset.mem_image.mpr ⟨_, hpar, rfl⟩⟩
  edge_label_eq p hp hne hobj := by
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact absurd rfl hne
    · rw [Finset.mem_biUnion] at hp
      obtain ⟨ij, hij, hp⟩ := hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rcases (Mchild ij.1 ij.2).parent_mem q hq with ⟨h1q, h2q⟩ | ⟨h1q, h2q, _⟩
      · simp only [h1q, h2q, optEdgeLabelAt_some, RawRLT.edgeLabelAt_object_singleton cs₁ ij.1.isLt,
          RawRLT.edgeLabelAt_object_singleton cs₂ ij.2.isLt, Option.some.injEq]
        exact hkey ij hij
      · rw [List.dropLast_cons_of_ne_nil h1q] at hobj
        have hobj' : optNodeTypeAt
            (some ⟨(cs₁[ij.1.val]).2,
              by cases h₁ with | object _ _ hcs => exact hcs _ (List.getElem_mem ij.1.isLt)⟩)
            q.1.dropLast = some .object := by
          simpa [RawRLT.nodeTypeAt_object_cons cs₁ ij.1.isLt] using hobj
        have hedge := (Mchild ij.1 ij.2).edge_label_eq q hq h1q hobj'
        simpa [RawRLT.edgeLabelAt_object_cons_of_ne_nil cs₁ ij.1.isLt h1q,
          RawRLT.edgeLabelAt_object_cons_of_ne_nil cs₂ ij.2.isLt h2q] using hedge

/-- Cost of `EditMapping.ofObjChildren` equals the sum of child mapping costs plus unmatched
subtree deletion/insertion costs. -/
theorem EditMapping.cost_ofObjChildren (γ : CostFunction Num)
    {cs₁ cs₂ : List (String × RawRLT Num)}
    (h₁ : (RawRLT.object cs₁).IsValid) (h₂ : (RawRLT.object cs₂).IsValid)
    (P : Finset (Fin cs₁.length × Fin cs₂.length))
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)
    (hkey : ∀ p ∈ P, (cs₁[p.1.val]).1 = (cs₂[p.2.val]).1)
    (Mchild : ∀ (i : Fin cs₁.length) (j : Fin cs₂.length),
      EditMapping
        (some ⟨(cs₁[i.val]).2,
          by cases h₁ with | object _ _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩)
        (some ⟨(cs₂[j.val]).2,
          by cases h₂ with | object _ _ hcs => exact hcs _ (List.getElem_mem j.isLt)⟩)) :
    (EditMapping.ofObjChildren h₁ h₂ P h11 hkey Mchild).cost γ =
      (∑ ij ∈ P, (Mchild ij.1 ij.2).cost γ) +
      (∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ (cs₁[i.val]).2) +
      (∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ (cs₂[j.val]).2) := by
  let M := EditMapping.ofObjChildren h₁ h₂ P h11 hkey Mchild
  have hroot : ([], []) ∈ M.pairs := Finset.mem_insert_self _ _
  rw [M.cost_eq_sum_objChildren γ hroot]
  let P_act := M.objChildPairs
  have hP_sub : P_act ⊆ P := by
    intro ij hij
    simp only [P_act, EditMapping.objChildPairs, Finset.mem_filter, M, EditMapping.ofObjChildren,
      Finset.mem_insert, Prod.mk.injEq, List.cons_ne_nil, and_self, false_or, Finset.mem_biUnion,
      Finset.mem_image] at hij
    obtain ⟨_, ab, hab, _, _, h1, h2⟩ := hij
    exact (Prod.ext (Fin.ext (List.cons.inj h1).1) (Fin.ext (List.cons.inj h2).1)) ▸ hab
  have hrestrict_eq : ∀ ij ∈ P, M.restrictObjChild ij.1 ij.2 = Mchild ij.1 ij.2 := by
    intro ij hij
    apply EditMapping.ext
    ext ⟨q₁, q₂⟩
    simp only [EditMapping.restrictObjChild, M, EditMapping.ofObjChildren, Finset.mem_filter,
      Finset.mem_product, Finset.mem_insert, Prod.mk.injEq, List.cons_ne_nil, and_self, false_or,
      Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ab, hab, r, hr, h1, h2⟩
      have hab_eq : ab = ij := Prod.ext (Fin.ext (List.cons.inj h1).1)
        (Fin.ext (List.cons.inj h2).1)
      subst hab_eq
      have hq1 : r.1 = q₁ := (List.cons.inj h1).2
      have hq2 : r.2 = q₂ := (List.cons.inj h2).2
      exact (Prod.ext hq1 hq2 : r = (q₁, q₂)) ▸ hr
    · intro hq
      have hpos := (Mchild ij.1 ij.2).mem_positions _ hq
      exact ⟨⟨hpos.1, hpos.2⟩, ij, hij, (q₁, q₂), hq, rfl, rfl⟩
  have hcongr : ∑ ij ∈ P_act, (M.restrictObjChild ij.1 ij.2).cost γ =
      ∑ ij ∈ P_act, (Mchild ij.1 ij.2).cost γ :=
    Finset.sum_congr rfl fun ij hij ↦ by rw [hrestrict_eq ij (hP_sub hij)]
  rw [hcongr]
  refine sum_childPairs_rebalance hP_sub h11
    (fun ij ↦ (Mchild ij.1 ij.2).cost γ)
    (fun i ↦ delTreeCost γ (cs₁[i.val]).2)
    (fun j ↦ insTreeCost γ (cs₂[j.val]).2) fun ij hij ↦ ?_
  rw [Finset.mem_sdiff] at hij
  have hempty : (Mchild ij.1 ij.2).pairs = ∅ :=
    (Mchild ij.1 ij.2).eq_empty_of_root_not_mem fun h0 ↦ hij.2 <|
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem <|
        Finset.mem_biUnion.mpr ⟨ij, hij.1, Finset.mem_image.mpr ⟨([], []), h0, rfl⟩⟩⟩
  rw [(Mchild ij.1 ij.2).cost_eq_cost_empty_of_pairs_eq_empty γ hempty]
  exact EditMapping.cost_empty_some_some γ _ _

/-- Reconstruct an edit distance mapping between two Bag trees from a partial matching `P` of
child indices and a family of child mappings `Mchild`. -/
def EditMapping.ofBagChildren {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    (P : Finset (Fin cs₁.length × Fin cs₂.length))
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)
    (Mchild : ∀ (i : Fin cs₁.length) (j : Fin cs₂.length),
      EditMapping
        (some ⟨cs₁[i.val],
          by cases h₁ with | bag _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩)
        (some ⟨cs₂[j.val],
          by cases h₂ with | bag _ hcs => exact hcs _ (List.getElem_mem j.isLt)⟩)) :
    EditMapping (some ⟨.bag cs₁, h₁⟩) (some ⟨.bag cs₂, h₂⟩) where
  pairs := insert ([], [])
    (P.biUnion fun ij ↦ (Mchild ij.1 ij.2).pairs.image fun q ↦ (ij.1.val :: q.1, ij.2.val :: q.2))
  mem_positions p hp := by
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact ⟨RawRLT.nil_mem_positions _, RawRLT.nil_mem_positions _⟩
    · rw [Finset.mem_biUnion] at hp
      obtain ⟨ij, _, hp⟩ := hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hpos := (Mchild ij.1 ij.2).mem_positions q hq
      exact ⟨(RawRLT.cons_mem_positions_bag cs₁ ij.1.val q.1).mpr ⟨ij.1.isLt, hpos.1⟩,
        (RawRLT.cons_mem_positions_bag cs₂ ij.2.val q.2).mpr ⟨ij.2.isLt, hpos.2⟩⟩
  same_type p hp := by
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · simp
    · rw [Finset.mem_biUnion] at hp
      obtain ⟨ij, _, hp⟩ := hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have hst := (Mchild ij.1 ij.2).same_type q hq
      simpa [RawRLT.nodeTypeAt_bag_cons cs₁ ij.1.isLt,
        RawRLT.nodeTypeAt_bag_cons cs₂ ij.2.isLt,
        RawRLT.dataTypeAt_bag_cons cs₁ ij.1.isLt,
        RawRLT.dataTypeAt_bag_cons cs₂ ij.2.isLt] using hst
  one_to_one p₁ hp₁ p₂ hp₂ := by
    rw [Finset.mem_insert] at hp₁ hp₂
    rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
    · simp
    · rw [Finset.mem_biUnion] at hp₂
      obtain ⟨_, _, hp₂⟩ := hp₂
      rw [Finset.mem_image] at hp₂
      obtain ⟨_, _, rfl⟩ := hp₂
      simp
    · rw [Finset.mem_biUnion] at hp₁
      obtain ⟨_, _, hp₁⟩ := hp₁
      rw [Finset.mem_image] at hp₁
      obtain ⟨_, _, rfl⟩ := hp₁
      simp
    · rw [Finset.mem_biUnion] at hp₁ hp₂
      obtain ⟨ij₁, hij₁, hp₁⟩ := hp₁
      obtain ⟨ij₂, hij₂, hp₂⟩ := hp₂
      rw [Finset.mem_image] at hp₁ hp₂
      obtain ⟨q₁, hq₁, rfl⟩ := hp₁
      obtain ⟨q₂, hq₂, rfl⟩ := hp₂
      constructor
      · intro hfst
        have hi : ij₁.1 = ij₂.1 := Fin.ext (List.cons.inj hfst).1
        have hj : ij₁.2 = ij₂.2 := (h11 ij₁ hij₁ ij₂ hij₂).mp hi
        have hij : ij₁ = ij₂ := Prod.ext hi hj
        subst hij
        have hq2 := ((Mchild ij₁.1 ij₁.2).one_to_one q₁ hq₁ q₂ hq₂).mp (List.cons.inj hfst).2
        simp [hq2]
      · intro hsnd
        have hj : ij₁.2 = ij₂.2 := Fin.ext (List.cons.inj hsnd).1
        have hi : ij₁.1 = ij₂.1 := (h11 ij₁ hij₁ ij₂ hij₂).mpr hj
        have hij : ij₁ = ij₂ := Prod.ext hi hj
        subst hij
        have hq1 := ((Mchild ij₁.1 ij₁.2).one_to_one q₁ hq₁ q₂ hq₂).mpr (List.cons.inj hsnd).2
        simp [hq1]
  parent_mem p hp := by
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [Finset.mem_biUnion] at hp
      obtain ⟨ij, hij, hp⟩ := hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rcases (Mchild ij.1 ij.2).parent_mem q hq with ⟨h1q, h2q⟩ | ⟨h1q, h2q, hpar⟩
      · refine Or.inr ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩
        simp [h1q, h2q]
      · refine Or.inr ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, Finset.mem_insert_of_mem ?_⟩
        rw [List.dropLast_cons_of_ne_nil h1q, List.dropLast_cons_of_ne_nil h2q]
        exact Finset.mem_biUnion.mpr ⟨ij, hij, Finset.mem_image.mpr ⟨_, hpar, rfl⟩⟩
  edge_label_eq p hp hne hobj := by
    rw [Finset.mem_insert] at hp
    rcases hp with rfl | hp
    · exact absurd rfl hne
    · rw [Finset.mem_biUnion] at hp
      obtain ⟨ij, _, hp⟩ := hp
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rcases (Mchild ij.1 ij.2).parent_mem q hq with ⟨h1q, _⟩ | ⟨h1q, h2q, _⟩
      · simp [h1q] at hobj
      · rw [List.dropLast_cons_of_ne_nil h1q] at hobj
        have hobj' : optNodeTypeAt
            (some ⟨cs₁[ij.1.val],
              by cases h₁ with | bag _ hcs => exact hcs _ (List.getElem_mem ij.1.isLt)⟩)
            q.1.dropLast = some .object := by
          simpa [RawRLT.nodeTypeAt_bag_cons cs₁ ij.1.isLt] using hobj
        have hedge := (Mchild ij.1 ij.2).edge_label_eq q hq h1q hobj'
        simpa [RawRLT.edgeLabelAt_bag_cons_of_ne_nil cs₁ ij.1.isLt h1q,
          RawRLT.edgeLabelAt_bag_cons_of_ne_nil cs₂ ij.2.isLt h2q] using hedge

/-- Cost of `EditMapping.ofBagChildren` equals the sum of child mapping costs plus unmatched
subtree deletion/insertion costs. -/
theorem EditMapping.cost_ofBagChildren (γ : CostFunction Num)
    {cs₁ cs₂ : List (RawRLT Num)}
    (h₁ : (RawRLT.bag cs₁).IsValid) (h₂ : (RawRLT.bag cs₂).IsValid)
    (P : Finset (Fin cs₁.length × Fin cs₂.length))
    (h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2)
    (Mchild : ∀ (i : Fin cs₁.length) (j : Fin cs₂.length),
      EditMapping
        (some ⟨cs₁[i.val],
          by cases h₁ with | bag _ hcs => exact hcs _ (List.getElem_mem i.isLt)⟩)
        (some ⟨cs₂[j.val],
          by cases h₂ with | bag _ hcs => exact hcs _ (List.getElem_mem j.isLt)⟩)) :
    (EditMapping.ofBagChildren h₁ h₂ P h11 Mchild).cost γ =
      (∑ ij ∈ P, (Mchild ij.1 ij.2).cost γ) +
      (∑ i ∈ Finset.univ \ P.image Prod.fst, delTreeCost γ cs₁[i.val]) +
      (∑ j ∈ Finset.univ \ P.image Prod.snd, insTreeCost γ cs₂[j.val]) := by
  let M := EditMapping.ofBagChildren h₁ h₂ P h11 Mchild
  have hroot : ([], []) ∈ M.pairs := Finset.mem_insert_self _ _
  rw [M.cost_eq_sum_bagChildren γ hroot]
  let P_act := M.bagChildPairs
  have hP_sub : P_act ⊆ P := by
    intro ij hij
    simp only [P_act, EditMapping.bagChildPairs, Finset.mem_filter, M, EditMapping.ofBagChildren,
      Finset.mem_insert, Prod.mk.injEq, List.cons_ne_nil, and_self, false_or, Finset.mem_biUnion,
      Finset.mem_image] at hij
    obtain ⟨_, ab, hab, _, _, h1, h2⟩ := hij
    exact (Prod.ext (Fin.ext (List.cons.inj h1).1) (Fin.ext (List.cons.inj h2).1)) ▸ hab
  have hrestrict_eq : ∀ ij ∈ P, M.restrictBagChild ij.1 ij.2 = Mchild ij.1 ij.2 := by
    intro ij hij
    apply EditMapping.ext
    ext ⟨q₁, q₂⟩
    simp only [EditMapping.restrictBagChild, M, EditMapping.ofBagChildren, Finset.mem_filter,
      Finset.mem_product, Finset.mem_insert, Prod.mk.injEq, List.cons_ne_nil, and_self, false_or,
      Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ab, hab, r, hr, h1, h2⟩
      have hab_eq : ab = ij := Prod.ext (Fin.ext (List.cons.inj h1).1)
        (Fin.ext (List.cons.inj h2).1)
      subst hab_eq
      have hq1 : r.1 = q₁ := (List.cons.inj h1).2
      have hq2 : r.2 = q₂ := (List.cons.inj h2).2
      exact (Prod.ext hq1 hq2 : r = (q₁, q₂)) ▸ hr
    · intro hq
      have hpos := (Mchild ij.1 ij.2).mem_positions _ hq
      exact ⟨⟨hpos.1, hpos.2⟩, ij, hij, (q₁, q₂), hq, rfl, rfl⟩
  have hcongr : ∑ ij ∈ P_act, (M.restrictBagChild ij.1 ij.2).cost γ =
      ∑ ij ∈ P_act, (Mchild ij.1 ij.2).cost γ :=
    Finset.sum_congr rfl fun ij hij ↦ by rw [hrestrict_eq ij (hP_sub hij)]
  rw [hcongr]
  refine sum_childPairs_rebalance hP_sub h11
    (fun ij ↦ (Mchild ij.1 ij.2).cost γ)
    (fun i ↦ delTreeCost γ cs₁[i.val])
    (fun j ↦ insTreeCost γ cs₂[j.val]) fun ij hij ↦ ?_
  rw [Finset.mem_sdiff] at hij
  have hempty : (Mchild ij.1 ij.2).pairs = ∅ :=
    (Mchild ij.1 ij.2).eq_empty_of_root_not_mem fun h0 ↦ hij.2 <|
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem <|
        Finset.mem_biUnion.mpr ⟨ij, hij.1, Finset.mem_image.mpr ⟨([], []), h0, rfl⟩⟩⟩
  rw [(Mchild ij.1 ij.2).cost_eq_cost_empty_of_pairs_eq_empty γ hempty]
  exact EditMapping.cost_empty_some_some γ _ _

/-- Value-node singleton mapping between two compatible Value leaves. -/
def EditMapping.ofValuePair {v₁ v₂ : JsonValue Num} (hτ : v₁.dataType = v₂.dataType) :
    EditMapping (some (RLT.value v₁)) (some (RLT.value v₂)) where
  pairs := {([], [])}
  mem_positions p hp := by
    rw [Finset.mem_singleton] at hp
    subst hp
    exact ⟨by simp, by simp⟩
  same_type p hp := by
    rw [Finset.mem_singleton] at hp
    subst hp
    simpa using hτ
  one_to_one p₁ hp₁ p₂ hp₂ := by
    rw [Finset.mem_singleton] at hp₁ hp₂
    subst hp₁; subst hp₂; simp
  parent_mem p hp := by
    rw [Finset.mem_singleton] at hp
    subst hp; exact Or.inl ⟨rfl, rfl⟩
  edge_label_eq p hp hne _ := by
    rw [Finset.mem_singleton] at hp
    subst hp; exact absurd rfl hne

/-- Cost of `EditMapping.ofValuePair` equals `γ(v₁, v₂)`. -/
@[simp] theorem EditMapping.cost_ofValuePair (γ : CostFunction Num) {v₁ v₂ : JsonValue Num}
    (hτ : v₁.dataType = v₂.dataType) :
    (EditMapping.ofValuePair hτ).cost γ = γ.cost (some (.value v₁)) (some (.value v₂)) := by
  have hunmL : (EditMapping.ofValuePair hτ).unmatchedLeft = ∅ := by
    ext x
    simp [EditMapping.unmatchedLeft_eq_sdiff, EditMapping.ofValuePair]
  have hunmR : (EditMapping.ofValuePair hτ).unmatchedRight = ∅ := by
    ext x
    simp [EditMapping.unmatchedRight_eq_sdiff, EditMapping.ofValuePair]
  rw [EditMapping.cost_eq_sum, hunmL, hunmR]
  simp [EditMapping.ofValuePair]

/-- Any root-preserving mapping between two Value leaves has cost `γ(v₁, v₂)`. -/
theorem EditMapping.cost_eq_value_of_root_mem (γ : CostFunction Num)
    {v₁ v₂ : JsonValue Num} {h₁ : (RawRLT.value v₁).IsValid} {h₂ : (RawRLT.value v₂).IsValid}
    (M : EditMapping (some ⟨.value v₁, h₁⟩) (some ⟨.value v₂, h₂⟩))
    (hroot : ([], []) ∈ M.pairs) :
    M.cost γ = γ.cost (some (.value v₁)) (some (.value v₂)) := by
  have hpairs : M.pairs = {([], [])} := by
    ext ⟨p₁, p₂⟩
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      have hpos := M.mem_positions _ hp
      simp only [optPositions_some, RawRLT.mem_positions_value] at hpos
      exact Prod.ext hpos.1 hpos.2
    · intro h; rw [h]; exact hroot
  have hunmL : M.unmatchedLeft = ∅ := by
    ext x
    simp [EditMapping.unmatchedLeft_eq_sdiff, hpairs]
  have hunmR : M.unmatchedRight = ∅ := by
    ext x
    simp [EditMapping.unmatchedRight_eq_sdiff, hpairs]
  rw [EditMapping.cost_eq_sum, hpairs, hunmL, hunmR]
  simp

/-- Every HMIL-equivalent pair of valid RLTs admits a zero-cost edit distance mapping. -/
theorem EditMapping.exists_zero_cost_of_rltEquiv (γ : CostFunction Num) {T₁ T₂ : RLT Num}
    (h : RLTEquiv T₁ T₂) : ∃ M : EditMapping (some T₁) (some T₂), M.cost γ = 0 := by
  obtain ⟨r₁, hr₁⟩ := T₁
  obtain ⟨r₂, hr₂⟩ := T₂
  change RawRLT.Equiv r₁ r₂ at h
  induction h with
  | value val =>
    cases hr₁
    cases hr₂
    refine ⟨EditMapping.ofValuePair (v₁ := val) (v₂ := val) rfl, ?_⟩
    exact (EditMapping.cost_ofValuePair γ (v₁ := val) (v₂ := val) rfl).trans (γ.cost_self _)
  | @object cs₁ cs₂ σ hkey _ ih =>
    have hcs₁ : ∀ p ∈ cs₁, p.2.IsValid := by cases hr₁ with | object _ _ h => exact h
    have hcs₂ : ∀ p ∈ cs₂, p.2.IsValid := by cases hr₂ with | object _ _ h => exact h
    have hchild : ∀ i : Fin cs₁.length, ∃ M : EditMapping
        (some ⟨(cs₁[i.val]).2, hcs₁ _ (List.getElem_mem i.isLt)⟩)
        (some ⟨(cs₂[(σ i).val]).2, hcs₂ _ (List.getElem_mem (σ i).isLt)⟩), M.cost γ = 0 :=
      fun i ↦ ih i (hcs₁ _ (List.getElem_mem i.isLt)) (hcs₂ _ (List.getElem_mem (σ i).isLt))
    choose Mc hMc using hchild
    let P : Finset (Fin cs₁.length × Fin cs₂.length) := Finset.univ.image fun i ↦ (i, σ i)
    have h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_image] at hp₁ hp₂
      obtain ⟨i₁, _, rfl⟩ := hp₁
      obtain ⟨i₂, _, rfl⟩ := hp₂
      exact ⟨fun h ↦ congrArg σ h, fun h ↦ σ.injective h⟩
    have hkeyP : ∀ p ∈ P, (cs₁[p.1.val]).1 = (cs₂[p.2.val]).1 := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨i, _, rfl⟩ := hp
      exact hkey i
    let Mchild : ∀ (i : Fin cs₁.length) (j : Fin cs₂.length), EditMapping
        (some ⟨(cs₁[i.val]).2, hcs₁ _ (List.getElem_mem i.isLt)⟩)
        (some ⟨(cs₂[j.val]).2, hcs₂ _ (List.getElem_mem j.isLt)⟩) := fun i j ↦
      if hji : j = σ i then hji ▸ Mc i else EditMapping.empty _ _
    refine ⟨EditMapping.ofObjChildren hr₁ hr₂ P h11 hkeyP Mchild, ?_⟩
    rw [EditMapping.cost_ofObjChildren γ hr₁ hr₂ P h11 hkeyP Mchild]
    have hL : Finset.univ \ P.image Prod.fst = ∅ := by
      ext i; simp [P]
    have hR : Finset.univ \ P.image Prod.snd = ∅ := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, P,
        Finset.notMem_empty, iff_false, not_not]
      exact ⟨(σ.symm j, j), ⟨σ.symm j, by simp⟩, rfl⟩
    have hsum : ∑ ij ∈ P, (Mchild ij.1 ij.2).cost γ = 0 := by
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_image] at hij
      obtain ⟨i, _, rfl⟩ := hij
      simpa [Mchild] using hMc i
    simp [hL, hR, hsum]
  | @bag cs₁ cs₂ σ _ ih =>
    have hcs₁ : ∀ c ∈ cs₁, c.IsValid := by cases hr₁ with | bag _ h => exact h
    have hcs₂ : ∀ c ∈ cs₂, c.IsValid := by cases hr₂ with | bag _ h => exact h
    have hchild : ∀ i : Fin cs₁.length, ∃ M : EditMapping
        (some ⟨cs₁[i.val], hcs₁ _ (List.getElem_mem i.isLt)⟩)
        (some ⟨cs₂[(σ i).val], hcs₂ _ (List.getElem_mem (σ i).isLt)⟩), M.cost γ = 0 :=
      fun i ↦ ih i (hcs₁ _ (List.getElem_mem i.isLt)) (hcs₂ _ (List.getElem_mem (σ i).isLt))
    choose Mc hMc using hchild
    let P : Finset (Fin cs₁.length × Fin cs₂.length) := Finset.univ.image fun i ↦ (i, σ i)
    have h11 : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 ↔ p₁.2 = p₂.2 := by
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mem_image] at hp₁ hp₂
      obtain ⟨i₁, _, rfl⟩ := hp₁
      obtain ⟨i₂, _, rfl⟩ := hp₂
      exact ⟨fun h ↦ congrArg σ h, fun h ↦ σ.injective h⟩
    let Mchild : ∀ (i : Fin cs₁.length) (j : Fin cs₂.length), EditMapping
        (some ⟨cs₁[i.val], hcs₁ _ (List.getElem_mem i.isLt)⟩)
        (some ⟨cs₂[j.val], hcs₂ _ (List.getElem_mem j.isLt)⟩) := fun i j ↦
      if hji : j = σ i then hji ▸ Mc i else EditMapping.empty _ _
    refine ⟨EditMapping.ofBagChildren hr₁ hr₂ P h11 Mchild, ?_⟩
    rw [EditMapping.cost_ofBagChildren γ hr₁ hr₂ P h11 Mchild]
    have hL : Finset.univ \ P.image Prod.fst = ∅ := by
      ext i; simp [P]
    have hR : Finset.univ \ P.image Prod.snd = ∅ := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, P,
        Finset.notMem_empty, iff_false, not_not]
      exact ⟨(σ.symm j, j), ⟨σ.symm j, by simp⟩, rfl⟩
    have hsum : ∑ ij ∈ P, (Mchild ij.1 ij.2).cost γ = 0 := by
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_image] at hij
      obtain ⟨i, _, rfl⟩ := hij
      simpa [Mchild] using hMc i
    simp [hL, hR, hsum]

/-- Every `OptRLTEquiv`-equivalent pair of optional RLTs admits a zero-cost edit mapping. -/
theorem EditMapping.exists_zero_cost_of_optRLTEquiv (γ : CostFunction Num)
    {T₁ T₂ : Option (RLT Num)} (h : OptRLTEquiv T₁ T₂) :
    ∃ M : EditMapping T₁ T₂, M.cost γ = 0 := by
  cases T₁ with
  | none =>
    cases T₂ with
    | none => exact ⟨EditMapping.empty none none, EditMapping.cost_empty_none_none γ⟩
    | some _ => cases h
  | some A =>
    cases T₂ with
    | none => cases h
    | some B => exact EditMapping.exists_zero_cost_of_rltEquiv γ h

end ChildDecomposition

end Papers.arxiv_2208_00782
